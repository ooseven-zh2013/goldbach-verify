import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5d
import Conjectures.Bsd.ClosureTiltOfDense
import Conjectures.Bsd.ClosureFreshSource
import Conjectures.Bsd.ClosureExportRadcomC03ext5e
import Conjectures.Bsd.ClosureExportRadcomC03ext5e.ShaFlags
import Conjectures.Bsd.ClosureExportRadcomC03ext5a.FlagAR
import Conjectures.Bsd.ClosureTiltOfSimple

open Conjectures.Bsd.SeedC03
open Coh Filter Topology

-- Adapted from openai/math, Apache-2.0, C03/Slope/{Heat,Anneal,FreshProof,
-- TiltCompat}.lean. Heat/Anneal layers reconstructed as HeatAux/AnnealAux
-- because Anneal.limit and the Heat schedule/step names are not exported.

namespace HeatAux

/-! ## Paths and schedule filters (source: `paths`, `schedule`) -/

/-- Length-`k` paths: `k` successive choices, each ranging over `atTop`.
The head of the list is the most recent choice, matching the source. -/
def pathsAux : ℕ → Filter (List ℕ)
  | 0 => pure []
  | k + 1 => (pathsAux k).bind fun l => atTop.map fun i => i :: l

/-- Common schedule filter: first choose a total length `N` (tending to
infinity), then a length-`N` path.  Several systems can share every step
choice by all converging along this one filter. -/
def scheduleAux : Filter (List ℕ) := atTop.bind pathsAux

theorem eventually_length_pathsAux (k : ℕ) :
    ∀ᶠ l in pathsAux k, l.length = k := by
  induction k with
  | zero => simp [pathsAux]
  | succ k ih => simpa only [pathsAux, eventually_bind, eventually_map,
      List.length_cons, Nat.succ.injEq, eventually_const] using ih

private lemma bind_neBot_aux {α β : Type*} (f : Filter α) (g : α → Filter β)
    [f.NeBot] (h : ∀ a, (g a).NeBot) : (f.bind g).NeBot := by
  rw [← frequently_true_iff_neBot]
  intro hn
  obtain ⟨a, ha⟩ := (eventually_bind.mp hn).exists
  have := h a
  obtain ⟨_, hb⟩ := ha.exists
  exact hb trivial

instance pathsAux_neBot (k : ℕ) : (pathsAux k).NeBot := by
  induction k with
  | zero => rw [pathsAux]; infer_instance
  | succ k ih => rw [pathsAux]; exact bind_neBot_aux _ _ fun _ => inferInstance

/-- Needed downstream for `tendsto_nhds_unique_of_eventuallyEq`
(together with a `T2Space S` instance at the instantiation site). -/
instance scheduleAux_neBot : scheduleAux.NeBot :=
  bind_neBot_aux _ _ fun _ => inferInstance

lemma scheduleAux_length_pos : ∀ᶠ l in scheduleAux, 0 < l.length := by
  rw [scheduleAux, eventually_bind]
  filter_upwards [eventually_gt_atTop 0] with N hn
  exact (eventually_length_pathsAux N).mono fun _ h => h.symm ▸ hn

/-! ## Generic slope type and projections -/

section Generic

variable {S : Type*} [TopologicalSpace S]
  (massOf momentOf : S → ℝ) (callOf : S → ℝ → ℝ)

/-- One annealing step (source: `Heat.Step`): mass and moment preserved,
call only increases, and eventually in the step choice `i` the new call
lies under the average of the old call at `t ± 2δ`, up to any `ε > 0`. -/
structure StepAux (δ : ℝ) (a : S) (b : ℕ → S) : Prop where
  mass (i) : massOf (b i) = massOf a
  moment (i) : momentOf (b i) = momentOf a
  lower (i t) : callOf a t ≤ callOf (b i) t
  upper (t : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop,
      callOf (b i) t ≤ (callOf a (t - 2 * δ) + callOf a (t + 2 * δ)) / 2 + ε

/-- Midpoint convexity estimate (source: `Heat.midpoint`).  Not needed
for the limit argument below; it is the piece the degree-level step
construction (source `Heat.step`, first half of `Heat.lean`) consumes,
so it is kept here in generic form for that later reconstruction.
Only convexity of `callOf a` itself is assumed. -/
lemma midpointAux {a : S}
    (hconv : ConvexOn ℝ Set.univ (callOf a)) (t δ : ℝ) :
    callOf a (t - δ) + callOf a (t + δ) ≤
      callOf a t + (callOf a (t - 2 * δ) + callOf a (t + 2 * δ)) / 2 := by
  have m (s : ℝ) := hconv.2 (Set.mem_univ t) (Set.mem_univ s)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at m
  have x := m (t - 2 * δ)
  have y := m (t + 2 * δ)
  rw [show 1 / 2 * t + 1 / 2 * (t - 2 * δ) = t - δ by ring] at x
  rw [show 1 / 2 * t + 1 / 2 * (t + 2 * δ) = t + δ by ring] at y
  linear_combination x + y

/-- An annealing system prepared for total length `N`
(source: the structure after `schedule_length_pos` in `Heat.lean`).
`f N l` is the state after the steps in `l`, with step size `C / N`. -/
structure ProcAux (a : S) (f : ℕ → List ℕ → S) (C : ℝ) : Prop where
  start : ∀ ⦃N⦄, 0 < N → f N [] = a
  step : ∀ ⦃N : ℕ⦄ ⦃l : List ℕ⦄, l.length < N →
    StepAux massOf momentOf callOf (C / (N : ℝ)) (f N l) (fun i => f N (i :: l))

namespace ProcAux

variable {a : S} {f : ℕ → List ℕ → S} {C : ℝ}
  (p : ProcAux massOf momentOf callOf a f C) {N : ℕ}
include p

/-- Mass, moment and the call lower bound are preserved along any
short path of length `≤ N`.  Pure unfolding of `StepAux` fields. -/
lemma invariant (hn : 0 < N) {l : List ℕ} (le : l.length ≤ N) :
    massOf (f N l) = massOf a ∧ momentOf (f N l) = momentOf a ∧
      ∀ t, callOf a t ≤ callOf (f N l) t := by
  induction l with
  | nil => rw [p.start hn]; exact ⟨rfl, rfl, fun _ => le_rfl⟩
  | cons i l ih =>
    have lt : l.length < N := le
    obtain ⟨m, n, h⟩ := ih lt.le
    have s := p.step lt
    exact ⟨(s.mass i).trans m, (s.moment i).trans n,
      fun t => (h t).trans (s.lower i t)⟩

/-- Quadratic call bound propagated through `k ≤ N` steps: each step
adds at most `4 * M * (C / N)^2 + 1 / N^2` (the `1 / N^2` is the
`ε` fed to `StepAux.upper`).  Pure unfolding of `StepAux.upper`. -/
lemma quadratic (hn : 0 < N) {M t₀ b : ℝ}
    (h : ∀ t, callOf a t ≤ b + M * (t - t₀) ^ 2)
    {k : ℕ} (hk : k ≤ N) (t : ℝ) :
    ∀ᶠ l in pathsAux k, callOf (f N l) t ≤
      b + M * (t - t₀) ^ 2 + k * (4 * M * (C / (N : ℝ)) ^ 2 + 1 / (N : ℝ) ^ 2) := by
  induction k generalizing t with
  | zero => simpa [pathsAux, p.start hn] using h t
  | succ k ih =>
    have lt : k < N := hk
    rw [pathsAux, eventually_bind]
    filter_upwards [ih lt.le (t - 2 * (C / (N : ℝ))),
      ih lt.le (t + 2 * (C / (N : ℝ))), eventually_length_pathsAux k]
      with l hl hr len
    have s := p.step (show l.length < N by omega)
    rw [eventually_map]
    filter_upwards [s.upper t (show 0 < 1 / (N : ℝ) ^ 2 by positivity)] with i hi
    push_cast
    linear_combination hi + hl / 2 + hr / 2

/-- After all `N` steps the call at `t` exceeds the initial call by at
most `ε + K / N`, for a constant `K` depending on `ε`, `C` and
`massOf a`.  This is the one place the call-Lipschitz bound is used,
and only for the initial `a`:
`hLip s t : |callOf a s - callOf a t| ≤ massOf a * |s - t|`
(source: `SLaw.call_lip`). -/
lemma error
    (hLip : ∀ s t, |callOf a s - callOf a t| ≤ massOf a * |s - t|)
    (t : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, ∀ ⦃N : ℕ⦄, 0 < N →
      ∀ᶠ l in pathsAux N, callOf (f N l) t ≤ callOf a t + ε + K / N := by
  let M := massOf a ^ 2 / (4 * ε)
  have h (s) : callOf a s ≤ callOf a t + ε + M * (s - t) ^ 2 := by
    have g : massOf a * |s - t| ≤ ε + M * |s - t| ^ 2 := by
      unfold M
      field_simp
      linear_combination sq_nonneg (2 * ε - massOf a * |s - t|)
    rw [sq_abs] at g
    linear_combination g + (abs_le.mp (hLip s t)).2
  refine ⟨4 * M * C ^ 2 + 1, ?_⟩
  intro N hn
  filter_upwards [ProcAux.quadratic massOf momentOf callOf p hn h le_rfl t] with l hl
  refine hl.trans_eq ?_
  rw [sub_self]
  field_simp
  ring

/-- The annealing limit along `scheduleAux` (source: the final
`limit` theorem of `Heat.lean`).

`hTendsto` is the generic `tendsto_of_call` principle for `S`:
convergence of mass, of moment, and of `callOf · t` for every `t`
implies convergence in `S`, along any filter.  `hLip` is the
call-Lipschitz bound for the initial `a` only, as in `error`. -/
theorem limit
    (hTendsto : ∀ {ι : Type} {l : Filter ι} {g : ι → S} {b : S},
      Tendsto (fun i => massOf (g i)) l (𝓝 (massOf b)) →
      Tendsto (fun i => momentOf (g i)) l (𝓝 (momentOf b)) →
      (∀ t, Tendsto (fun i => callOf (g i) t) l (𝓝 (callOf b t))) →
      Tendsto g l (𝓝 b))
    (hLip : ∀ s t, |callOf a s - callOf a t| ≤ massOf a * |s - t|) :
    Tendsto (fun l : List ℕ => f l.length l) scheduleAux (𝓝 a) := by
  refine @hTendsto (List ℕ) scheduleAux (fun l => f l.length l) a (tendsto_const_nhds.congr' ?_) (tendsto_const_nhds.congr' ?_) ?_
  · exact scheduleAux_length_pos.mono fun _ hp => (ProcAux.invariant massOf momentOf callOf p hp le_rfl).1.symm
  · exact scheduleAux_length_pos.mono fun _ hp => (ProcAux.invariant massOf momentOf callOf p hp le_rfl).2.1.symm
  intro t
  rw [tendsto_order]
  constructor
  · intro x hx
    exact scheduleAux_length_pos.mono fun _ hp =>
      hx.trans_le ((ProcAux.invariant massOf momentOf callOf p hp le_rfl).2.2 t)
  intro x hx
  have he : 0 < (x - callOf a t) / 2 := by linarith
  obtain ⟨K, hK⟩ := ProcAux.error massOf momentOf callOf p hLip t he
  rw [scheduleAux, eventually_bind]
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat K).eventually (gt_mem_nhds he)]
    with N hn hN
  filter_upwards [hK hn, eventually_length_pathsAux N] with l hl len
  rw [len]
  exact hl.trans_lt (by change K / (N : ℝ) < _ at hN; linarith)

end ProcAux

end Generic

end HeatAux

open HeatAux

namespace DegStepAux

variable {W : Coh} [W.Strict] [W.Metric] {X : W.G.Ob}

/-- Degree-level Heat step at `u := X.full`, with exactly the type of
the `heatStepAux` hypothesis in `anneal-aux.lean`.
Source: `step` in Heat.lean (first half), proof copied field by
field; see the file header for the unverified names. -/
theorem heatStepAux :
    ∀ {D : Deg W.G.Cut ℝ} {E : ℕ → Deg W.G.Cut ℝ},
      D.FullOn X.full → (∀ i, (E i).FullOn X.full) →
      (∀ i x, (E i).Reg x ↔ D.Reg x) →
      (∀ i, (E i).deg X.full = D.deg X.full) →
      ∀ g : ℕ → W.G.Cut → ℝ,
        (∀ i x, D.Reg x → (E i).deg x - D.deg x = g i x) →
        (∀ i x, D.Reg x → 0 ≤ g i x) →
        ∀ {δ : ℝ}, (∀ i x y, D.Reg x → D.Reg y →
          |g i x - g i y| ≤ δ * dist x y) →
        (∀ x, D.Reg x → Tendsto (fun i => g i x) atTop (𝓝 0)) →
        StepAux (fun s => s.mass) (fun s => s.moment) (fun s => s.call)
          δ D.slope (fun i => (E i).slope) := by
  intro D E hd he reg top g diff nn δ lip fresh
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    show (E i).slope.mass = D.slope.mass
    rw [(he i).mass, hd.mass]
  · intro i
    show (E i).slope.moment = D.slope.moment
    rw [(he i).moment, hd.moment, top]
  · intro i t
    show D.slope.call t ≤ (E i).slope.call t
    rw [hd.call, (he i).call, hd.H_le_iff]
    intro x hx
    refine le_trans ?_ ((he i).score_le_H t ((reg i x).mpr hx))
    unfold Deg.score
    linear_combination (nn i x hx) - diff i x hx
  · intro t ε pos
    show ∀ᶠ i in atTop,
      (E i).slope.call t ≤
        (D.slope.call (t - 2 * δ) + D.slope.call (t + 2 * δ)) / 2 + ε
    let x := D.hi t
    have hx : D.Opt t x := hd.hi_opt t
    filter_upwards [(fresh x hx.1).eventually (ge_mem_nhds pos)] with i hi
    rw [(he i).call, (he i).H_le_iff]
    intro y hy
    have y' := (reg i y).mp hy
    have l := (abs_le.mp (lip i x y hx.1 y')).1
    rw [DistRank.eq, d1_eq_sub] at l
    have v := hd.score_supermod hx.1 y' t
    rw [hx.2] at v
    have m := HeatAux.midpointAux (fun s => s.mass) (fun s => s.moment)
      (fun s => s.call) D.slope.call_convex t δ
    change D.slope.call (t - δ) + D.slope.call (t + δ) ≤
      D.slope.call t +
        (D.slope.call (t - 2 * δ) + D.slope.call (t + 2 * δ)) / 2 at m
    rw [hd.call, hd.call, hd.call t] at m
    have a := hd.score_le_H (t - δ) (hd.sup hx.1 y')
    have b := hd.score_le_H (t + δ) (hd.inf hx.1 y')
    unfold Deg.score at v a b ⊢
    change g i x ≤ ε at hi
    linear_combination v + m + a + b + l + hi + diff i y y'

/-!
## Assembling `procLimitAux` (draft fragment)

`anneal-aux.lean` also assumes

```
procLimitAux :
  ∀ {S : Type*} [TopologicalSpace S] {a : S} {f : ℕ → List ℕ → S} {C : ℝ}
    {massOf momentOf : S → ℝ} {callOf : S → ℝ → ℝ},
    ProcAux massOf momentOf callOf a f C →
    Tendsto (fun l : List ℕ => f l.length l) scheduleAux (𝓝 a)
```

That fully generic statement is NOT provable from slope facts (it is
false for arbitrary `S` and projections); what `AnnealAux.limit`
actually uses is only the slope instance
`S :=` (type of `D.slope`, never named),
`massOf := fun s => s.mass`, `momentOf := fun s => s.moment`,
`callOf := fun s => s.call`.  So at merge time either specialise the
`procLimitAux` hypothesis in `anneal-aux.lean` to that instance, or
inline the fragment below in `AnnealAux.limit` in place of
`procLimitAux p`.

The fragment assumes `HeatAux.ProcAux.limit` from `heat-aux.lean`
has been merged in above (it is not copied into this file): that
theorem takes a `tendsto_of_call`-shaped hypothesis and a
call-Lipschitz hypothesis for the initial slope only.  Both are
discharged by the slope lemmas listed in the header:

* `hTendsto := fun hm hM hc => tendsto_of_call hm hM hc`
  (source `SLaw.tendsto_of_call`; exported name/namespace unverified,
  and the implicit `{ι} {l} {f} {a}` must unify with the
  `∀ {ι} {l} {g} {b}` shape `ProcAux.limit` expects — the mass /
  moment / call goals there are stated with the projection lambdas,
  so beta-reduction must be accepted by unification, else wrap with
  `show`/`simpa only []` at merge time);
* `hLip := fun a s t => a.call_lip s t`
  (source `SLaw.call_lip`; dot form on the slope value).

With those two terms in hand the assembly is one line, as in the
generic fragment below (stated for arbitrary `S` and projections
with the two analytic facts as hypotheses, which is exactly the
shape `heat-aux.lean`'s `ProcAux.limit` consumes).
-/

/-- Generic assembly fragment: from a `tendsto_of_call`-shaped
principle and a call-Lipschitz bound, the `ProcAux` limit along
`scheduleAux`.  At the slope instance, feed
`hTendsto := fun hm hM hc => tendsto_of_call hm hM hc` and
`hLip := fun a s t => a.call_lip s t` (both unverified exported
names; see header).  `HeatAux.ProcAux.limit` is from
`heat-aux.lean` and must be merged in above this fragment. -/
theorem procLimitAux_of {S : Type*} [TopologicalSpace S]
    (massOf momentOf : S → ℝ) (callOf : S → ℝ → ℝ)
    (hTendsto : ∀ {ι : Type} {l : Filter ι} {g : ι → S} {b : S},
      Tendsto (fun i => massOf (g i)) l (𝓝 (massOf b)) →
      Tendsto (fun i => momentOf (g i)) l (𝓝 (momentOf b)) →
      (∀ t, Tendsto (fun i => callOf (g i) t) l (𝓝 (callOf b t))) →
      Tendsto g l (𝓝 b))
    (hLip : ∀ (a : S) (s t : ℝ),
      |callOf a s - callOf a t| ≤ massOf a * |s - t|) :
    ∀ {a : S} {f : ℕ → List ℕ → S} {C : ℝ},
      ProcAux massOf momentOf callOf a f C →
      Tendsto (fun l : List ℕ => f l.length l) scheduleAux (𝓝 a) :=
  fun p => ProcAux.limit massOf momentOf callOf p hTendsto (hLip _)

end DegStepAux

open HeatAux

namespace AnnealAux

variable {W : Coh} [W.Strict] [W.Metric] {X : W.G.Ob} {A : W.C.Ob} {x : X.Flag}
variable {n : ℕ} (z : Fin (n + 1) → X.Flag)

def frac (N k : ℕ) : ℝ := ((N : ℝ) - k) / N

lemma frac_nn {N k : ℕ} (h : k ≤ N) : 0 ≤ frac N k :=
  div_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (by positivity)

def residual (N k : ℕ) : Fin (n + 1) → X.Flag :=
  Fin.cons (dil (frac N k) (z 0)) (fun i => z i.succ)

def atStep (N k : ℕ) (A : W.C.Ob) := (W.D A).tilt (residual z N k)

def scaleAux (v : W.Place) (N : ℕ) : ℝ := 1 / ((N : ℝ) * v.weight)

def moveAux (x : X.Flag) (A : W.C.Ob) (v : W.Place) (N : ℕ) : W.C.Ob :=
  v.flagMod A (dil (scaleAux v N) x)

lemma scale_nonneg (v : W.Place) (N : ℕ) : 0 ≤ scaleAux v N := by
  unfold scaleAux
  have := v.pos
  positivity

lemma move_comm (h : W.RFlag A x) (v : W.Place) (N : ℕ) :
    W.Comm A (moveAux x A v N) :=
  ((h.dil (scale_nonneg v N)).lattice v).comm

variable {N k : ℕ}

lemma start (h : 0 < N) : atStep z N 0 A = (W.D A).tilt z := by
  have one : frac N 0 = 1 := by simp [frac, (by positivity : (N : ℝ) ≠ 0)]
  have eq : residual z N 0 = z := by
    funext i
    cases i using Fin.cases with
    | zero =>
      show dil (frac N 0) (z 0) = z 0
      rw [one]
      exact dil_one_eq _
    | succ i => simp [residual]
  rw [atStep, eq]

lemma final_step :
    atStep z N N A = (W.D A).tilt (fun i : Fin n => z i.succ) := by
  exact Deg.ext rfl rfl

lemma scale_eq (v : W.Place) (N : ℕ) :
    v.weight * scaleAux v N = 1 / (N : ℝ) := by
  unfold scaleAux
  rw [← div_div, mul_div_cancel₀ _ v.pos.ne']

lemma diff (v : W.Place) (lt : k < N) (U : W.G.Cut) :
    (atStep z N (k + 1) (moveAux (z 0) A v N)).deg U -
        (atStep z N k A).deg U =
      v.excess A (dil (scaleAux v N) (z 0)) U := by
  simp only [atStep, Deg.deg_tilt, Fin.sum_univ_succ, residual, Fin.cons_zero,
    Fin.cons_succ, moveAux, Coh.D_deg, Place.excess,
    pair_dil_left (frac_nn lt.le),
    pair_dil_left (frac_nn (show k + 1 ≤ N from lt)),
    pair_dil_left (scale_nonneg v N)]
  rw [← mul_assoc v.weight, scale_eq]
  unfold frac
  push_cast
  ring

lemma excess_full (h : W.RFlag A x) (v : W.Place) :
    v.excess A x X.full = 0 := by
  have da : W.deg A X.full = W.d A := h.eta ▸ W.deg_full A
  have db := W.deg_full (v.flagMod A x)
  rw [← (h.lattice v).comm.eta, h.eta] at db
  have top : indic (X.full.bound X.full) = anchor 1 := by
    rw [show X.full.bound X.full = ⊤ from Subtype.ext (inf_idem _)]
    exact ind_top
  rw [Place.excess, da, db, h.d, top, pair_anchor]
  ring

variable {v : ℕ → W.Place} (fresh : Pairwise fun i j => (v i).Coprime (v j))

/-- Heat-layer interface: the source Heat step theorem specialised to
`Deg W.G.Cut ℝ` at `u := X.full`, concluding in self-owned `StepAux`.
To be discharged by the Heat-layer draft (or by repackaging an exported
Heat step theorem's mass/moment/lower/upper fields, if one exists). -/
variable (heatStepAux :
  ∀ {D : Deg W.G.Cut ℝ} {E : ℕ → Deg W.G.Cut ℝ},
    D.FullOn X.full → (∀ i, (E i).FullOn X.full) →
    (∀ i x, (E i).Reg x ↔ D.Reg x) →
    (∀ i, (E i).deg X.full = D.deg X.full) →
    ∀ g : ℕ → W.G.Cut → ℝ,
      (∀ i x, D.Reg x → (E i).deg x - D.deg x = g i x) →
      (∀ i x, D.Reg x → 0 ≤ g i x) →
      ∀ {δ : ℝ}, (∀ i x y, D.Reg x → D.Reg y →
        |g i x - g i y| ≤ δ * dist x y) →
      (∀ x, D.Reg x → Tendsto (fun i => g i x) atTop (𝓝 0)) →
      StepAux (fun s => s.mass) (fun s => s.moment) (fun s => s.call)
        δ D.slope (fun i => (E i).slope))

lemma move_step (h : W.RFlag A (z 0)) {l u : ℝ} (le : l ≤ u)
    (cap : InCap l u (z 0)) (lt : k < N) :
    StepAux (fun s => s.mass) (fun s => s.moment) (fun s => s.call)
      ((u - l) / N) (atStep z N k A).slope
      (fun i => (atStep z N (k + 1) (moveAux (z 0) A (v i) N)).slope) := by
  have valid (j) (B) (hb : W.RFlag B (z 0)) :
      (atStep z N j B).FullOn X.full :=
    ((hb.eta ▸ Coh.Bundle.fullOn hb.bundle).tilt _)
  have c (i) := move_comm h (v i) N
  have hd (i) := h.dil (scale_nonneg (v i) N)
  refine heatStepAux (valid _ _ h) (fun i => valid _ _ ((c i).rFlag h))
    (fun i _ => (c i).reg_iff.symm) ?_
    (fun i => (v i).excess A (dil (scaleAux (v i) N) (z 0)))
    (fun i U _ => diff z (v i) lt U) ?_ ?_ ?_
  · intro i
    rw [← sub_eq_zero, diff z (v i) lt, excess_full (hd i)]
  · exact fun i _ r => (v i).excess_nonneg (hd i) r
  · intro i _ _ r s
    have sc := scale_nonneg (v i) N
    refine ((v i).excess_lip (hd i) (mul_le_mul_of_nonneg_left le sc)
      (cap.dil sc) r s).trans_eq ?_
    rw [← mul_sub, ← mul_assoc (v i).weight, scale_eq]
    ring
  · intro U r
    exact Place.excess_fresh h r fresh fun i => by
      have := (v i).pos
      have : 0 < N := by omega
      unfold scaleAux
      positivity

/-- Heat-layer interface: limit theorem for `ProcAux` along
`scheduleAux`, generic in the slope type.  To be discharged by the
Heat-layer draft. -/
variable (procLimitAux :
  ∀ {S : Type*} [TopologicalSpace S] {a : S} {f : ℕ → List ℕ → S} {C : ℝ}
    {massOf momentOf : S → ℝ} {callOf : S → ℝ → ℝ},
    ProcAux massOf momentOf callOf a f C →
    Tendsto (fun l : List ℕ => f l.length l) scheduleAux (𝓝 a))

theorem limit (h : W.RFlag A (z 0)) :
    Tendsto (fun l : List ℕ =>
      ((W.D (Anneal.walk A (z 0) v l.length l)).tilt
        (fun i : Fin n => z i.succ)).slope)
      scheduleAux (𝓝 ((W.D A).tilt z).slope) := by
  obtain ⟨g, hg⟩ := h.simple.levels
  have p : ProcAux (fun s => s.mass) (fun s => s.moment) (fun s => s.call)
      ((W.D A).tilt z).slope
      (fun N l => (atStep z N l.length (Anneal.walk A (z 0) v N l)).slope)
      (g.hi - g.lo) := by
    constructor
    · intro N hn
      simp only [List.length_nil, Anneal.walk, start z hn]
    · intro N l lt
      simp only [Anneal.walk, List.length_cons]
      exact move_step z fresh heatStepAux
        ((Anneal.walk_comm h v N l).rFlag h) g.lo_le_hi hg.cap lt
  simpa only [final_step] using procLimitAux p

end AnnealAux

theorem mulExtAux {P Q R M : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace R] [TopologicalSpace M] [Mul M] [ContinuousMul M]
    {ι : Type*} {t : P → Q → R} (ct : Continuous (Function.uncurry t))
    {s : Set P} {u : Set Q} (ds : Dense s) (du : Dense u)
    {f : (ι → P) → M} {g : (ι → Q) → M} {k : (ι → R) → M}
    (cf : Continuous f) (cg : Continuous g) (ck : Continuous k)
    (h : ∀ x y, (∀ i, x i ∈ s) → (∀ i, y i ∈ u) →
      k (fun i => t (x i) (y i)) = f x * g y) (x y) :
    k (fun i => t (x i) (y i)) = f x * g y := by
  have cl : Continuous (fun z : (ι → P) × (ι → Q) => k (fun i => t (z.1 i) (z.2 i))) := by
    refine ck.comp' (continuous_pi fun i => ?_)
    exact ct.comp₂ ((continuous_apply i).comp continuous_fst)
      ((continuous_apply i).comp continuous_snd)
  exact congrFun (Continuous.ext_on
    ((dense_pi Set.univ (fun _ _ => ds)).prod (dense_pi Set.univ (fun _ _ => du)))
    cl ((cf.comp' continuous_fst).mul (cg.comp' continuous_snd))
    (fun z hz => h z.1 z.2 (fun i => hz.1 i trivial) (fun i => hz.2 i trivial))) (x, y)

theorem tiltCompatOfDenseAux {W : Coh} [W.Metric] [W.Strict]
    (S : (A : W.C.Ob) → Set (W.η.ob A).Flag)
    (hd : ∀ ⦃A⦄, W.Bundle A → Dense (S A))
    (h : ∀ {A B} (_ : W.Bundle A) (_ : W.Bundle B) {n : ℕ}
      (x : Fin n → (W.η.ob A).Flag) (y : Fin n → (W.η.ob B).Flag),
      (∀ i, x i ∈ S A) → (∀ i, y i ∈ S B) →
      ((W.D (A*B)).tilt (fun i => (W.η.ob A).tensorFlag (W.η.ob B) (x i) (y i))).slope =
        ((W.D A).tilt x).slope * ((W.D B).tilt y).slope) :
    W.TiltCompat where
  mul {A B} ha hb {n} x y := by
    have hm : (W.D (A*B)).FullOn ((W.η.ob A * W.η.ob B).full) := by
      rw [← W.η.ob_mul (Sheet.Map.Total.all A) (Sheet.Map.Total.all B)]
      exact Coh.Bundle.fullOn (ha.mul hb)
    have ct : Continuous (Function.uncurry ((W.η.ob A).tensorFlag (W.η.ob B))) :=
      Continuous.cadd
        ((Sheet.Ob.via_lFlag _ _).continuous_map.comp continuous_fst)
        ((Sheet.Ob.via_rFlag _ _).continuous_map.comp continuous_snd)
    exact mulExtAux ct (hd ha) (hd hb)
      (Deg.FullOn.continuous_slope_tilt (Coh.Bundle.fullOn ha))
      (Deg.FullOn.continuous_slope_tilt (Coh.Bundle.fullOn hb))
      (Deg.FullOn.continuous_slope_tilt hm) (h ha hb) x y

theorem tensorFreshAux {W : Coh} [W.Strict] [W.Metric] [W.TensorCompat]
    {v : ℕ → W.Place} (fresh : Pairwise fun i j => (v i).Coprime (v j))
    {X Y : W.G.Ob} {A B : W.C.Ob} (a : W.Bundle A) (b : W.Bundle B)
    {n : ℕ} {x : Fin n → X.Flag} {y : Fin n → Y.Flag}
    (hx : ∀ i, W.RFlag A (x i)) (hy : ∀ i, W.RFlag B (y i)) :
    ((W.D (A*B)).tilt (fun i => X.tensorFlag Y (x i) (y i))).slope =
      ((W.D A).tilt x).slope * ((W.D B).tilt y).slope := by
  induction n generalizing A B with
  | zero =>
    simp only [Deg.tilt_empty]
    exact Coh.TensorCompat.mul a b
  | succ n ih =>
    let z i := X.tensorFlag Y (x i) (y i)
    have procLim : ∀ {S : Type*} [TopologicalSpace S] {a : S}
        {f : ℕ → List ℕ → S} {C : ℝ}
        {massOf momentOf : S → ℝ} {callOf : S → ℝ → ℝ},
        HeatAux.ProcAux massOf momentOf callOf a f C →
        Tendsto (fun l : List ℕ => f l.length l) HeatAux.scheduleAux (𝓝 a) :=
      fun p => DegStepAux.procLimitAux_of _ _ _
        (fun hm hM hc => tendsto_of_call hm hM hc)
        (fun a s t => a.call_lip s t) p
    refine tendsto_nhds_unique_of_eventuallyEq
      (AnnealAux.limit z fresh DegStepAux.heatStepAux procLim
        ((hx 0).tensor (hy 0)))
      ((AnnealAux.limit x fresh DegStepAux.heatStepAux procLim (hx 0)).mul
        (AnnealAux.limit y fresh DegStepAux.heatStepAux procLim (hy 0))) ?_
    refine Eventually.of_forall fun l => ?_
    simp only [z, Coh.Anneal.walk_mul (hx 0) (hy 0)]
    have ca := Coh.Anneal.walk_comm (hx 0) v l.length l
    have cb := Coh.Anneal.walk_comm (hy 0) v l.length l
    exact ih ca.right cb.right (fun i => ca.rFlag (hx i.succ))
      (fun i => cb.rFlag (hy i.succ))

theorem tiltFreshAux {W : Coh} [W.Strict] [W.Metric] [W.TensorCompat]
    {v : ℕ → W.Place} (fresh : Pairwise fun i j => (v i).Coprime (v j))
    [W.Dense] : W.TiltCompat :=
  tiltCompatOfDenseAux
    (fun A => {x | W.RFlag A x})
    (fun _ a => a.dense_rFlag rfl)
    (fun a b _ _ _ hx hy => tensorFreshAux fresh a b hx hy)

theorem Conjectures.Bsd.ClosureTiltFreshFixed : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [W.Strict] [W.Metric] [W.TensorCompat] {v : ℕ → W.Place} (fresh : Pairwise fun i j => (v i).Coprime (v j)) [W.Dense], W.TiltCompat) := by
  intro W _ _ _ v fresh _
  exact tiltFreshAux fresh
