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
-- TiltCompat,FlagLattice,RFlag,FlagMod,FlagRules,FreshEstimate}.lean and
-- AR/LatticeDefs.lean. The Heat/Anneal layers are reconstructed as
-- HeatAux/AnnealAux and the unexported flag predicate, cap predicate and
-- walk are replaced by an abstract predicate P with an RFlagAPIAux bridge,
-- InCapAux (anchor bounds) and walkAux, since those names are not
-- exported in this environment.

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

/-! ## Self-owned cap, scale, move and walk

`InCapAux` is the anchor-bound conjunction (the source cap
predicate is a plain definition there, so a genuine cap term is
definitionally an `InCapAux`); `scaleAux`/`moveAux`/`walkAux`
are the source scale/move/walk, defined once here and shared by
the API lemmas and `AnnealAux`. -/

def InCapAux {W : Coh} {X : W.G.Ob} (a b : ℝ) (x : X.Flag) : Prop :=
  anchor a ≤ x ∧ x ≤ anchor b

/-- Source cap dilation: dilating a capped flag scales its bounds. -/
lemma InCapAux.dil {W : Coh} {X : W.G.Ob} {x : X.Flag} {a b : ℝ}
    (h : InCapAux a b x) {s : ℝ} (hs : 0 ≤ s) :
    InCapAux (s * a) (s * b) (dil s x) := by
  unfold InCapAux
  rw [← dil_anchor hs, ← dil_anchor hs]
  exact ⟨dil_mono s h.1, dil_mono s h.2⟩

def scaleAux {W : Coh} (v : W.Place) (N : ℕ) : ℝ :=
  1 / ((N : ℝ) * v.weight)

def moveAux {W : Coh} {X : W.G.Ob} (x : X.Flag) (A : W.C.Ob)
    (v : W.Place) (N : ℕ) : W.C.Ob :=
  v.flagMod A (dil (scaleAux v N) x)

/-- Self-owned walk: head of the list is the most recent
choice, matching `HeatAux.pathsAux`. -/
def walkAux {W : Coh} {X : W.G.Ob} (A : W.C.Ob) (x : X.Flag)
    (v : ℕ → W.Place) (N : ℕ) : List ℕ → W.C.Ob
  | [] => A
  | i :: l => moveAux x (walkAux A x v N l) (v i) N

lemma walkAux_nil {W : Coh} {X : W.G.Ob} {A : W.C.Ob} {x : X.Flag}
    (v : ℕ → W.Place) (N : ℕ) : walkAux A x v N [] = A :=
  rfl

lemma walkAux_cons {W : Coh} {X : W.G.Ob} {A : W.C.Ob} {x : X.Flag}
    (v : ℕ → W.Place) (N i : ℕ) (l : List ℕ) :
    walkAux A x v N (i :: l) = moveAux x (walkAux A x v N l) (v i) N :=
  rfl

lemma scaleAux_nonneg {W : Coh} (v : W.Place) (N : ℕ) :
    0 ≤ scaleAux v N := by
  unfold scaleAux
  have := v.pos
  positivity

/-! ## Abstract flag predicate API

The genuine flag predicate is not exported, so it is never named:
`P` is an abstract predicate and `RFlagAPIAux P` packages exactly the
facts the annealing argument consumes (density, core bundle/eta/cap
data, the deep lattice/excess facts, and closure under dilation,
commensurability transport and tensor).  The bridge
`exists_rFlagAPIAux` below is the only place where exported lemmas
whose types mention the genuine predicate are applied, to a value
whose type is inferred from `Bundle.dense_rFlag`; `dense` is the
first field so that this pins the existential witness `P`. -/

/-- Core data of a flag, trimmed to what the argument uses:
bundle, eta, and capped anchor bounds (source: `simple.levels`
plus `Supports.cap`). -/
structure RFlagCoreAux {W : Coh} {X : W.G.Ob} (A : W.C.Ob)
    (x : X.Flag) : Prop where
  bundle : W.Bundle A
  eta : W.η.ob A = X
  cap : ∃ l u : ℝ, l ≤ u ∧ InCapAux l u x

/-- Deep facts (theorems in the source, fields here), stated at the
given `A, x` only; dilated/transported versions come from applying
`deep` to `api.dil`/`api.comm` values.  `excess_lip` takes the cap
as anchor bounds so the unexported cap predicate need not be named. -/
structure RFlagDeepAux {W : Coh} {X : W.G.Ob} (A : W.C.Ob)
    (x : X.Flag) : Prop where
  /-- Source `RFlag.lattice`. -/
  lat (v : W.Place) : v.Lat A (v.flagMod A x)
  /-- Source `RFlag.d`. -/
  dflag (v : W.Place) :
    W.d (v.flagMod A x) = W.d A + v.weight * len x
  /-- Source `Place.excess_nonneg`. -/
  excess_nonneg (v : W.Place) (U : W.G.Cut) :
    W.Reg A U → 0 ≤ v.excess A x U
  /-- Source `Place.excess_lip`, cap unfolded to anchor bounds. -/
  excess_lip (v : W.Place) (l r : ℝ) (le : l ≤ r)
      (lo : anchor l ≤ x) (hi : x ≤ anchor r) (U Y : W.G.Cut) :
    W.Reg A U → W.Reg A Y →
    |v.excess A x U - v.excess A x Y| ≤
      v.weight * (r - l) * dist U Y
  /-- Source `Place.excess_fresh`. -/
  excess_fresh {v : ℕ → W.Place}
      (fresh : Pairwise fun i j => (v i).Coprime (v j))
      (U : W.G.Cut) (hu : W.Reg A U) (c : ℕ → ℝ)
      (hc : ∀ i, 0 < c i) :
    Tendsto (fun i => (v i).excess A (dil (c i) x) U) atTop (𝓝 0)

structure RFlagAPIAux {W : Coh} [W.Strict] [W.Metric]
    (P : ∀ {X : W.G.Ob}, W.C.Ob → X.Flag → Prop) : Prop where
  /-- Source `Bundle.dense_rFlag`; first field, pins `P` in the bridge. -/
  dense {X : W.G.Ob} {A : W.C.Ob} (a : W.Bundle A)
      (he : W.η.ob A = X) : Dense {x : X.Flag | P A x}
  core {X : W.G.Ob} {A : W.C.Ob} {x : X.Flag} :
    P A x → RFlagCoreAux A x
  deep {X : W.G.Ob} {A : W.C.Ob} {x : X.Flag} :
    P A x → RFlagDeepAux A x
  /-- Source `RFlag.dil`. -/
  dil {X : W.G.Ob} {A : W.C.Ob} {x : X.Flag} {t : ℝ} :
    P A x → 0 ≤ t → P A (dil t x)
  /-- Source `Comm.rFlag`. -/
  comm {X : W.G.Ob} {A B : W.C.Ob} {x : X.Flag} :
    W.Comm A B → P A x → P B x
  /-- Source `RFlag.tensor`. -/
  tensor {X Y : W.G.Ob} {A B : W.C.Ob} {x : X.Flag} {y : Y.Flag} :
    P A x → P B y → P (A * B) (X.tensorFlag Y x y)
  /-- Source `RFlag.flagMod_tensor`. -/
  flagMod_tensor {X Y : W.G.Ob} {A B : W.C.Ob}
      {x : X.Flag} {y : Y.Flag} :
    P A x → P B y → ∀ v : W.Place,
      v.flagMod (A * B) (X.tensorFlag Y x y) =
        v.flagMod A x * v.flagMod B y

section APIUse

variable {W : Coh} [W.Strict] [W.Metric] {X Y : W.G.Ob}
  {A B : W.C.Ob} {x : X.Flag} {y : Y.Flag}
  {P : ∀ {X : W.G.Ob}, W.C.Ob → X.Flag → Prop}

/-- Move-commensurability replacement: lattice of the dilated flag,
then `Lat.comm`. -/
lemma moveCommAux (api : RFlagAPIAux P) (hx : P A x) {s : ℝ}
    (hs : 0 ≤ s) (v : W.Place) :
    W.Comm A (v.flagMod A (dil s x)) :=
  ((api.deep (api.dil hx hs)).lat v).comm

/-- Excess at the full cut vanishes (source excess-full lemma). -/
lemma excessFullAux (api : RFlagAPIAux P) (hx : P A x) (v : W.Place) :
    v.excess A x X.full = 0 := by
  have h := api.core hx
  have da : W.deg A X.full = W.d A := h.eta ▸ W.deg_full A
  have db := W.deg_full (v.flagMod A x)
  rw [← ((api.deep hx).lat v).comm.eta, h.eta] at db
  have top : indic (X.full.bound X.full) = anchor 1 := by
    rw [show X.full.bound X.full = ⊤ from Subtype.ext (inf_idem _)]
    exact ind_top
  rw [Place.excess, da, db, (api.deep hx).dflag v, top, pair_anchor]
  ring

/-- Walk-commensurability replacement for `walkAux`. -/
lemma walkAuxCommAux (api : RFlagAPIAux P) (hx : P A x)
    (v : ℕ → W.Place) (N : ℕ) (l : List ℕ) :
    W.Comm A (walkAux A x v N l) := by
  induction l with
  | nil =>
    show W.Comm A A
    exact (api.core hx).bundle.comm
  | cons i l ih =>
    exact ih.trans
      (moveCommAux api (api.comm ih hx) (scaleAux_nonneg (v i) N) (v i))

/-- Walk-tensor replacement for `walkAux`: dilate the tensor
flag, then `flagMod_tensor` at the two walk states. -/
lemma walkAuxMulAux (api : RFlagAPIAux P) (hx : P A x) (hy : P B y)
    (v : ℕ → W.Place) (N : ℕ) (l : List ℕ) :
    walkAux (A * B) (X.tensorFlag Y x y) v N l =
      walkAux A x v N l * walkAux B y v N l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    show moveAux _ _ _ _ = moveAux x _ _ _ * moveAux y _ _ _
    unfold moveAux
    rw [ih, X.dil_tensorFlag]
    exact api.flagMod_tensor
      (api.dil (api.comm (walkAuxCommAux api hx v N l) hx)
        (scaleAux_nonneg (v i) N))
      (api.dil (api.comm (walkAuxCommAux api hy v N l) hy)
        (scaleAux_nonneg (v i) N))
      (v i)

end APIUse

/-- Bridge: the abstract predicate and its API exist.  The witness
`P` is inferred from the `dense` field (`Bundle.dense_rFlag`);
after that every hypothesis below has the genuine, unnameable type
and the fields are the source lemmas applied to it. -/
theorem exists_rFlagAPIAux {W : Coh} [W.Strict] [W.Metric] [W.Dense] :
    ∃ P : ∀ {X : W.G.Ob}, W.C.Ob → X.Flag → Prop,
      RFlagAPIAux P := by
  refine ⟨_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X A a he
    exact a.dense_rFlag he
  · intro X A x hx
    obtain ⟨g, hg⟩ := hx.simple.levels
    exact ⟨hx.bundle, hx.eta, g.lo, g.hi, g.lo_le_hi, hg.cap.1, hg.cap.2⟩
  · intro X A x hx
    exact ⟨fun v => hx.lattice v,
      fun v => hx.d v,
      fun v U hu => v.excess_nonneg hx hu,
      fun v l r le lo hi U Y hu hy =>
        v.excess_lip hx le ⟨lo, hi⟩ hu hy,
      fun fresh U hu c hc => Place.excess_fresh hx hu fresh hc⟩
  · intro X A x t hx ht
    exact hx.dil ht
  · intro X A B x c hx
    exact c.rFlag hx
  · intro X Y A B x y hx hy
    exact hx.tensor hy
  · intro X Y A B x y hx hy v
    exact hx.flagMod_tensor hy v

namespace AnnealAux

variable {W : Coh} [W.Strict] [W.Metric] {X : W.G.Ob} {A : W.C.Ob} {x : X.Flag}
variable {n : ℕ} (z : Fin (n + 1) → X.Flag)

def frac (N k : ℕ) : ℝ := ((N : ℝ) - k) / N

lemma frac_nn {N k : ℕ} (h : k ≤ N) : 0 ≤ frac N k :=
  div_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (by positivity)

def residual (N k : ℕ) : Fin (n + 1) → X.Flag :=
  Fin.cons (dil (frac N k) (z 0)) (fun i => z i.succ)

def atStep (N k : ℕ) (A : W.C.Ob) := (W.D A).tilt (residual z N k)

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
    pair_dil_left (scaleAux_nonneg v N)]
  rw [← mul_assoc v.weight, scale_eq]
  unfold frac
  push_cast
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

lemma move_step {P : ∀ {X : W.G.Ob}, W.C.Ob → X.Flag → Prop}
    (api : RFlagAPIAux P) (hx : P A (z 0)) {l u : ℝ} (le : l ≤ u)
    (cap : InCapAux l u (z 0)) (lt : k < N) :
    StepAux (fun s => s.mass) (fun s => s.moment) (fun s => s.call)
      ((u - l) / N) (atStep z N k A).slope
      (fun i => (atStep z N (k + 1) (moveAux (z 0) A (v i) N)).slope) := by
  have valid (j) (B) (hb : P B (z 0)) :
      (atStep z N j B).FullOn X.full :=
    (((api.core hb).eta ▸ Coh.Bundle.fullOn (api.core hb).bundle).tilt _)
  have c (i) : W.Comm A (moveAux (z 0) A (v i) N) :=
    moveCommAux api hx (scaleAux_nonneg (v i) N) (v i)
  have hd (i) := api.dil hx (scaleAux_nonneg (v i) N)
  refine heatStepAux (valid _ _ hx) (fun i => valid _ _ (api.comm (c i) hx))
    (fun i _ => (c i).reg_iff.symm) ?_
    (fun i => (v i).excess A (dil (scaleAux (v i) N) (z 0)))
    (fun i U _ => diff z (v i) lt U) ?_ ?_ ?_
  · intro i
    rw [← sub_eq_zero, diff z (v i) lt, excessFullAux api (hd i) (v i)]
  · exact fun i _ r => (api.deep (hd i)).excess_nonneg (v i) _ r
  · intro i _ _ r s
    have sc := scaleAux_nonneg (v i) N
    have cap' := cap.dil sc
    refine ((api.deep (hd i)).excess_lip (v i) _ _
      (mul_le_mul_of_nonneg_left le sc) cap'.1 cap'.2 _ _ r s).trans_eq ?_
    rw [← mul_sub, ← mul_assoc (v i).weight, scale_eq]
    ring
  · intro U r
    exact (api.deep hx).excess_fresh fresh U r
      (fun i => scaleAux (v i) N) fun i => by
        have := (v i).pos
        have : 0 < N := by omega
        unfold scaleAux
        positivity

variable (procLimitAux :
  ∀ {S : Type*} [TopologicalSpace S] {a : S} {f : ℕ → List ℕ → S} {C : ℝ}
    {massOf momentOf : S → ℝ} {callOf : S → ℝ → ℝ},
    ProcAux massOf momentOf callOf a f C →
    Tendsto (fun l : List ℕ => f l.length l) scheduleAux (𝓝 a))

theorem limit {P : ∀ {X : W.G.Ob}, W.C.Ob → X.Flag → Prop}
    (api : RFlagAPIAux P) (hx : P A (z 0)) :
    Tendsto (fun l : List ℕ =>
      ((W.D (walkAux A (z 0) v l.length l)).tilt
        (fun i : Fin n => z i.succ)).slope)
      scheduleAux (𝓝 ((W.D A).tilt z).slope) := by
  obtain ⟨l, u, le, cap⟩ := (api.core hx).cap
  have p : ProcAux (fun s => s.mass) (fun s => s.moment) (fun s => s.call)
      ((W.D A).tilt z).slope
      (fun N l => (atStep z N l.length (walkAux A (z 0) v N l)).slope)
      (u - l) := by
    constructor
    · intro N hn
      simp only [List.length_nil, walkAux_nil, start z hn]
    · intro N l lt
      simp only [walkAux_cons, List.length_cons]
      exact move_step z fresh heatStepAux api
        (api.comm (walkAuxCommAux api hx v N l) hx) le cap lt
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
    {P : ∀ {X : W.G.Ob}, W.C.Ob → X.Flag → Prop} (api : RFlagAPIAux P)
    {v : ℕ → W.Place} (fresh : Pairwise fun i j => (v i).Coprime (v j))
    {X Y : W.G.Ob} {A B : W.C.Ob} (a : W.Bundle A) (b : W.Bundle B)
    {n : ℕ} {x : Fin n → X.Flag} {y : Fin n → Y.Flag}
    (hx : ∀ i, P A (x i)) (hy : ∀ i, P B (y i)) :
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
      (AnnealAux.limit z fresh DegStepAux.heatStepAux procLim api
        (api.tensor (hx 0) (hy 0)))
      ((AnnealAux.limit x fresh DegStepAux.heatStepAux procLim api
          (hx 0)).mul
        (AnnealAux.limit y fresh DegStepAux.heatStepAux procLim api
          (hy 0))) ?_
    refine Eventually.of_forall fun l => ?_
    simp only [z, walkAuxMulAux api (hx 0) (hy 0)]
    have ca := walkAuxCommAux api (hx 0) v l.length l
    have cb := walkAuxCommAux api (hy 0) v l.length l
    exact ih ca.right cb.right (fun i => api.comm ca (hx i.succ))
      (fun i => api.comm cb (hy i.succ))

theorem tiltFreshAux {W : Coh} [W.Strict] [W.Metric] [W.TensorCompat]
    {v : ℕ → W.Place} (fresh : Pairwise fun i j => (v i).Coprime (v j))
    [W.Dense] : W.TiltCompat := by
  obtain ⟨P, api⟩ := exists_rFlagAPIAux (W := W)
  exact tiltCompatOfDenseAux
    (fun A => {x | P A x})
    (fun _ a => api.dense a rfl)
    (fun a b _ _ _ hx hy => tensorFreshAux api fresh a b hx hy)

theorem Conjectures.Bsd.ClosureTiltFreshFixed : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [W.Strict] [W.Metric] [W.TensorCompat] {v : ℕ → W.Place} (fresh : Pairwise fun i j => (v i).Coprime (v j)) [W.Dense], W.TiltCompat) := by
  intro W _ _ _ v fresh _
  exact tiltFreshAux fresh
