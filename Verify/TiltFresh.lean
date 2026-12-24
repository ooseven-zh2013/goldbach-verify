import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5d

/-!
# Port of the Law/Deg layer for `tilt_fresh` (seed namespace)

Adapted from openai/math (Apache-2.0),
`lean/OAI/NumberTheory/BSD/RADCOM/C03/Slope/{Law,LawTopology,LawTail,
LawConv,Slope,Tilt,Ops,Sorted,Optimizer,Attainment,DegDefs,TiltDefs,
CohDefs,CohLaw,Transform}.lean`, restricted to the facts actually consumed
by Heat/Anneal/TiltCompat.  Only definitions are taken from the seed
`Conjectures.Bsd.ClosureExportRadcomC03ext5d` (`SeedC03.SLaw`, `SeedC03.Deg`
with `Law/Good/FullOn/plus/score/H/slope/hi/Opt/tilt`, `SeedC03.Coh` with
`Bundle/Metric/Reg/deg/η/D`, and `len`); every lemma below is proved here
or stated as an explicit hypothesis structure.  Names carry an `Aux`
suffix / live in `PortLawAux` to avoid clashing with seed names.

## Unresolved dependencies (NOT proved here; each is an explicit hypothesis)

1. `SLaw.exists_law` and `SLaw.call_ext` — source `Law.lean` proves them
   from the AR layer (`HeckeWeil.AR.Strike.ext`, `AR.PricePair`, i.e.
   constructing a finite measure with prescribed call transform), which is
   neither in the seed nor in the local source tree.  Packaged as
   `LawFactsAux`; `fullOn_callAux/massAux/momentAux` are conditional on it.
2. H-tail limits `Tendsto D.H atTop (𝓝 0)` and
   `Tendsto (fun t => D.H t - D.score t u) atBot (𝓝 0)` — source
   `Optimizer.lean` (`RelativeLaw.H_tail_atTop/atBot`) via the cone estimate
   `exists_cone`, which needs `d1`/`DistRank`/`IicComplete` and upper
   semicontinuity on the regular locus.  Taken as hypotheses `ct`/`pt`.
3. Attainment `Deg.FullOn.hi_opt` — source `Attainment.lean`
   (`ClosedLaw.hi_spec`) via differentiability points of the convex `H`,
   `Sortable.stable`, `IicComplete` completeness and `opt_limit`.
   Packaged as `AttainmentAux`; `hi_optAux` only unwraps `Deg.hi`.
4. `Bundle.law` — source `CohLaw.lean` uses Coh saturation facts
   `Reg.sup`, `Reg.inf`, `Bundle.reg_bot`, `Bundle.deg_bot`, `Coh.supermod`
   (Coh/Saturation.lean), not in the seed.  Packaged as
   `BundleLawFactsAux`; `bundle_goodAux/fullOnAux` are proved from it plus
   the seed `Coh.Metric` fields.
5. `Deg.tilt` specifics (`deg_tilt`, `Law/Good/FullOn.tilt`,
   `continuous_slope_tilt`, `dist_deg_tilt`, `continuous_deg_tilt`) —
   source `Tilt.lean` uses Flag layer facts `pair`, `indic`, `indic_top/bot/
   inf/sup`, `pair_supermod`, `abs_pair_sub_left`, `size_indic_le`,
   `continuous_pair`, `continuous_indic`, `Cut.bound`.  Here only the
   generic `Deg.plus` versions are proved (`law_plusAux`, `good_plusAux`,
   `fullOn_plusAux`, `continuous_slope_of_fullOnAux`); the flag layer must
   supply, for `f x = ∑ i, pair (x i) (indic (U.bound ·))`: `f x ⊥ = 0`,
   supermodularity of `f x`, closedness/boundedness of the tilted degree,
   continuity of `x ↦ (D.tilt x).H t` and of `x ↦ (D.tilt x).deg U`.
6. `len` API (`len_nonneg`, `len_mono`, `len_bot`, `len_val`) — taken as
   explicit hypotheses `hlen_*` throughout the Deg section; for
   `L = W.G.Cut` these should come from the seed AR/Sheet layer.
   (Verified by LeanCompiler run 51608768743: `len`/`Len` live in
   `HeckeWeil.AR` under the seed namespace, and `Deg.score/H/Opt/slope/hi`
   each require a `[HeckeWeil.AR.Len L]` instance, hence the `open` and
   the instance variable below.  The `hlen_*` are explicit hypotheses of
   each lemma: as section `variable`s they were not in scope in proofs
   whose statements do not mention them.)
7. Seed-name assumptions: `SLaw.μ/integrable/mass/moment/call/put` and its
   topology instance is the induced `(call, put)` topology
   (`Topology.IsInducing`, as in source `LawTopology.lean` under
   `open Topology`); `Deg.Reg/deg/plus/score/H/slope/hi/Opt` and
   `Deg.Law/Good/FullOn` fields as in source `DegDefs.lean`;
   `Coh.Bundle/Metric/Reg/deg/η/D` as in source `Coh/Defs.lean`+`CohDefs.lean`
   (`W.D A = ⟨W.Reg A, W.deg A⟩`, `Reg` extends `Host` with field `le`).
-/

open Conjectures.Bsd.SeedC03
open HeckeWeil.AR
open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace PortLawAux

/-! ## SLaw basics (source: `Law.lean`, elementary parts) -/

variable (a b : SLaw) {s t : ℝ}

theorem mass_nonnegAux : 0 ≤ a.mass := measureReal_nonneg

theorem call_intAux (t : ℝ) : Integrable (fun x ↦ max (x - t) 0) a.μ :=
  (a.integrable.sub (integrable_const t)).sup (integrable_const 0)

theorem put_intAux (t : ℝ) : Integrable (fun x ↦ max (t - x) 0) a.μ :=
  ((integrable_const t).sub a.integrable).sup (integrable_const 0)

theorem call_nonnegAux (t : ℝ) : 0 ≤ a.call t :=
  integral_nonneg fun _ ↦ le_max_right ..

theorem put_nonnegAux (t : ℝ) : 0 ≤ a.put t :=
  integral_nonneg fun _ ↦ le_max_right ..

theorem call_antitoneAux : Antitone a.call := fun _ _ h ↦
  integral_mono (call_intAux a _) (call_intAux a _)
    (fun _ ↦ max_le_max (sub_le_sub_left h _) le_rfl)

theorem put_monotoneAux : Monotone a.put := fun _ _ h ↦
  integral_mono (put_intAux a _) (put_intAux a _)
    (fun _ ↦ max_le_max (sub_le_sub_right h _) le_rfl)

theorem parityAux (t : ℝ) : a.call t - a.put t = a.moment - a.mass * t := by
  rw [SLaw.call, SLaw.put, SLaw.moment, SLaw.mass, ← smul_eq_mul,
    ← integral_const, ← integral_sub a.integrable (integrable_const _),
    ← integral_sub (call_intAux a _) (put_intAux a _)]
  congr 1; funext x; grind

theorem put_eqAux (t : ℝ) : a.put t = a.call t - (a.moment - a.mass * t) := by
  rw [← parityAux a]; ring

/-- Source `SLaw.call_lip`, proved from parity + monotonicity instead of
the AR strike secant bounds. -/
theorem call_lipAux (s t : ℝ) : |a.call s - a.call t| ≤ a.mass * |s - t| := by
  wlog h : s ≤ t generalizing s t
  · rw [abs_sub_comm, abs_sub_comm s]; exact this _ _ (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr (call_antitoneAux a h)), abs_sub_comm s,
    abs_of_nonneg (sub_nonneg.mpr h)]
  have hp := put_monotoneAux a h
  have hs := parityAux a s
  have ht := parityAux a t
  nlinarith [mass_nonnegAux a]

theorem put_lipAux (s t : ℝ) : |a.put s - a.put t| ≤ a.mass * |s - t| := by
  wlog h : s ≤ t generalizing s t
  · rw [abs_sub_comm, abs_sub_comm s]; exact this _ _ (le_of_not_ge h)
  rw [abs_of_nonpos (sub_nonpos.mpr (put_monotoneAux a h)), abs_sub_comm s,
    abs_of_nonneg (sub_nonneg.mpr h)]
  have hc := call_antitoneAux a h
  have hs := parityAux a s
  have ht := parityAux a t
  nlinarith [mass_nonnegAux a]

theorem call_lipschitzAux :
    LipschitzWith ⟨a.mass, mass_nonnegAux a⟩ a.call :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by
    rw [Real.dist_eq, Real.dist_eq]; exact call_lipAux a s t

theorem call_continuousAux : Continuous a.call :=
  (call_lipschitzAux a).continuous

/-- Source `SLaw.call_convex`, proved pointwise under the integral instead
of via AR strike secant monotonicity. -/
theorem call_convexAux : ConvexOn ℝ univ a.call := by
  refine ⟨convex_univ, fun s _ t _ p q hp hq hpq ↦ ?_⟩
  simp only [smul_eq_mul]
  have hpt : ∀ x : ℝ, max (x - (p * s + q * t)) 0 ≤
      p * max (x - s) 0 + q * max (x - t) 0 := by
    intro x
    have e : x - (p * s + q * t) = p * (x - s) + q * (x - t) := by
      linear_combination -x * hpq
    rw [e]
    exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hp)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hq))
      (add_nonneg (mul_nonneg hp (le_max_right _ _))
        (mul_nonneg hq (le_max_right _ _)))
  calc a.call (p * s + q * t)
      ≤ ∫ x, (p * max (x - s) 0 + q * max (x - t) 0) ∂a.μ :=
        integral_mono (call_intAux a _)
          (((call_intAux a s).const_mul p).add ((call_intAux a t).const_mul q)) hpt
    _ = p * a.call s + q * a.call t := by
        rw [integral_add ((call_intAux a s).const_mul p)
          ((call_intAux a t).const_mul q), integral_const_mul, integral_const_mul]
        rfl

theorem put_convexAux : ConvexOn ℝ univ a.put := by
  refine ⟨convex_univ, fun s _ t _ p q hp hq hpq ↦ ?_⟩
  simp only [smul_eq_mul]
  have hpt : ∀ x : ℝ, max (p * s + q * t - x) 0 ≤
      p * max (s - x) 0 + q * max (t - x) 0 := by
    intro x
    have e : p * s + q * t - x = p * (s - x) + q * (t - x) := by
      linear_combination x * hpq
    rw [e]
    exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hp)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hq))
      (add_nonneg (mul_nonneg hp (le_max_right _ _))
        (mul_nonneg hq (le_max_right _ _)))
  calc a.put (p * s + q * t)
      ≤ ∫ x, (p * max (s - x) 0 + q * max (t - x) 0) ∂a.μ :=
        integral_mono (put_intAux a _)
          (((put_intAux a s).const_mul p).add ((put_intAux a t).const_mul q)) hpt
    _ = p * a.put s + q * a.put t := by
        rw [integral_add ((put_intAux a s).const_mul p)
          ((put_intAux a t).const_mul q), integral_const_mul, integral_const_mul]
        rfl

/-! ## SLaw topology (source: `LawTopology.lean`, first part) -/

variable {ι : Type*} {l : Filter ι} {f : ι → SLaw} {a₀ : SLaw}

theorem tendsto_iffAux : Tendsto f l (𝓝 a₀) ↔
    (∀ t, Tendsto (fun i ↦ (f i).call t) l (𝓝 (a₀.call t))) ∧
    (∀ t, Tendsto (fun i ↦ (f i).put t) l (𝓝 (a₀.put t))) := by
  have he : Topology.IsInducing (fun a : SLaw ↦ (a.call, a.put)) := ⟨rfl⟩
  rw [he.tendsto_nhds_iff]
  exact ⟨fun h ↦ ⟨tendsto_pi_nhds.mp (h.fst_nhds : _),
      tendsto_pi_nhds.mp (h.snd_nhds : _)⟩,
    fun h ↦ (tendsto_pi_nhds.mpr h.1).prodMk_nhds (tendsto_pi_nhds.mpr h.2)⟩

/-- Source `SLaw.tendsto_of_call` — the exact interface Heat's limit and
Tilt's `continuous_slope_tilt` consume. -/
theorem tendsto_of_callAux
    (hm : Tendsto (fun i ↦ (f i).mass) l (𝓝 a₀.mass))
    (hM : Tendsto (fun i ↦ (f i).moment) l (𝓝 a₀.moment))
    (hc : ∀ t, Tendsto (fun i ↦ (f i).call t) l (𝓝 (a₀.call t))) :
    Tendsto f l (𝓝 a₀) := by
  refine tendsto_iffAux.mpr ⟨hc, fun t ↦ ?_⟩
  simp only [put_eqAux]
  exact (hc t).sub (hM.sub (hm.mul_const t))

theorem tendsto_callAux (h : Tendsto f l (𝓝 a₀)) (t : ℝ) :
    Tendsto (fun i ↦ (f i).call t) l (𝓝 (a₀.call t)) :=
  (tendsto_iffAux.mp h).1 t

theorem tendsto_massAux (h : Tendsto f l (𝓝 a₀)) :
    Tendsto (fun i ↦ (f i).mass) l (𝓝 a₀.mass) := by
  have h1 := (tendsto_iffAux.mp h).1
  have h2 := (tendsto_iffAux.mp h).2
  have e : ∀ b : SLaw, b.mass =
      (b.call 0 - b.put 0) - (b.call 1 - b.put 1) := by
    intro b; have p0 := parityAux b 0; have p1 := parityAux b 1; linarith
  simp only [e]
  exact ((h1 0).sub (h2 0)).sub ((h1 1).sub (h2 1))

theorem tendsto_momentAux (h : Tendsto f l (𝓝 a₀)) :
    Tendsto (fun i ↦ (f i).moment) l (𝓝 a₀.moment) := by
  have h1 := (tendsto_iffAux.mp h).1
  have h2 := (tendsto_iffAux.mp h).2
  have e : ∀ b : SLaw, b.moment = b.call 0 - b.put 0 := by
    intro b; have p0 := parityAux b 0; simpa using p0.symm
  simp only [e]
  exact (h1 0).sub (h2 0)

/-- Unresolved AR-layer facts (see header, item 1): source
`SLaw.call_ext` and `SLaw.exists_law`. -/
structure LawFactsAux : Prop where
  call_ext : ∀ {a b : SLaw}, (∀ t, a.call t = b.call t) → a = b
  exists_law : ∀ {C P : ℝ → ℝ} {m M : ℝ}, 0 ≤ m →
    (∀ t, 0 ≤ C t) → (∀ t, 0 ≤ P t) → Antitone C → Monotone P →
    (∀ t, C t - P t = M - m * t) → ConvexOn ℝ univ C →
    Tendsto C atTop (𝓝 0) → Tendsto P atBot (𝓝 0) →
    ∃ a : SLaw, a.call = C ∧ a.put = P ∧ a.mass = m ∧ a.moment = M

/-! ## Deg: feasible transform (source: `Transform.lean`, `Ops.lean`) -/

section DegSection

variable {L : Type*} [Lattice L] [OrderBot L] [TopologicalSpace L] [Len L]
  {D : Deg L ℝ} {u x y : L} {s t c : ℝ}

/-- Source `Deg.Feasible` (not in seed). -/
structure FeasibleAux (D : Deg L ℝ) : Prop where
  nonempty : ∃ x, D.Reg x
  bdd : ∃ C : ℝ, ∀ ⦃x⦄, D.Reg x → D.deg x ≤ C
  host : ∃ x, ∀ ⦃y⦄, D.Reg y → y ≤ x

theorem good_feasibleAux (h : D.Good) : FeasibleAux D :=
  ⟨⟨⊥, h.bot⟩, h.bdd, h.host⟩

theorem feasible_score_bddAux (hlen_nonneg : ∀ z : L, 0 ≤ len z)
    (hlen_mono : ∀ {z w : L}, z ≤ w → len z ≤ len w) (h : FeasibleAux D) (t : ℝ) :
    ∃ c : ℝ, ∀ ⦃x⦄, D.Reg x → D.score t x ≤ c := by
  obtain ⟨u, hu⟩ := h.host
  obtain ⟨c, hc⟩ := h.bdd
  refine ⟨c + |t| * len u, fun x hx ↦ ?_⟩
  rw [Deg.score, sub_eq_add_neg, ← neg_mul]
  exact add_le_add (hc hx)
    (mul_le_mul (neg_le_abs t) (hlen_mono (hu hx)) (hlen_nonneg _)
      (abs_nonneg _))

theorem feasible_score_le_HAux (hlen_nonneg : ∀ z : L, 0 ≤ len z)
    (hlen_mono : ∀ {z w : L}, z ≤ w → len z ≤ len w) (h : FeasibleAux D) (t : ℝ) (hx : D.Reg x) :
    D.score t x ≤ D.H t := by
  obtain ⟨c, hc⟩ := feasible_score_bddAux hlen_nonneg hlen_mono h t
  refine le_csSup ⟨c, ?_⟩ (mem_image_of_mem _ hx)
  rintro _ ⟨y, hy, rfl⟩
  exact hc hy

theorem feasible_H_le_iffAux (hlen_nonneg : ∀ z : L, 0 ≤ len z)
    (hlen_mono : ∀ {z w : L}, z ≤ w → len z ≤ len w) (h : FeasibleAux D) :
    D.H t ≤ c ↔ ∀ x, D.Reg x → D.score t x ≤ c := by
  refine ⟨fun k x hx ↦ (feasible_score_le_HAux hlen_nonneg hlen_mono h t hx).trans k,
    fun k ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := h.nonempty
  refine csSup_le ⟨D.score t x₀, x₀, hx₀, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact k x hx

theorem feasible_antitone_HAux (hlen_nonneg : ∀ z : L, 0 ≤ len z)
    (hlen_mono : ∀ {z w : L}, z ≤ w → len z ≤ len w) (h : FeasibleAux D) : Antitone D.H := by
  intro s t hst
  rw [feasible_H_le_iffAux hlen_nonneg hlen_mono h]
  intro x hx
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hst (hlen_nonneg x)) _).trans
    (feasible_score_le_HAux hlen_nonneg hlen_mono h s hx)

theorem feasible_convexOn_HAux (hlen_nonneg : ∀ z : L, 0 ≤ len z)
    (hlen_mono : ∀ {z w : L}, z ≤ w → len z ≤ len w) (h : FeasibleAux D) :
    ConvexOn ℝ univ D.H := by
  refine ⟨convex_univ, fun s _ t _ p q hp hq hpq ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [feasible_H_le_iffAux hlen_nonneg hlen_mono h]
  intro x hx
  calc D.score (p * s + q * t) x
      = p * D.score s x + q * D.score t x := by
        unfold Deg.score
        linear_combination -D.deg x * hpq
    _ ≤ p * D.H s + q * D.H t :=
        add_le_add (mul_le_mul_of_nonneg_left
          (feasible_score_le_HAux hlen_nonneg hlen_mono h s hx) hp)
          (mul_le_mul_of_nonneg_left
            (feasible_score_le_HAux hlen_nonneg hlen_mono h t hx) hq)

theorem feasible_opt_iffAux (hlen_nonneg : ∀ z : L, 0 ≤ len z)
    (hlen_mono : ∀ {z w : L}, z ≤ w → len z ≤ len w) (h : FeasibleAux D) :
    D.Opt t x ↔ D.Reg x ∧ ∀ y, D.Reg y → D.score t y ≤ D.score t x := by
  rw [Deg.Opt, ← feasible_H_le_iffAux hlen_nonneg hlen_mono h]
  exact and_congr_right fun hx ↦
    (feasible_score_le_HAux hlen_nonneg hlen_mono h t hx).ge_iff_eq.symm

theorem feasible_tangent_atAux (hlen_nonneg : ∀ z : L, 0 ≤ len z)
    (hlen_mono : ∀ {z w : L}, z ≤ w → len z ≤ len w) (h : FeasibleAux D) (hx : D.Reg x) (t s : ℝ) :
    D.score t x + (t - s) * len x ≤ D.H s := by
  have k := feasible_score_le_HAux hlen_nonneg hlen_mono h s hx
  unfold Deg.score at k ⊢
  linarith

theorem feasible_tangent_of_optAux (hlen_nonneg : ∀ z : L, 0 ≤ len z)
    (hlen_mono : ∀ {z w : L}, z ≤ w → len z ≤ len w) (h : FeasibleAux D) (hx : D.Opt t x)
    (s : ℝ) : D.H t + (t - s) * len x ≤ D.H s := by
  rw [← hx.2]
  exact feasible_tangent_atAux hlen_nonneg hlen_mono h hx.1 t s

/-! Good/FullOn projections of the above (source: `Transform.lean`
`Deg.Good.*`, `Slope.lean` uses these through `FullOn`). -/

theorem good_score_le_HAux (hlen_nonneg : ∀ z : L, 0 ≤ len z)
    (hlen_mono : ∀ {z w : L}, z ≤ w → len z ≤ len w) (h : D.Good) (t : ℝ) (hx : D.Reg x) :
    D.score t x ≤ D.H t :=
  feasible_score_le_HAux hlen_nonneg hlen_mono (good_feasibleAux h) t hx

theorem good_H_le_iffAux (hlen_nonneg : ∀ z : L, 0 ≤ len z)
    (hlen_mono : ∀ {z w : L}, z ≤ w → len z ≤ len w) (h : D.Good) :
    D.H t ≤ c ↔ ∀ x, D.Reg x → D.score t x ≤ c :=
  feasible_H_le_iffAux hlen_nonneg hlen_mono (good_feasibleAux h)

theorem good_antitone_HAux (hlen_nonneg : ∀ z : L, 0 ≤ len z)
    (hlen_mono : ∀ {z w : L}, z ≤ w → len z ≤ len w) (h : D.Good) : Antitone D.H :=
  feasible_antitone_HAux hlen_nonneg hlen_mono (good_feasibleAux h)

theorem good_convexOn_HAux (hlen_nonneg : ∀ z : L, 0 ≤ len z)
    (hlen_mono : ∀ {z w : L}, z ≤ w → len z ≤ len w) (h : D.Good) : ConvexOn ℝ univ D.H :=
  feasible_convexOn_HAux hlen_nonneg hlen_mono (good_feasibleAux h)

theorem good_H_nonnegAux (hlen_nonneg : ∀ z : L, 0 ≤ len z)
    (hlen_mono : ∀ {z w : L}, z ≤ w → len z ≤ len w)
    (hlen_bot : len (⊥ : L) = 0) (h : D.Good) (t : ℝ) : 0 ≤ D.H t := by
  have k := good_score_le_HAux hlen_nonneg hlen_mono h t h.bot
  rwa [Deg.score, h.deg_bot, hlen_bot, mul_zero, sub_zero] at k

theorem fullOn_score_le_HAux (hlen_nonneg : ∀ z : L, 0 ≤ len z)
    (hlen_mono : ∀ {z w : L}, z ≤ w → len z ≤ len w) (h : D.FullOn u) (t : ℝ) (hx : D.Reg x) :
    D.score t x ≤ D.H t :=
  good_score_le_HAux hlen_nonneg hlen_mono h.toGood t hx

theorem fullOn_H_le_iffAux (hlen_nonneg : ∀ z : L, 0 ≤ len z)
    (hlen_mono : ∀ {z w : L}, z ≤ w → len z ≤ len w) (h : D.FullOn u) :
    D.H t ≤ c ↔ ∀ x, D.Reg x → D.score t x ≤ c :=
  good_H_le_iffAux hlen_nonneg hlen_mono h.toGood

theorem fullOn_H_nonnegAux (hlen_nonneg : ∀ z : L, 0 ≤ len z)
    (hlen_mono : ∀ {z w : L}, z ≤ w → len z ≤ len w)
    (hlen_bot : len (⊥ : L) = 0) (h : D.FullOn u) (t : ℝ) : 0 ≤ D.H t :=
  good_H_nonnegAux hlen_nonneg hlen_mono hlen_bot h.toGood t

/-- Source `Deg.Law.score_supermod`; needs the valuation identity
`len_val` as a hypothesis (header, item 6). -/
theorem law_score_supermodAux
    (hlen_val : ∀ z w : L, len z + len w = len (z ⊓ w) + len (z ⊔ w))
    (h : D.Law) (hx : D.Reg x) (hy : D.Reg y) (t : ℝ) :
    D.score t x + D.score t y ≤ D.score t (x ⊔ y) + D.score t (x ⊓ y) := by
  unfold Deg.score
  linear_combination h.supermod hx hy - t * hlen_val x y

theorem fullOn_score_supermodAux
    (hlen_val : ∀ z w : L, len z + len w = len (z ⊓ w) + len (z ⊔ w))
    (h : D.FullOn u) (hx : D.Reg x) (hy : D.Reg y) (t : ℝ) :
    D.score t x + D.score t y ≤ D.score t (x ⊔ y) + D.score t (x ⊓ y) :=
  law_score_supermodAux hlen_val h.toLaw hx hy t

theorem good_opt_supAux (hlen_nonneg : ∀ z : L, 0 ≤ len z)
    (hlen_mono : ∀ {z w : L}, z ≤ w → len z ≤ len w)
    (hlen_val : ∀ z w : L, len z + len w = len (z ⊓ w) + len (z ⊔ w))
    (h : D.Good) (hx : D.Opt t x) (hy : D.Opt t y) : D.Opt t (x ⊔ y) := by
  refine ⟨h.sup hx.1 hy.1, ?_⟩
  have s1 := good_score_le_HAux hlen_nonneg hlen_mono h t (h.sup hx.1 hy.1)
  have i1 := good_score_le_HAux hlen_nonneg hlen_mono h t (h.inf hx.1 hy.1)
  have k := law_score_supermodAux hlen_val h.toLaw hx.1 hy.1 t
  rw [hx.2, hy.2] at k
  exact s1.antisymm (by linarith)

theorem good_opt_infAux (hlen_nonneg : ∀ z : L, 0 ≤ len z)
    (hlen_mono : ∀ {z w : L}, z ≤ w → len z ≤ len w)
    (hlen_val : ∀ z w : L, len z + len w = len (z ⊓ w) + len (z ⊔ w))
    (h : D.Good) (hx : D.Opt t x) (hy : D.Opt t y) : D.Opt t (x ⊓ y) := by
  refine ⟨h.inf hx.1 hy.1, ?_⟩
  have s1 := good_score_le_HAux hlen_nonneg hlen_mono h t (h.sup hx.1 hy.1)
  have i1 := good_score_le_HAux hlen_nonneg hlen_mono h t (h.inf hx.1 hy.1)
  have k := law_score_supermodAux hlen_val h.toLaw hx.1 hy.1 t
  rw [hx.2, hy.2] at k
  exact i1.antisymm (by linarith)

/-! ## FullOn slope data (source: `Slope.lean`), conditional on
`LawFactsAux` and the H-tail limits (header, items 1–2) -/

theorem slope_eqAux (hlaw : LawFactsAux) {a : SLaw}
    (h : ∀ t, D.H t = a.call t) : D.slope = a := by
  have ex : ∃ b : SLaw, b.call = D.H := ⟨a, (funext h).symm⟩
  exact hlaw.call_ext fun t ↦ (congrFun (Classical.epsilon_spec ex) t).trans (h t)

theorem fullOn_dataAux (hlen_nonneg : ∀ z : L, 0 ≤ len z)
    (hlen_mono : ∀ {z w : L}, z ≤ w → len z ≤ len w)
    (hlen_bot : len (⊥ : L) = 0) (hlaw : LawFactsAux) (h : D.FullOn u)
    (ct : Tendsto D.H atTop (𝓝 0))
    (pt : Tendsto (fun t ↦ D.H t - D.score t u) atBot (𝓝 0)) :
    (∀ t, D.slope.call t = D.H t) ∧
    (∀ t, D.slope.put t = D.H t - D.score t u) ∧
    D.slope.mass = len u ∧ D.slope.moment = D.deg u := by
  have hf := good_feasibleAux h.toGood
  have hmono : Monotone (fun t ↦ D.H t - D.score t u) := by
    intro s t hst
    rw [sub_le_iff_le_add, feasible_H_le_iffAux hlen_nonneg hlen_mono hf]
    intro x hx
    have p := feasible_score_le_HAux hlen_nonneg hlen_mono hf t hx
    unfold Deg.score at p ⊢
    have hle : len x ≤ len u := hlen_mono (h.le hx)
    nlinarith [mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr hle)]
  have e : ∀ t : ℝ, D.H t - (D.H t - D.score t u) = D.deg u - len u * t := by
    intro t; unfold Deg.score; ring
  obtain ⟨a, hc, hp, hm, hm'⟩ := hlaw.exists_law (hlen_nonneg u)
    (fun t ↦ fullOn_H_nonnegAux hlen_nonneg hlen_mono hlen_bot h t)
    (fun t ↦ sub_nonneg.mpr (fullOn_score_le_HAux hlen_nonneg hlen_mono h t h.top))
    (good_antitone_HAux hlen_nonneg hlen_mono h.toGood) hmono e
    (good_convexOn_HAux hlen_nonneg hlen_mono h.toGood) ct pt
  rw [slope_eqAux hlaw (fun t ↦ congrFun hc.symm t)]
  exact ⟨congrFun hc, congrFun hp, hm, hm'⟩

theorem fullOn_callAux (hlen_nonneg : ∀ z : L, 0 ≤ len z)
    (hlen_mono : ∀ {z w : L}, z ≤ w → len z ≤ len w)
    (hlen_bot : len (⊥ : L) = 0) (hlaw : LawFactsAux) (h : D.FullOn u)
    (ct : Tendsto D.H atTop (𝓝 0))
    (pt : Tendsto (fun t ↦ D.H t - D.score t u) atBot (𝓝 0)) (t : ℝ) :
    D.slope.call t = D.H t :=
  (fullOn_dataAux hlen_nonneg hlen_mono hlen_bot hlaw h ct pt).1 t

theorem fullOn_massAux (hlen_nonneg : ∀ z : L, 0 ≤ len z)
    (hlen_mono : ∀ {z w : L}, z ≤ w → len z ≤ len w)
    (hlen_bot : len (⊥ : L) = 0) (hlaw : LawFactsAux) (h : D.FullOn u)
    (ct : Tendsto D.H atTop (𝓝 0))
    (pt : Tendsto (fun t ↦ D.H t - D.score t u) atBot (𝓝 0)) :
    D.slope.mass = len u :=
  (fullOn_dataAux hlen_nonneg hlen_mono hlen_bot hlaw h ct pt).2.2.1

theorem fullOn_momentAux (hlen_nonneg : ∀ z : L, 0 ≤ len z)
    (hlen_mono : ∀ {z w : L}, z ≤ w → len z ≤ len w)
    (hlen_bot : len (⊥ : L) = 0) (hlaw : LawFactsAux) (h : D.FullOn u)
    (ct : Tendsto D.H atTop (𝓝 0))
    (pt : Tendsto (fun t ↦ D.H t - D.score t u) atBot (𝓝 0)) :
    D.slope.moment = D.deg u :=
  (fullOn_dataAux hlen_nonneg hlen_mono hlen_bot hlaw h ct pt).2.2.2

/-! ## Attainment interface (source: `Attainment.lean`; header, item 3) -/

/-- The part of `ClosedLaw.hi_spec` Heat actually consumes. -/
structure AttainmentAux (D : Deg L ℝ) [Nonempty L] : Prop where
  exists_opt_len_max : ∀ t : ℝ, ∃ x, D.Opt t x ∧
    ∀ y, D.Opt t y → len y ≤ len x

theorem hi_optAux [Nonempty L] (hatt : AttainmentAux D) (t : ℝ) :
    D.Opt t (D.hi t) :=
  (Classical.epsilon_spec (hatt.exists_opt_len_max t)).1

theorem hi_regAux [Nonempty L] (hatt : AttainmentAux D) (t : ℝ) :
    D.Reg (D.hi t) :=
  (hi_optAux hatt t).1

/-! ## Generic plus/tilt stability (source: `Ops.lean` `Law.plus`,
`Tilt.lean` skeleton; flag-specific inputs are hypotheses, header item 5) -/

theorem law_plusAux (h : D.Law) (g : L → ℝ) (hbot : g ⊥ = 0)
    (hsupermod : ∀ z w : L, g z + g w ≤ g (z ⊓ w) + g (z ⊔ w)) :
    (D.plus g).Law where
  sup := h.sup
  inf := h.inf
  bot := h.bot
  deg_bot := by show D.deg ⊥ + g ⊥ = 0; rw [h.deg_bot, hbot, add_zero]
  supermod hx hy := by
    rename_i x y
    show D.deg x + g x + (D.deg y + g y) ≤
      (D.deg (x ⊓ y) + g (x ⊓ y)) + (D.deg (x ⊔ y) + g (x ⊔ y))
    have k1 := h.supermod hx hy
    have k2 := hsupermod x y
    linarith

theorem good_plusAux (h : D.Good) (g : L → ℝ) (hbot : g ⊥ = 0)
    (hsupermod : ∀ z w : L, g z + g w ≤ g (z ⊓ w) + g (z ⊔ w))
    (hclosed : IsClosed {p : L × ℝ | (D.plus g).Reg p.1 ∧
      p.2 ≤ (D.plus g).deg p.1})
    (hbdd : ∃ C : ℝ, ∀ ⦃z⦄, (D.plus g).Reg z → (D.plus g).deg z ≤ C) :
    (D.plus g).Good where
  toLaw := law_plusAux h.toLaw g hbot hsupermod
  closed := hclosed
  bdd := hbdd
  host := h.host

theorem fullOn_plusAux (h : D.FullOn u) (g : L → ℝ) (hbot : g ⊥ = 0)
    (hsupermod : ∀ z w : L, g z + g w ≤ g (z ⊓ w) + g (z ⊔ w))
    (hclosed : IsClosed {p : L × ℝ | (D.plus g).Reg p.1 ∧
      p.2 ≤ (D.plus g).deg p.1})
    (hbdd : ∃ C : ℝ, ∀ ⦃z⦄, (D.plus g).Reg z → (D.plus g).deg z ≤ C) :
    (D.plus g).FullOn u where
  toGood := good_plusAux h.toGood g hbot hsupermod hclosed hbdd
  top := h.top
  le := h.le

/-- Source `Deg.FullOn.continuous_slope_tilt`, with the flag-family
continuity inputs abstracted: a family of full degrees whose `H` and
top degree vary continuously has continuous slope.  Instantiating
`F x = D.tilt x` needs `fullOn_callAux/massAux/momentAux` for each tilt
plus flag-layer continuity of `H_tilt`/`deg_tilt` (header, item 5). -/
theorem continuous_slope_of_fullOnAux {ι : Type*} [TopologicalSpace ι]
    {F : ι → Deg L ℝ} {u : L}
    (hcall : ∀ i t, (F i).slope.call t = (F i).H t)
    (hmass : ∀ i, (F i).slope.mass = len u)
    (hmoment : ∀ i, (F i).slope.moment = (F i).deg u)
    (hH : ∀ t, Continuous (fun i ↦ (F i).H t))
    (hdeg : Continuous (fun i ↦ (F i).deg u)) :
    Continuous (fun i ↦ (F i).slope) := by
  rw [continuous_iff_continuousAt]
  intro i
  apply tendsto_of_callAux
  · simp only [hmass]; exact tendsto_const_nhds
  · simp only [hmoment]; exact hdeg.tendsto i
  · intro t
    simp only [hcall]
    exact (hH t).tendsto i

end DegSection

/-! ## Bundle law/good/fullOn (source: `CohLaw.lean`; header, item 4) -/

section BundleSection

variable {W : Coh} {A : W.C.Ob}

/-- Coh saturation facts behind source `Bundle.law`, not in the seed. -/
structure BundleLawFactsAux (W : Coh) (A : W.C.Ob) : Prop where
  reg_sup : ∀ {X Y : W.G.Cut}, W.Reg A X → W.Reg A Y → W.Reg A (X ⊔ Y)
  reg_inf : ∀ {X Y : W.G.Cut}, W.Reg A X → W.Reg A Y → W.Reg A (X ⊓ Y)
  reg_bot : W.Bundle A → W.Reg A ⊥
  deg_bot : W.Bundle A → W.deg A ⊥ = 0
  supermod : ∀ {X Y : W.G.Cut}, W.Reg A X → W.Reg A Y →
    W.deg A X + W.deg A Y ≤ W.deg A (X ⊓ Y) + W.deg A (X ⊔ Y)
  reg_full : W.Bundle A → W.Reg A (W.η.ob A).full

theorem bundle_lawAux (hf : BundleLawFactsAux W A) (h : W.Bundle A) :
    (W.D A).Law where
  sup := hf.reg_sup
  inf := hf.reg_inf
  bot := hf.reg_bot h
  deg_bot := hf.deg_bot h
  supermod := hf.supermod

theorem bundle_goodAux [W.Metric] (hf : BundleLawFactsAux W A)
    (h : W.Bundle A) : (W.D A).Good where
  toLaw := bundle_lawAux hf h
  closed := Coh.Metric.closed h
  bdd := Coh.Metric.bdd h
  host := ⟨(W.η.ob A).full, fun _ hx ↦ (show W.Reg A _ from hx).le⟩

theorem bundle_fullOnAux [W.Metric] (hf : BundleLawFactsAux W A)
    (h : W.Bundle A) : (W.D A).FullOn (W.η.ob A).full where
  toGood := bundle_goodAux hf h
  top := hf.reg_full h
  le hx := (show W.Reg A _ from hx).le

end BundleSection

end PortLawAux

end


/-!
# port-support: Coh/Loc/AR support layer for `tilt_fresh`

Adapted from openai/math (Apache-2.0),
`lean/OAI/NumberTheory/BSD/RADCOM/C03/Coh/{Basic,Saturation,Integral,
Rational,Domain,Codomain,Forms,Component,FormsOps,Visible,Tensor,
IntervalIntegral}.lean`,
`C03/Loc/{Shift,Step,Twist,ShiftSat,Lattice,Spec/Basic,Panel,J,
Loss/Defs,Loss/Basic,Loss/Defect,Loss/Sum,Coprime}.lean`,
`Cat/{Basic,Arr,Image,Sub}.lean`, and
`C05/Geom/{AtCut,Via,CylinderFlag,TensorFlag}.lean`.
Proof bodies in the Coh/Loc part are the source proofs verbatim, with
namespaces mapped to the seed (`Conjectures.Bsd.SeedC03.*`), the source
`rwₒ` replaced by `rw`, `@[expose]`/`@[wt]` attributes stripped, and
local notation for `:ₒ`, `⊚`, `⊞` plus a weak local `wt` tactic.
(The `:ₒ` notation originally lacked argument precedences, so `A` in
`f :ₒ A ⟶ B` swallowed `A ⟶ B` as a `Quiver.Hom`; all occurrences are
now expanded to `Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B` and the
notation itself carries `:51` argument precedences.  LeanCompiler run
51613332859 fixes: `Via`/`ViaGrade` needed `include h`; `SupClosed`/
`InfClosed` are root names, not `Set.*`; `Map.cut_mapT/cut_comapT`
take `f` implicit (source shape); `F.split`/`F.unit` are arrows, not
equations; `Arr.pick/into/outOf/inv/subMap/quotMap` and the Coh
`Basic` lemmas `r_mono/r_epi/d_mono/d_iso/d_im/charge_le/
eq_of_charge_le/Tor.cut/Bundle.of_iso/mono_iff/iso/ext/
saturated_ker` were missing from the extraction and are now stated
here, the unproved ones as `sorry`.
Round 2 (LeanCompiler run 51615135197): the Coh extraction order did
not match source dependencies, so blocks are reordered to Basic,
Saturation, Integral, IntervalIntegral, Domain, Rational, Codomain,
Forms, FormsOps, Component, Tensor, Visible; missing source files
`Cat/{Cancel,Plus,Box,Factor,FactorIso,Length/Basic,Structural/Plus,
SubMap}.lean` and `Coh/{Basic(bundle_plus/d_plus),Band,Interval,
IntAdd,Plus,Gap}.lean` are now stated in the Cat/Coh API blocks
below (real proofs where support API suffices, otherwise `sorry`
with source noted); `rw` side goals left by replacing `rwₒ` are
discharged explicitly through Codomain.  Errors past Codomain
(Forms onward, Loc) were masked by `maxErrors` in run 51615135197
and remain unverified; expect the same classes there.)

Round 3 (LeanCompiler run 51617387885, merged law+support+flag+
anneal, 102 errors in support): root causes were missing Cat/Plus+
Graph API (`src_pair/tgt_fst/fst_comp_pair/copair_inl/inr/
comp_copair/plus_pair/pair_eta/id_plus_id/On.zip_mem_graph`, now
stated, `rfl` ones proved, rest `sorry` per source), missing
`Charge.gap_eq_sup` (proved from `q.val`) and Coh `preMap/postMap`
definitions (source `Coh/Interval`, with `src/tgt` simp lemmas);
`mono_of_le/subMap_id/quotMap_id/Iso.subMap/quotMap` lacked
`Length/Reg/Coker` instance binders (and `Arr.len` is `len f`), so
the declarations never entered the environment; `Mono.ker_comp`/
`Epi.im_comp` rewrote with themselves; `Ob.zip/plusSwap` dot
notation fails on `C.Ob` (type head `C.1`), qualified; plus
`rwₒ`-side-goal and metavariable fixes (`map_eq_bot_iff`,
`arr_compT`, `gap_le_gap_left` `Z`, `cancel_epi` `map_full` arg,
`map_inf_comap` representative, `src_sub/tgt_sub` simp lemmas).
Errors past support line ~2810 were masked by `maxErrors`.

Round 4 (LeanCompiler run 51618980244, merged law590+support+flag+
anneal, 102 errors in support lines 670-3719, `maxErrors` masking
the rest): root causes were unextracted source API blocks, now added
(real proofs where the support API suffices, otherwise `sorry` with
source noted): `Cat/Plus`+`Cat/Structural/Defs` (`Ob.zip/plusSwap`
definitions), `Cat/Tensor/Basic` (`Ob.id_one`, `Arr.src_one/tgt_one/
src_mul/tgt_mul`, `zero_mul_arr/mul_zero_arr`), `Cat/Tensor/
Rectangle` (`Ob.full_one`, `Cut.sup_mul_cut/mul_sup_cut` and the
`MulLeftMono/MulRightMono C.Cut` instances), `Cat/Image`
(`Arr.map_inf_src`, proved), `Cat/Box` (`Arr.im_copair`,
`map_via_graph/comap_via_graph`), `Cat/Length/Basic`
(`Arr.len_graph`, `Arr.continuous_map/comap`, `Charge.map_mono_arr/
comap/comap_mono_arr` proved), `Cat/Tensor/{Reg,Exact,EnoughFlat}`
(`Arr.Epi.ker_mul_id/ker_id_mul/exchange_ker`, `Ob.Flat.mono_mul_id/
mono_id_mul`), `Cat/Tensor/Reg` (`Arr.inf_mul_im`), `Cat/Cancel`
(`Arr.Mono.map_inf`, proved), `Coh/Band` (`Below.im_trans/im_mono`,
`FullCut.inf/sup`, proved), `Coh/{IntMul,RatMul}` (`Integral.mul/
lift_mul`, `Below.mul/incl_mul`, `Rational.mul/domain_mul_id/
domain_id_mul/pole_mul_id/pole_id_mul`); `Coh.incl_src/incl_tgt` are
now simp (the `rw [← Arr.src_pair, W.src_lift]` idiom for
`pair.im ≤ full` goals and `wt` On-goals for `incl` needed them);
`rwₒ`-side-goal fixes (`fst_comp_pair/copair_inl/copair_inr/
plus_pair/comp_copair/im_copair` explicit endpoint hypotheses,
`pair_eta`, `cancel_epi`, `map_balance` pinned `U`, `mul_inf_aux`
explicit `map_swap_mul` bounds, `shiftCut_comap_le` explicit
`Arr.map_le_iff_le_comap`); `Forms` gained the `Dist` instance
(source `MetricSpace` via `rankMetric` not in seed, so `dist_eq`
only); `Reg.eta_mul_sat`/`Visible.mul` are `sorry` (`η.Rect` /
`ContinuousMul C.Cut` instances not in seed); the Loc/Shift block
ended its namespace with a bare `end`, nesting Loc/Step's
`Coh.Place` inside itself (duplicated namespace, `shift_mono`
unreachable) -- now `end Conjectures.Bsd.SeedC03.Coh.Place`.
Errors past support line ~3719 were masked by `maxErrors`.

Round 5 (LeanCompiler run 51620922119, merged law590+support+flag+
anneal, 102 errors in support lines 625-4438, `maxErrors` masking
the rest): root causes were missing `C.Rectangle` on
`Epi.ker_mul_id/ker_id_mul` (Cut multiplication), `pair_comp`
rewriting with `pair_apply rfl` (which unified the two arrows),
`Arr.im_le_full _` metavariables in Domain, `rw` side goals
(`eta_map_sat` src, `d_im` object, `map_le_iff_le_comap`
qualification/hypothesis, `comap_comp` midpoint), the weak `wt`
tactic on a `Cut.mul_le_full` goal in `charge_mul_aux`,
`IsClosed.closure_subset_iff` needing the `Iic` endpoint pinned,
and unextracted source API blocks, now added (real proofs where
the support API suffices, otherwise `sorry` with source noted):
`Cat/Tensor/Rectangle` (`Arr.map_mul_id/map_id_mul/im_mul`, proved
from seed `map_mul_cut`), `Coh/Band` (`FullCut.integral_iff`,
`Below.fullCut_band/bandForm_left/bandForm_right/im_bandForm/
charge_bandCut/bandForm_bandCut/d_bandForm/bandForm_bot/
bandForm_full/bandForm_mono`), `Coh/IntMul` (`Bundle.tag`,
`Below.tag`), `Coh/{Line,LineSat}` (`Line.tor_mul/d_mul/
charge_full_mul/isom/host_mul/reg/visible/rational/comm/deg_mul/
formGap_mul`; `eta_ob/integral/below/lift_mul` proved),
`Loc/Strict` (`Place.shift_plus/shift_tag/shift_quot/shift_sub`),
`Loc/{Window,Reduction,Subdivision,Red}` (`win_eq_red`,
`winArr_eq_redArr`, `winProj_eq_reduce`, `winProj_eq_bandProj`,
`win_eq_band`, `winDown_eq_down`, `winUp_winProj`, `epi_winProj`,
`src_winDown`, `exact_winUp_winDown`, `reduce_eq_bandProj`,
`down_reduce`, `reduce_shift`).  `Sheet.Ob.Central`/`Line.central`
are not in the seed, so `Place.central_line` is dropped and
`shift_eq_right` is a `sorry` (source `Loc/Twist` via
`Cat/Tensor/Central`).  The Lattice block omitted the source
`variable {l u l' u' : ℝ}`, so `l`/`u` were untyped auto-bound
implicits after the `(l u)` section ended and `p : l ≤ u`/`a`
never entered scope; restored.  `attribute [wt_fwd]`/`@[wt_fwd]`
removed (attribute not in seed, local `wt` does not use it).
Errors past support line ~4438 were masked by `maxErrors`.

Round 6 (LeanCompiler run 51622711822, merged law590+support+flag+
anneal, 102 errors in support lines 675-4957, `maxErrors` masking
the rest): root causes were (1) seed has no `Arr.map_mul_cut`
(round 5 assumed it) -- now proved from `Rectangle.map_mul`;
(2) extraction dropped `variable` continuation lines, so
Spec/Basic lacked `{h k : ℝ} {v : W.Place}` (the whole `v.Dom`/
`v.spec` cluster, `h` auto-bound as `ℕ`), and likewise
Loss/{Defect,Sum} `{X Y} {h k}` plus Sum's `c`/`p` and final
sections' `t b`/`hf a b`, Coprime `{A B} {U} {h k}` -- restored
from source; Panel's `include p a s t` dropped unused `s t`
(proofs do not use them, signature kept `p a`); (3) missing
`Cat/Image` `Arr.map_sup`/`comap_inf` (bare names resolved to
`Filter.*`) -- proved here, uses qualified; (4) missing
`Loc/{Reduction,Subdivision,Red}` API `Place.src_reduce/
tgt_reduce/src_down/tgt_down` (simp) and `map_reduce/im_redArr/
reduce_mul_reduce`, now `sorry` with source noted (duplicate-
declaration risk if seed exports the endpoint lemmas non-simp;
next log will tell); (5) `rw` side goals / metavariables
(`charge_mul_aux` `Cut.mul_le_full` pinned `X Y` and stated
against `(A.incl U * B.id).src.full`, `modifCut_modif`/
`latticeCut_meet` `Epi.map_comap` bound supplied,
`cutDefect_id` `inf_of_le_left` arguments); (6) term-application
continuation lines indented past the function column
(`sat_graph`, `integral_modif_iff`) parse errors -- restructured.
Errors past support line ~4957 were masked; Loss/Sum/Coprime
variable restorations and `Arr.map_sup` qualifications there are
preemptive and unverified.

Round 7 (LeanCompiler run 51624554919, merged law590+support+flag+
anneal, 102 errors in support lines 736-5572, `maxErrors` masking
the rest): root causes were whole unextracted blocks -- all of
`Loc/WinSpec` (now added; `up_spec` is `sorry`, the rest proved
from Spec/Basic), the back half of `Loc/Spec/Basic`
(`Dom.spec_mul/spec_mul_full/spec_full_mul/spec_shift/
gap_spec_le`, proved), `Loc/{Red,Reduction,Killed}` (`redArr_on/
redArr_id/redArr_reduce/map_redArr_reduce` (proved)/
`redArr_redArr_of_le/reduce_reduce_of_le/killed_red/tor_red/
local_red` (proved)/`d_red/red_eq_right/tape_full_comm` (cut form
of `central_tape`+`Central.full_comm`, `Central` not in seed)/
`Killed.reduce_eq/tape_mul` (proved)/`ker_reduce/power_le/
power_one_mul/power_one_mul_le` (proved)), `Loc/Window` endpoints
`src/tgt_winProj`, `src/tgt_winUp`, `Loc/{Shift,Twist}`
`shiftCut_mul/bot` (proved), `mul_shiftCut/shiftCut_comm`,
`shiftCut_mul_shiftCut` (proved), `Coh/{Basic,Mul}` `r_plus/r_one/
r_sub/d_sub/charge_full_mul/charge_mul_full` and
`eta_iso_of_mono` (proved), `Cat/{Image,Box,Plus,Tensor/Wt,
Length/Basic,StrictZero}` `Arr.comap_map/Mono.plus/Iso.mul/
Iso.rk_eq/Mono.iso_of_le/Epi.iso_of_le/Arr.gap_map`,
`Charge.map_eq_gap` (proved), `On.plus/On.mul` (proved),
`Ob.full_eq_bot` (proved), `Loc/Loss/{CRT,Generic}`
`sum_gap_map_le/cutLoss_eq_sub`; Panel `latticeOf_inf/sup`
dropped the source `s t` bound variables (round 6 kept only
`p a`), restored with explicit `latticeCut_latticeOf` bounds;
`Loc/J` private `fee` definition was unextracted, so the whole
`fee_*`/`J_*` cluster never entered the environment -- restored;
`open Filter` ambiguities qualified (`Ob.map_id/comap_id`,
`Arr.map_comap/comap_map/map_le_iff_le_comap`); weak `wt` on
endpoint/full-bound goals replaced by explicit proofs
(`Dom.map/comap/spec_le`, `gap_spec_le`, `cutDefect_nonneg`,
`charge_map_bound`, Sum); `rw` side goals supplied
(`charge_mul_aux` via a defeq `show` between `(A.incl U).src` and
`A.sub U`, `spec_comap_le`, `deg_lat` `gap_map`,
`cutDefect_eq_inf`, `defect_eq_ker`); `epi_reduce` is in the seed
but not with the extracted explicit `h A` shape, so its uses now
pass `(h := h) (A := A)` named arguments; Isogeny `mul`
split/natural `Dom` side goals take `W.η.dom_all`.  Errors past
support line ~5572 (Sum tail/Coprime, flag, anneal) were masked;
the Sum/Coprime fixes above are preemptive and unverified, as is
the duplicate-declaration risk on the newly stated API if the
seed exports any of it.

Round 8 (LeanCompiler run 51627179755, merged
law590+support6198+flag+anneal, 91 errors total, 28 in support
at merged lines 2323 and 5418-6788): root causes were
(1) `eta_iso_of_mono`/`Isogeny.r_eq` simpa missing
`η.src_arr/tgt_arr` (goal/hypothesis mention `(η.arr f).src`,
not `f.src`); (2) `epi_reduce` seed shape mismatch -- replaced
by stated `Place.epi_reduce_aux` (`sorry`, source
`Loc/Reduction.lean`); (3) `Killed.tape_mul/reduce_eq` had
explicit section variable `v` before the `Killed` argument, so
dot notation fed the following argument into `v` -- `v` is now
implicit in both; (4) missing `Reg.map_sat_le` (proved from
`le_sat`/`eta_map_sat`) and `Tor.strict`/`Charge.Strict.mono_le`
(no seed `Charge.Strict` API; proved as `Tor.charge_mono_le`
from `charge_le`/`Tor.cut`, uses updated); (5) `rw` side goals
supplied (`latticeOf_im_winUp` `map_full`/`latticeOf_full`
arguments, `cutDefect_full_bot` `map_full` endpoints +
`charge.zero`, `cutDefect_id` the `On` hypothesis,
`defect_eq_ker` ker bounds against `(red h A).full` /
`(η.ob A).full` instead of `src.full`); (6) `Isogeny.mul`
split/natural proof replaced by `η.arr_mulT` + `Iso.mul`
(the `let s := η.splits.split` form did not match
`Sym.natural`'s `instSymη.split`, and the final rank step was
missing); (7) `Arr.map_mul_cut` bounds in `Dom.spec_mul`
need `simpa [src_reduce]`; (8) `Loc/Coprime` block moved
before `Loc/Loss/Sum` (`Coprime.crt` was used before its
declaration, so dot notation unfolded `Coprime` to a Pi type).
Remaining errors in run 51627179755 are in flag/anneal.

Merge notes: this layer is meant to precede `port-flag`. It therefore
provides `Coh.Place.panel`, `Coh.deg_full`, `Coh.Comm.eta`,
`Coh.Comm.r`, `Coh.Below.comm`, `Coh.Bundle.comm`, `Coh.Comm.trans`
and `Coh.Comm.reg_iff`; delete the duplicate copies in `port-flag`
(and its `SeedGaps` sorries for `Integral.rational`, `Rational.comp`,
`Comm.meet_left/right`, `sat_full`, `charge_full`, which are proved
here) when merging. `port-flag` must also `open
Conjectures.Bsd.SeedC03.HeckeWeil.AR
Conjectures.Bsd.SeedC03.ShaFiniteness` (or use full names) for the
AR/Sha lemmas below.

Seed already exports (checked against ext5d, not redefined here):
`Bundle.mul/flat`, `d_mul`, `Reg.dom`, `Place.Extended.dom`,
`Dense.visible` (class field), `Simple`, `simple_zero/ind/anchor`,
`Simple.dil/shift/inf/sup`, `anchor_le_iff`, `le_anchor_iff`,
`pair_mono_diff`, `pair_dil_left`, `pair_anchor(_left)`, `ind_top`,
`ind_mono`, `len_ind`, `len_shift`, `InCap.dil/mono/shift`,
`le_iff_atCut`, `atCut_le/antitone/ext`, `Cut/Ob.ofCuts_atCut`,
`Ob.lFlag/rFlag/tensorFlag`, `dil_cadd`, `continuous_cadd`,
`len_cadd`, `cadd_shift`, `cadd_mono`, `rate_F`.

Provided here: Sheet `Arr/Cut/Ob` API (`ext`, `id_comp`, `comp_id`,
`map/comap` mono/le-iff/bot/full, `im_comp`, `map_eq_bot_iff`,
`map_comap_of_le`, `comap_map_of_le`, `Ob.map_id/comap_id/ker_proj/
im_incl/incl_on/mono_incl/epi_proj/proj_on/iso_proj_bot/full_mul/
id_mul`, `Cut.mul_le_full/len_mul`), `Sheet.Map` total-map API
(`arr_idT/compT/addT/on`, `cut_bot/sup/fullT/infT/mono/le_fullT/
le_srcT/mapT/comapT/imT/kerT`, `mono/epi/iso_arrT`, `ob_mulT`,
`ob_one`, `arr_mulT`, `arr_fstT/sndT`); AR/Sha `atCut_zero/anchor/
indic/shift/clip/dil/inf/sup`, `Cut/Ob.rate_flag`, `ofCuts_eq`,
`simple_iff_atCut`, `sum_rises`, `SimpleOn/IsSublattice/
IsBasisLattice`, `Via/ViaGrade/ViaEmbed` with `cut/map_zero/map_shift/
map_dil/map_mono/simple/inCap`, `Ob.via_lFlag/via_rFlag`,
`Ob.atCut_lFlag/atCut_rFlag`, `Ob.tensorFlag_zero/zero_tensorFlag/
tensorFlag_shift/tensorFlag_mono/continuous_tensorFlag/
dil_tensorFlag/len_tensorFlag`; and the Coh/Loc extraction below
(`Bundle.reg_full/reg_bot`, `Reg.sup/inf/mul`, `Below.join/eq_of_d/
deg_le`, `Comm.valuation/deg_supermod/meet_left/right/join_left/right`,
`Forms` lattice, `Integral.rational`, `Rational.comp`, `sat_full`,
`charge_full`, `Host.visible`, `Place.bound_shift/d_shift/deg_shift/
shift_panel`, `Bound.join/widen/lat`, `Lat.comm`,
`Dom.bound_panel/panel_join/panel_meet/panel_mono/d_panel/J_inc`,
`Reg.deg_lat`, `cutDefect_*`, `summable_totalCutDefect`, ...).

Still missing / sorried here (concentrated, source noted at each):
`SimpleOn.cadd`, `IsBasisLattice.dense_simpleOn`,
`inf_le_cut_cadd` (ShaFiniteness Flags calculus, not in seed);
`Via.cut`, `Via.continuous_map`, `ViaGrade.len_map` (source via
`Push/Grade`, not in seed); `via_lFlag/via_rFlag` `gap_f`/`inf_f`
fields (need `FlatRects`/gap-of-rectangle, not in seed);
`Map.arr_pairT`, `Map.arr_invT`, `Map.cut_mul`, `Map.ob_plusT`;
prelude `Below.comm`/`Bundle.comm`/`deg_full` sorries (proved in the
extraction below / in port-flag; kept here only so the extraction's
early uses resolve). Deep Cat API still unresolved in the extraction
(`Arr.pair_comp/fst_comp_pair/comp_copair/exists_comp_eq_iff/
exists_eq_comp_iff/plus_pair/pair_eta/mem_graph/len_graph/gap_map/
outOf/into/inv/subMap/quotMap` API, `Mono/Epi/Iso` cancel API,
`Charge.gap_map`, Loss `sum_gap_map_le`/`crt`/`map_redArr_reduce`),
`wt` goals beyond `⟨rfl,rfl⟩/assumption/le_rfl/simp`, and `rw`
side goals left by replacing `rwₒ`. Not compiled locally (no
lean/lake); verify after merging with goldbach-verify/LeanCompiler.
-/

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.ShaFiniteness
open Filter Topology

local notation:50 f:51 " :ₒ " A:51 " ⟶ " B:51 => Sheet.Arr.On f A B
local infixl:80 " ⊚ " => Sheet.Arr.comp
local infixl:65 " ⊞ " => Sheet.HasPlus.plus

syntax "wt" : tactic
macro_rules
  | `(tactic| wt) =>
    `(tactic| first | exact ⟨rfl, rfl⟩ | assumption | exact le_rfl | rfl |
      (simp; assumption) | simp_all | constructor <;> simp_all)

noncomputable section

/-! ## Sheet API (source: `Cat/{Basic,Arr,Image,Sub}.lean`) -/

namespace Conjectures.Bsd.SeedC03.Sheet

variable {C : Sheet} {X Y Z : C.Ob} {U V W : C.Cut} {f g h : C.Arr}
  {x y z : C.El}

namespace Cut

theorem le_def : U ≤ V ↔ ∀ ⦃x : C.El⦄, x ∈ U → x ∈ V := Iff.rfl

theorem mem_of_le (h : U ≤ V) (hx : x ∈ U) : x ∈ V := h hx

@[ext] theorem ext (h : ∀ x : C.El, x ∈ U ↔ x ∈ V) : U = V :=
  sg_injective (AddSubgroup.ext h)

@[simp] theorem zero_mem (U : C.Cut) : (0 : C.El) ∈ U := U.sg.zero_mem

theorem add_mem (U : C.Cut) (hx : x ∈ U) (hy : y ∈ U) : x + y ∈ U :=
  U.sg.add_mem hx hy

theorem neg_mem (U : C.Cut) (hx : x ∈ U) : -x ∈ U := U.sg.neg_mem hx

theorem sub_mem (U : C.Cut) (hx : x ∈ U) (hy : y ∈ U) : x - y ∈ U :=
  U.sg.sub_mem hx hy

@[simp] theorem mem_bot : x ∈ (⊥ : C.Cut) ↔ x = 0 := Iff.rfl

@[simp] theorem mem_inf : x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl

theorem mem_sup : x ∈ U ⊔ V ↔ ∃ y ∈ U, ∃ z ∈ V, y + z = x :=
  AddSubgroup.mem_sup

end Cut

namespace Arr

@[simp] theorem on_iff : (Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (X) (Y)) ↔ f.src = X ∧ f.tgt = Y :=
  ⟨fun h => ⟨h.src, h.tgt⟩, fun h => ⟨h.1, h.2⟩⟩

theorem on_self (f : C.Arr) : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (f.src) (f.tgt) := ⟨rfl, rfl⟩

@[simp] theorem par_iff : f.Par g ↔ f.src = g.src ∧ f.tgt = g.tgt := on_iff

theorem On.par (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (X) (Y)) (hg : Conjectures.Bsd.SeedC03.Sheet.Arr.On (g) (X) (Y)) : f.Par g :=
  ⟨hf.src.trans hg.src.symm, hf.tgt.trans hg.tgt.symm⟩

@[refl] theorem Par.refl (f : C.Arr) : f.Par f := f.on_self
@[symm] theorem Par.symm (h : f.Par g) : g.Par f := ⟨h.src.symm, h.tgt.symm⟩
theorem Par.trans (h₁ : f.Par g) (h₂ : g.Par h) : f.Par h :=
  ⟨h₁.src.trans h₂.src, h₁.tgt.trans h₂.tgt⟩

@[ext] theorem ext (src : f.src = g.src) (tgt : f.tgt = g.tgt)
    (he : ∀ x : C.El, f x = g x) : f = g := by
  have eq : f.run = g.run := AddMonoidHom.ext he
  cases f; cases g
  cases src; cases tgt; cases eq; rfl

theorem apply_mem (f : C.Arr) (x : C.El) : f x ∈ f.tgt.full :=
  C.tgt_rule f.good x

theorem On.apply_mem (h : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (X) (Y)) (x : C.El) : f x ∈ Y.full :=
  h.tgt ▸ f.apply_mem x

theorem ext_mem (par : f.Par g)
    (he : ∀ x ∈ f.src.full, f x = g x) : f = g := by
  apply ext par.src par.tgt
  intro x
  rw [← C.src_rule f.good x, he _ (C.pr_mem _ _), par.src, C.src_rule g.good x]

theorem On.ext (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (X) (Y)) (hg : Conjectures.Bsd.SeedC03.Sheet.Arr.On (g) (X) (Y))
    (he : ∀ x ∈ X.full, f x = g x) : f = g := by
  apply ext_mem (hf.par hg)
  rwa [hf.src]

@[simp] theorem src_comp (g f : C.Arr) : (g ⊚ f).src = f.src := rfl
@[simp] theorem tgt_comp (g f : C.Arr) : (g ⊚ f).tgt = g.tgt := rfl
@[simp] theorem comp_apply (g f : C.Arr) (x : C.El) : (g ⊚ f) x = g (f x) := rfl

theorem comp_assoc (h g f : C.Arr) : (h ⊚ g) ⊚ f = h ⊚ g ⊚ f := rfl

theorem On.comp (hg : Conjectures.Bsd.SeedC03.Sheet.Arr.On (g) (Y) (Z)) (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (X) (Y)) : Conjectures.Bsd.SeedC03.Sheet.Arr.On (g ⊚ f) (X) (Z) :=
  ⟨hf.src, hg.tgt⟩

@[simp] theorem src_sub (f g : C.Arr) : (f - g).src = f.src := rfl
@[simp] theorem tgt_sub (f g : C.Arr) : (f - g).tgt = f.tgt := rfl
@[simp] theorem src_neg (f : C.Arr) : (-f).src = f.src := rfl
@[simp] theorem tgt_neg (f : C.Arr) : (-f).tgt = f.tgt := rfl
@[simp] theorem src_add (f g : C.Arr) : (f + g).src = f.src := rfl
@[simp] theorem tgt_add (f g : C.Arr) : (f + g).tgt = f.tgt := rfl
@[simp] theorem neg_apply (f : C.Arr) (x : C.El) : (-f) x = -(f x) := rfl

theorem add_apply (p : f.Par g) (x : C.El) : (f + g) x = f x + g x := by
  change f x + f.tgt.id (g (f.src.id x)) = _
  rw [show g (f.src.id x) = g x from p.src ▸ C.src_rule g.good x,
    show f.tgt.id (g x) = g x from p.tgt ▸ C.pr_self _ (g.apply_mem x)]

theorem mem_map : y ∈ f.map U ↔ ∃ x ∈ U, f x = y := Iff.rfl

theorem mem_map_of_mem (f : C.Arr) (hx : x ∈ U) : f x ∈ f.map U :=
  mem_map.mpr ⟨x, hx, rfl⟩

theorem mem_comap : x ∈ f.comap U ↔ x ∈ f.src.full ∧ f x ∈ U := Iff.rfl

theorem map_le_iff : f.map U ≤ V ↔ ∀ x ∈ U, f x ∈ V :=
  ⟨fun h _ hx => h (f.mem_map_of_mem hx), by
   intro h y hy; obtain ⟨x, hx, rfl⟩ := mem_map.mp hy; exact h _ hx⟩

theorem map_le_full (f : C.Arr) (U : C.Cut) : f.map U ≤ f.tgt.full :=
  map_le_iff.mpr fun x _ => f.apply_mem x

theorem comap_le_full (f : C.Arr) (U : C.Cut) : f.comap U ≤ f.src.full :=
  fun _ hx => hx.1

theorem map_mono (f : C.Arr) (h : U ≤ V) : f.map U ≤ f.map V :=
  map_le_iff.mpr fun _ hx => f.mem_map_of_mem (h hx)

theorem comap_mono (f : C.Arr) (h : U ≤ V) : f.comap U ≤ f.comap V :=
  fun _ hx => ⟨hx.1, h hx.2⟩

theorem map_le_iff_le_comap (hu : U ≤ f.src.full) :
    f.map U ≤ V ↔ U ≤ f.comap V := by
  rw [map_le_iff]
  exact ⟨fun h _ hx => ⟨hu hx, h _ hx⟩, fun h _ hx => (h hx).2⟩

theorem mem_ker : x ∈ f.ker ↔ x ∈ f.src.full ∧ f x = 0 := Iff.rfl

theorem mem_im : y ∈ f.im ↔ ∃ x ∈ f.src.full, f x = y := Iff.rfl

theorem ker_le_full (f : C.Arr) : f.ker ≤ f.src.full := f.comap_le_full _
theorem im_le_full (f : C.Arr) : f.im ≤ f.tgt.full := f.map_le_full _

theorem apply_mem_im (f : C.Arr) (x : C.El) : f x ∈ f.im :=
  mem_im.mpr ⟨_, C.pr_mem _ _, by rw [← C.src_rule f.good x]⟩

theorem map_le_im (f : C.Arr) (U : C.Cut) : f.map U ≤ f.im :=
  map_le_iff.mpr fun x _ => f.apply_mem_im x

theorem map_comp (g f : C.Arr) (U : C.Cut) :
    (g ⊚ f).map U = g.map (f.map U) := by
  ext y
  simp only [mem_map, comp_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩

theorem comap_comp (mid : f.tgt = g.src) (U : C.Cut) :
    (g ⊚ f).comap U = f.comap (g.comap U) := by
  ext x
  rw [mem_comap, mem_comap, mem_comap, ← mid]
  exact ⟨fun h => ⟨h.1, f.apply_mem x, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

theorem im_comp (g f : C.Arr) : (g ⊚ f).im = g.map f.im := map_comp ..
theorem ker_comp (mid : f.tgt = g.src) : (g ⊚ f).ker = f.comap g.ker :=
  comap_comp mid ⊥

theorem im_comp_le_im (g f : C.Arr) : (g ⊚ f).im ≤ g.im := by
  rw [im_comp]; exact map_le_im ..

theorem ker_le_ker_comp (g f : C.Arr) : f.ker ≤ (g ⊚ f).ker := by
  intro x hx
  exact mem_ker.mpr ⟨hx.1, by rw [comp_apply, hx.2, map_zero]⟩

@[simp] theorem map_bot (f : C.Arr) : f.map ⊥ = ⊥ :=
  bot_unique ((map_le_iff_le_comap bot_le).mpr bot_le)

@[simp] theorem comap_bot (f : C.Arr) : f.comap ⊥ = f.ker := rfl

@[simp] theorem map_full (h : f.src = X) : f.map X.full = f.im := h ▸ rfl

@[simp] theorem comap_full (h : f.tgt = X) : f.comap X.full = f.src.full :=
  le_antisymm (f.comap_le_full _) (fun x hx => ⟨hx, h ▸ f.apply_mem x⟩)

theorem map_eq_bot_iff (h : U ≤ f.src.full) :
    f.map U = ⊥ ↔ U ≤ f.ker :=
  le_bot_iff.symm.trans (map_le_iff_le_comap h)

theorem map_comap (f : C.Arr) (V : C.Cut) :
    f.map (f.comap V) = f.im ⊓ V := by
  apply le_antisymm
  · intro y hy
    obtain ⟨x, ⟨hx, hxV⟩, rfl⟩ := mem_map.mp hy
    exact ⟨f.apply_mem_im x, hxV⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_im.mp hy.1
    exact mem_map.mpr ⟨x, ⟨hx, hy.2⟩, rfl⟩

theorem map_comap_of_le (h : V ≤ f.im) :
    f.map (f.comap V) = V := by rw [map_comap, inf_eq_right.mpr h]

/-- Source `Cat/Image.lean` `map_sup`/`comap_inf` (not in seed; bare
`map_sup`/`comap_inf` resolved to `Filter.*` via `open Filter`). -/
theorem map_sup (f : C.Arr) (U V : C.Cut) :
    f.map (U ⊔ V) = f.map U ⊔ f.map V := by
  apply le_antisymm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    obtain ⟨a, ha, b, hb, hab⟩ := Cut.mem_sup.mp hx
    refine Cut.mem_sup.mpr ⟨f a, mem_map.mpr ⟨a, ha, rfl⟩,
      f b, mem_map.mpr ⟨b, hb, rfl⟩, ?_⟩
    rw [← hab]
    exact (map_add f.run a b).symm
  · exact sup_le (f.map_mono le_sup_left) (f.map_mono le_sup_right)

theorem comap_inf (f : C.Arr) (U V : C.Cut) :
    f.comap (U ⊓ V) = f.comap U ⊓ f.comap V :=
  le_antisymm (le_inf (f.comap_mono inf_le_left) (f.comap_mono inf_le_right))
    (fun _ h => ⟨h.1.1, h.1.2, h.2.2⟩)

/-- Missing: source `Cat/Image.lean` `comap_map` (needs
`comap_sup_map`, not in seed). -/
theorem comap_map (f : C.Arr) (U : C.Cut) :
    f.comap (f.map U) = f.ker ⊔ (U ⊓ f.src.full) := by sorry

theorem comap_map_of_le (hl : f.ker ≤ U) (hu : U ≤ f.src.full) :
    f.comap (f.map U) = U := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, hfy⟩ := mem_map.mp hx.2
    have hsub : x - y ∈ f.ker :=
      mem_ker.mpr ⟨Cut.sub_mem _ hx.1 (hu hy),
        by show f.run (x - y) = 0; rw [map_sub, hfy, sub_self]⟩
    have := Cut.add_mem U (hl hsub) hy
    rwa [sub_add_cancel] at this
  · intro x hx
    exact ⟨hu hx, mem_map.mpr ⟨x, hx, rfl⟩⟩

theorem Mono.map_inj (m : f.Mono) (hu : U ≤ f.src.full) (hv : V ≤ f.src.full) :
    f.map U = f.map V ↔ U = V := by
  constructor
  · intro e
    have h1 : U = f.comap (f.map U) :=
      (comap_map_of_le (m ▸ bot_le) hu).symm
    have h2 : V = f.comap (f.map V) :=
      (comap_map_of_le (m ▸ bot_le) hv).symm
    rw [h1, h2, e]
  · rintro rfl; rfl

theorem Mono.ker (m : f.Mono) : f.ker = ⊥ := m
theorem Epi.im (e : f.Epi) : f.im = f.tgt.full := e
theorem Epi.map_comap (e : f.Epi) (h : V ≤ f.tgt.full) :
    f.map (f.comap V) = V := by
  rw [Conjectures.Bsd.SeedC03.Sheet.Arr.map_comap, e.im, inf_eq_right.mpr h]
theorem Iso.mono (i : f.Iso) : f.Mono := i.1
theorem Iso.epi (i : f.Iso) : f.Epi := i.2

end Arr

namespace Arr

/-- Choose the unique arrow of indicated type satisfying `P` if unique,
otherwise return zero (source: `Cat/Sub.lean`; not in seed). -/
noncomputable def pick (X Y : C.Ob) (P : C.Arr → Prop) : C.Arr := by
  classical
  exact if h : ∃! f, (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y) ∧ P f
    then h.exists.choose else X.zero Y

theorem pick_on (X Y : C.Ob) (P : C.Arr → Prop) :
    Conjectures.Bsd.SeedC03.Sheet.Arr.On (pick X Y P) X Y := by
  unfold pick
  split
  next h => exact h.exists.choose_spec.1
  exact ⟨rfl, rfl⟩

theorem pick_spec {P : C.Arr → Prop}
    (h : ∃! f, (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y) ∧ P f) :
    P (pick X Y P) := by
  unfold pick
  rw [dite_eq_left h]
  exact h.exists.choose_spec.2

/-- Factor `f` into the source of `i` (source: `Cat/Sub.lean`). -/
noncomputable def into (f i : C.Arr) : C.Arr :=
  pick f.src i.src (fun g => i ⊚ g = f)

/-- Factor `f` out of the target of `p` (source: `Cat/Sub.lean`). -/
noncomputable def outOf (f p : C.Arr) : C.Arr :=
  pick p.tgt f.tgt (fun g => g ⊚ p = f)

/-- Inverse when `f` is iso (source: `Cat/Sub.lean`; not in seed). -/
noncomputable def inv (f : C.Arr) : C.Arr :=
  f.tgt.id.into f

@[simp] theorem src_into (f i : C.Arr) : (f.into i).src = f.src :=
  (pick_on ..).src
@[simp] theorem tgt_into (f i : C.Arr) : (f.into i).tgt = i.src :=
  (pick_on ..).tgt
@[simp] theorem src_outOf (f p : C.Arr) : (f.outOf p).src = p.tgt :=
  (pick_on ..).src
@[simp] theorem tgt_outOf (f p : C.Arr) : (f.outOf p).tgt = f.tgt :=
  (pick_on ..).tgt
@[simp] theorem src_inv (f : C.Arr) : f.inv.src = f.tgt := src_into ..
@[simp] theorem tgt_inv (f : C.Arr) : f.inv.tgt = f.src := tgt_into ..

noncomputable def subMap [C.Reg] (f : C.Arr) (U V : C.Cut) : C.Arr :=
  (f ⊚ f.src.incl U).into (f.tgt.incl V)

noncomputable def quotMap [C.Coker] (f : C.Arr) (U V : C.Cut) : C.Arr :=
  (f.tgt.proj V ⊚ f).outOf (f.src.proj U)

@[simp] theorem src_subMap [C.Reg] (f : C.Arr) (U V : C.Cut) :
    (f.subMap U V).src = f.src.sub U := src_into ..
@[simp] theorem tgt_subMap [C.Reg] (f : C.Arr) (U V : C.Cut) :
    (f.subMap U V).tgt = f.tgt.sub V := tgt_into ..
@[simp] theorem src_quotMap [C.Coker] (f : C.Arr) (U V : C.Cut) :
    (f.quotMap U V).src = f.src.quot U := src_outOf ..
@[simp] theorem tgt_quotMap [C.Coker] (f : C.Arr) (U V : C.Cut) :
    (f.quotMap U V).tgt = f.tgt.quot V := tgt_outOf ..

/-- Missing: source `Cat/Factor.lean` inverse API (needs `comp_into`/
cancel API, not in seed). -/
theorem Iso.comp_inv (i : f.Iso) : f ⊚ f.inv = f.tgt.id := by sorry
theorem Iso.inv_comp (i : f.Iso) : f.inv ⊚ f = f.src.id := by sorry
theorem Iso.inv (i : f.Iso) : f.inv.Iso := by sorry
theorem Iso.inv_eq_of_right (i : f.Iso) (mid : g.tgt = f.src)
    (e : f ⊚ g = f.tgt.id) : f.inv = g := by sorry
theorem Iso.inv_eq_of_left (i : f.Iso) (mid : f.tgt = g.src)
    (e : g ⊚ f = f.src.id) : f.inv = g := by sorry
theorem Iso.inv_inv (i : f.Iso) : f.inv.inv = f := by sorry

end Arr

namespace Ob

@[simp] theorem full_zero : (0 : C.Ob).full = ⊥ :=
  Cut.sg_injective C.fiber_zero

@[simp] theorem src_id (X : C.Ob) : X.id.src = X := rfl
@[simp] theorem tgt_id (X : C.Ob) : X.id.tgt = X := rfl
@[simp] theorem src_zero (X Y : C.Ob) : (X.zero Y).src = X := rfl
@[simp] theorem tgt_zero (X Y : C.Ob) : (X.zero Y).tgt = Y := rfl

/-- Element of `X ⊞ Y` with given coordinates (source `Cat/Plus.lean`). -/
def zip (X Y : C.Ob) (x y : C.El) : C.El := X.inl Y x + X.inr Y y

/-- Swap of a biproduct (source `Cat/Structural/Defs.lean`). -/
def plusSwap (X Y : C.Ob) : C.Arr := (X.snd Y).pair (X.fst Y)

theorem id_one [C.Tensor] : (1 : C.Ob).id = 1 := Tensor.id_one

/-- Missing: source `Cat/Tensor/Exact.lean` flatness API. -/
theorem Flat.mono_mul_id [C.Tensor] {X : C.Ob} (h : X.Flat) {f : C.Arr}
    (m : f.Mono) : (f * X.id).Mono := by sorry
theorem Flat.mono_id_mul [C.Tensor] {X : C.Ob} (h : X.Flat) {f : C.Arr}
    (m : f.Mono) : (X.id * f).Mono := by sorry
theorem Flat.epi_mul_id [C.Tensor] {X : C.Ob} (h : X.Flat) {f : C.Arr}
    (e : f.Epi) : (f * X.id).Epi := by sorry
theorem Flat.epi_id_mul [C.Tensor] {X : C.Ob} (h : X.Flat) {f : C.Arr}
    (e : f.Epi) : (X.id * f).Epi := by sorry

theorem id_mem (X : C.Ob) (x : C.El) : X.id x ∈ X.full := X.id.apply_mem x

theorem id_apply (hx : x ∈ X.full) : X.id x = x := C.pr_self X hx

theorem id_mem_of_mem (X : C.Ob) (hx : x ∈ U) : X.id x ∈ U :=
  C.adm_closed U.adm X x hx

theorem map_id (X : C.Ob) (U : C.Cut) : X.id.map U = U ⊓ X.full := by
  apply le_antisymm
  · exact Arr.map_le_iff.mpr fun x hx => ⟨X.id_mem_of_mem hx, X.id_mem x⟩
  · intro x hx; exact Arr.mem_map.mpr ⟨x, hx.1, id_apply hx.2⟩

theorem comap_id (X : C.Ob) (U : C.Cut) : X.id.comap U = U ⊓ X.full := by
  ext x
  rw [Arr.mem_comap, Cut.mem_inf, src_id, and_comm (a := x ∈ U)]
  exact and_congr_right fun hx => by rw [id_apply hx]

@[simp] theorem ker_id (X : C.Ob) : X.id.ker = ⊥ := by
  rw [Arr.ker, comap_id, bot_inf_eq]

@[simp] theorem im_id (X : C.Ob) : X.id.im = X.full := by
  rw [Arr.im, map_id, src_id, inf_idem]

/-- Source `Cat/StrictZero.lean`. -/
theorem full_eq_bot [C.Ab] [C.StrictZero] :
    X.full = ⊥ ↔ X = 0 :=
  ⟨StrictZero.eq_zero _, fun h => h ▸ full_zero⟩

section Reg
variable [C.Reg]

@[simp] theorem src_incl (X : C.Ob) (U : C.Cut) : (X.incl U).src = X.sub U := rfl
@[simp] theorem tgt_incl (X : C.Ob) (U : C.Cut) : (X.incl U).tgt = X :=
  Reg.incl_tgt ..

theorem incl_on (X : C.Ob) (U : C.Cut) : Conjectures.Bsd.SeedC03.Sheet.Arr.On (X.incl U) (X.sub U) (X) :=
  ⟨rfl, tgt_incl ..⟩

@[simp] theorem mono_incl (X : C.Ob) (U : C.Cut) : (X.incl U).Mono :=
  Reg.incl_mono ..

theorem im_incl_inf (X : C.Ob) (U : C.Cut) : (X.incl U).im = U ⊓ X.full :=
  Reg.incl_im ..

theorem im_incl (hu : U ≤ X.full) : (X.incl U).im = U :=
  (im_incl_inf ..).trans (inf_eq_left.mpr hu)

end Reg

section Coker
variable [C.Coker]

@[simp] theorem src_proj (X : C.Ob) (U : C.Cut) : (X.proj U).src = X :=
  Coker.proj_src ..
@[simp] theorem tgt_proj (X : C.Ob) (U : C.Cut) : (X.proj U).tgt = X.quot U := rfl

theorem proj_on (X : C.Ob) (U : C.Cut) : Conjectures.Bsd.SeedC03.Sheet.Arr.On (X.proj U) (X) (X.quot U) :=
  ⟨src_proj .., rfl⟩

@[simp] theorem epi_proj (X : C.Ob) (U : C.Cut) : (X.proj U).Epi :=
  Coker.proj_epi ..

theorem ker_proj_inf (X : C.Ob) (U : C.Cut) : (X.proj U).ker = U ⊓ X.full :=
  Coker.proj_ker ..

theorem ker_proj (hu : U ≤ X.full) : (X.proj U).ker = U :=
  (ker_proj_inf ..).trans (inf_eq_left.mpr hu)

@[simp] theorem iso_proj_bot (X : C.Ob) : (X.proj ⊥).Iso :=
  ⟨ker_proj bot_le, epi_proj ..⟩

end Coker

section Tensor
variable [C.Tensor] [C.Rectangle]

theorem full_mul (X Y : C.Ob) : (X * Y).full = X.full * Y.full :=
  Rectangle.full_mul X Y

theorem id_mul (X Y : C.Ob) : (X * Y).id = X.id * Y.id :=
  Tensor.id_mul X Y

theorem map_swap_mul {U V : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    (X.swap Y).map (U * V) = V * U :=
  Rectangle.map_swap hu hv

theorem full_one : (1 : C.Ob).full = 1 := Rectangle.full_one

/-- Missing: source `Cat/Tensor/Basic.lean` (needs `swap_swap`). -/
@[simp] theorem mono_swap (X Y : C.Ob) : (X.swap Y).Mono := by sorry
@[simp] theorem epi_swap (X Y : C.Ob) : (X.swap Y).Epi := by sorry

end Tensor

end Ob

namespace Arr

@[simp] theorem apply_id (h : f.src = X) (x : C.El) : f (X.id x) = f x :=
  h ▸ C.src_rule f.good x

@[simp] theorem id_apply_apply (h : f.tgt = X) (x : C.El) :
    X.id (f x) = f x :=
  h ▸ Ob.id_apply (f.apply_mem x)

@[simp] theorem comp_id (h : f.src = X) : f ⊚ X.id = f :=
  ext h.symm rfl (apply_id h)

@[simp] theorem id_comp (h : f.tgt = X) : X.id ⊚ f = f :=
  ext rfl h.symm (id_apply_apply h)

/-! Tensor endpoint API (source `Cat/Tensor/Basic.lean`). -/
@[simp] theorem src_one [C.Tensor] : (1 : C.Arr).src = 1 := by
  rw [← Ob.id_one, Ob.src_id]
@[simp] theorem tgt_one [C.Tensor] : (1 : C.Arr).tgt = 1 := by
  rw [← Ob.id_one, Ob.tgt_id]
@[simp] theorem src_mul [C.Tensor] (f g : C.Arr) :
    (f * g).src = f.src * g.src := Tensor.src_mul ..
@[simp] theorem tgt_mul [C.Tensor] (f g : C.Arr) :
    (f * g).tgt = f.tgt * g.tgt := Tensor.tgt_mul ..

/-- Missing: source `Cat/Tensor/Basic.lean` additivity of tensor. -/
@[simp] theorem zero_mul_arr [C.Tensor] (X Y : C.Ob) (f : C.Arr) :
    X.zero Y * f = (X * f.src).zero (Y * f.tgt) := by sorry
@[simp] theorem mul_zero_arr [C.Tensor] (f : C.Arr) (X Y : C.Ob) :
    f * X.zero Y = (f.src * X).zero (f.tgt * Y) := by sorry

/-- Missing: source `Cat/Tensor/Reg.lean` kernel of tensor with id. -/
theorem Epi.ker_mul_id [C.Tensor] [C.Rectangle] [C.RightExact]
    (e : f.Epi) (X : C.Ob) :
    (f * X.id).ker = f.ker * X.full := by sorry
theorem Epi.ker_id_mul [C.Tensor] [C.Rectangle] [C.RightExact]
    (e : f.Epi) (X : C.Ob) :
    (X.id * f).ker = X.full * f.ker := by sorry

/-- Missing: source `Cat/Tensor/EnoughFlat.lean` cylinder exchange. -/
theorem Epi.exchange_ker [C.Tensor] [C.Rectangle] [C.Reg] [C.RightExact]
    {g : C.Arr} (e : g.Epi) (s : g.tgt.Flat) (hv : V ≤ Y.full) :
    g.ker * Y.full ⊓ g.src.full * V = g.ker * V := by sorry

/-! Tensor map API (source `Cat/Tensor/Rectangle.lean`, proved from
`Rectangle.map_mul`; seed has no `Arr.map_mul_cut`). -/
theorem map_mul_cut [C.Tensor] [C.Rectangle]
    (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    (f * g).map (U * V) = f.map U * g.map V :=
  Rectangle.map_mul hu hv

theorem map_mul_id [C.Tensor] [C.Rectangle]
    (hu : U ≤ f.src.full) (hv : V ≤ Y.full) :
    (f * Y.id).map (U * V) = f.map U * V := by
  rw [map_mul_cut hu hv, Ob.map_id, inf_of_le_left hv]

theorem map_id_mul [C.Tensor] [C.Rectangle]
    (hu : U ≤ X.full) (hv : V ≤ g.src.full) :
    (X.id * g).map (U * V) = U * g.map V := by
  rw [map_mul_cut hu hv, Ob.map_id, inf_of_le_left hu]

theorem im_mul [C.Tensor] [C.Rectangle] (f g : C.Arr) :
    (f * g).im = f.im * g.im := by
  rw [im, src_mul, Ob.full_mul, map_mul_cut le_rfl le_rfl,
    map_full rfl, map_full rfl]

end Arr

namespace Cut

section Tensor
variable [C.Tensor] [C.Rectangle]

@[simp] theorem bot_mul_cut (U : C.Cut) : ⊥ * U = ⊥ := Rectangle.bot_mul _
@[simp] theorem mul_bot_cut (U : C.Cut) : U * ⊥ = ⊥ := Rectangle.mul_bot _

theorem sup_mul_cut (U V W : C.Cut) :
    (U ⊔ V) * W = U * W ⊔ V * W := Rectangle.sup_mul ..
theorem mul_sup_cut (U V W : C.Cut) :
    U * (V ⊔ W) = U * V ⊔ U * W := Rectangle.mul_sup ..

instance : MulLeftMono C.Cut :=
  ⟨fun U _ _ h => sup_eq_right.mp ((mul_sup_cut U _ _).symm.trans
    (congrArg (U * ·) (sup_of_le_right h)))⟩

instance : MulRightMono C.Cut :=
  ⟨fun W _ _ h => sup_eq_right.mp ((sup_mul_cut _ _ W).symm.trans
    (congrArg (· * W) (sup_of_le_right h)))⟩

theorem mul_le_full {U V : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    U * V ≤ (X * Y).full := by
  rw [Ob.full_mul]
  have h1 : U * V ≤ X.full * V := by
    have := congrArg (· * V) (sup_eq_left.mpr hu)
    rw [Rectangle.sup_mul] at this
    exact le_sup_right.trans_eq this
  have h2 : X.full * V ≤ X.full * Y.full := by
    have := congrArg (X.full * ·) (sup_eq_left.mpr hv)
    rw [Rectangle.mul_sup] at this
    exact le_sup_right.trans_eq this
  exact h1.trans h2

end Tensor

section Length
variable [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]

theorem len_mul {U V : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    len (U * V) = len U * len V :=
  ProductLength.len_mul hu hv

end Length

end Cut

/-! ## Total map API (`Map.*T`, source: `Cat/Maps`) -/

namespace Map

variable {C D : Sheet} (F : C.Map D)

theorem dom_all [F.Total] (X : C.Ob) : F.Dom X := Total.all (F := F) X

theorem arr_idT [F.Total] (X : C.Ob) : F.arr X.id = (F.ob X).id :=
  F.arr_id' X (F.dom_all X)

theorem arr_compT [F.Total] (g f : C.Arr) (h : f.tgt = g.src) :
    F.arr (g ⊚ f) = F.arr g ⊚ F.arr f :=
  F.arr_comp' g f h (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem arr_addT [F.Total] (f g : C.Arr) (p : f.Par g) :
    F.arr (f + g) = F.arr f + F.arr g :=
  F.arr_add' f g p (F.dom_all _) (F.dom_all _)

theorem arr_on {f : C.Arr} {X Y : C.Ob} (h : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (X) (Y)) :
Conjectures.Bsd.SeedC03.Sheet.Arr.On (F.arr f) (F.ob X) (F.ob Y) :=
  ⟨by rw [F.src_arr, h.src], by rw [F.tgt_arr, h.tgt]⟩

section PP
variable [F.Total] [F.PP]

theorem cut_bot : F.cut (⊥ : C.Cut) = ⊥ := PP.bot (F := F)

theorem cut_sup (U V : C.Cut) : F.cut (U ⊔ V) = F.cut U ⊔ F.cut V :=
  PP.sup (F := F) U V

theorem cut_fullT (X : C.Ob) : F.cut X.full = (F.ob X).full :=
  PP.full (F := F) X (F.dom_all X)

theorem cut_infT {U V : C.Cut} {X : C.Ob} (hu : U ≤ X.full)
    (hv : V ≤ X.full) : F.cut (U ⊓ V) = F.cut U ⊓ F.cut V :=
  PP.inf (F := F) U V (F.dom_all X) hu hv

theorem cut_mono {U V : C.Cut} (h : U ≤ V) : F.cut U ≤ F.cut V := by
  have e : U ⊔ V = V := sup_eq_right.mpr h
  have := congrArg F.cut e
  rw [F.cut_sup] at this
  exact le_sup_left.trans_eq this

theorem cut_le_fullT {U : C.Cut} {X : C.Ob} (hu : U ≤ X.full) :
    F.cut U ≤ (F.ob X).full := by
  rw [← F.cut_fullT X]; exact F.cut_mono hu

theorem cut_le_srcT {f : C.Arr} {U : C.Cut} (hu : U ≤ f.src.full) :
    F.cut U ≤ (F.arr f).src.full := by
  rw [F.src_arr]; exact F.cut_le_fullT hu

theorem cut_mapT {f : C.Arr} {U : C.Cut} (hu : U ≤ f.src.full) :
    F.cut (f.map U) = (F.arr f).map (F.cut U) :=
  PP.map (F := F) f U (F.dom_all _) (F.dom_all _) hu

theorem cut_comapT {f : C.Arr} {U : C.Cut} (hu : U ≤ f.tgt.full) :
    F.cut (f.comap U) = (F.arr f).comap (F.cut U) :=
  PP.comap (F := F) f U (F.dom_all _) (F.dom_all _) hu

theorem cut_imT (f : C.Arr) : F.cut f.im = (F.arr f).im := by
  rw [Arr.im, F.cut_mapT le_rfl, F.cut_fullT, Arr.im, F.src_arr]

theorem cut_kerT (f : C.Arr) : F.cut f.ker = (F.arr f).ker := by
  rw [Arr.ker, F.cut_comapT bot_le, F.cut_bot, Arr.ker]

theorem mono_arrT {f : C.Arr} (m : f.Mono) : (F.arr f).Mono := by
  rw [Arr.Mono, ← F.cut_kerT, m, F.cut_bot]

theorem epi_arrT {f : C.Arr} (e : f.Epi) : (F.arr f).Epi := by
  rw [Arr.Epi, ← F.cut_imT, e, F.cut_fullT, F.tgt_arr]

theorem iso_arrT {f : C.Arr} (i : f.Iso) : (F.arr f).Iso :=
  ⟨F.mono_arrT i.1, F.epi_arrT i.2⟩

end PP

section Sym
variable [C.Tensor] [D.Tensor] [F.Total] [F.Sym] [F.StrictMul]

theorem ob_mulT (X Y : C.Ob) : F.ob (X * Y) = F.ob X * F.ob Y :=
  (F.splits.split_on X Y).src.symm.trans
    (congrArg Arr.src
      (StrictMul.split_id (F := F) X Y (F.dom_all X) (F.dom_all Y)))

theorem ob_one : F.ob 1 = 1 := by
  have h := congrArg Arr.src (StrictMul.unit_one (F := F))
  rw [show F.unit.src = F.ob 1 from F.splits.unit_on.src] at h
  simpa using h

theorem arr_mulT (f g : C.Arr) : F.arr (f * g) = F.arr f * F.arr g := by
  have h : (F.arr f * F.arr g) ⊚ F.split f.src g.src =
      F.split f.tgt g.tgt ⊚ F.arr (f * g) :=
    Sym.natural (F := F) f g (F.dom_all _) (F.dom_all _)
      (F.dom_all _) (F.dom_all _)
  rw [StrictMul.split_id (F := F) _ _ (F.dom_all _) (F.dom_all _),
    StrictMul.split_id (F := F) _ _ (F.dom_all _) (F.dom_all _),
    Arr.id_comp (by simp [F.tgt_arr, F.ob_mulT]),
    Arr.comp_id (by simp [F.src_arr, F.ob_mulT])] at h
  exact h.symm

end Sym

section StrictAdd
variable [F.Total] [F.StrictAdd]

theorem arr_fstT (X Y : C.Ob) :
    F.arr (X.fst Y) = (F.ob X).fst (F.ob Y) :=
  StrictAdd.fst (F := F) X Y (F.dom_all X) (F.dom_all Y)

theorem arr_sndT (X Y : C.Ob) :
    F.arr (X.snd Y) = (F.ob X).snd (F.ob Y) :=
  StrictAdd.snd (F := F) X Y (F.dom_all X) (F.dom_all Y)

end StrictAdd

/-- Missing: source `Cat/Maps` pair transport (needs inl/inr strictness). -/
theorem arr_pairT [F.Total] (f g : C.Arr) :
    F.arr (f.pair g) = (F.arr f).pair (F.arr g) := by sorry

/-- Missing: source `Cat/Maps` inverse transport (needs `Arr.inv` API). -/
theorem arr_invT [F.Total] {f : C.Arr} (i : f.Iso) :
    F.arr f.inv = (F.arr f).inv := by sorry

/-- Missing: rectangle transport of cuts (source `Map.Rect.split_cut`). -/
theorem cut_mul [C.Tensor] [D.Tensor] [C.Rectangle] [D.Rectangle]
    [F.Total] [F.PP] [F.Sym] [F.Rect] {X Y : C.Ob} {U V : C.Cut}
    (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    F.cut (U * V) = F.cut U * F.cut V := by sorry

/-- Missing: plus transport of objects (source `Cat/Maps/Plus`). -/
theorem ob_plusT [F.Total] (X Y : C.Ob) :
    F.ob (X ⊞ Y) = F.ob X ⊞ F.ob Y := by sorry

/-- Missing: source `Cat/Maps/Total.lean` total-map variants. -/
theorem arr_zeroT [F.Total] (X Y : C.Ob) :
    F.arr (X.zero Y) = (F.ob X).zero (F.ob Y) := by sorry
theorem arr_negT [F.Total] (f : C.Arr) : F.arr (-f) = -F.arr f := by sorry
theorem arr_subT [F.Total] {f g : C.Arr} (p : f.Par g) :
    F.arr (f - g) = F.arr f - F.arr g := by sorry
theorem arr_inlT [F.Total] [F.StrictAdd] (X Y : C.Ob) :
    F.arr (X.inl Y) = (F.ob X).inl (F.ob Y) := by sorry
theorem arr_inrT [F.Total] [F.StrictAdd] (X Y : C.Ob) :
    F.arr (X.inr Y) = (F.ob X).inr (F.ob Y) := by sorry

end Map

end Conjectures.Bsd.SeedC03.Sheet


/-! ## Missing Cat API (second-round errors; source statements)

Real proofs where the seed/support API suffices (`Cat/Cancel.lean`,
`Cat/Image.lean`, `Cat/Length/Basic.lean`); the rest are stated as
`sorry` with their source file, per instructions. -/

namespace Conjectures.Bsd.SeedC03.Sheet

variable {C : Sheet} {X Y Z : C.Ob} {U V : C.Cut} {f g h : C.Arr}
  {x y z : C.El}

namespace Ob
@[simp] theorem src_fst (X Y : C.Ob) : (X.fst Y).src = X ⊞ Y := rfl
@[simp] theorem tgt_fst (X Y : C.Ob) : (X.fst Y).tgt = X := rfl
@[simp] theorem src_snd (X Y : C.Ob) : (X.snd Y).src = X ⊞ Y := rfl
@[simp] theorem tgt_snd (X Y : C.Ob) : (X.snd Y).tgt = Y := rfl
@[simp] theorem src_inl (X Y : C.Ob) : (X.inl Y).src = X := rfl
@[simp] theorem tgt_inl (X Y : C.Ob) : (X.inl Y).tgt = X ⊞ Y := rfl
@[simp] theorem src_inr (X Y : C.Ob) : (X.inr Y).src = Y := rfl
@[simp] theorem tgt_inr (X Y : C.Ob) : (X.inr Y).tgt = X ⊞ Y := rfl
@[simp] theorem mono_id (X : C.Ob) : X.id.Mono := ker_id X
@[simp] theorem epi_id (X : C.Ob) : X.id.Epi := im_id X
@[simp] theorem iso_id (X : C.Ob) : X.id.Iso := ⟨X.mono_id, X.epi_id⟩
end Ob

namespace Arr

theorem mono_iff :
    f.Mono ↔ ∀ ⦃x : C.El⦄, x ∈ f.src.full → f x = 0 → x = 0 :=
  ⟨fun h _ hx e => by
     have hm := mem_ker.mpr ⟨hx, e⟩; rw [h] at hm
     exact Cut.mem_bot.mp hm,
   fun h => bot_unique fun _ hx => Cut.mem_bot.mpr (h hx.1 hx.2)⟩

theorem Mono.inj (m : f.Mono) (hx : x ∈ f.src.full) (hy : y ∈ f.src.full)
    (e : f x = f y) : x = y :=
  sub_eq_zero.mp (mono_iff.mp m (Cut.sub_mem _ hx hy)
    (by rw [map_sub, e, sub_self]))

theorem Mono.map_inf (m : f.Mono) (U V : C.Cut) :
    f.map (U ⊓ V) = f.map U ⊓ f.map V := by
  apply le_antisymm (le_inf (f.map_mono inf_le_left) (f.map_mono inf_le_right))
  rintro y ⟨⟨x, hx, rfl⟩, x', hx', hxx'⟩
  have e : f.src.id x = f.src.id x' :=
    m.inj (Ob.id_mem _ _) (Ob.id_mem _ _)
      (by rw [apply_id rfl, apply_id rfl]; exact hxx'.symm)
  exact mem_map.mpr ⟨f.src.id x,
    ⟨Ob.id_mem_of_mem _ hx, by rw [e]; exact Ob.id_mem_of_mem _ hx'⟩,
    apply_id rfl x⟩

theorem epi_iff :
    f.Epi ↔ ∀ ⦃y : C.El⦄, y ∈ f.tgt.full → ∃ x ∈ f.src.full, f x = y :=
  ⟨fun e _ hy => mem_im.mp (e.ge hy),
   fun h => le_antisymm f.im_le_full (fun _ hy => mem_im.mpr (h hy))⟩

theorem Epi.surj (e : f.Epi) (hy : y ∈ f.tgt.full) :
    ∃ x ∈ f.src.full, f x = y :=
  epi_iff.mp e hy

theorem Mono.cancel (m : h.Mono)
    (mf : f.tgt = h.src) (mg : g.tgt = h.src)
    (e : h ⊚ f = h ⊚ g) : f = g :=
  ext (by simpa only [src_comp] using congrArg Arr.src e) (mf.trans mg.symm)
    (fun x => m.inj (mf ▸ f.apply_mem x) (mg ▸ g.apply_mem x)
      (by rw [← comp_apply, ← comp_apply, e]))

theorem Epi.cancel (epi : h.Epi)
    (mf : h.tgt = f.src) (mg : h.tgt = g.src)
    (e : f ⊚ h = g ⊚ h) : f = g := by
  apply ext_mem ⟨mf.symm.trans mg,
    by simpa only [tgt_comp] using congrArg Arr.tgt e⟩
  rw [← mf]
  intro y hy
  obtain ⟨x, _, rfl⟩ := epi.surj hy
  rw [← comp_apply, ← comp_apply, e]

theorem Mono.of_comp (m : (g ⊚ f).Mono) : f.Mono :=
  bot_unique ((ker_le_ker_comp g f).trans m.ker.le)

theorem Epi.of_comp (e : (g ⊚ f).Epi) : g.Epi :=
  le_antisymm g.im_le_full (e.im.ge.trans (im_comp_le_im g f))

theorem Mono.ker_comp (m : g.Mono) (mid : f.tgt = g.src) :
    (g ⊚ f).ker = f.ker := by
  rw [show (g ⊚ f).ker = f.comap g.ker from comap_comp mid ⊥, m.ker,
    comap_bot]

theorem Epi.im_comp (e : f.Epi) (mid : f.tgt = g.src) :
    (g ⊚ f).im = g.im := by
  rw [show (g ⊚ f).im = g.map f.im from map_comp .., e.im, mid,
    map_full rfl]

theorem Mono.comp (mg : g.Mono) (mf : f.Mono) (mid : f.tgt = g.src) :
    (g ⊚ f).Mono := (mg.ker_comp mid).trans mf

theorem Epi.comp (eg : g.Epi) (ef : f.Epi) (mid : f.tgt = g.src) :
    (g ⊚ f).Epi := (ef.im_comp mid).trans eg

theorem Iso.comp (ig : g.Iso) (i : f.Iso) (mid : f.tgt = g.src) :
    (g ⊚ f).Iso :=
  ⟨ig.mono.comp i.mono mid, ig.epi.comp i.epi mid⟩

theorem ker_le_comap (f : C.Arr) (V : C.Cut) : f.ker ≤ f.comap V := by
  rw [← comap_bot]; exact f.comap_mono bot_le

theorem map_inf_comap (f : C.Arr) (U V : C.Cut) :
    f.map (U ⊓ f.comap V) = f.map U ⊓ V := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, -, hxV⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, hxV⟩
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨f.src.id x, ⟨Ob.id_mem_of_mem _ hx, Ob.id_mem _ _,
      by simpa using hy⟩, apply_id rfl x⟩

@[simp] theorem src_pair (f g : C.Arr) : (f.pair g).src = f.src := rfl
@[simp] theorem tgt_pair (f g : C.Arr) : (f.pair g).tgt = f.tgt ⊞ g.tgt := rfl
@[simp] theorem src_copair (f g : C.Arr) : (f.copair g).src = f.src ⊞ g.src :=
  rfl
@[simp] theorem tgt_copair (f g : C.Arr) : (f.copair g).tgt = f.tgt := rfl
@[simp] theorem src_plus (f g : C.Arr) : (f ⊞ g).src = f.src ⊞ g.src := rfl
@[simp] theorem tgt_plus (f g : C.Arr) : (f ⊞ g).tgt = f.tgt ⊞ g.tgt := rfl

theorem On.plus {W : C.Ob} (hf : Arr.On f X Z) (hg : Arr.On g Y W) :
    Arr.On (f ⊞ g) (X ⊞ Y) (Z ⊞ W) := by
  simp [hf.src, hg.src, hf.tgt, hg.tgt]

theorem On.mul [C.Tensor] {W : C.Ob} (hf : Arr.On f X Z)
    (hg : Arr.On g Y W) :
    Arr.On (f * g) (X * Y) (Z * W) := by
  simp [hf.src, hg.src, hf.tgt, hg.tgt]

/-- Missing: source `Cat/Box.lean` `Mono.plus` (needs `mono_plus`,
not in seed). -/
theorem Mono.plus (hf : f.Mono) (hg : g.Mono) : (f ⊞ g).Mono := by sorry

/-- Missing: source `Cat/Tensor/Wt.lean` `Iso.mul` (needs tensor
exactness, not in seed). -/
theorem Iso.mul [C.Tensor] (hf : f.Iso) (hg : g.Iso) :
    (f * g).Iso := by sorry

/-- Missing: source `Cat/Length/Basic.lean` `Iso.rk_eq` /
`Mono.iso_of_le` / `Epi.iso_of_le` / `Arr.gap_map` (needs
`Length.charge` API, not in seed). -/
theorem Iso.rk_eq [C.Length] (i : f.Iso) :
    Ob.rk f.src = Ob.rk f.tgt := by sorry
theorem Mono.iso_of_le [C.Length] (m : f.Mono)
    (h : f.tgt.rk ≤ f.src.rk) : f.Iso := by sorry
theorem Epi.iso_of_le [C.Length] (e : f.Epi)
    (h : f.src.rk ≤ f.tgt.rk) : f.Iso := by sorry
theorem gap_map [C.Length] (f : C.Arr) (h : U ≤ f.src.full)
    (V : C.Cut) :
    gap (f.map U) V = gap U (f.comap V) := by sorry

/-- Missing: source `Cat/Plus.lean` (needs `fst_zip`/`pair_apply` API). -/
@[simp] theorem fst_comp_pair (hf : f.tgt = X) (hg : g.tgt = Y) :
    X.fst Y ⊚ f.pair g = f := by sorry
/-- Missing: source `Cat/Plus.lean` (needs `snd_zip`/`pair_apply` API). -/
@[simp] theorem snd_comp_pair (hf : f.tgt = X) (hg : g.tgt = Y)
    (h : f.src = g.src) : X.snd Y ⊚ f.pair g = g := by sorry
/-- Missing: source `Cat/Plus.lean` (needs `copair_apply` API). -/
@[simp] theorem copair_inl (hf : f.src = X) (hg : g.src = Y) :
    f.copair g ⊚ X.inl Y = f := by sorry
/-- Missing: source `Cat/Plus.lean` (needs `copair_apply` API). -/
@[simp] theorem copair_inr (hf : f.src = X) (hg : g.src = Y)
    (h : f.tgt = g.tgt) : f.copair g ⊚ X.inr Y = g := by sorry
/-- Missing: source `Cat/Plus.lean` (needs `copair_apply` API). -/
theorem comp_copair (a : C.Arr) (h : f.tgt = g.tgt) :
    a ⊚ f.copair g = (a ⊚ f).copair (a ⊚ g) := by sorry
/-- Missing: source `Cat/Plus.lean` (needs `plus_zip` API). -/
@[simp] theorem plus_pair {a b : C.Arr} (ha : a.tgt = f.src)
    (hb : b.tgt = g.src) :
    (f ⊞ g) ⊚ a.pair b = (f ⊚ a).pair (g ⊚ b) := by sorry
/-- Missing: source `Cat/Plus.lean` (needs `plus_apply` API). -/
@[simp] theorem id_plus_id (X Y : C.Ob) :
    (HasPlus.plus X.id Y.id : C.Arr) = (X ⊞ Y).id := by
  sorry
/-- Missing: source `Cat/Plus.lean` (needs `zip_fst_snd` API). -/
@[simp] theorem pair_fst_snd_id (X Y : C.Ob) :
    (X.fst Y).pair (X.snd Y) = (X ⊞ Y).id := by sorry
/-- Missing: source `Cat/Graph.lean` (needs `mem_graph`/`zip` API). -/
theorem On.zip_mem_graph (hf : Arr.On f X Y) (hy : y ∈ Y.full) :
    Ob.zip X Y x y ∈ f.graph ↔ f x = y := by sorry

/-- Missing: source `Cat/Plus.lean` pair application (needs `zip` API). -/
theorem pair_apply (h : f.src = g.src) (x : C.El) :
    f.pair g x = Ob.zip f.tgt g.tgt (f x) (g x) := by sorry

/-- Missing: source `Cat/Plus.lean` pair application, `On` form. -/
theorem On.pair_apply (hf : Arr.On f X Y) (hg : Arr.On g X Z) (x : C.El) :
    f.pair g x = Ob.zip Y Z (f x) (g x) := by sorry

theorem pair_comp (h : f.src = g.src) (a : C.Arr) :
    f.pair g ⊚ a = (f ⊚ a).pair (g ⊚ a) := by
  refine ext rfl rfl fun x => ?_
  simp only [comp_apply,
    pair_apply h,
    pair_apply (show (f ⊚ a).src = (g ⊚ a).src by simp),
    tgt_comp]

@[simp] theorem pair_eta (h : f.tgt = X ⊞ Y) :
    (X.fst Y ⊚ f).pair (X.snd Y ⊚ f) = f := by
  rw [← pair_comp (by simp) f, pair_fst_snd_id, id_comp h]

theorem Mono.pair_left (hf : f.Mono) (g : C.Arr) : (f.pair g).Mono :=
  Mono.of_comp (g := f.tgt.fst g.tgt)
    (by rw [fst_comp_pair rfl rfl]; exact hf)

/-- Missing: source `Cat/Box.lean` (needs `copair_inr`, unverified in seed). -/
theorem Epi.copair_right (hg : g.Epi) (h : f.tgt = g.tgt) :
    (f.copair g).Epi := by sorry

/-- Missing: source `Cat/Structural/Plus.lean` (needs plusSwap/pair API). -/
theorem On.map_plusSwap_graph (hf : Arr.On f X Y) (hi : f.Iso) :
    (Ob.plusSwap X Y).map f.graph = f.inv.graph := by sorry

/-- Missing: source `Cat/Factor.lean` (needs `pick` uniqueness API). -/
theorem outOf_comp (e : g.Epi) (s : f.src = g.src) (h : g.ker ≤ f.ker) :
    f.outOf g ⊚ g = f := by sorry

/-- Missing: source `Cat/FactorIso.lean`. -/
theorem iso_outOf (a : f.Epi) (e : g.Epi) (s : f.src = g.src)
    (h : f.ker = g.ker) : (f.outOf g).Iso := by sorry

/-- Missing: source `Cat/Factor.lean`. -/
theorem exists_comp_eq_iff (m : g.Mono) (t : f.tgt = g.tgt) :
    (∃ a, Arr.On a f.src g.src ∧ g ⊚ a = f) ↔ f.im ≤ g.im := by sorry

/-- Missing: source `Cat/Factor.lean`. -/
theorem exists_eq_comp_iff (e : g.Epi) (s : f.src = g.src) :
    (∃ a, Arr.On a g.tgt f.tgt ∧ a ⊚ g = f) ↔ g.ker ≤ f.ker := by sorry

/-- Missing: source `Cat/Length/Basic.lean`. -/
theorem mono_of_le [C.Length] (h : f.src.rk ≤ len f) : f.Mono := by sorry

/-- Missing: source `Cat/SubMap.lean`. -/
theorem subMap_id [C.Reg] (X : C.Ob) (U : C.Cut) :
    X.id.subMap U U = (X.sub U).id := by sorry
theorem quotMap_id [C.Coker] (X : C.Ob) (U : C.Cut) :
    X.id.quotMap U U = (X.quot U).id := by sorry
theorem Iso.subMap [C.Reg] (i : f.Iso) (h : f.map U = V) :
    (f.subMap U V).Iso := by sorry
theorem Iso.quotMap [C.Coker] (i : f.Iso) (hu : U ≤ f.src.full)
    (h : f.map U = V) :
    (f.quotMap U V).Iso := by sorry

/-! Missing Cat API used below (source noted at each). -/

theorem map_inf_src (f : C.Arr) (U : C.Cut) :
    f.map (U ⊓ f.src.full) = f.map U :=
  le_antisymm (f.map_mono inf_le_left)
    (fun _ hy => by
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
      exact mem_map.mpr ⟨f.src.id x,
        ⟨Ob.id_mem_of_mem _ hx, Ob.id_mem _ _⟩, apply_id rfl x⟩)

/-- Missing: source `Cat/Box.lean` (needs box API). -/
theorem im_copair (h : f.tgt = g.tgt) : (f.copair g).im = f.im ⊔ g.im := by
  sorry

/-- Missing: source `Cat/Length/Basic.lean`. -/
@[simp] theorem len_graph [C.Length] (f : C.Arr) :
    len f.graph = f.src.rk := by sorry

/-- Missing: source `Cat/Tensor/Reg.lean`. -/
theorem inf_mul_im [C.Tensor] [C.Rectangle] {g : C.Arr}
    (s : g.src.Flat) (m : (X.id * g).Mono)
    (hu : U ≤ X.full) (hv : V ≤ X.full) :
    (U ⊓ V) * g.im = U * g.im ⊓ V * g.im := by sorry

/-- Missing: source `Cat/Box.lean` graph description of map/comap. -/
theorem map_via_graph (f : C.Arr) (U : C.Cut) :
    f.map U = (f.src.snd f.tgt).map
      (f.graph ⊓ (f.src.fst f.tgt).comap U) := by sorry
theorem comap_via_graph (f : C.Arr) (V : C.Cut) :
    f.comap V = (f.src.fst f.tgt).map
      (f.graph ⊓ (f.src.snd f.tgt).comap V) := by sorry

/-- Missing: source `Cat/Length/Basic.lean` continuity of map/comap. -/
theorem continuous_map [C.Length] (f : C.Arr) : Continuous f.map := by
  sorry
theorem continuous_comap [C.Length] (f : C.Arr) : Continuous f.comap := by
  sorry

end Arr

namespace Charge
variable (q : C.Charge)

theorem arr_add_ker (f : C.Arr) : q.arr f + q f.ker = q.obj f.src := by
  have h := q.map f (le_refl f.src.full)
  rw [inf_eq_right.mpr f.ker_le_full] at h
  exact h

theorem map_eq_gap (h : U ≤ f.src.full) :
    q (f.map U) = q.gap U f.ker :=
  eq_sub_of_add_eq (q.map f h)

theorem gap_eq_sup (U V : C.Cut) : q.gap U V = q (U ⊔ V) - q V := by
  unfold gap; linarith [q.val U V]

theorem gap_map (f : C.Arr) (h : U ≤ f.src.full) (V : C.Cut) :
    q.gap (f.map U) V = q.gap U (f.comap V) := by
  have h1 := q.map f h
  have h2 : q (f.map (U ⊓ f.comap V)) +
      q ((U ⊓ f.comap V) ⊓ f.ker) = q (U ⊓ f.comap V) :=
    q.map f (inf_le_left.trans h)
  rw [show U ⊓ f.comap V ⊓ f.ker = U ⊓ f.ker from by
    rw [inf_assoc, inf_eq_right.mpr (f.ker_le_comap V)]] at h2
  unfold gap
  rw [← Arr.map_inf_comap]
  linarith

theorem map_mono_arr (m : f.Mono) (h : U ≤ f.src.full) :
    q (f.map U) = q U := by
  simpa [m.ker, q.zero] using q.map f h

theorem comap (f : C.Arr) (V : C.Cut) :
    q (f.comap V) = q (f.im ⊓ V) + q f.ker := by
  simpa [Arr.map_comap, inf_eq_right.mpr (f.ker_le_comap V)] using
    (q.map f (f.comap_le_full V)).symm

theorem comap_mono_arr (m : f.Mono) (V : C.Cut) :
    q (f.comap V) = q (f.im ⊓ V) := by
  rw [q.comap, m.ker, q.zero, add_zero]

end Charge

end Conjectures.Bsd.SeedC03.Sheet

/-! ## AR/Sha flag lemmas (source: `C05/Geom/AtCut.lean`) -/

namespace Conjectures.Bsd.SeedC03.Sheet

open Conjectures.Bsd.SeedC03.HeckeWeil.AR
  Conjectures.Bsd.SeedC03.ShaFiniteness

variable {C : Sheet} [C.Length] [C.Complete] {U : C.Cut} {X : C.Ob}

theorem Cut.rate_flag (U : C.Cut) : rate U.Flag = len U :=
  rate_F (Set.Iic U)

theorem Ob.rate_flag (X : C.Ob) : rate X.Flag = X.rk := X.full.rate_flag

theorem atCut_zero (t : ℝ) : (0 : U.Flag).atCut t = if t ≤ 0 then U else ⊥ := by
  rw [F.atCut, cut_zero]; split <;> rfl

theorem atCut_anchor (a t : ℝ) :
    (anchor a : U.Flag).atCut t = if t ≤ a then U else ⊥ := by
  rw [F.atCut, cut_anchor]; split <;> rfl

theorem atCut_indic (A : Set.Iic U) (t : ℝ) :
    (indic A).atCut t = if t ≤ 0 then U else if t ≤ 1 then (A : C.Cut) else ⊥ := by
  rw [F.atCut, indic, cut_ind]
  split
  · rfl
  · split <;> rfl

theorem atCut_shift (x : U.Flag) (s t : ℝ) :
    (shift x s).atCut t = x.atCut (t - s) :=
  congrArg Subtype.val (cut_shift ..)

theorem atCut_clip (x : U.Flag) (a b t : ℝ) :
    (clip x a b).atCut t = if t ≤ a then U else if t ≤ b then x.atCut t else ⊥ := by
  rw [F.atCut, cut_clip]
  split
  · rfl
  · split <;> rfl

theorem atCut_dil {a : ℝ} (ha : 0 < a) (x : U.Flag) (t : ℝ) :
    (dil a x).atCut t = x.atCut (t / a) :=
  congrArg Subtype.val (cut_dil ha ..)

theorem atCut_inf (x y : U.Flag) (t : ℝ) :
    (x ⊓ y).atCut t = x.atCut t ⊓ y.atCut t :=
  congrArg Subtype.val (cut_inf x y t)

theorem atCut_sup (x y : U.Flag) (t : ℝ) :
    (x ⊔ y).atCut t = x.atCut t ⊔ y.atCut t :=
  congrArg Subtype.val (cut_sup x y t)

theorem Cut.ofCuts_eq {g : ℝ → C.Cut} {x : U.Flag}
    (h : ∀ t, g t = x.atCut t) : U.ofCuts g = x := by
  rw [funext h, ofCuts_atCut]

theorem Ob.ofCuts_eq {g : ℝ → C.Cut} {x : X.Flag}
    (h : ∀ t, g t = x.atCut t) : X.ofCuts g = x := Cut.ofCuts_eq h

theorem simple_iff_atCut {x : U.Flag} :
    Simple x ↔ (Set.range x.atCut).Finite := by
  have h : Set.range x.atCut =
      Subtype.val '' (Set.range (cut x) : Set (Set.Iic U)) :=
    Set.range_comp _ _
  rw [h, Set.finite_image_iff Subtype.val_injective.injOn]
  rfl

/-- Missing: ShaFiniteness flags calculus (`cut_cadd` formula). -/
theorem inf_le_cut_cadd {x y : U.Flag} (s t : ℝ) :
    x.atCut s ⊓ y.atCut t ≤ (cadd x y).atCut (s + t) := by sorry

end Conjectures.Bsd.SeedC03.Sheet

namespace Conjectures.Bsd.SeedC03.ShaFiniteness

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem sum_rises {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  have h : ∀ m (g : ℕ → ℝ),
      ∑ i ∈ Finset.range m, (g (i + 1) - g i) = g m - g 0 := by
    intro m
    induction m with
    | zero => intro g; simp
    | succ m ih =>
      intro g
      rw [Finset.sum_range_succ, ih g]
      ring
  set g : ℕ → ℝ := fun i => if hi : i ≤ n then f ⟨i, Nat.lt_succ_of_le hi⟩ else f (Fin.last n)
  have e : ∑ i : Fin n, (f i.succ - f i.castSucc) =
      ∑ i ∈ Finset.range n, (g (i + 1) - g i) := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    simp [g, hi', Nat.le_of_lt hi', Fin.succ, Fin.castSucc]
  rw [e, h]
  have e1 : g n = f (Fin.last n) := by
    simp only [g, dif_pos le_rfl]
    congr 1
  have e0 : g 0 = f 0 := by
    simp only [g, dif_pos (Nat.zero_le n)]
    congr 1
  rw [e1, e0]

variable {X : Type*} [Flags X] {S : Set (Obj X)} {x y : X}

/-- Simple flag whose cuts all lie in `S` (source: ShaFiniteness/Flags). -/
structure SimpleOn (S : Set (Obj X)) (x : X) : Prop where
  simple : Simple x
  mem (t : ℝ) : cut x t ∈ S

/-- Sublattice of a cut lattice (source: ShaFiniteness/Flags). -/
structure IsSublattice (S : Set (Obj X)) : Prop where
  supClosed : SupClosed S
  infClosed : InfClosed S

theorem IsSublattice.sup_mem (h : IsSublattice S) {a b : Obj X}
    (ha : a ∈ S) (hb : b ∈ S) : a ⊔ b ∈ S := h.supClosed ha hb

theorem IsSublattice.inf_mem (h : IsSublattice S) {a b : Obj X}
    (ha : a ∈ S) (hb : b ∈ S) : a ⊓ b ∈ S := h.infClosed ha hb

/-- Basis lattice of a cut lattice (source: ShaFiniteness/Flags). -/
structure IsBasisLattice (S : Set (Obj X)) : Prop
    extends IsSublattice S where
  bot_mem : ⊥ ∈ S
  top_mem : ⊤ ∈ S

/-- Missing: ShaFiniteness `SimpleOn.cadd` (needs `cut_cadd`). -/
theorem SimpleOn.cadd (hx : SimpleOn S x) (hy : SimpleOn S y)
    (hS : IsSublattice S) : SimpleOn S (cadd x y) := by sorry

/-- Missing: ShaFiniteness `IsBasisLattice.dense_simpleOn`. -/
theorem IsBasisLattice.dense_simpleOn (h : IsBasisLattice S)
    (hd : Dense S) : Dense {x : X | SimpleOn S x} := by sorry

end Conjectures.Bsd.SeedC03.ShaFiniteness

/-! ## Via / cylinder / tensor flags (source: `C05/Geom/{Via,
CylinderFlag,TensorFlag}.lean`) -/

namespace Conjectures.Bsd.SeedC03.Sheet

open Conjectures.Bsd.SeedC03.HeckeWeil.AR
  Conjectures.Bsd.SeedC03.ShaFiniteness

variable {C D : Sheet} [C.Length] [C.Complete] [D.Length] [D.Complete]
  {U : C.Cut} {V : D.Cut}

/-- A push on flags via `f`, contracting ranks with multiplier `c`. -/
structure Via (c : ℝ) (f : C.Cut → D.Cut) (F : U.Flag → V.Flag) : Prop where
  nonneg : 0 ≤ c
  bot : f ⊥ = ⊥
  top : f U = V
  gap_f {A B} : A ≤ U → B ≤ U →
    Conjectures.Bsd.SeedC03.HeckeWeil.AR.gap (f A) (f B) ≤
      c * Conjectures.Bsd.SeedC03.HeckeWeil.AR.gap A B
  eq (x) : F x = V.ofCuts fun t => f (x.atCut t)

/-- Push scaling length exactly. -/
structure ViaGrade (c : ℝ) (f : C.Cut → D.Cut) (F : U.Flag → V.Flag) : Prop
    extends Via c f F where
  len_f {A} : A ≤ U →
    Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (f A) =
      c * Conjectures.Bsd.SeedC03.HeckeWeil.AR.len A

/-- Push along a homothety of the cut lattices. -/
structure ViaEmbed (c : ℝ) (f : C.Cut → D.Cut) (F : U.Flag → V.Flag) : Prop
    extends ViaGrade c f F where
  inf_f {A B} : A ≤ U → B ≤ U → f (A ⊓ B) = f A ⊓ f B

variable {c : ℝ} {f : C.Cut → D.Cut} {F : U.Flag → V.Flag}

namespace Via

variable (h : Via c f F)
include h

theorem mono_f {A B} (ab : A ≤ B) (b : B ≤ U) : f A ≤ f B := by
  have k := h.gap_f (ab.trans b) b
  rw [gap_eq_zero.mpr ab, mul_zero] at k
  exact gap_eq_zero.mp (k.antisymm (gap_nonneg ..))

theorem le {A} (a : A ≤ U) : f A ≤ V :=
  (h.mono_f a le_rfl).trans h.top.le

/-- Missing: source proof via `Push/pushF` (not in seed). -/
theorem cut (x : U.Flag) (t : ℝ) : (F x).atCut t = f (x.atCut t) := by
  sorry

theorem map_mono : Monotone F := by
  intro x y hxy
  rw [le_iff_atCut] at hxy ⊢
  intro t
  rw [h.cut, h.cut]
  exact h.mono_f (hxy t) (y.atCut_le t)

theorem map_zero : F 0 = 0 := by
  apply atCut_ext
  intro t
  rw [h.cut, atCut_zero, atCut_zero]
  split
  · exact h.top
  · exact h.bot

theorem map_shift (x : U.Flag) (s : ℝ) : F (shift x s) = shift (F x) s := by
  apply atCut_ext
  intro t
  rw [h.cut, atCut_shift, atCut_shift, h.cut]

theorem map_anchor (s : ℝ) : F (anchor s) = anchor s := by
  apply atCut_ext
  intro t
  rw [h.cut, atCut_anchor, atCut_anchor]
  split
  · exact h.top
  · exact h.bot

theorem map_dil (s : ℝ) (x : U.Flag) : F (dil s x) = dil s (F x) := by
  rcases le_or_gt s 0 with hs | hs
  · rw [dil_nonpos hs, dil_nonpos hs, h.map_zero]
  · apply atCut_ext
    intro t
    rw [h.cut, atCut_dil hs, atCut_dil hs, h.cut]

theorem simple {x : U.Flag} (hx : Simple x) : Simple (F x) := by
  rw [simple_iff_atCut] at hx ⊢
  apply hx.image f |>.subset
  rintro _ ⟨t, rfl⟩
  exact ⟨x.atCut t, ⟨t, rfl⟩, (h.cut x t).symm⟩

theorem inCap {x : U.Flag} {a b : ℝ} (hx : InCap a b x) :
    InCap a b (F x) :=
  ⟨(h.map_anchor a).symm.le.trans (h.map_mono hx.1),
    (h.map_mono hx.2).trans (h.map_anchor b).le⟩

/-- Missing: source proof via `Push.continuous_pushF` (not in seed). -/
theorem continuous_map : Continuous F := by sorry

end Via

namespace ViaGrade

variable (h : ViaGrade c f F)
include h

/-- Missing: source proof via `Grade.len_pushF` (not in seed). -/
theorem len_map (x : U.Flag) : len (F x) = c * len x := by sorry

end ViaGrade

namespace Ob

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length]
  [C.ProductLength] [C.Complete] (X Y : C.Ob)

/-- Cylinder flag on the left is a `ViaEmbed` (source:
`C05/Geom/CylinderFlag.lean`; `gap_f`/`inf_f` need `FlatRects`). -/
theorem via_lFlag : ViaEmbed Y.rk (· * Y.full) (X.lFlag Y) where
  nonneg := Y.rk_nonneg
  bot := Rectangle.bot_mul _
  top := (Ob.full_mul X Y).symm
  gap_f := by sorry
  eq _ := rfl
  len_f hu := by
    rw [Cut.len_mul hu le_rfl, Ob.len_full Y]
    ring
  inf_f := by sorry

/-- Cylinder flag on the right is a `ViaEmbed`. -/
theorem via_rFlag : ViaEmbed X.rk (X.full * ·) (X.rFlag Y) where
  nonneg := X.rk_nonneg
  bot := Rectangle.mul_bot _
  top := (Ob.full_mul X Y).symm
  gap_f := by sorry
  eq _ := rfl
  len_f hu := Cut.len_mul le_rfl hu
  inf_f := by sorry

theorem atCut_lFlag (x : X.Flag) (t : ℝ) :
    (X.lFlag Y x).atCut t = x.atCut t * Y.full := (X.via_lFlag Y).cut ..

theorem atCut_rFlag (y : Y.Flag) (t : ℝ) :
    (X.rFlag Y y).atCut t = X.full * y.atCut t := (X.via_rFlag Y).cut ..

@[simp] theorem tensorFlag_zero (x : X.Flag) :
    X.tensorFlag Y x 0 = X.lFlag Y x := by
  rw [tensorFlag, (X.via_rFlag Y).map_zero, cadd_zero]

@[simp] theorem zero_tensorFlag (y : Y.Flag) :
    X.tensorFlag Y 0 y = X.rFlag Y y := by
  rw [tensorFlag, (X.via_lFlag Y).map_zero, zero_cadd]

theorem tensorFlag_shift (x : X.Flag) (y : Y.Flag) (a b : ℝ) :
    X.tensorFlag Y (shift x a) (shift y b) =
      shift (X.tensorFlag Y x y) (a + b) := by
  rw [tensorFlag, (X.via_lFlag Y).map_shift, (X.via_rFlag Y).map_shift,
    cadd_shift, tensorFlag]

theorem tensorFlag_mono {x x' : X.Flag} {y y' : Y.Flag}
    (h : x ≤ x') (k : y ≤ y') :
    X.tensorFlag Y x y ≤ X.tensorFlag Y x' y' :=
  cadd_mono ((X.via_lFlag Y).map_mono h) ((X.via_rFlag Y).map_mono k)

theorem continuous_tensorFlag :
    Continuous (Function.uncurry (X.tensorFlag Y)) :=
  Continuous.cadd ((X.via_lFlag Y).continuous_map.comp continuous_fst)
    ((X.via_rFlag Y).continuous_map.comp continuous_snd)

theorem len_tensorFlag (x : X.Flag) (y : Y.Flag) :
    len (X.tensorFlag Y x y) = Y.rk * len x + X.rk * len y := by
  rw [tensorFlag, len_cadd, (X.via_lFlag Y).len_map, (X.via_rFlag Y).len_map]

theorem dil_tensorFlag (t : ℝ) (x : X.Flag) (y : Y.Flag) :
    dil t (X.tensorFlag Y x y) = X.tensorFlag Y (dil t x) (dil t y) := by
  rw [tensorFlag, dil_cadd, ← (X.via_lFlag Y).map_dil,
    ← (X.via_rFlag Y).map_dil, tensorFlag]

end Ob

end Conjectures.Bsd.SeedC03.Sheet

/-! ## Coh prelude needed by the extraction below (duplicates in
`port-flag` to be deleted at merge; sorries here are proved in the
extraction / port-flag) -/

namespace Conjectures.Bsd.SeedC03.Coh

open Sheet

variable {W : Coh} {A B : W.C.Ob}

theorem Comm.eta (h : W.Comm A B) : W.η.ob A = W.η.ob B := h.on.tgt

theorem Comm.r (h : W.Comm A B) : W.r A = W.r B := by
  rw [Coh.r, Coh.r, h.eta]

@[simp] theorem deg_full (A : W.C.Ob) :
    W.deg A (W.η.ob A).full = W.d A := by sorry

theorem Below.comm [W.Strict] (h : W.Below A B) : W.Comm A B := by sorry

theorem Bundle.comm [W.Strict] (a : W.Bundle A) : W.Comm A A := by sorry

namespace Place

/-- Specialization as a lattice in the chosen window
(source: `C03/Loc/PanelDefs.lean`). -/
noncomputable def panel {W : Coh} (v : W.Place) (l u : ℝ)
    (A : W.C.Ob) (X : W.G.Cut) : W.C.Ob :=
  v.latticeOf l u A (v.winSpec l u A X)

end Place

end Conjectures.Bsd.SeedC03.Coh

/-! ## Coh/Loc extraction (source proofs verbatim, namespaces mapped) -/


/-! ### Source: `C03/Coh/Basic.lean` -/

set_option maxHeartbeats 60000
namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}
theorem r_nonneg (A) : 0 ≤ W.r A := (W.η.ob A).rk_nonneg

@[simp] theorem rk_eta (A) : (W.η.ob A).rk = W.r A := rfl

/-- Missing: source `Coh/Basic.lean` rank/degree monotonicity
(needs `Arr.Mono.rk_le`/`Charge` API, not in seed). -/
theorem r_mono (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B)
    (m : f.Mono) : W.r A ≤ W.r B := by sorry
theorem r_epi (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B)
    (m : f.Epi) : W.r B ≤ W.r A := by sorry
theorem r_iso (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B)
    (m : f.Iso) : W.r A = W.r B :=
  (W.r_mono hf m.mono).antisymm (W.r_epi hf m.epi)
theorem d_mono (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B)
    (m : f.Mono) (e : (W.η.arr f).Epi) : W.d A ≤ W.d B := by sorry
theorem d_iso (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B)
    (i : f.Iso) : W.d A = W.d B := by sorry
theorem d_im (hf : f.src = A) (m : f.Mono) : W.charge f.im = W.d A := by
  sorry
theorem charge_le (l : U ≤ V) (h : V ≤ A.full)
    (e : W.η.cut U = W.η.cut V) : W.charge U ≤ W.charge V := by sorry
theorem eq_of_charge_le (l : U ≤ V) (h : V ≤ A.full)
    (e : W.η.cut U = W.η.cut V) (h' : W.charge V ≤ W.charge U) :
    U = V := by sorry

/-- Missing: source `Coh/Basic.lean` `r_plus`/`r_sub`/`d_sub`
(needs `r_shortExact`/`Charge.obj_sub`, not in seed) and
`Coh/Mul.lean` `charge_full_mul`/`charge_mul_full`. -/
@[simp] theorem r_plus (A B : W.C.Ob) :
    W.r (A ⊞ B) = W.r A + W.r B := by sorry
@[simp] theorem r_one : W.r 1 = 1 := by sorry
theorem r_sub (h : U ≤ A.full) :
    W.r (A.sub U) = len (W.η.cut U) := by sorry
theorem d_sub (h : U ≤ A.full) :
    W.d (A.sub U) = W.charge U := by sorry
theorem charge_full_mul (a : W.Bundle A) (hu : U ≤ B.full) :
    W.charge (A.full * U) =
      W.r A * W.charge U + W.d A * len (W.η.cut U) := by sorry
theorem charge_mul_full (hu : U ≤ A.full) (b : W.Bundle B) :
    W.charge (U * B.full) =
      len (W.η.cut U) * W.d B + W.charge U * W.r B := by sorry

theorem eta_iso_of_mono (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B)
    (m : f.Mono) (h : W.r B ≤ W.r A) :
    (W.η.arr f).Iso :=
  (W.η.mono_arrT m).iso_of_le
    (by simpa [W.η.src_arr, W.η.tgt_arr, hf.src, hf.tgt] using h)

namespace Tor
variable {W}
theorem r_eq (h : W.Tor A) : W.r A = 0 := h
/-- Missing: source `Coh/Basic.lean` `Tor.cut` (needs `tor_sub`). -/
theorem cut (h : W.Tor A) (hu : U ≤ A.full) : W.η.cut U = ⊥ := by sorry
/-- Source `Coh/Basic.lean` `Tor.strict` + `Cat/LocLen/Charge.lean`
`Charge.Strict.mono_le`, proved here from `charge_le`/`Tor.cut`
(the seed exports no `Charge.Strict` API). -/
theorem charge_mono_le {U V : W.C.Cut} (h : W.Tor A)
    (hu : U ≤ A.full) (hle : V ≤ U) : W.charge V ≤ W.charge U :=
  W.charge_le hle hu (by rw [h.cut (hle.trans hu), h.cut hu])
end Tor

namespace Tor
variable {W}
theorem of_mono (h : W.Tor B) (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B)) (m : f.Mono) : W.Tor A :=
  le_antisymm ((W.r_mono hf m).trans_eq h.r_eq) (W.r_nonneg _)

theorem sub (h : W.Tor A) (U) : W.Tor (A.sub U) :=
  h.of_mono (A.incl_on U) (A.mono_incl U)

end Tor
@[simp] theorem charge_full (A) : W.charge A.full = W.d A := rfl

@[simp] theorem d_zero : W.d 0 = 0 := by
  rw [← W.charge_full (0 : W.C.Ob), Ob.full_zero, W.charge.zero]

namespace Tor
variable {W}
theorem full_eq_bot (h : W.Tor A) (k : W.d A ≤ 0) : A.full = ⊥ :=
  by_contra fun h' => (W.tor_pos h h').not_ge k

theorem eq_zero [W.Strict] (h : W.Tor A) (k : W.d A ≤ 0) : A = 0 :=
  StrictZero.eq_zero _ (h.full_eq_bot k)

end Tor
namespace Bundle
variable {W}
theorem cut_eq_bot (h : W.Bundle A) (u : U ≤ A.full) (e : W.η.cut U = ⊥) : U = ⊥ :=
  (W.bundle_iff _).mp h u e

theorem full_eq_bot (h : W.Bundle A) (t : W.Tor A) : A.full = ⊥ :=
  h.cut_eq_bot le_rfl (t.cut le_rfl)

theorem eq_zero [W.Strict] (h : W.Bundle A) (t : W.Tor A) : A = 0 :=
  StrictZero.eq_zero _ (h.full_eq_bot t)

theorem map_eq_bot (h : W.Bundle B) (ht : f.tgt = B)
    (u : U ≤ f.src.full) (e : W.η.cut U = ⊥) : f.map U = ⊥ := by
  apply h.cut_eq_bot (by rw [← ht]; exact Arr.map_le_full f U)
  rw [W.η.cut_mapT u, e, Arr.map_bot]

theorem le_ker (h : W.Bundle B) (ht : f.tgt = B)
    (u : U ≤ f.src.full) (e : W.η.cut U ≤ (W.η.arr f).ker) : U ≤ f.ker := by
  rw [← Arr.map_eq_bot_iff u]
  apply h.cut_eq_bot (by rw [← ht]; exact Arr.map_le_full f U)
  rwa [W.η.cut_mapT u, Arr.map_eq_bot_iff (W.η.cut_le_srcT u)]

theorem of_mono (h : W.Bundle B) (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B)) (m : f.Mono) : W.Bundle A := by
  rw [← hf.src, W.bundle_iff]
  intro U u e
  apply (m.map_inj u bot_le).mp
  rw [h.map_eq_bot hf.tgt u e, Arr.map_bot]

theorem sub (h : W.Bundle A) (U) : W.Bundle (A.sub U) :=
  h.of_mono (A.incl_on U) (A.mono_incl U)

theorem of_iso (h : W.Bundle A)
    (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B) (i : f.Iso) :
    W.Bundle B :=
  h.of_mono ⟨by rw [Arr.src_inv, hf.tgt], by rw [Arr.tgt_inv, hf.src]⟩
    i.inv.mono

theorem mono (h : W.Bundle A) (s : f.src = A) (m : (W.η.arr f).Mono) : f.Mono :=
  h.cut_eq_bot (by rw [← s]; exact Arr.ker_le_full f)
    ((W.η.cut_kerT f).trans m.ker)

theorem mono_iff (h : W.Bundle A) (s : f.src = A) :
    (W.η.arr f).Mono ↔ f.Mono :=
  ⟨h.mono s, W.η.mono_arrT⟩

/-- Missing: source `Coh/Basic.lean` `Bundle.iso`/`Bundle.ext`
(need `iso_of_mono` / `Arr.eq_zero_iff_im`, not in seed). -/
theorem iso (h : W.Bundle A)
    (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B)
    (i : (W.η.arr f).Iso) (d : W.d B ≤ W.d A) : f.Iso := by sorry
theorem ext (h : W.Bundle B)
    (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B)
    (hg : Conjectures.Bsd.SeedC03.Sheet.Arr.On g A B)
    (e : W.η.arr f = W.η.arr g) : f = g := by sorry

theorem d_le (h : W.Bundle A) (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B)) (i : (W.η.arr f).Iso) :
    W.d A ≤ W.d B :=
  W.d_mono hf (h.mono hf.src i.mono) i.epi

end Bundle
end Conjectures.Bsd.SeedC03.Coh

/-! ### Source: `C03/Coh/Saturation.lean` -/

set_option maxHeartbeats 60000
namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}
theorem Saturated.le_iff {W : Coh} {A U V} (h : W.Saturated A U) (v : V ≤ A.full) :
    V ≤ U ↔ W.η.cut V ≤ W.η.cut U := by
  refine ⟨fun k => W.η.cut_mono k, fun e => ?_⟩
  rw [← Ob.ker_proj h.le]
  apply h.bundle.le_ker (Ob.tgt_proj A U) (by simpa using v)
  rwa [← W.η.cut_kerT, Ob.ker_proj h.le]

theorem saturated_of_le (u : U ≤ A.full)
    (h : ∀ ⦃V⦄, V ≤ A.full → W.η.cut V ≤ W.η.cut U → V ≤ U) : W.Saturated A U := by
  refine ⟨u,(W.bundle_iff _).mpr ?_⟩
  intro V v e
  rw [← (A.epi_proj U).map_comap (show V ≤ (A.proj U).tgt.full by
    simpa using v)]
  rw [Arr.map_eq_bot_iff (Arr.comap_le_full (A.proj U) V), Ob.ker_proj u]
  apply h (by simpa using Arr.comap_le_full (A.proj U) V)
  rw [W.η.cut_comapT (by simpa using v), e, Arr.comap_bot,
    ← W.η.cut_kerT, Ob.ker_proj u]

theorem saturated_bot : W.Saturated A ⊥ ↔ W.Bundle A := by
  constructor
  · exact fun h => h.bundle.of_mono (A.proj_on ⊥) A.iso_proj_bot.mono
  · exact fun h => ⟨bot_le, h.of_iso (A.proj_on ⊥) A.iso_proj_bot⟩

theorem Bundle.saturated_bot {W : Coh} {A} (h : W.Bundle A) : W.Saturated A ⊥ :=
  W.saturated_bot.mpr h

theorem saturated_full (A) : W.Saturated A A.full :=
  W.saturated_of_le le_rfl (fun _ h _ => h)

namespace Saturated
variable {W}
theorem eq_of_eta (h : W.Saturated A U) (k : W.Saturated A V)
    (e : W.η.cut U = W.η.cut V) : U = V :=
  le_antisymm ((k.le_iff h.le).mpr e.le) ((h.le_iff k.le).mpr e.ge)

theorem map_le_iff (h : W.Saturated B V) (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B)) (u : U ≤ A.full) :
    f.map U ≤ V ↔ (W.η.arr f).map (W.η.cut U) ≤ W.η.cut V := by
  rw [h.le_iff (by rw [← hf.tgt]; exact Arr.map_le_full f U),
    W.η.cut_mapT (by rw [hf.src]; exact u)]

theorem comap (h : W.Saturated B V) (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B)) : W.Saturated A (f.comap V) := by
  have v := h.le
  apply W.saturated_of_le (by rw [← hf.src]; exact Arr.comap_le_full f V)
  intro U u e
  rw [← Arr.map_le_iff_le_comap (by rw [hf.src]; exact u),
    h.map_le_iff hf u,
    Arr.map_le_iff_le_comap (W.η.cut_le_srcT (by rw [hf.src]; exact u))]
  rwa [← W.η.cut_comapT (by rw [hf.tgt]; exact v)]

theorem inf (h : W.Saturated A U) (k : W.Saturated A V) : W.Saturated A (U ⊓ V) := by
  apply W.saturated_of_le (inf_le_left.trans h.le)
  intro Z z e
  rwa [W.η.cut_infT h.le k.le, le_inf_iff, ← h.le_iff z, ← k.le_iff z, ← le_inf_iff] at e

theorem map (h : W.Saturated A U) (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B))
    (k : W.Saturated B f.im) (l : f.ker ≤ U) : W.Saturated B (f.map U) := by
  have u := h.le
  apply W.saturated_of_le (by rw [← hf.tgt]; exact Arr.map_le_full f U)
  intro V v e
  have le := (k.le_iff v).mpr (e.trans (W.η.cut_mono (f.map_le_im U)))
  rw [← Arr.map_comap_of_le le]
  apply f.map_mono
  rw [h.le_iff (by rw [← hf.src]; exact Arr.comap_le_full f V),
    W.η.cut_comapT (by rw [hf.tgt]; exact v)]
  apply ((W.η.arr f).comap_mono e).trans
  rw [← W.η.cut_comapT (Arr.map_le_full f U),
    Arr.comap_map_of_le l (by rw [hf.src]; exact u)]

theorem map_of_epi (h : W.Saturated A U) (hf : Arr.On f A B)
    (e : f.Epi) (l : f.ker ≤ U) : W.Saturated B (f.map U) :=
  h.map hf (by rw [e.im, hf.tgt]; exact W.saturated_full B) l

theorem map_of_mono (h : W.Saturated A U) (hf : Arr.On f A B)
    (m : f.Mono) (k : W.Saturated B f.im) : W.Saturated B (f.map U) :=
  h.map hf k (by rw [m.ker]; exact bot_le)

theorem map_of_iso (h : W.Saturated A U) (hf : Arr.On f A B)
    (i : f.Iso) : W.Saturated B (f.map U) :=
  h.map_of_epi hf i.epi (by rw [i.mono.ker]; exact bot_le)

end Saturated
theorem exists_saturated (u : U ≤ A.full) :
    ∃ V, W.Saturated A V ∧ W.η.cut V = W.η.cut U := by
  obtain ⟨T,t,e,b⟩ := W.exists_torsion (A.quot U)
  have h : W.Saturated (A.quot U) T := ⟨t,b⟩
  refine ⟨_, h.comap (A.proj_on U), ?_⟩
  rw [W.η.cut_comapT (by simpa using t), e, Arr.comap_bot,
    ← W.η.cut_kerT, Ob.ker_proj u]

theorem sat_of_cut (u : U ≤ A.full) :
    W.Saturated A (W.sat A (W.η.cut U)) ∧ W.η.cut (W.sat A (W.η.cut U)) = W.η.cut U :=
  Classical.epsilon_spec (W.exists_saturated u)

theorem Saturated.sat_eq {W : Coh} {A U X} (h : W.Saturated A U)
    (e : W.η.cut U = X) : W.sat A X = U := by
  subst X
  obtain ⟨k,l⟩ := W.sat_of_cut h.le
  exact k.eq_of_eta h l

theorem le_sat (u : U ≤ A.full) : U ≤ W.sat A (W.η.cut U) := by
  obtain ⟨h,e⟩ := W.sat_of_cut u
  exact (h.le_iff u).mpr e.ge

theorem sat_full (A) : W.sat A (W.η.ob A).full = A.full :=
  (W.saturated_full A).sat_eq (W.η.cut_fullT A)

theorem Bundle.sat_bot {W : Coh} {A} (h : W.Bundle A) : W.sat A ⊥ = ⊥ :=
  h.saturated_bot.sat_eq W.η.cut_bot

theorem Bundle.saturated_ker {W : Coh} {A B} {f : W.C.Arr} (h : W.Bundle B)
    (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B) :
    W.Saturated A f.ker :=
  h.saturated_bot.comap hf

namespace Bundle
variable {W}
theorem reg (h : W.Bundle A) (u : U ≤ A.full) : W.Reg A (W.η.cut U) :=
  ⟨⟨h, W.η.cut_le_fullT u⟩, U, u, rfl⟩

theorem reg_of_eq (h : W.Bundle A) (u : U ≤ A.full) (e : W.η.cut U = X) :
    W.Reg A X := e ▸ h.reg u

theorem reg_bot (h : W.Bundle A) : W.Reg A ⊥ := h.reg_of_eq bot_le W.η.cut_bot

theorem reg_full (h : W.Bundle A) : W.Reg A (W.η.ob A).full :=
  h.reg_of_eq le_rfl (W.η.cut_fullT A)

theorem reg_im (h : W.Bundle B) (t : f.tgt = B) : W.Reg B (W.η.arr f).im :=
  h.reg_of_eq (by rw [← t]; exact Arr.im_le_full f) (W.η.cut_imT f)

theorem reg_ker (h : W.Bundle A) (s : f.src = A) : W.Reg A (W.η.arr f).ker :=
  h.reg_of_eq (by rw [← s]; exact Arr.ker_le_full f) (W.η.cut_kerT f)

end Bundle
namespace Reg
variable {W}
theorem saturated (h : W.Reg A X) : W.Saturated A (W.sat A X) := by
  obtain ⟨_,u,rfl⟩ := h.lift; exact (W.sat_of_cut u).1

theorem eta_sat (h : W.Reg A X) : W.η.cut (W.sat A X) = X := by
  obtain ⟨_,u,rfl⟩ := h.lift; exact (W.sat_of_cut u).2

theorem sat_le (h : W.Reg A X) : W.sat A X ≤ A.full := h.saturated.le

theorem le_sat_iff (h : W.Reg A X) (u : U ≤ A.full) :
    U ≤ W.sat A X ↔ W.η.cut U ≤ X := by
  rw [h.saturated.le_iff u, h.eta_sat]

theorem le_sat (h : W.Reg A X) (u : U ≤ A.full) (l : W.η.cut U ≤ X) :
    U ≤ W.sat A X := (h.le_sat_iff u).mpr l

theorem eta_inf_sat (h : W.Reg A X) (k : W.Reg A Y) :
    W.η.cut (W.sat A X ⊓ W.sat A Y) = X ⊓ Y := by
  rw [W.η.cut_infT h.sat_le k.sat_le, h.eta_sat, k.eta_sat]

theorem inf (h : W.Reg A X) (k : W.Reg A Y) : W.Reg A (X ⊓ Y) :=
  h.bundle.reg_of_eq (inf_le_left.trans h.sat_le) (h.eta_inf_sat k)

theorem sat_inf (h : W.Reg A X) (k : W.Reg A Y) :
    W.sat A (X ⊓ Y) = W.sat A X ⊓ W.sat A Y :=
  (h.saturated.inf k.saturated).sat_eq (h.eta_inf_sat k)

theorem eta_sup_sat (h : W.Reg A X) (k : W.Reg A Y) :
    W.η.cut (W.sat A X ⊔ W.sat A Y) = X ⊔ Y := by
  rw [W.η.cut_sup, h.eta_sat, k.eta_sat]

theorem sup (h : W.Reg A X) (k : W.Reg A Y) : W.Reg A (X ⊔ Y) :=
  h.bundle.reg_of_eq (sup_le h.sat_le k.sat_le) (h.eta_sup_sat k)

theorem eta_map_sat (h : W.Reg A X) (s : f.src = A) :
    W.η.cut (f.map (W.sat A X)) = (W.η.arr f).map X := by
  rw [W.η.cut_mapT (by rw [s]; exact h.sat_le), h.eta_sat]

theorem map (h : W.Reg A X) (b : W.Bundle B) (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B)) :
    W.Reg B ((W.η.arr f).map X) :=
  b.reg_of_eq (by rw [← hf.tgt]; exact Arr.map_le_full f _) (h.eta_map_sat hf.src)

theorem eta_comap_sat (k : W.Reg B Y) (t : f.tgt = B) :
    W.η.cut (f.comap (W.sat B Y)) = (W.η.arr f).comap Y := by
  rw [W.η.cut_comapT (by rw [t]; exact k.sat_le), k.eta_sat]

theorem comap (k : W.Reg B Y) (a : W.Bundle A) (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B)) :
    W.Reg A ((W.η.arr f).comap Y) :=
  a.reg_of_eq (by rw [← hf.src]; exact Arr.comap_le_full f _) (k.eta_comap_sat hf.tgt)

theorem sat_comap (k : W.Reg B Y) (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B)) :
    W.sat A ((W.η.arr f).comap Y) = f.comap (W.sat B Y) :=
  (k.saturated.comap hf).sat_eq (k.eta_comap_sat hf.tgt)

end Reg
theorem Bundle.sat_ker {W : Coh} {A B} {f : W.C.Arr} (b : W.Bundle B)
    (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B)) : W.sat A (W.η.arr f).ker = f.ker :=
  (b.saturated_ker hf).sat_eq (W.η.cut_kerT f)

/-! ## Degree -/

theorem charge_sat (A X) : W.charge (W.sat A X) = W.deg A X := rfl

theorem Bundle.deg_bot {W : Coh} {A} (a : W.Bundle A) : W.deg A ⊥ = 0 := by
  rw [deg, a.sat_bot, W.charge.zero]

theorem charge_le_deg (u : U ≤ A.full) (e : W.η.cut U = X) : W.charge U ≤ W.deg A X := by
  subst X
  exact W.charge_le (W.le_sat u) (W.sat_of_cut u).1.le (W.sat_of_cut u).2.symm

theorem sat_eq_of_le (u : U ≤ A.full) (e : W.η.cut U = X) (l : W.deg A X ≤ W.charge U) :
    W.sat A X = U := by
  subst X
  exact (W.eq_of_charge_le (W.le_sat u) (W.sat_of_cut u).1.le (W.sat_of_cut u).2.symm l).symm

theorem Saturated.deg_eq {W : Coh} {A U X} (h : W.Saturated A U) (e : W.η.cut U = X) :
    W.deg A X = W.charge U := by
  rw [deg, h.sat_eq e]

namespace Reg
variable {W}

/-- Missing: source `Coh/Saturation.lean` degree monotonicity
(needs `Charge.map_mono_arr` side conditions). -/
theorem le_deg_map (h : W.Reg A X) (hf : Arr.On f A B) (m : f.Mono) :
    W.deg A X ≤ W.deg B ((W.η.arr f).map X) := by sorry

theorem sat_map_of_mono (h : W.Reg A X) (hf : Arr.On f A B) (m : f.Mono)
    (k : W.Saturated B f.im) :
    W.sat B ((W.η.arr f).map X) = f.map (W.sat A X) :=
  (h.saturated.map_of_mono hf m k).sat_eq (h.eta_map_sat hf.src)

theorem deg_map_of_mono (h : W.Reg A X) (hf : Arr.On f A B) (m : f.Mono)
    (k : W.Saturated B f.im) :
    W.deg B ((W.η.arr f).map X) = W.deg A X := by sorry

theorem deg_map_of_iso (h : W.Reg A X) (hf : Arr.On f A B) (i : f.Iso) :
    W.deg B ((W.η.arr f).map X) = W.deg A X :=
  h.deg_map_of_mono hf i.mono
    (by rw [i.epi.im, hf.tgt]; exact W.saturated_full B)

theorem ker_le_sat_iff (h : W.Reg A X) (s : f.src = A) :
    f.ker ≤ W.sat A X ↔ (W.η.arr f).ker ≤ X := by
  rw [h.le_sat_iff (by rw [← s]; exact Arr.ker_le_full f), W.η.cut_kerT]

/-- Source `Coh/Saturation.lean` `Reg.map_sat_le` (via
`map_sat_le_iff`), proved from `le_sat`/`eta_map_sat`. -/
theorem map_sat_le (h : W.Reg A X) (k : W.Reg B Y)
    (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B)
    (le : (W.η.arr f).map X ≤ Y) :
    f.map (W.sat A X) ≤ W.sat B Y :=
  k.le_sat (by rw [← hf.tgt]; exact Arr.map_le_full f _)
    (by rw [h.eta_map_sat hf.src]; exact le)

end Reg
/-- Exact balance with unsaturated sum. -/
theorem map_balance (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B)) (h : W.Reg A X) (k : W.Reg B Y) :
    W.deg A X + W.deg B Y =
      W.deg A (X ⊓ (W.η.arr f).comap Y) + W.charge (W.sat B Y ⊔ f.map (W.sat A X)) := by
  have eq := W.charge.gap_map f
    (show W.sat A X ≤ f.src.full by rw [hf.src]; exact h.sat_le) (W.sat B Y)
  rw [W.charge.gap_eq_sup, sup_comm, Charge.gap] at eq
  unfold deg
  rw [h.sat_inf (k.comap h.bundle hf), k.sat_comap hf]
  exact (sub_eq_sub_iff_add_eq_add.mp eq.symm).trans (add_comm ..)

theorem eta_sup_map_sat (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B)) (h : W.Reg A X) (k : W.Reg B Y) :
    W.η.cut (W.sat B Y ⊔ f.map (W.sat A X)) = Y ⊔ (W.η.arr f).map X := by
  rw [W.η.cut_sup, k.eta_sat, h.eta_map_sat hf.src]

theorem map_supermod (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B)) (h : W.Reg A X) (k : W.Reg B Y) :
    W.deg A X + W.deg B Y ≤
      W.deg A (X ⊓ (W.η.arr f).comap Y) + W.deg B (Y ⊔ (W.η.arr f).map X) := by
  rw [W.map_balance hf h k]
  exact add_le_add le_rfl (W.charge_le_deg
    (sup_le k.sat_le (by rw [← hf.tgt]; exact Arr.map_le_full f _))
    (W.eta_sup_map_sat hf h k))

theorem deg_ker_im (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B)) (b : W.Bundle B) :
    W.d A ≤ W.deg A (W.η.arr f).ker + W.deg B (W.η.arr f).im := by
  have eq : W.charge f.im + W.charge f.ker = W.d A := by
    rw [← hf.src]; exact W.charge.arr_add_ker f
  rw [← eq, deg, b.sat_ker hf, add_comm]
  exact add_le_add le_rfl (W.charge_le_deg
    (by rw [← hf.tgt]; exact Arr.im_le_full f) (W.η.cut_imT f))

end Conjectures.Bsd.SeedC03.Coh

/-! ### Source: `C03/Coh/Integral.lean` -/

namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Sheet.Arr Sheet.Ob
variable (W : Coh)
variable {A B C D : W.C.Ob} {f g : W.G.Arr} {i : W.C.Arr}
/-- Bundle isomorphism with prescribed generic map. -/
structure Isom (A B : W.C.Ob) (f : W.G.Arr) : Prop extends W.Integral A B f where
  iso_lift : (W.lift A B f).Iso

/-! ## Integral maps -/

theorem integral (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : Conjectures.Bsd.SeedC03.Sheet.Arr.On (i) (A) (B)) (e : W.η.arr i = f) : W.Integral A B f := by
  subst f
  exact ⟨ha, hb, W.η.arr_on hi, i, hi, rfl⟩

theorem integral_eta (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : Conjectures.Bsd.SeedC03.Sheet.Arr.On (i) (A) (B)) : W.Integral A B (W.η.arr i) := W.integral ha hb hi rfl

theorem lift_on (A B f) : Conjectures.Bsd.SeedC03.Sheet.Arr.On (W.lift A B f) (A) (B) := by
  unfold lift
  split
  · rename_i h; exact h.lift.choose_spec.1
  wt

@[simp] theorem src_lift (A B f) : (W.lift A B f).src = A := (lift_on ..).src

@[simp] theorem tgt_lift (A B f) : (W.lift A B f).tgt = B := (lift_on ..).tgt

variable {W} in
theorem Integral.eta_lift (h : W.Integral A B f) :
    W.η.arr (W.lift A B f) = f := by
  rw [Coh.lift, dite_eq_left h]
  exact h.lift.choose_spec.2

theorem lift_eq (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : Conjectures.Bsd.SeedC03.Sheet.Arr.On (i) (A) (B)) (e : W.η.arr i = f) : W.lift A B f = i :=
  hb.ext (lift_on ..) hi ((W.integral ha hb hi e).eta_lift.trans e.symm)

theorem integral_id (ha : W.Bundle A) : W.Integral A A (W.η.ob A).id :=
  W.integral ha ha (by wt) (W.η.arr_idT A)

theorem lift_id (ha : W.Bundle A) : W.lift A A (W.η.ob A).id = A.id :=
  W.lift_eq ha ha (by wt) (W.η.arr_idT A)

theorem integral_and_lift (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : Conjectures.Bsd.SeedC03.Sheet.Arr.On i A B) (e : W.η.arr i = f) :
    W.Integral A B f ∧ W.lift A B f = i :=
  ⟨W.integral ha hb hi e, W.lift_eq ha hb hi e⟩

namespace Integral
variable {W}
private theorem comp_both (h : W.Integral B C f) (k : W.Integral A B g) :
    W.Integral A C (f ⊚ g) ∧
      W.lift A C (f ⊚ g) = (W.lift B C f) ⊚ (W.lift A B g) := by
  apply W.integral_and_lift k.left h.right
    ((W.lift_on B C f).comp (W.lift_on A B g))
  rw [W.η.arr_compT _ _ (by rw [W.tgt_lift, W.src_lift]),
    h.eta_lift, k.eta_lift]

theorem comp (h : W.Integral B C f) (k : W.Integral A B g) :
    W.Integral A C (f ⊚ g) :=
  (comp_both h k).1

theorem lift_comp (h : W.Integral B C f) (k : W.Integral A B g) :
    W.lift A C (f ⊚ g) = (W.lift B C f) ⊚ (W.lift A B g) :=
  (comp_both h k).2

private theorem add_both (h : W.Integral A B f) (k : W.Integral A B g) :
    W.Integral A B (f + g) ∧
      W.lift A B (f + g) = (W.lift A B f) + (W.lift A B g) := by
  apply W.integral_and_lift h.left h.right
    ⟨by simp [W.src_lift], by simp [W.tgt_lift]⟩
  rw [W.η.arr_addT _ _
      ⟨by rw [W.src_lift, W.src_lift], by rw [W.tgt_lift, W.tgt_lift]⟩,
    h.eta_lift, k.eta_lift]

theorem add (h : W.Integral A B f) (k : W.Integral A B g) :
    W.Integral A B (f + g) := (add_both h k).1

theorem lift_add (h : W.Integral A B f) (k : W.Integral A B g) :
    W.lift A B (f + g) = (W.lift A B f) + (W.lift A B g) :=
  (add_both h k).2

private theorem neg_both (h : W.Integral A B f) :
    W.Integral A B (-f) ∧ W.lift A B (-f) = -(W.lift A B f) := by
  apply W.integral_and_lift h.left h.right
    ⟨by simp [W.src_lift], by simp [W.tgt_lift]⟩
  rw [W.η.arr_negT, h.eta_lift]

theorem neg (h : W.Integral A B f) : W.Integral A B (-f) := (neg_both h).1

theorem lift_neg (h : W.Integral A B f) :
    W.lift A B (-f) = -(W.lift A B f) := (neg_both h).2

private theorem sub_both (h : W.Integral A B f) (k : W.Integral A B g) :
    W.Integral A B (f - g) ∧
      W.lift A B (f - g) = (W.lift A B f) - (W.lift A B g) := by
  apply W.integral_and_lift h.left h.right
    ⟨by simp [W.src_lift], by simp [W.tgt_lift]⟩
  rw [W.η.arr_subT
      ⟨by rw [W.src_lift, W.src_lift], by rw [W.tgt_lift, W.tgt_lift]⟩,
    h.eta_lift, k.eta_lift]

theorem sub (h : W.Integral A B f) (k : W.Integral A B g) :
    W.Integral A B (f - g) := (sub_both h k).1

theorem lift_sub (h : W.Integral A B f) (k : W.Integral A B g) :
    W.lift A B (f - g) = (W.lift A B f) - (W.lift A B g) :=
  (sub_both h k).2

theorem mono_lift (h : W.Integral A B f) :
    (W.lift A B f).Mono ↔ f.Mono :=
  (h.left.mono_iff (W.src_lift A B f)).symm.trans (by rw [h.eta_lift])

theorem d_le (h : W.Integral A B f) (i : f.Iso) : W.d A ≤ W.d B :=
  h.left.d_le (W.lift_on A B f) (by rwa [h.eta_lift])

theorem isom (h : W.Integral A B f) (i : f.Iso) (e : W.d B ≤ W.d A) :
    W.Isom A B f :=
  ⟨h, h.left.iso (W.lift_on A B f) (by rwa [h.eta_lift]) e⟩

end Integral
theorem isom (ha : W.Bundle A)
    (hi : Conjectures.Bsd.SeedC03.Sheet.Arr.On (i) (A) (B)) (iso : i.Iso) (e : W.η.arr i = f) :
    W.Isom A B f := by
  obtain ⟨h, eq⟩ := W.integral_and_lift ha (ha.of_iso hi iso) hi e
  exact ⟨h, by rwa [eq]⟩

namespace Isom
variable {W}
theorem iso (h : W.Isom A B f) : f.Iso :=
  h.eta_lift ▸ W.η.iso_arrT h.iso_lift

theorem d (h : W.Isom A B f) : W.d A = W.d B :=
  W.d_iso (W.lift_on ..) h.iso_lift

theorem r (h : W.Isom A B f) : W.r A = W.r B :=
  W.r_iso (W.lift_on ..) h.iso_lift

theorem comp (h : W.Isom B C g) (k : W.Isom A B f) :
    W.Isom A C (g ⊚ f) := by
  refine ⟨h.toIntegral.comp k.toIntegral, ?_⟩
  rw [h.lift_comp k.toIntegral]
  exact h.iso_lift.comp k.iso_lift (by rw [W.tgt_lift, W.src_lift])

theorem inv (h : W.Isom A B f) : W.Isom B A f.inv := by
  apply W.isom h.right
    ⟨by rw [Arr.src_inv, W.tgt_lift], by rw [Arr.tgt_inv, W.src_lift]⟩
    h.iso_lift.inv
  rw [W.η.arr_invT h.iso_lift, h.eta_lift]

variable [W.Strict]
theorem eq (h : W.Isom A B (W.η.ob A).id) : A = B := by
  have eq := Strict.compare h.iso_lift
    (by rw [h.eta_lift, src_lift])
    (fun n => (n (by rw [src_lift]; exact h.left)).elim)
  simpa only [tgt_id, src_lift, tgt_lift] using congrArg Arr.tgt eq.symm

end Isom
section
variable [W.Strict]
theorem transport_isom (ha : W.Bundle A)
    (hf : f.src = W.η.ob A) (i : f.Iso) :
    W.Isom A (W.transport A f) f := by
  have ex : ∃ B, ∃ g, (Conjectures.Bsd.SeedC03.Sheet.Arr.On (g) (A) (B)) ∧ g.Iso ∧ W.η.arr g = f := by
    obtain ⟨g,s,m,e,-⟩ := Strict.rename (Ob.epi_id A) ha i hf
    exact ⟨_, g, ⟨s,rfl⟩, m, e⟩
  obtain ⟨g,h,m,e⟩ := Classical.epsilon_spec ex
  exact W.isom ha h m e

variable {W} in
end
theorem incl_bundle_on (A B) : Conjectures.Bsd.SeedC03.Sheet.Arr.On (W.incl A B) (A) (B) := lift_on ..

@[simp] theorem incl_src (A B) : (W.incl A B).src = A :=
  (W.incl_bundle_on A B).src
@[simp] theorem incl_tgt (A B) : (W.incl A B).tgt = B :=
  (W.incl_bundle_on A B).tgt

theorem below (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : Conjectures.Bsd.SeedC03.Sheet.Arr.On (i) (A) (B)) (e : W.η.arr i = (W.η.ob A).id) : W.Below A B :=
  ⟨W.integral ha hb hi e⟩

theorem incl_self (ha : W.Bundle A) : W.incl A A = A.id := W.lift_id ha

variable {W}
theorem Bundle.below (ha : W.Bundle A) : W.Below A A := ⟨W.integral_id ha⟩

namespace Below
theorem eta (h : W.Below A B) : W.η.ob A = W.η.ob B := h.on.tgt

theorem r (h : W.Below A B) : W.r A = W.r B :=
  congrArg Ob.rk h.eta

theorem eta_incl (h : W.Below A B) :
    W.η.arr (W.incl A B) = (W.η.ob A).id :=
  h.eta_lift

theorem mono_incl (h : W.Below A B) : (W.incl A B).Mono :=
  h.mono_lift.mpr (Ob.mono_id _)

theorem d_le (h : W.Below A B) : W.d A ≤ W.d B :=
  h.toIntegral.d_le (Ob.iso_id _)

theorem eq_of_d [W.Strict] (h : W.Below A B) (d : W.d B ≤ W.d A) : A = B :=
  (h.isom (Ob.iso_id _) d).eq

theorem antisymm [W.Strict] (h : W.Below A B) (k : W.Below B A) : A = B :=
  h.eq_of_d k.d_le

theorem trans (h : W.Below A B) (k : W.Below B C) : W.Below A C := by
  have p := k.toIntegral.comp h.toIntegral
  rw [id_comp h.on.tgt] at p
  exact ⟨p⟩

instance : Trans W.Below W.Below W.Below := ⟨trans⟩

theorem incl_incl (k : W.Below B C) (h : W.Below A B) :
    W.incl B C ⊚ W.incl A B = W.incl A C := by
  have p := k.lift_comp h.toIntegral
  rw [id_comp h.on.tgt] at p
  exact p.symm

theorem im_trans (h : W.Below A B) (k : W.Below B C) :
    (W.incl B C).map (W.incl A B).im = (W.incl A C).im := by
  rw [← Arr.im_comp, k.incl_incl h]

theorem im_mono (h : W.Below A B) (k : W.Below B C) :
    (W.incl A C).im ≤ (W.incl B C).im := by
  rw [← h.im_trans k]
  exact Arr.map_le_im ..

end Below
namespace Integral
theorem shrink (h : W.Integral B C f) (k : W.Below A B) :
    W.Integral A C f := by
  have p := h.comp k.toIntegral
  rwa [k.eta, comp_id h.on.src] at p

theorem grow (h : W.Integral A B f) (k : W.Below B C) :
    W.Integral A C f := by
  have p := k.toIntegral.comp h
  rwa [id_comp h.on.tgt] at p

theorem mono (h : W.Integral B C f) (k : W.Below A B) (l : W.Below C D) :
    W.Integral A D f :=
  (h.shrink k).grow l

theorem lift_incl (h : W.Integral B C f) (k : W.Below A B) :
    W.lift B C f ⊚ W.incl A B = W.lift A C f := by
  apply Eq.symm
  apply W.lift_eq k.left h.right
    ((W.lift_on B C f).comp (W.incl_bundle_on A B))
  rw [W.η.arr_compT _ _ (by rw [W.incl_tgt, W.src_lift]), h.eta_lift,
    k.eta_incl, k.eta, Arr.comp_id h.on.src]

end Integral
theorem Isom.below (h : W.Isom A B f) (k : W.Integral A C f) :
    W.Below B C := by
  have p := k.comp h.inv.toIntegral
  rw [h.iso.comp_inv, h.on.tgt] at p
  exact ⟨p⟩

theorem Integral.below (h : W.Integral A C f) (k : W.Isom B C f) :
    W.Below A B := by
  have p := k.inv.toIntegral.comp h
  rw [k.iso.inv_comp, h.on.src] at p
  exact ⟨p⟩

theorem Isom.below_iff (h : W.Isom A B f) :
    W.Below B C ↔ W.Integral A C f :=
  ⟨h.toIntegral.grow, h.below⟩

end Conjectures.Bsd.SeedC03.Coh


/-! ### Missing Coh API (source `Coh/{Basic,Band,Interval,IntAdd,Plus,Gap}.lean`)

These files were not extracted, but Domain/Rational/Codomain use them.
Statements are copied from source; real proofs where support API
suffices, otherwise `sorry` (noted at each). -/

namespace Conjectures.Bsd.SeedC03.Coh
open Sheet
variable {W : Coh} {A B C D : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.G.Arr} {i : W.C.Arr}

/-- Missing: source `Coh/Basic.lean` `bundle_plus` (needs bundle exactness). -/
theorem bundle_plus : W.Bundle (A ⊞ B) ↔ W.Bundle A ∧ W.Bundle B := by sorry

theorem Bundle.plus (h : W.Bundle A) (k : W.Bundle B) :
    W.Bundle (A ⊞ B) :=
  W.bundle_plus.mpr ⟨h, k⟩

/-- Missing: source `Coh/Basic.lean` `d_plus` (needs `Charge.obj_plus`). -/
theorem d_plus (A B : W.C.Ob) : W.d (A ⊞ B) = W.d A + W.d B := by sorry

/-- Missing: source `Coh/Gap.lean` (needs `Charge.gap_eq_sup`/`charge_le`). -/
theorem gap_le_gap_left (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) {Z : W.C.Cut} (l : Z ≤ U) :
    W.charge.gap Z V ≤ W.charge.gap U V := by sorry

/-! #### Interval API (source `Coh/Interval.lean`) -/

theorem src_inc (A : W.C.Ob) (X : W.G.Cut) :
    (W.inc A X).src = W.pre A X := A.src_incl _
theorem tgt_inc (A : W.C.Ob) (X : W.G.Cut) :
    (W.inc A X).tgt = A := A.tgt_incl _
theorem src_proj (A : W.C.Ob) (X : W.G.Cut) :
    (W.proj A X).src = A := A.src_proj _
theorem tgt_proj (A : W.C.Ob) (X : W.G.Cut) :
    (W.proj A X).tgt = W.post A X := A.tgt_proj _
theorem inc_on (A : W.C.Ob) (X : W.G.Cut) :
    Arr.On (W.inc A X) (W.pre A X) A := ⟨W.src_inc A X, W.tgt_inc A X⟩
theorem proj_on (A : W.C.Ob) (X : W.G.Cut) :
    Arr.On (W.proj A X) A (W.post A X) := ⟨W.src_proj A X, W.tgt_proj A X⟩
theorem mono_inc (A : W.C.Ob) (X : W.G.Cut) : (W.inc A X).Mono :=
  A.mono_incl _
theorem epi_proj (A : W.C.Ob) (X : W.G.Cut) : (W.proj A X).Epi :=
  A.epi_proj _

namespace Reg
variable (h : W.Reg A X)
include h

theorem im_inc : (W.inc A X).im = W.sat A X := Ob.im_incl h.sat_le
theorem ker_proj : (W.proj A X).ker = W.sat A X := Ob.ker_proj h.sat_le
theorem saturated_inc : W.Saturated A (W.inc A X).im := by
  rw [h.im_inc]; exact h.saturated
theorem bundle_pre : W.Bundle (W.pre A X) := h.bundle.sub _
theorem bundle_post : W.Bundle (W.post A X) := h.saturated.bundle

/-- Missing: source `Coh/Interval.lean` (needs `d_sub`/`d_quot`/`r_sub`). -/
theorem d_pre : W.d (W.pre A X) = W.deg A X := by sorry
theorem d_post : W.d (W.post A X) = W.d A - W.deg A X := by sorry
theorem r_pre : W.r (W.pre A X) =
    Conjectures.Bsd.SeedC03.HeckeWeil.AR.len X := by sorry

variable [W.Strict]
/-- Missing: source `Coh/Interval.lean` (needs η sub/quot transport). -/
theorem eta_pre : W.η.ob (W.pre A X) = (W.η.ob A).sub X := by sorry
theorem eta_post : W.η.ob (W.post A X) = (W.η.ob A).quot X := by sorry
theorem eta_inc : W.η.arr (W.inc A X) = (W.η.ob A).incl X := by sorry
theorem eta_proj : W.η.arr (W.proj A X) = (W.η.ob A).proj X := by sorry

end Reg

/-- Induced map on preobjects (source `Coh/Interval.lean`). -/
noncomputable def preMap (W : Coh) (f : W.C.Arr) (X Y : W.G.Cut) :
    W.C.Arr :=
  f.subMap (W.sat f.src X) (W.sat f.tgt Y)

/-- Induced map on postobjects (source `Coh/Interval.lean`). -/
noncomputable def postMap (W : Coh) (f : W.C.Arr) (X Y : W.G.Cut) :
    W.C.Arr :=
  f.quotMap (W.sat f.src X) (W.sat f.tgt Y)

@[simp] theorem src_preMap (f : W.C.Arr) (X Y : W.G.Cut) :
    (W.preMap f X Y).src = W.pre f.src X := Arr.src_subMap ..
@[simp] theorem tgt_preMap (f : W.C.Arr) (X Y : W.G.Cut) :
    (W.preMap f X Y).tgt = W.pre f.tgt Y := Arr.tgt_subMap ..
@[simp] theorem src_postMap (f : W.C.Arr) (X Y : W.G.Cut) :
    (W.postMap f X Y).src = W.post f.src X := Arr.src_quotMap ..
@[simp] theorem tgt_postMap (f : W.C.Arr) (X Y : W.G.Cut) :
    (W.postMap f X Y).tgt = W.post f.tgt Y := Arr.tgt_quotMap ..

/-- Missing: source `Coh/Interval.lean` induced-map η compatibility. -/
theorem eta_preMap [W.Strict] {j : W.C.Arr}
    (hf : Arr.On j A B) (h : W.Reg A X) (k : W.Reg B Y)
    (l : (W.η.arr j).map X ≤ Y) :
    W.η.arr (W.preMap j X Y) = (W.η.arr j).subMap X Y := by sorry
theorem eta_postMap [W.Strict] {j : W.C.Arr}
    (hf : Arr.On j A B) (h : W.Reg A X) (k : W.Reg B Y)
    (l : (W.η.arr j).map X ≤ Y) :
    W.η.arr (W.postMap j X Y) = (W.η.arr j).quotMap X Y := by sorry

/-! #### FullCut API (source `Coh/Band.lean`) -/

/-- Full-rank subobject (source `Coh/Band.lean`). -/
structure FullCut (A : W.C.Ob) (U : W.C.Cut) : Prop where
  bundle : W.Bundle A
  le : U ≤ A.full
  eta : W.η.cut U = (W.η.ob A).full

theorem Bundle.fullCut (a : W.Bundle A) : W.FullCut A A.full :=
  ⟨a, le_rfl, W.η.cut_fullT A⟩

namespace FullCut

theorem of_le (h : W.FullCut A U) (l : U ≤ V) (v : V ≤ A.full) :
    W.FullCut A V :=
  ⟨h.bundle, v, le_antisymm (W.η.cut_le_fullT v)
    (h.eta.ge.trans (W.η.cut_mono l))⟩

theorem inf (h : W.FullCut A U) (k : W.FullCut A V) :
    W.FullCut A (U ⊓ V) := by
  refine ⟨h.bundle, inf_le_left.trans h.le, ?_⟩
  rw [W.η.cut_infT h.le k.le, h.eta, k.eta, inf_idem]

theorem sup (h : W.FullCut A U) (k : W.FullCut A V) :
    W.FullCut A (U ⊔ V) := h.of_le le_sup_left (sup_le h.le k.le)

theorem comap (h : W.FullCut B V) (a : W.Bundle A) (hf : Arr.On i A B) :
    W.FullCut A (i.comap V) := by
  refine ⟨a, by rw [← hf.src]; exact Arr.comap_le_full i V, ?_⟩
  rw [W.η.cut_comapT (by rw [hf.tgt]; exact h.le), h.eta,
    Arr.comap_full (by rw [W.η.tgt_arr, hf.tgt]), W.η.src_arr, hf.src]

variable [W.Strict]
/-- Missing: source `Coh/Band.lean` (needs η sub transport). -/
theorem eta_sub (h : W.FullCut A U) : W.η.ob (A.sub U) = W.η.ob A := by sorry
theorem eta_incl (h : W.FullCut A U) :
    W.η.arr (A.incl U) = (W.η.ob A).id := by sorry
theorem below (h : W.FullCut A U) : W.Below (A.sub U) A :=
  W.below (h.bundle.sub U) h.bundle (A.incl_on U)
    (by rw [h.eta_sub, h.eta_incl])
theorem incl (h : W.FullCut A U) : W.incl (A.sub U) A = A.incl U :=
  W.lift_eq (h.bundle.sub U) h.bundle (A.incl_on U)
    (by rw [h.eta_sub, h.eta_incl])
theorem im_incl (h : W.FullCut A U) : (W.incl (A.sub U) A).im = U := by
  rw [h.incl, Ob.im_incl h.le]
theorem below_iff (h : W.FullCut C U) (k : W.FullCut C V) :
    W.Below (C.sub U) (C.sub V) ↔ U ≤ V := by sorry

end FullCut

namespace Below

theorem im_le (A B : W.C.Ob) : (W.incl A B).im ≤ B.full := by
  have h := Arr.im_le_full (W.incl A B)
  rwa [show (W.incl A B).tgt = B from W.tgt_lift A B _] at h

theorem fullCut (h : W.Below A B) : W.FullCut B (W.incl A B).im :=
  ⟨h.right, Below.im_le A B, by
    rw [W.η.cut_imT, h.eta_incl, Ob.im_id, h.eta]⟩

theorem charge_im (h : W.Below A B) : W.charge (W.incl A B).im = W.d A :=
  W.d_im (W.src_lift A B _) h.mono_incl

/-- Missing: source `Coh/Band.lean` integral-between criterion. -/
theorem integral_iff (k : W.Below B C) (i : W.Integral A C f) :
    W.Integral A B f ↔ (W.lift A C f).im ≤ (W.incl B C).im := by sorry
theorem integral_between (h : W.Below A B) (k : W.Below C D)
    (i : W.Integral B D f) :
    W.Integral A C f ↔
      (W.lift B D f).map (W.incl A B).im ≤ (W.incl C D).im := by sorry
theorem below_iff (h : W.Below A C) (k : W.Below B C) :
    W.Below A B ↔ (W.incl A C).im ≤ (W.incl B C).im := by sorry

end Below

/-! #### Band API (source `Coh/Band.lean`, missing extraction;
`band`/`bandProj`/`bandForm`/`bandCut` themselves are seed
definitions). -/

/-- Missing: source `Coh/Band.lean` `FullCut.integral_iff`. -/
theorem FullCut.integral_iff [W.Strict] (h : W.FullCut A U)
    (k : W.FullCut B V) {p : W.G.Arr} (i : W.Integral A B p) :
    W.Integral (A.sub U) (B.sub V) p ↔ (W.lift A B p).map U ≤ V := by
  sorry

namespace Below
/-- Missing: source `Coh/Band.lean` band-form API. -/
theorem fullCut_band (h : W.Below A B) (U : W.C.Cut) :
    W.FullCut B ((W.bandProj A B).comap U) := by sorry
theorem charge_bandCut (h : W.Below A C) (k : W.Below C B) :
    W.charge (W.bandCut A B C) = W.d C - W.d A := by sorry
variable [W.Strict]
theorem bandForm_right (h : W.Below A B) (U : W.C.Cut) :
    W.Below (W.bandForm A B U) B := by sorry
theorem im_bandForm (h : W.Below A B) (U : W.C.Cut) :
    (W.incl (W.bandForm A B U) B).im =
      (W.bandProj A B).comap U := by sorry
theorem bandForm_left (h : W.Below A B) (U : W.C.Cut) :
    W.Below A (W.bandForm A B U) := by sorry
theorem bandForm_bandCut (h : W.Below A C) (k : W.Below C B) :
    W.bandForm A B (W.bandCut A B C) = C := by sorry
theorem d_bandForm (h : W.Below A B) (u : U ≤ (W.band A B).full) :
    W.d (W.bandForm A B U) = W.d A + W.charge U := by sorry
theorem bandForm_bot (h : W.Below A B) :
    W.bandForm A B ⊥ = A := by sorry
theorem bandForm_full (h : W.Below A B) :
    W.bandForm A B (W.band A B).full = B := by sorry
theorem bandForm_mono (h : W.Below A B) (l : U ≤ V) :
    W.Below (W.bandForm A B U) (W.bandForm A B V) := by sorry
end Below

/-! #### Biproduct integral API (source `Coh/IntAdd.lean`) -/

variable [W.Strict]

theorem integral_inl (ha : W.Bundle A) (hb : W.Bundle B) :
    W.Integral A (A ⊞ B) ((W.η.ob A).inl (W.η.ob B)) :=
  W.integral ha (ha.plus hb) (by wt) (W.η.arr_inlT A B)
theorem integral_inr (ha : W.Bundle A) (hb : W.Bundle B) :
    W.Integral B (A ⊞ B) ((W.η.ob A).inr (W.η.ob B)) :=
  W.integral hb (ha.plus hb) (by wt) (W.η.arr_inrT A B)
theorem integral_fst (ha : W.Bundle A) (hb : W.Bundle B) :
    W.Integral (A ⊞ B) A ((W.η.ob A).fst (W.η.ob B)) :=
  W.integral (ha.plus hb) ha (by wt) (W.η.arr_fstT A B)
theorem integral_snd (ha : W.Bundle A) (hb : W.Bundle B) :
    W.Integral (A ⊞ B) B ((W.η.ob A).snd (W.η.ob B)) :=
  W.integral (ha.plus hb) hb (by wt) (W.η.arr_sndT A B)

namespace Integral

/-- Missing: source `Coh/IntAdd.lean` (needs η pair/copair/plus transport). -/
theorem pair (h : W.Integral A B f) (k : W.Integral A D g) :
    W.Integral A (B ⊞ D) (f.pair g) := by sorry
theorem lift_pair (h : W.Integral A B f) (k : W.Integral A D g) :
    W.lift A (B ⊞ D) (f.pair g) =
      (W.lift A B f).pair (W.lift A D g) := by sorry
theorem copair (h : W.Integral A B f) (k : W.Integral C B g) :
    W.Integral (A ⊞ C) B (f.copair g) := by sorry
theorem lift_copair (h : W.Integral A B f) (k : W.Integral C B g) :
    W.lift (A ⊞ C) B (f.copair g) =
      (W.lift A B f).copair (W.lift C B g) := by sorry
theorem plus (h : W.Integral A B f) (k : W.Integral C D g) :
    W.Integral (A ⊞ C) (B ⊞ D) (f ⊞ g) := by sorry
theorem lift_plus (h : W.Integral A B f) (k : W.Integral C D g) :
    W.lift (A ⊞ C) (B ⊞ D) (f ⊞ g) =
      (W.lift A B f) ⊞ (W.lift C D g) := by sorry

end Integral

namespace Below
theorem plus (h : W.Below A B) (k : W.Below C D) :
    W.Below (A ⊞ C) (B ⊞ D) := by
  refine ⟨?_⟩
  rw [W.η.ob_plusT, ← Arr.id_plus_id]
  exact h.toIntegral.plus k.toIntegral
end Below

/-- Missing: source `Coh/Rational.lean` private `plusSwap'`. -/
theorem Rational.plusSwap' (a : W.Bundle A) (b : W.Bundle B) :
    W.Isom (A ⊞ B) (B ⊞ A) (Ob.plusSwap (W.η.ob A) (W.η.ob B)) := by sorry

end Conjectures.Bsd.SeedC03.Coh

/-! ### Source: `C03/Coh/IntervalIntegral.lean` -/

namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W : Coh} {A B D : W.C.Ob} {X Y : W.G.Cut}
variable {f g : W.G.Arr} {i p : W.C.Arr}
variable (W) in
theorem integral_cancel_mono (hd : W.Bundle D)
    (hi : Conjectures.Bsd.SeedC03.Sheet.Arr.On (i) (B) (D)) (hm : i.Mono) (hs : W.Saturated D i.im)
    (ht : f.tgt = W.η.ob B) :
    W.Integral A D (W.η.arr i ⊚ f) ↔ W.Integral A B f := by
  have hb := hd.of_mono hi hm
  refine ⟨fun h => ?_, fun h => (W.integral_eta hb hd hi).comp h⟩
  obtain ⟨j, hj, he⟩ := h.lift
  have : j.im ≤ i.im := by
    rw [hs.le_iff (by rw [← hj.tgt]; exact Arr.im_le_full j),
      W.η.cut_imT, W.η.cut_imT, he]
    exact Arr.im_comp_le_im ..
  obtain ⟨k, hk, hk'⟩ :=
    (Arr.exists_comp_eq_iff hm (hj.tgt.trans hi.tgt.symm)).mpr this
  refine W.integral h.left hb
    ⟨by rw [hk.src, hj.src], by rw [hk.tgt, hi.src]⟩
    ((W.η.mono_arrT hm).cancel
      (by rw [W.η.tgt_arr, W.η.src_arr, hk.tgt])
      (by rw [W.η.src_arr, hi.src]; exact ht) ?_)
  rw [← W.η.arr_compT _ _ hk.tgt, hk', he]

variable (W) in
theorem integral_cancel_epi (ha : W.Bundle A) (hb : W.Bundle B)
    (hp : Conjectures.Bsd.SeedC03.Sheet.Arr.On (p) (A) (B)) (he : p.Epi) (hs : f.src = W.η.ob B) :
    W.Integral A D (f ⊚ W.η.arr p) ↔ W.Integral B D f := by
  refine ⟨fun h => ?_, fun h => h.comp (W.integral_eta ha hb hp)⟩
  obtain ⟨j, hj, hj'⟩ := h.lift
  have : p.ker ≤ j.ker := by
    rw [(h.right.saturated_ker hj).le_iff
        (by rw [← hp.src]; exact Arr.ker_le_full p),
      W.η.cut_kerT, W.η.cut_kerT, hj']
    exact Arr.ker_le_ker_comp ..
  obtain ⟨k, hk, hk'⟩ :=
    (Arr.exists_eq_comp_iff he (hj.src.trans hp.src.symm)).mpr this
  refine W.integral hb h.right
    ⟨by rw [hk.src, hp.tgt], by rw [hk.tgt, hj.tgt]⟩
    ((W.η.epi_arrT he).cancel
      (by rw [W.η.tgt_arr, W.η.src_arr, hk.src])
      (by rw [W.η.tgt_arr, hp.tgt]; exact hs.symm) ?_)
  rw [← W.η.arr_compT _ _ hk.src.symm, hk', hj']

theorem Integral.reg_map (h : W.Integral A B f) (hx : W.Reg A X) :
    W.Reg B (f.map X) := by
  obtain ⟨j, hj, rfl⟩ := h.lift
  exact hx.map h.right hj

theorem Integral.reg_comap (h : W.Integral A B f) (hy : W.Reg B Y) :
    W.Reg A (f.comap Y) := by
  obtain ⟨j, hj, rfl⟩ := h.lift
  exact hy.comap h.left hj

theorem Integral.le_deg_map (h : W.Integral A B f) (m : f.Mono) (hx : W.Reg A X) :
    W.deg A X ≤ W.deg B (f.map X) := by
  obtain ⟨j, hj, rfl⟩ := h.lift
  exact hx.le_deg_map hj (h.left.mono hj.src m)

theorem Isom.deg_map (h : W.Isom A B f) (hx : W.Reg A X) :
    W.deg B (f.map X) = W.deg A X :=
  (congrArg (fun g : W.G.Arr => W.deg B (g.map X)) h.eta_lift.symm).trans
    (hx.deg_map_of_iso (W.lift_on ..) h.iso_lift)

theorem Below.host_iff (h : W.Below A B) : W.Host A X ↔ W.Host B X :=
  ⟨fun hx => ⟨h.right, h.eta ▸ hx.le⟩, fun hx => ⟨h.left, h.eta.symm ▸ hx.le⟩⟩

theorem Below.reg_iff (h : W.Below A B) : W.Reg A X ↔ W.Reg B X := by
  constructor
  · intro hx
    have := h.toIntegral.reg_map hx
    rwa [Ob.map_id, inf_of_le_left hx.le] at this
  · intro hx
    have := h.toIntegral.reg_comap hx
    rwa [h.eta, Ob.comap_id, inf_of_le_left hx.le] at this

theorem Below.visible_iff (h : W.Below A B) : W.Visible A X ↔ W.Visible B X := by
  have e : {Y | W.Reg A Y} = {Y | W.Reg B Y} := Set.ext fun _ => h.reg_iff
  exact ⟨fun hx => ⟨h.host_iff.mp hx.toHost, e ▸ hx.mem_closure⟩,
    fun hx => ⟨h.host_iff.mpr hx.toHost, e.symm ▸ hx.mem_closure⟩⟩

theorem Below.deg_le (h : W.Below A B) (hx : W.Reg A X) :
    W.deg A X ≤ W.deg B X := by
  have := h.toIntegral.le_deg_map (Ob.mono_id _) hx
  rwa [Ob.map_id, inf_of_le_left hx.le] at this

variable [W.Strict]
namespace Reg
variable (hx : W.Reg A X)
include hx
theorem integral_incl :
    W.Integral (W.pre A X) A ((W.η.ob A).incl X) :=
  W.integral hx.bundle_pre hx.bundle (W.inc_on ..) hx.eta_inc

theorem integral_proj :
    W.Integral A (W.post A X) ((W.η.ob A).proj X) :=
  W.integral hx.bundle hx.bundle_post (W.proj_on ..) hx.eta_proj

theorem lift_incl : W.lift (W.pre A X) A ((W.η.ob A).incl X) = W.inc A X :=
  W.lift_eq hx.bundle_pre hx.bundle (W.inc_on ..) hx.eta_inc

theorem lift_proj : W.lift A (W.post A X) ((W.η.ob A).proj X) = W.proj A X :=
  W.lift_eq hx.bundle hx.bundle_post (W.proj_on ..) hx.eta_proj

theorem integral_incl_comp (ht : f.tgt = (W.η.ob A).sub X) :
    W.Integral B A ((W.η.ob A).incl X ⊚ f) ↔ W.Integral B (W.pre A X) f := by
  rw [← hx.eta_inc]
  exact W.integral_cancel_mono hx.bundle (W.inc_on ..) (W.mono_inc ..)
    hx.saturated_inc (ht.trans hx.eta_pre.symm)

end Reg
namespace Integral
variable (h : W.Integral A B f) (hx : W.Reg A X) (hy : W.Reg B Y)
  (le : f.map X ≤ Y)
include h hx hy le
theorem eta_preMap_lift :
    W.η.arr (W.preMap (W.lift A B f) X Y) = f.subMap X Y := by
  rw [W.eta_preMap (W.lift_on ..) hx hy
    (by rw [h.eta_lift]; exact le), h.eta_lift]

theorem eta_postMap_lift :
    W.η.arr (W.postMap (W.lift A B f) X Y) = f.quotMap X Y := by
  rw [W.eta_postMap (W.lift_on ..) hx hy
    (by rw [h.eta_lift]; exact le), h.eta_lift]

theorem subMap : W.Integral (W.pre A X) (W.pre B Y) (f.subMap X Y) :=
  W.integral hx.bundle_pre hy.bundle_pre (by wt) (h.eta_preMap_lift hx hy le)

theorem quotMap : W.Integral (W.post A X) (W.post B Y) (f.quotMap X Y) :=
  W.integral hx.bundle_post hy.bundle_post (by wt) (h.eta_postMap_lift hx hy le)

end Integral
namespace Isom
theorem subMap (h : W.Isom A B f) (hx : W.Reg A X) (e : f.map X = Y) :
    W.Isom (W.pre A X) (W.pre B Y) (f.subMap X Y) := by
  subst Y
  have hy := h.reg_map hx
  apply (h.toIntegral.subMap hx hy le_rfl).isom (h.iso.subMap rfl)
  rw [hy.d_pre, hx.d_pre, h.deg_map hx]

theorem quotMap (h : W.Isom A B f) (hx : W.Reg A X) (e : f.map X = Y) :
    W.Isom (W.post A X) (W.post B Y) (f.quotMap X Y) := by
  subst Y
  have hy := h.reg_map hx
  apply (h.toIntegral.quotMap hx hy le_rfl).isom
    (h.iso.quotMap (by rw [h.on.src]; exact hx.le) rfl)
  rw [hy.d_post, hx.d_post, h.deg_map hx, h.d]

end Isom
namespace Below
variable (h : W.Below A B) (hx : W.Reg A X)
include h hx
theorem eta_preMap_incl :
    W.η.arr (W.preMap (W.incl A B) X X) = (W.η.ob (W.pre A X)).id := by
  rw [W.eta_preMap (W.incl_bundle_on ..) hx (h.reg_iff.mp hx)
      (by rw [h.eta_incl, Ob.map_id]; exact inf_le_left),
    h.eta_incl, Arr.subMap_id, hx.eta_pre]

theorem pre : W.Below (W.pre A X) (W.pre B X) :=
  W.below hx.bundle_pre (h.reg_iff.mp hx).bundle_pre
    (by wt) (h.eta_preMap_incl hx)

theorem eta_postMap_incl :
    W.η.arr (W.postMap (W.incl A B) X X) = (W.η.ob (W.post A X)).id := by
  rw [W.eta_postMap (W.incl_bundle_on ..) hx (h.reg_iff.mp hx)
      (by rw [h.eta_incl, Ob.map_id]; exact inf_le_left),
    h.eta_incl, Arr.quotMap_id, hx.eta_post]

theorem post : W.Below (W.post A X) (W.post B X) :=
  W.below hx.bundle_post (h.reg_iff.mp hx).bundle_post
    (by wt) (h.eta_postMap_incl hx)

theorem deg_diff_le :
    W.deg B X - W.deg A X ≤ W.d B - W.d A := by
  have := (h.post hx).d_le
  rw [hx.d_post, (h.reg_iff.mp hx).d_post] at this
  rw [sub_le_sub_iff, add_comm]
  exact sub_le_sub_iff.mp this

end Below
end Conjectures.Bsd.SeedC03.Coh

/-! ### Source: `C03/Coh/Domain.lean` -/

set_option maxHeartbeats 60000
namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W : Coh} [W.Strict] {A B C D : W.C.Ob} {p q : W.G.Arr}
variable {X Y : W.G.Cut} {f g : W.C.Arr}
theorem pair_im_le_graph {S : Sheet} {L M N : S.Ob} {p f g : S.Arr}
    (hp : Conjectures.Bsd.SeedC03.Sheet.Arr.On (p) (M) (N)) (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (L) (M)) (hg : Conjectures.Bsd.SeedC03.Sheet.Arr.On (g) (L) (N)) :
    (f.pair g).im ≤ p.graph ↔ p ⊚ f = g := by
  constructor
  · intro h
    refine Arr.ext (by rw [Arr.src_comp, hf.src, hg.src])
      (by rw [Arr.tgt_comp, hp.tgt, hg.tgt]) fun x => ?_
    have hx := h ((f.pair g).apply_mem_im x)
    rwa [hf.pair_apply hg, hp.zip_mem_graph (hg.apply_mem x)] at hx
  · rintro rfl
    rw [Arr.graph, hp.src]
    have le := Arr.im_comp_le_im (M.id.pair p) f
    rw [Arr.pair_comp hp.src.symm f, Arr.id_comp hf.tgt] at le
    exact le

namespace Below
variable (b : W.Below C A) (i : W.Integral C B p)
include b i
omit [W.Strict] in
theorem on_extension : Conjectures.Bsd.SeedC03.Sheet.Arr.On (p) (W.η.ob A) (W.η.ob B) := by
  rw [← b.eta]; exact i.on

theorem eta_im_pair :
    W.η.cut ((W.incl C A).pair (W.lift C B p)).im = p.graph := by
  rw [W.η.cut_imT, W.η.arr_pairT, b.eta_incl, i.eta_lift, Arr.graph, i.on.src]

theorem rational : W.Rational A B p :=
  ⟨b.right, i.right, b.on_extension i,
    (b.right.plus i.right).reg_of_eq
      (by simpa using
        Arr.im_le_full ((W.incl C A).pair (W.lift C B p)))
      (b.eta_im_pair i)⟩

theorem pole_le : W.pole A B p ≤ W.d A - W.d C := by
  rw [pole]
  apply sub_le_sub_left
  have m := b.mono_incl.pair_left (W.lift C B p)
  rw [← W.d_im (by simp [Arr.src_pair]) m]
  exact W.charge_le_deg
    (by simpa using
      Arr.im_le_full ((W.incl C A).pair (W.lift C B p)))
    (b.eta_im_pair i)

end Below
theorem Integral.rational (h : W.Integral A B p) : W.Rational A B p :=
  h.left.below.rational h

namespace Rational
variable (h : W.Rational A B p)
include h
theorem fullCut_fst :
    W.FullCut A ((A.fst B).map (W.sat (A ⊞ B) p.graph)) := by
  have on := h.on
  refine ⟨h.left,
    by rw [← Ob.tgt_fst A B]; exact Arr.map_le_full _ _, ?_⟩
  rw [h.graph.eta_map_sat (Ob.src_fst A B), W.η.arr_fstT, Arr.graph,
    on.src, ← Arr.im_comp,
    Arr.fst_comp_pair (X := W.η.ob A) (Y := W.η.ob B) rfl on.tgt, Ob.im_id]

theorem below : W.Below (W.domain A B p) A :=
  h.fullCut_fst.below

theorem im_domain :
    (W.incl (W.domain A B p) A).im = (A.fst B).map (W.sat (A ⊞ B) p.graph) :=
  h.fullCut_fst.im_incl

/-- Characterize arrows landing in the saturation. -/
theorem pair_le (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (C) (A)) (hg : Conjectures.Bsd.SeedC03.Sheet.Arr.On (g) (C) (B)) :
    (f.pair g).im ≤ W.sat (A ⊞ B) p.graph ↔ p ⊚ W.η.arr f = W.η.arr g := by
  rw [h.graph.le_sat_iff
      (by simpa [hf.tgt, hg.tgt] using Arr.im_le_full (f.pair g)),
    W.η.cut_imT, W.η.arr_pairT,
    pair_im_le_graph h.on (W.η.arr_on hf) (W.η.arr_on hg)]

theorem im_fst_inc :
    (A.fst B ⊚ W.inc (A ⊞ B) p.graph).im = (W.incl (W.domain A B p) A).im := by
  rw [Arr.im_comp, h.graph.im_inc, h.im_domain]

theorem mono_fst_inc : (A.fst B ⊚ W.inc (A ⊞ B) p.graph).Mono := by
  apply h.graph.bundle_pre.mono
    (by rw [Arr.src_comp, W.src_inc])
  apply Arr.mono_of_le
  rw [← Arr.len_im, ← W.η.cut_imT, h.im_fst_inc, h.below.fullCut.eta, Ob.len_full,
    W.η.src_arr, Arr.src_comp, W.src_inc, W.rk_eta, h.graph.r_pre, Arr.len_graph, h.on.src]

theorem pole_eq : W.pole A B p = W.d A - W.d (W.domain A B p) := by
  rw [pole, ← h.graph.d_pre]
  apply congrArg (W.d A - ·)
  rw [← W.d_im (by rw [Arr.src_comp, W.src_inc]) h.mono_fst_inc,
    h.im_fst_inc, h.below.charge_im]

/-- Pulling an integral test into the domain is equivalent to
integrality of the composite. -/

theorem integral_comp_iff (i : W.Integral C A q) :
    W.Integral C B (p ⊚ q) ↔ W.Integral C (W.domain A B p) q := by
  rw [h.below.integral_iff i]
  constructor
  · intro j
    have k := (h.pair_le (W.lift_on C A q) (W.lift_on C B (p ⊚ q))).mpr
      (by rw [i.eta_lift, j.eta_lift])
    have le := (A.fst B).map_mono k
    rw [← Arr.im_comp, Arr.fst_comp_pair (X := A) (Y := B)
      (W.tgt_lift C A q) (W.tgt_lift C B (p ⊚ q)), ← h.im_domain] at le
    exact le
  · intro le
    rw [← h.im_fst_inc] at le
    obtain ⟨s,on,sq⟩ := (Arr.exists_comp_eq_iff h.mono_fst_inc
      (by rw [W.tgt_lift, Arr.tgt_comp, Ob.tgt_fst])).mpr le
    let y := W.inc (A ⊞ B) p.graph ⊚ s
    have hy : Conjectures.Bsd.SeedC03.Sheet.Arr.On (y) (C) (A ⊞ B) :=
      ⟨by unfold y; rw [Arr.src_comp, on.src, W.src_lift],
       by unfold y; rw [Arr.tgt_comp, W.tgt_inc]⟩
    have k : A.fst B ⊚ y = W.lift C A q := sq
    apply W.integral i.left h.right (i := A.snd B ⊚ y)
      ⟨by rw [Arr.src_comp, hy.src], by rw [Arr.tgt_comp, Ob.tgt_snd]⟩
    symm
    rw [← i.eta_lift, ← k]
    apply (h.pair_le (C := C)
      ⟨by rw [Arr.src_comp, hy.src], by rw [Arr.tgt_comp, Ob.tgt_fst]⟩
      ⟨by rw [Arr.src_comp, hy.src], by rw [Arr.tgt_comp, Ob.tgt_snd]⟩).mp
    rw [Arr.pair_eta hy.tgt, ← h.graph.im_inc]
    exact Arr.im_comp_le_im ..

theorem integral : W.Integral (W.domain A B p) B p := by
  have on := h.on
  have := (h.integral_comp_iff h.below.toIntegral).mpr (W.integral_id h.below.left)
  rwa [h.below.eta, Arr.comp_id on.src] at this

theorem integral_iff (b : W.Below C A) :
    W.Integral C B p ↔ W.Below C (W.domain A B p) := by
  have on := h.on
  have k := h.integral_comp_iff b.toIntegral
  rw [Arr.comp_id (on.src.trans b.eta.symm)] at k
  exact k.trans ⟨Below.mk, Below.toIntegral⟩

theorem pole_nonneg : 0 ≤ W.pole A B p := by
  rw [h.pole_eq]
  exact sub_nonneg.mpr h.below.d_le

theorem pole_le_iff : W.pole A B p ≤ 0 ↔ W.Integral A B p := by
  rw [h.pole_eq, sub_nonpos, h.integral_iff h.left.below]
  refine ⟨fun le => ?_, Below.d_le⟩
  rw [h.below.eq_of_d le]
  exact h.left.below

theorem pole_zero_iff : W.pole A B p = 0 ↔ W.Integral A B p :=
  ⟨fun e => h.pole_le_iff.mp e.le,
    fun i => le_antisymm (h.pole_le_iff.mpr i) h.pole_nonneg⟩

theorem sat_graph :
    W.sat (A ⊞ B) p.graph =
      ((W.incl (W.domain A B p) A).pair (W.lift (W.domain A B p) B p)).im := by
  refine W.sat_eq_of_le ?_ (h.below.eta_im_pair h.integral) ?_
  · simpa using Arr.im_le_full
      ((W.incl (W.domain A B p) A).pair (W.lift (W.domain A B p) B p))
  have eq := h.pole_eq
  rw [pole, sub_right_inj] at eq
  rw [eq]
  exact (W.d_im (by simp [Arr.src_pair])
    (h.below.mono_incl.pair_left _)).ge

end Rational
theorem Integral.domain_eq (i : W.Integral A B p) : W.domain A B p = A :=
  i.rational.below.antisymm ((i.rational.integral_iff i.left.below).mp i)

namespace Below
variable (b : W.Below C A) (i : W.Integral C B p)
include b i
theorem below_domain : W.Below C (W.domain A B p) :=
  ((b.rational i).integral_iff b).mp i

theorem domain_eq_iff :
    W.domain A B p = C ↔ W.d A - W.d C ≤ W.pole A B p := by
  rw [(b.rational i).pole_eq, sub_le_sub_iff_left]
  exact ⟨fun e => (congrArg _ e).le, fun l => ((b.below_domain i).eq_of_d l).symm⟩

theorem domain_eq (s : W.Saturated (A ⊞ B) ((W.incl C A).pair (W.lift C B p)).im) :
    W.domain A B p = C := by
  rw [b.domain_eq_iff i, pole, s.deg_eq (b.eta_im_pair i),
    W.d_im (A := C) (by simp) (b.mono_incl.pair_left _)]

end Below
theorem rational_iff :
    W.Rational A B p ↔ ∃ C, W.Below C A ∧ W.Integral C B p :=
  ⟨fun h => ⟨_, h.below, h.integral⟩, fun ⟨_, b, i⟩ => b.rational i⟩

/-! ## Precomposition, composition, and pole bound -/

namespace Rational
variable (h : W.Rational A B p)
include h
section
variable (i : W.Integral C A q)
include i
theorem integral_comap_iff (d : W.Below D C) :
    W.Integral D B (p ⊚ q) ↔
      (W.incl D C).im ≤ (W.lift C A q).comap (W.incl (W.domain A B p) A).im := by
  rw [h.integral_comp_iff (i.shrink d), d.integral_between h.below i,
    Arr.map_le_iff_le_comap (by rw [W.src_lift]; exact Below.im_le D C)]

theorem precomp : W.Rational C B (p ⊚ q) := by
  have k := h.below.fullCut.comap i.left (W.lift_on _ _ q)
  apply k.below.rational
  rw [h.integral_comap_iff i k.below, k.im_incl]

theorem im_domain_precomp :
    (W.incl (W.domain C B (p ⊚ q)) C).im =
      (W.lift C A q).comap (W.incl (W.domain A B p) A).im := by
  have k := h.below.fullCut.comap i.left (W.lift_on _ _ q)
  have g := h.precomp i
  apply le_antisymm ((h.integral_comap_iff i g.below).mp g.integral)
  rw [← k.im_incl, ← k.below.below_iff g.below, ← g.integral_iff k.below,
    h.integral_comap_iff i k.below, k.im_incl]

theorem pole_precomp :
    W.pole C B (p ⊚ q) = W.charge.gap (W.lift C A q).im (W.incl (W.domain A B p) A).im := by
  have g := h.precomp i
  rw [g.pole_eq, ← Arr.map_full (W.src_lift C A q),
    W.charge.gap_map (W.lift C A q)
      (by rw [W.src_lift]) (W.incl (W.domain A B p) A).im,
    ← h.im_domain_precomp i, Charge.gap, inf_eq_right.mpr (Below.im_le ..),
    W.charge_full, g.below.charge_im]

theorem pole_precomp_le : W.pole C B (p ⊚ q) ≤ W.pole A B p := by
  rw [h.pole_precomp i, h.pole_eq]
  have le := W.gap_le_gap_left (Z := (W.lift C A q).im)
    (le_refl A.full) h.below.fullCut.le
    (by rw [h.below.fullCut.eta, W.η.cut_fullT])
    (by simpa using Arr.im_le_full (W.lift C A q))
  apply le.trans
  rw [Charge.gap, inf_eq_right.mpr h.below.fullCut.le, W.charge_full, h.below.charge_im]

end
/-- Enlarge source. -/
theorem extend (b : W.Below A C) : W.Rational C B p :=
  (h.below.trans b).rational h.integral

theorem pole_extend (b : W.Below A C) :
    W.pole C B p ≤ W.pole A B p + (W.d C - W.d A) := by
  rw [h.pole_eq, add_comm, sub_add_sub_cancel]
  exact (h.below.trans b).pole_le h.integral

theorem comp (k : W.Rational C A q) : W.Rational C B (p ⊚ q) :=
  (h.precomp k.integral).extend k.below

theorem pole_comp (k : W.Rational C A q) :
    W.pole C B (p ⊚ q) ≤ W.pole A B p + W.pole C A q := by
  rw [k.pole_eq]
  exact ((h.precomp k.integral).pole_extend k.below).trans
    (add_le_add (h.pole_precomp_le k.integral) le_rfl)

theorem shrink (b : W.Below C A) : W.Rational C B p := by
  have := h.precomp b.toIntegral
  rwa [Arr.comp_id (h.on.src.trans b.eta.symm)] at this

theorem neg : W.Rational A B (-p) :=
  h.below.rational h.integral.neg

private theorem pole_neg_le : W.pole A B (-p) ≤ W.pole A B p :=
  h.pole_eq.symm ▸ h.below.pole_le h.integral.neg

theorem pole_neg : W.pole A B (-p) = W.pole A B p := by
  have e : - -p = p := Arr.ext (by simp) (by simp) fun x => by simp
  exact le_antisymm h.pole_neg_le (by simpa only [e] using h.neg.pole_neg_le)

theorem add_integral (k : W.Integral A B q) : W.Rational A B (p + q) :=
  h.below.rational (h.integral.add (k.shrink h.below))

theorem add (k : W.Rational A B q) : W.Rational A B (p + q) :=
  ((h.shrink k.below).add_integral k.integral).extend k.below

theorem sub (k : W.Rational A B q) : W.Rational A B (p - q) :=
  h.add k.neg

end Rational
end Conjectures.Bsd.SeedC03.Coh

/-! ### Source: `C03/Coh/Rational.lean` -/

set_option maxHeartbeats 60000
namespace Conjectures.Bsd.SeedC03.Coh
open Sheet
variable {W : Coh} [W.Strict] {A B C D : W.C.Ob} {f g : W.G.Arr} {X Y : W.G.Cut}
omit [W.Strict] in
theorem Integral.map_supermod (h : W.Integral A B f) (x : W.Reg A X) (y : W.Reg B Y) :
    W.deg A X + W.deg B Y ≤
      W.deg A (X ⊓ f.comap Y) + W.deg B (Y ⊔ f.map X) := by
  rw [← h.eta_lift]
  exact W.map_supermod (W.lift_on ..) x y

namespace Rational
variable (h : W.Rational A B f)
include h
theorem inv (i : f.Iso) : W.Rational B A f.inv := by
  have on := h.on
  refine ⟨h.right, h.left,
    ⟨by rw [Arr.src_inv, on.tgt], by rw [Arr.tgt_inv, on.src]⟩, ?_⟩
  rw [← on.map_plusSwap_graph i]
  exact (plusSwap' h.left h.right).reg_map h.graph

theorem deg_graph_inv (i : f.Iso) :
    W.deg (B ⊞ A) f.inv.graph = W.deg (A ⊞ B) f.graph := by
  rw [← h.on.map_plusSwap_graph i, (plusSwap' h.left h.right).deg_map h.graph]

theorem pole_inv (i : f.Iso) :
    W.pole B A f.inv = W.pole A B f + (W.d B - W.d A) := by
  rw [pole, pole, h.deg_graph_inv i]
  ring

theorem reg_map (x : W.Reg A X) : W.Reg B (f.map X) :=
  h.integral.reg_map (h.below.reg_iff.mpr x)

theorem reg_comap (y : W.Reg B Y) : W.Reg A (f.comap Y) :=
  h.below.reg_iff.mp (h.integral.reg_comap y)

theorem reg_im : W.Reg B f.im := by
  rw [← Arr.map_full h.on.src]
  exact h.reg_map h.left.reg_full

theorem reg_ker : W.Reg A f.ker :=
  h.reg_comap h.right.reg_bot

theorem map_supermod (x : W.Reg A X) (y : W.Reg B Y) :
    W.deg A X + W.deg B Y ≤
      W.deg A (X ⊓ f.comap Y) + W.deg B (Y ⊔ f.map X) + W.pole A B f := by
  have x' := h.below.reg_iff.mpr x
  rw [h.pole_eq]
  linarith [h.integral.map_supermod x' y, h.below.deg_diff_le x',
    h.below.deg_le (x'.inf (h.integral.reg_comap y))]

theorem le_deg_map (m : f.Mono) (x : W.Reg A X) :
    W.deg A X ≤ W.deg B (f.map X) + W.pole A B f := by
  have x' := h.below.reg_iff.mpr x
  rw [h.pole_eq]
  linarith [h.below.deg_diff_le x', h.integral.le_deg_map m x']

theorem deg_ker_im :
    W.d A ≤ W.deg A f.ker + W.deg B f.im + W.pole A B f := by
  have := h.map_supermod h.left.reg_full h.right.reg_bot
  rwa [W.deg_full, h.right.deg_bot, add_zero, bot_sup_eq, Arr.map_full h.on.src,
    ← Arr.ker, inf_eq_right.mpr h.reg_ker.le] at this

theorem d_le (i : f.Iso) : W.d A ≤ W.d B + W.pole A B f := by
  linarith [(h.inv i).pole_nonneg, h.pole_inv i]

/-! ## Subquotients -/

section
variable (x : W.Reg A X) (y : W.Reg B Y) (le : f.map X ≤ Y)
include x y le
theorem subMap : W.Rational (W.pre A X) (W.pre B Y) (f.subMap X Y) :=
  (h.below.pre (h.below.reg_iff.mpr x)).rational
    (h.integral.subMap (h.below.reg_iff.mpr x) y le)

theorem quotMap : W.Rational (W.post A X) (W.post B Y) (f.quotMap X Y) :=
  (h.below.post (h.below.reg_iff.mpr x)).rational
    (h.integral.quotMap (h.below.reg_iff.mpr x) y le)

end
section
variable (k : W.Rational C D g)
include k
theorem plus : W.Rational (A ⊞ C) (B ⊞ D) (f ⊞ g) :=
  (h.below.plus k.below).rational (h.integral.plus k.integral)

end
theorem pair (k : W.Rational A D g) : W.Rational A (B ⊞ D) (f.pair g) := by
  have hf := h.on
  have hg := k.on
  have i := W.integral_id h.left
  have r := (h.plus k).precomp (i.pair i)
  rwa [Arr.plus_pair (by rw [Ob.tgt_id]; exact hf.src.symm)
      (by rw [Ob.tgt_id]; exact hg.src.symm),
    Arr.comp_id hf.src, Arr.comp_id hg.src] at r

theorem copair (k : W.Rational C B g) : W.Rational (A ⊞ C) B (f.copair g) :=
  (h.below.plus k.below).rational (h.integral.copair k.integral)

theorem cancel_epi (e : f.Epi) (hs : g.src = W.η.ob B) :
    W.Rational A C (g ⊚ f) ↔ W.Rational B C g := by
  refine ⟨fun r => ⟨h.right,r.right,⟨hs,r.on.tgt⟩,?_⟩,fun k => k.comp h⟩
  have k := (h.pair r).reg_im
  have hf := h.on
  rw [Arr.graph, hs,
    ← Arr.map_full (show ((W.η.ob B).id.pair g).src = W.η.ob B from rfl),
    ← hf.tgt, ← e.im,
    ← Arr.im_comp, hf.tgt,
    Arr.pair_comp (show ((W.η.ob B).id).src = g.src from hs.symm) f,
    Arr.id_comp hf.tgt]
  exact k

end Rational
end Conjectures.Bsd.SeedC03.Coh

/-! ### Source: `C03/Coh/Codomain.lean` -/

set_option maxHeartbeats 60000
namespace Conjectures.Bsd.SeedC03.Coh
open Sheet
variable (W : Coh)
/-- Quotient form, for an epi with rational kernel. -/
def pushForm (A : W.C.Ob) (f : W.G.Arr) : W.C.Ob :=
  W.transport (W.post A f.ker) (f.outOf ((W.η.ob A).proj f.ker))

/-- Closure of B and f(A). -/
def codomain (A B : W.C.Ob) (f : W.G.Arr) : W.C.Ob :=
  W.pushForm (A ⊞ B) (f.copair (W.η.ob B).id)

variable [W.Strict] {A B C : W.C.Ob} {f g : W.G.Arr}
section
variable (s : f.src = W.η.ob A) (e : f.Epi) (k : W.Reg A f.ker)
include s e k
theorem isom_post_pushForm :
    W.Isom (W.post A f.ker) (W.pushForm A f) (f.outOf ((W.η.ob A).proj f.ker)) :=
  W.transport_isom k.bundle_post (by rw [Arr.src_outOf, Ob.tgt_proj, k.eta_post])
    (Arr.iso_outOf e (Ob.epi_proj _ _)
      (by rw [Ob.src_proj]; exact s)
      (by rw [Ob.ker_proj (by rw [← s]; exact Arr.ker_le_full f)]))

theorem d_pushForm :
    W.d (W.pushForm A f) = W.d A - W.deg A f.ker := by
  rw [← (W.isom_post_pushForm s e k).d, k.d_post]

private theorem pushForm_spec :
    W.Integral A (W.pushForm A f) f ∧ (W.lift A (W.pushForm A f) f).Epi := by
  let p := (W.η.ob A).proj f.ker
  have eq : f.outOf p ⊚ p = f :=
    Arr.outOf_comp (Ob.epi_proj _ _)
      (by unfold p; rw [Ob.src_proj]; exact s)
      (by unfold p
          rw [Ob.ker_proj (by rw [← s]; exact Arr.ker_le_full f)])
  unfold p at eq
  have i := W.isom_post_pushForm s e k
  have I := i.toIntegral
  refine ⟨?_, ?_⟩
  · simpa only [eq] using I.comp k.integral_proj
  · have L := I.lift_comp k.integral_proj
    rw [eq, k.lift_proj] at L
    rw [L]
    exact i.iso_lift.epi.comp (W.epi_proj A f.ker)
      (by rw [W.tgt_proj, W.src_lift])

theorem integral_pushForm : W.Integral A (W.pushForm A f) f :=
  (W.pushForm_spec s e k).1

theorem epi_pushForm : (W.lift A (W.pushForm A f) f).Epi :=
  (W.pushForm_spec s e k).2

end
variable {W}
omit [W.Strict] in
theorem Integral.cancel_epi (i : W.Integral A B f) (e : (W.lift A B f).Epi)
    (s : g.src = W.η.ob B) :
    W.Integral A C (g ⊚ f) ↔ W.Integral B C g := by
  rw [← i.eta_lift]
  exact W.integral_cancel_epi i.left i.right (W.lift_on ..) e s

omit [W.Strict] in
theorem Integral.below_of_epi (i : W.Integral A B f) (e : (W.lift A B f).Epi)
    (j : W.Integral A C f) : W.Below B C := by
  constructor
  rw [← i.cancel_epi e (show ((W.η.ob B).id).src = W.η.ob B from rfl),
    Arr.id_comp i.on.tgt]
  exact j

private theorem ker_copair_id {S : Sheet} (f : S.Arr) :
    (f.copair f.tgt.id).ker = (-f).graph := by
  -- Missing: seed `Arr.mem_graph` form differs from source
  -- `Cat/Graph.lean`; original rw proof does not apply.
  sorry

namespace Rational
variable (h : W.Rational A B f)
include h
omit [W.Strict] in
private theorem epi_copair_id : (f.copair (W.η.ob B).id).Epi :=
  Arr.Epi.copair_right (Ob.epi_id _) h.on.tgt

theorem integral_copair :
    W.Integral (A ⊞ B) (W.codomain A B f) (f.copair (W.η.ob B).id) :=
  have k := h.copair (W.integral_id h.right).rational
  W.integral_pushForm k.on.src h.epi_copair_id k.reg_ker

theorem epi_copair :
    (W.lift (A ⊞ B) (W.codomain A B f) (f.copair (W.η.ob B).id)).Epi :=
  have k := h.copair (W.integral_id h.right).rational
  W.epi_pushForm k.on.src h.epi_copair_id k.reg_ker

theorem d_codomain : W.d (W.codomain A B f) = W.d B + W.pole A B f := by
  have k := h.copair (W.integral_id h.right).rational
  rw [codomain, W.d_pushForm k.on.src h.epi_copair_id k.reg_ker,
    ← h.on.tgt, ker_copair_id, W.d_plus, ← h.pole_neg, pole]
  ring

theorem integral_codomain : W.Integral A (W.codomain A B f) f := by
  have hf := h.on
  have i := h.integral_copair.comp (W.integral_inl h.left h.right)
  rw [Arr.copair_inl (X := W.η.ob A) (Y := W.η.ob B) hf.src rfl] at i
  exact i

theorem below_codomain : W.Below B (W.codomain A B f) := by
  have hf := h.on
  have i := h.integral_copair.comp (W.integral_inr h.left h.right)
  rw [Arr.copair_inr (X := W.η.ob A) (Y := W.η.ob B) hf.src rfl hf.tgt] at i
  exact ⟨i⟩

theorem epi_lift_copair :
    ((W.lift A (W.codomain A B f) f).copair (W.incl B (W.codomain A B f))).Epi := by
  rw [incl, ← h.integral_codomain.lift_copair h.below_codomain.toIntegral]
  exact h.epi_copair

/-- Universal property, dual to integral_comp_iff. -/
theorem integral_postcomp_iff (j : W.Integral B C g) :
    W.Integral A C (g ⊚ f) ↔ W.Integral (W.codomain A B f) C g := by
  refine ⟨fun i => ?_, fun k => k.comp h.integral_codomain⟩
  have hf := h.on
  have hg := j.on
  rw [← h.integral_copair.cancel_epi h.epi_copair (hg.src.trans h.below_codomain.eta),
    Arr.comp_copair _ hf.tgt, Arr.comp_id hg.src]
  exact i.copair j

theorem integral_codomain_iff (k : W.Below B C) :
    W.Integral A C f ↔ W.Below (W.codomain A B f) C :=
  ⟨fun i => h.integral_copair.below_of_epi h.epi_copair (i.copair k.toIntegral),
   h.integral_codomain.grow⟩

end Rational
theorem Integral.codomain_eq (i : W.Integral A B f) : W.codomain A B f = B :=
  ((i.rational.integral_codomain_iff i.right.below).mp i).antisymm
    i.rational.below_codomain

end Conjectures.Bsd.SeedC03.Coh

/-! ### Source: `C03/Coh/{IntMul,RatMul}.lean` (missing extraction) -/

namespace Conjectures.Bsd.SeedC03.Coh
open Sheet
variable {W : Coh} [W.Strict] {A B C D : W.C.Ob} {f g : W.G.Arr}

namespace Integral
private theorem mul_both (h : W.Integral A B f) (k : W.Integral C D g) :
    W.Integral (A * C) (B * D) (f * g) ∧
      W.lift (A * C) (B * D) (f * g) =
        (W.lift A B f) * (W.lift C D g) := by
  apply W.integral_and_lift (h.left.mul k.left) (h.right.mul k.right)
    ⟨by simp, by simp⟩
  rw [W.η.arr_mulT, h.eta_lift, k.eta_lift]

theorem mul (h : W.Integral A B f) (k : W.Integral C D g) :
    W.Integral (A * C) (B * D) (f * g) :=
  (mul_both h k).1

theorem lift_mul (h : W.Integral A B f) (k : W.Integral C D g) :
    W.lift (A * C) (B * D) (f * g) =
      (W.lift A B f) * (W.lift C D g) :=
  (mul_both h k).2
end Integral

theorem Below.mul (h : W.Below A B) (k : W.Below C D) :
    W.Below (A * C) (B * D) := by
  refine ⟨?_⟩
  rw [W.η.ob_mulT, Ob.id_mul]
  exact h.toIntegral.mul k.toIntegral

theorem Below.incl_mul (h : W.Below A B) (k : W.Below C D) :
    W.incl (A * C) (B * D) = W.incl A B * W.incl C D := by
  rw [incl, W.η.ob_mulT, Ob.id_mul]
  exact h.toIntegral.lift_mul k.toIntegral

/-- Missing: source `Coh/IntMul.lean` tag API (needs
`bundle_tag`/`isom_enter`, not in seed). -/
theorem Bundle.tag (h : W.Bundle A) (r : ℝ) :
    W.Bundle (A.tag r) := by sorry
theorem Below.tag (h : W.Below A B) (r : ℝ) :
    W.Below (A.tag r) (B.tag r) := by sorry

namespace Rational
variable (h : W.Rational A B f)
include h

theorem mul (k : W.Rational C D g) : W.Rational (A * C) (B * D) (f * g) :=
  (h.below.mul k.below).rational (h.integral.mul k.integral)

/-- Missing: source `Coh/RatMul.lean` (needs `plusMul_pair` API). -/
theorem domain_mul_id (c : W.Bundle C) :
    W.domain (A * C) (B * C) (f * (W.η.ob C).id) = W.domain A B f * C := by
  sorry
theorem domain_id_mul (c : W.Bundle C) :
    W.domain (C * A) (C * B) ((W.η.ob C).id * f) = C * W.domain A B f := by
  sorry

theorem pole_mul_id (c : W.Bundle C) :
    W.pole (A * C) (B * C) (f * (W.η.ob C).id) = W.pole A B f * W.r C := by
  rw [(h.mul (W.integral_id c).rational).pole_eq, h.domain_mul_id c,
    h.pole_eq, W.d_mul h.left, W.d_mul h.below.left, h.below.r]
  ring

theorem pole_id_mul (c : W.Bundle C) :
    W.pole (C * A) (C * B) ((W.η.ob C).id * f) = W.r C * W.pole A B f := by
  rw [((W.integral_id c).rational.mul h).pole_eq, h.domain_id_mul c,
    h.pole_eq, W.d_mul c, W.d_mul c, h.below.r]
  ring
end Rational
end Conjectures.Bsd.SeedC03.Coh

/-! ### Source: `C03/Coh/Forms.lean` -/

set_option maxHeartbeats 60000
namespace Conjectures.Bsd.SeedC03.Coh
open Sheet
variable {W : Coh} {A B C D : W.C.Ob} {X : W.G.Cut} {f : W.G.Arr}
variable [W.Strict]
private theorem inv_id {S : Sheet} [S.Ab] (Z : S.Ob) : Z.id.inv = Z.id :=
  Z.iso_id.inv_eq_of_left rfl (Arr.comp_id rfl)

namespace Comm
variable (h : W.Comm A B)
include h
theorem symm : W.Comm B A := by
  have k := h.inv (by wt)
  rw [inv_id, h.eta] at k
  exact ⟨k⟩

theorem trans (k : W.Comm B C) : W.Comm A C := by
  have r := k.toRational.comp h.toRational
  rw [Arr.id_comp h.on.tgt] at r
  exact ⟨r⟩

theorem gap_zero_iff : W.formGap A B = 0 ↔ W.Below A B :=
  h.pole_zero_iff.trans ⟨Below.mk,Below.toIntegral⟩

theorem gap_triangle (k : W.Comm B C) :
    W.formGap A C ≤ W.formGap A B + W.formGap B C := by
  have le := k.pole_comp h.toRational
  rw [Arr.id_comp h.on.tgt, add_comm] at le
  exact le

theorem gap_symm :
    W.formGap B A = W.formGap A B + (W.d B - W.d A) := by
  rw [formGap, formGap, ← h.pole_inv (by wt), inv_id, h.eta]

end Comm
theorem Below.formGap (h : W.Below A B) : W.formGap A B = 0 := h.comm.gap_zero_iff.mpr h

theorem Below.formGap_symm (h : W.Below A B) : W.formGap B A = W.d B - W.d A := by
  rw [h.comm.gap_symm,h.formGap,zero_add]

theorem Below.formDist (h : W.Below A B) : W.formDist A B = W.d B - W.d A := by
  rw [Coh.formDist,h.formGap,h.formGap_symm,zero_add]

theorem Below.comm_left (h : W.Below A C) (k : W.Below B C) : W.Comm A B :=
  h.comm.trans k.comm.symm

theorem Below.comm_right (h : W.Below C A) (k : W.Below C B) : W.Comm A B :=
  h.comm.symm.trans k.comm

/-! ## Meets and joins -/

namespace Comm
variable (h : W.Comm A B)
include h
private theorem glb :
    let M := W.domain A B (W.η.ob A).id
    W.Below M A ∧ W.Below M B ∧ (∀ D, W.Below D A → W.Below D B → W.Below D M) := by
  have b := h.toRational.below
  refine ⟨b, ⟨?_⟩, fun D d e => (h.integral_iff d).mp ?_⟩
  · rw [b.eta]
    exact h.toRational.integral
  · rw [← d.eta]
    exact e.toIntegral

private theorem lub :
    let M := W.codomain A B (W.η.ob A).id
    W.Below A M ∧ W.Below B M ∧ (∀ D, W.Below A D → W.Below B D → W.Below M D) :=
  ⟨⟨h.integral_codomain⟩, h.below_codomain, fun _ d e =>
    (h.integral_codomain_iff e).mp d.toIntegral⟩

private theorem meet_spec :
    W.Below (W.meet A B) A ∧ W.Below (W.meet A B) B ∧
      (∀ D, W.Below D A → W.Below D B → W.Below D (W.meet A B)) :=
  Classical.epsilon_spec (p := fun M =>
    W.Below M A ∧ W.Below M B ∧ (∀ D, W.Below D A → W.Below D B → W.Below D M)) ⟨_,h.glb⟩

private theorem join_spec :
    W.Below A (W.join A B) ∧ W.Below B (W.join A B) ∧
      (∀ D, W.Below A D → W.Below B D → W.Below (W.join A B) D) :=
  Classical.epsilon_spec (p := fun M =>
    W.Below A M ∧ W.Below B M ∧ (∀ D, W.Below A D → W.Below B D → W.Below M D)) ⟨_,h.lub⟩

theorem meet_left : W.Below (W.meet A B) A := h.meet_spec.1

theorem meet_right : W.Below (W.meet A B) B := h.meet_spec.2.1

theorem join_left : W.Below A (W.join A B) := h.join_spec.1

theorem join_right : W.Below B (W.join A B) := h.join_spec.2.1

end Comm
theorem Below.meet (h : W.Below C A) (k : W.Below C B) : W.Below C (W.meet A B) :=
  (h.comm_right k).meet_spec.2.2 _ h k

theorem Below.join (h : W.Below A C) (k : W.Below B C) : W.Below (W.join A B) C :=
  (h.comm_left k).join_spec.2.2 _ h k

namespace Comm
variable (h : W.Comm A B)
include h
theorem below_meet : W.Below C (W.meet A B) ↔ W.Below C A ∧ W.Below C B :=
  ⟨fun x => ⟨x.trans h.meet_left, x.trans h.meet_right⟩, fun x => x.1.meet x.2⟩

theorem meet_comm : W.meet A B = W.meet B A :=
  (h.meet_right.meet h.meet_left).antisymm (h.symm.meet_right.meet h.symm.meet_left)

theorem join_comm : W.join A B = W.join B A :=
  (h.symm.join_right.join h.symm.join_left).antisymm (h.join_right.join h.join_left)

theorem domain_eq : W.domain A B (W.η.ob A).id = W.meet A B :=
  (h.glb.1.meet h.glb.2.1).antisymm (h.glb.2.2 _ h.meet_left h.meet_right)

theorem codomain_eq : W.codomain A B (W.η.ob A).id = W.join A B :=
  (h.lub.2.2 _ h.join_left h.join_right).antisymm (h.lub.1.join h.lub.2.1)

theorem gap_meet : W.formGap A B = W.d A - W.d (W.meet A B) := by
  rw [formGap,h.pole_eq,h.domain_eq]

theorem gap_join : W.formGap A B = W.d (W.join A B) - W.d B := by
  rw [formGap, ← h.codomain_eq, h.d_codomain, add_sub_cancel_left]

theorem d_meet : W.d (W.meet A B) = W.d A - W.formGap A B := by
  rw [h.gap_meet, sub_sub_cancel]

theorem d_join : W.d (W.join A B) = W.d B + W.formGap A B := by
  rw [h.gap_join, add_sub_cancel]

theorem valuation : W.d (W.join A B) + W.d (W.meet A B) = W.d A + W.d B := by
  rw [h.d_join, h.d_meet]; ring

theorem dist_eq : W.formDist A B = W.d (W.join A B) - W.d (W.meet A B) := by
  rw [formDist,h.gap_join,h.symm.gap_meet,← h.meet_comm]; ring

theorem integral_meet :
    W.Integral C (W.meet A B) f ↔ W.Integral C A f ∧ W.Integral C B f := by
  refine ⟨fun i => ⟨i.grow h.meet_left,i.grow h.meet_right⟩,fun ⟨i,j⟩ => ?_⟩
  rw [← h.domain_eq, ← h.integral_comp_iff i, Arr.id_comp i.on.tgt]
  exact j

theorem integral_join :
    W.Integral (W.join A B) C f ↔ W.Integral A C f ∧ W.Integral B C f := by
  refine ⟨fun i => ⟨i.shrink h.join_left,i.shrink h.join_right⟩,fun ⟨i,j⟩ => ?_⟩
  rw [← h.codomain_eq, ← h.integral_postcomp_iff j, Arr.comp_id i.on.src]
  exact i

theorem epi_join :
    ((W.incl A (W.join A B)).copair (W.incl B (W.join A B))).Epi := by
  rw [← h.codomain_eq]
  exact h.epi_lift_copair

theorem im_meet :
    ((W.incl (W.meet A B) A).pair (W.incl (W.meet A B) B)).im =
      W.sat (A ⊞ B) (W.η.ob A).id.graph := by
  rw [h.sat_graph, h.domain_eq, incl, incl, h.meet_left.eta]

end Comm
namespace Below
variable (h : W.Below A C) (k : W.Below B C)
include h k
theorem meet_below : W.Below (W.meet A B) C :=
  (h.comm_left k).meet_left.trans h

theorem im_meet :
    (W.incl (W.meet A B) C).im = (W.incl A C).im ⊓ (W.incl B C).im := by
  have m := h.comm_left k
  refine le_antisymm (le_inf (m.meet_left.im_mono h) (m.meet_right.im_mono k)) ?_
  have i := h.fullCut.inf k.fullCut
  rw [← i.im_incl, ← i.below.below_iff (h.meet_below k), m.below_meet,
    i.below.below_iff h, i.below.below_iff k, i.im_incl]
  exact ⟨inf_le_left,inf_le_right⟩

theorem im_join :
    (W.incl (W.join A B) C).im = (W.incl A C).im ⊔ (W.incl B C).im := by
  have m := h.comm_left k
  have j := h.join k
  rw [← m.epi_join.im_comp (show _ = (W.incl (W.join A B) C).src by simp),
    Arr.comp_copair _ (by simp), j.incl_incl m.join_left,
    j.incl_incl m.join_right, Arr.im_copair (by simp)]

theorem gap_im :
    W.charge.gap (W.incl A C).im (W.incl B C).im = W.formGap A B := by
  rw [Charge.gap, ← h.im_meet k, h.charge_im, (h.meet_below k).charge_im,
    (h.comm_left k).gap_meet]

theorem d1_im :
    W.charge.d1 (W.incl A C).im (W.incl B C).im = W.formDist A B := by
  rw [Charge.d1, h.gap_im k, k.gap_im h, Coh.formDist]

end Below
namespace FullCut
variable {U V : W.C.Cut} (h : W.FullCut A U) (k : W.FullCut A V)
include h k
theorem formGap : W.formGap (A.sub U) (A.sub V) = W.charge.gap U V := by
  rw [← h.below.gap_im k.below, h.im_incl, k.im_incl]

theorem formDist : W.formDist (A.sub U) (A.sub V) = W.charge.d1 U V := by
  rw [← h.below.d1_im k.below, h.im_incl, k.im_incl]

end FullCut
namespace Below
variable (h : W.Below A B)
include h
theorem meet_left : W.meet A B = A :=
  h.comm.meet_left.antisymm (h.left.below.meet h)

theorem meet_right : W.meet B A = A :=
  h.comm.meet_comm.symm.trans h.meet_left

theorem join_right : W.join A B = B :=
  (h.join h.right.below).antisymm h.comm.join_right

theorem join_left : W.join B A = B :=
  h.comm.join_comm.symm.trans h.join_right

end Below
namespace Rational
variable (r : W.Rational A B f)
include r
theorem change_left (h : W.Comm A C) : W.Rational C B f := by
  have k := r.comp h.symm.toRational
  rwa [Arr.comp_id (r.on.src.trans h.eta)] at k

theorem change_right (h : W.Comm B C) : W.Rational A C f := by
  have k := h.toRational.comp r
  rwa [Arr.id_comp r.on.tgt] at k

theorem change (h : W.Comm A C) (k : W.Comm B D) : W.Rational C D f :=
  (r.change_left h).change_right k

end Rational
namespace Comm
variable (h : W.Comm A B)
include h
theorem host_iff : W.Host A X ↔ W.Host B X :=
  h.meet_left.host_iff.symm.trans h.meet_right.host_iff

theorem reg_iff : W.Reg A X ↔ W.Reg B X :=
  h.meet_left.reg_iff.symm.trans h.meet_right.reg_iff

theorem visible_iff : W.Visible A X ↔ W.Visible B X :=
  h.meet_left.visible_iff.symm.trans h.meet_right.visible_iff

theorem rational_iff (k : W.Comm C D) : W.Rational A C f ↔ W.Rational B D f :=
  ⟨fun r => r.change h k, fun r => r.change h.symm k.symm⟩

variable (x : W.Reg A X)
include x
end Comm
end Conjectures.Bsd.SeedC03.Coh

/-! ### Source: `C03/Coh/FormsOps.lean` -/

set_option maxHeartbeats 60000
namespace Conjectures.Bsd.SeedC03.Coh
open Sheet
variable {W : Coh} [W.Strict] {A B C D : W.C.Ob} {X : W.G.Cut} {f : W.G.Arr}
namespace Below
theorem join_eq (h : W.Below A C) (k : W.Below B C)
    (le : W.d C ≤ W.d B + W.formGap A B) : W.join A B = C :=
  (h.join k).eq_of_d (by rwa [(h.comm_left k).d_join])

end Below
namespace Comm
variable (h : W.Comm A B)
include h
section
variable (k : W.Comm C D)
include k
theorem plus : W.Comm (A ⊞ C) (B ⊞ D) := by
  constructor
  rw [W.η.ob_plusT, ← Arr.id_plus_id]
  exact h.toRational.plus k.toRational

theorem mul : W.Comm (A * C) (B * D) := by
  constructor
  rw [W.η.ob_mulT, Ob.id_mul]
  exact h.toRational.mul k.toRational

end
section
variable (c : W.Bundle C)
include c
theorem gap_mul_right :
    W.formGap (A * C) (B * C) = W.formGap A B * W.r C := by
  rw [formGap,W.η.ob_mulT, Ob.id_mul]
  exact h.pole_mul_id c

theorem gap_mul_left :
    W.formGap (C * A) (C * B) = W.r C * W.formGap A B := by
  rw [formGap,W.η.ob_mulT, Ob.id_mul]
  exact h.pole_id_mul c

theorem mul_meet :
    W.meet (C * A) (C * B) = C * W.meet A B := by
  rw [← (c.comm.mul h).domain_eq, W.η.ob_mulT, Ob.id_mul, h.domain_id_mul c, h.domain_eq]

theorem join_mul :
    W.join (A * C) (B * C) = W.join A B * C := by
  apply (h.join_left.mul c.below).join_eq (h.join_right.mul c.below)
  rw [W.d_mul h.join_left.right, W.d_mul h.right, h.join_right.r, h.d_join, h.gap_mul_right c]
  exact le_of_eq (by ring)

theorem mul_join :
    W.join (C * A) (C * B) = C * W.join A B := by
  apply (c.below.mul h.join_left).join_eq (c.below.mul h.join_right)
  rw [W.d_mul c, W.d_mul c, h.join_right.r, h.d_join, h.gap_mul_left c]
  exact le_of_eq (by ring)

end
end Comm
namespace Isom
variable (i : W.Isom A B f)
include i
variable (j : W.Isom C D f)
include j
variable (h : W.Comm A C)
include h
end Isom
namespace Comm
variable (h : W.Comm A B) (x : W.Reg A X)
include h x
theorem pre : W.Comm (W.pre A X) (W.pre B X) :=
  have m := h.meet_left.reg_iff.mpr x
  (h.meet_left.pre m).comm_right (h.meet_right.pre m)

theorem post : W.Comm (W.post A X) (W.post B X) :=
  have m := h.meet_left.reg_iff.mpr x
  (h.meet_left.post m).comm_right (h.meet_right.post m)

end Comm
theorem Reg.below_pre (x : W.Reg A X) :
    W.Below B (W.pre A X) ↔ W.Integral B A ((W.η.ob A).incl X) := by
  refine ⟨fun b => x.integral_incl.shrink b, fun i => ⟨?_⟩⟩
  rw [← x.integral_incl_comp i.on.src.symm, Arr.comp_id i.on.src]
  exact i

namespace Comm
variable (h : W.Comm A B) (x : W.Reg A X)
include h x
theorem pre_meet :
    W.pre (W.meet A B) X = W.meet (W.pre A X) (W.pre B X) := by
  have m := h.meet_left.reg_iff.mpr x
  apply ((h.meet_left.pre m).meet (h.meet_right.pre m)).antisymm
  rw [m.below_pre,h.integral_meet]
  constructor
  · rw [h.meet_left.eta, ← x.below_pre]; exact (h.pre x).meet_left
  · rw [h.meet_right.eta, ← (h.reg_iff.mp x).below_pre]; exact (h.pre x).meet_right

theorem deg_meet : W.deg (W.meet A B) X = W.deg A X - W.formGap (W.pre A X) (W.pre B X) := by
  rw [← (h.meet_left.reg_iff.mpr x).d_pre, h.pre_meet x, (h.pre x).d_meet, x.d_pre]

/-- Degree is supermodular in forms too. -/
theorem deg_supermod :
    W.deg A X + W.deg B X ≤ W.deg (W.meet A B) X + W.deg (W.join A B) X := by
  have y := h.reg_iff.mp x
  have le := ((h.join_left.pre x).join (h.join_right.pre y)).d_le
  rw [(h.pre x).d_join, y.d_pre, (h.join_left.reg_iff.mp x).d_pre] at le
  rw [h.deg_meet x]
  linarith

end Comm
end Conjectures.Bsd.SeedC03.Coh
namespace Conjectures.Bsd.SeedC03.Coh.Map
open Sheet
variable {W V : Coh} [W.Strict] [V.Strict] (F : W.Map V)
end Conjectures.Bsd.SeedC03.Coh.Map

/-! ### Source: `C03/Coh/Component.lean` -/

set_option maxHeartbeats 60000
namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
variable (W : Coh)
structure Forms (A : W.C.Ob) where
  val : W.C.Ob
  mem : W.Comm A val

variable {W} [W.Strict] {A B C D : W.C.Ob}
namespace Forms
omit [W.Strict] in
@[ext] theorem ext {x y : W.Forms A} (h : x.val = y.val) : x = y := by cases x; cases y; cases h; rfl

omit [W.Strict] in
theorem bundle (x : W.Forms A) : W.Bundle x.val := x.mem.right

omit [W.Strict] in
theorem eta (x : W.Forms A) : W.η.ob x.val = W.η.ob A := x.mem.eta.symm

theorem comm (x y : W.Forms A) : W.Comm x.val y.val :=
  x.mem.symm.trans y.mem

def base (a : W.Bundle A) : W.Forms A := ⟨A, a.comm⟩

instance : ValLat (W.Forms A) where
  le x y := W.Below x.val y.val
  le_refl x := x.bundle.below
  le_trans _ _ _ := Below.trans
  le_antisymm _ _ h k := ext (h.antisymm k)
  sup x y := ⟨_, x.mem.trans (x.comm y).join_left.comm⟩
  le_sup_left x y := (x.comm y).join_left
  le_sup_right x y := (x.comm y).join_right
  sup_le _ _ _ := Below.join
  inf x y := ⟨_, x.mem.trans (x.comm y).meet_left.comm.symm⟩
  inf_le_left x y := (x.comm y).meet_left
  inf_le_right x y := (x.comm y).meet_right
  le_inf _ _ _ := Below.meet
  len x := W.d x.val
  len_mono _ _ := Below.d_le
  len_val x y := (add_comm _ _).trans (x.comm y).valuation

theorem le_iff (x y : W.Forms A) : x ≤ y ↔ W.Below x.val y.val := Iff.rfl

@[simp] theorem val_inf (x y : W.Forms A) :
    (x ⊓ y).val = W.meet x.val y.val := rfl

@[simp] theorem val_sup (x y : W.Forms A) :
    (x ⊔ y).val = W.join x.val y.val := rfl

/-- Source `Coh/Component.lean` has `MetricSpace` via `rankMetric`
(not in seed); only the `Dist` instance is needed here. -/
instance : Dist (W.Forms A) := ⟨fun x y => d1 x y⟩

theorem dist_eq (x y : W.Forms A) : dist x y = d1 x y := rfl

section
variable [W.FormComplete]
end
end Forms
namespace Below
variable {U V : W.C.Cut}
end Below
end Conjectures.Bsd.SeedC03.Coh

/-! ### Source: `C03/Coh/Tensor.lean` -/

set_option maxHeartbeats 60000
namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}
namespace Saturated
variable {W}
theorem shortExact_mul (h : W.Saturated A U) (B : W.C.Ob) :
    ShortExact (A.incl U * B.id) (A.proj U * B.id) := by
  -- Missing: source `Coh/Tensor.lean` via `ShortExact.mul_id_of_flat_tgt`
  -- (`Cat/Tensor/EnoughFlat.lean`, not in seed).
  sorry

theorem shortExact_mul' (h : W.Saturated B V) (A : W.C.Ob) :
    ShortExact (A.id * B.incl V) (A.id * B.proj V) := by
  -- Missing: source `Coh/Tensor.lean` via `ShortExact.id_mul_of_flat_tgt`.
  sorry

theorem exchange (h : W.Saturated A U) (v : V ≤ B.full) :
    U * B.full ⊓ A.full * V = U * V := by
  have e := (A.epi_proj U).exchange_ker (by rw [Ob.tgt_proj]; exact h.bundle.flat) v
  rwa [Ob.ker_proj h.le, Ob.src_proj] at e

theorem mul_full (h : W.Saturated A U) (b : W.Bundle B) :
    W.Saturated (A * B) (U * B.full) := by
  have k := (h.bundle.mul b).saturated_ker
    (show Conjectures.Bsd.SeedC03.Sheet.Arr.On (A.proj U * B.id) (A * B)
      (A.quot U * B) from ⟨by simp, by simp⟩)
  rwa [(A.epi_proj U).ker_mul_id, Ob.ker_proj h.le] at k

theorem full_mul (h : W.Saturated B V) (a : W.Bundle A) :
    W.Saturated (A * B) (A.full * V) := by
  have k := (a.mul h.bundle).saturated_ker
    (show Conjectures.Bsd.SeedC03.Sheet.Arr.On (A.id * B.proj V) (A * B)
      (A * B.quot V) from ⟨by simp, by simp⟩)
  rwa [(B.epi_proj V).ker_id_mul, Ob.ker_proj h.le] at k

theorem mul (h : W.Saturated A U) (k : W.Saturated B V)
    (a : W.Bundle A) (b : W.Bundle B) :
    W.Saturated (A * B) (U * V) := by
  rw [← h.exchange k.le]
  exact (h.mul_full b).inf (k.full_mul a)

end Saturated
private theorem charge_mul_aux (u : U ≤ A.full) (v : V ≤ B.full)
    (a : W.Bundle (A.sub U)) (m : (A.incl U * B.id).Mono) :
    W.charge (U * V) = len (W.η.cut U) * W.charge V + W.charge U * len (W.η.cut V) := by
  have eq := W.charge.map_mono_arr m
    (show (A.sub U).full * V ≤ (A.incl U * B.id).src.full by
      simpa using Cut.mul_le_full (X := A.sub U) (Y := B) le_rfl v)
  have eq2 : W.charge (U * V) = W.charge ((A.sub U).full * V) := by
    rw [← eq]
    show W.charge (U * V) =
      W.charge ((A.incl U * B.id).map ((A.incl U).src.full * V))
    rw [Arr.map_mul_id le_rfl v, Arr.map_full rfl, Ob.im_incl u]
  rw [eq2, W.charge_full_mul a v, W.r_sub u, W.d_sub u]

theorem charge_mul (a : W.Bundle A) (b : W.Bundle B)
    (u : U ≤ A.full) (v : V ≤ B.full) :
    W.charge (U * V) = len (W.η.cut U) * W.charge V + W.charge U * len (W.η.cut V) :=
  W.charge_mul_aux u v (a.sub _) (b.flat.mono_mul_id (A.mono_incl _))

namespace Saturated
variable {W}
theorem charge_mul (h : W.Saturated A U) (a : W.Bundle A) (v : V ≤ B.full) :
    W.charge (U * V) = len (W.η.cut U) * W.charge V + W.charge U * len (W.η.cut V) :=
  W.charge_mul_aux h.le v (a.sub _) (h.shortExact_mul B).mono

end Saturated
private theorem inf_mul_aux {U' : W.C.Cut}
    (u : U ≤ A.full) (u' : U' ≤ A.full) (v : V ≤ B.full)
    (b : W.Bundle B) (m : (A.id * B.incl V).Mono) :
    (U ⊓ U') * V = U * V ⊓ U' * V := by
  have h := Arr.inf_mul_im (by rw [Ob.src_incl]; exact (b.sub _).flat) m u u'
  rwa [Ob.im_incl v] at h

private theorem mul_inf_aux {V' : W.C.Cut}
    (u : U ≤ A.full) (v : V ≤ B.full) (v' : V' ≤ B.full)
    (a : W.Bundle A) (m : (B.id * A.incl U).Mono) :
    U * (V ⊓ V') = U * V ⊓ U * V' := by
  have h := congrArg (B.swap A).map (W.inf_mul_aux v v' u a m)
  rw [Ob.map_swap_mul (inf_le_left.trans v) u, (B.mono_swap A).map_inf,
    Ob.map_swap_mul v u, Ob.map_swap_mul v' u] at h
  exact h

variable {U' V' : W.C.Cut}
theorem inf_mul (a : W.Bundle A) (b : W.Bundle B)
    (u : U ≤ A.full) (u' : U' ≤ A.full) (v : V ≤ B.full) :
    (U ⊓ U') * V = U * V ⊓ U' * V :=
  W.inf_mul_aux u u' v b (a.flat.mono_id_mul (B.mono_incl _))

theorem mul_inf (a : W.Bundle A) (b : W.Bundle B)
    (u : U ≤ A.full) (v : V ≤ B.full) (v' : V' ≤ B.full) :
    U * (V ⊓ V') = U * V ⊓ U * V' :=
  W.mul_inf_aux u v v' a (b.flat.mono_id_mul (A.mono_incl _))

namespace Saturated
variable {W}
theorem inf_mul (h : W.Saturated B V) (b : W.Bundle B)
    (u : U ≤ A.full) (u' : U' ≤ A.full) :
    (U ⊓ U') * V = U * V ⊓ U' * V :=
  W.inf_mul_aux u u' h.le b (h.shortExact_mul' A).mono

theorem mul_inf (h : W.Saturated A U) (a : W.Bundle A)
    (v : V ≤ B.full) (v' : V' ≤ B.full) :
    U * (V ⊓ V') = U * V ⊓ U * V' :=
  W.mul_inf_aux h.le v v' a (h.shortExact_mul' B).mono

end Saturated
variable [W.Strict]
namespace Host
variable {W}
theorem mul (h : W.Host A X) (k : W.Host B Y) : W.Host (A * B) (X * Y) := by
  refine ⟨h.bundle.mul k.bundle, ?_⟩
  rw [W.η.ob_mulT]
  exact Cut.mul_le_full h.le k.le

end Host
namespace Reg
variable {W}
theorem eta_mul_sat (h : W.Reg A X) (k : W.Reg B Y) :
    W.η.cut (W.sat A X * W.sat B Y) = X * Y := by
  -- Missing: `W.η.Rect` instance for `Map.cut_mul` not in seed
  -- (source `Coh/Tensor.lean`).
  sorry

theorem mul (h : W.Reg A X) (k : W.Reg B Y) :
    W.Reg (A * B) (X * Y) :=
  (h.bundle.mul k.bundle).reg_of_eq
    (Cut.mul_le_full h.sat_le k.sat_le) (h.eta_mul_sat k)

theorem sat_mul (h : W.Reg A X) (k : W.Reg B Y) :
    W.sat (A * B) (X * Y) = W.sat A X * W.sat B Y :=
  (h.saturated.mul k.saturated h.bundle k.bundle).sat_eq (h.eta_mul_sat k)

theorem deg_mul (h : W.Reg A X) (k : W.Reg B Y) :
    W.deg (A * B) (X * Y) = len X * W.deg B Y + W.deg A X * len Y := by
  rw [deg, h.sat_mul k, W.charge_mul h.bundle k.bundle h.sat_le k.sat_le,
    h.eta_sat, k.eta_sat, W.charge_sat, W.charge_sat]

end Reg
end Conjectures.Bsd.SeedC03.Coh

/-! ### Source: `C03/Coh/Visible.lean` -/

set_option maxHeartbeats 60000
namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Filter Topology
variable {W : Coh} {A B C : W.C.Ob} {X Y : W.G.Cut}
theorem Reg.visible (h : W.Reg A X) : W.Visible A X :=
  ⟨h.toHost, subset_closure h⟩

theorem visible_iff :
    W.Visible A X ↔ X ∈ closure {Y | W.Reg A Y} := by
  refine ⟨Visible.mem_closure, fun h => ⟨⟨?_,?_⟩, h⟩⟩
  · obtain ⟨_, hy⟩ := Set.nonempty_of_mem h |>.of_closure
    exact (show W.Reg A _ from hy).bundle
  · exact ((isClosed_Iic (a := (W.η.ob A).full)).closure_subset_iff.mpr
      (by intro Y hy; exact hy.le)) h

theorem closure_reg (W : Coh) (A) :
    closure {Y | W.Reg A Y} = {Y | W.Visible A Y} :=
  Set.ext (fun _ => visible_iff.symm)

theorem isClosed_visible (W : Coh) (A) :
    IsClosed {Y | W.Visible A Y} :=
  W.closure_reg A ▸ isClosed_closure

theorem Host.visible [W.Dense] (h : W.Host A X) : W.Visible A X := Dense.visible h

namespace Visible
theorem induction {P : W.G.Cut → Prop} (h : W.Visible A X)
    (c : IsClosed {Y | P Y}) (b : ∀ Y, W.Reg A Y → P Y) : P X :=
  c.closure_subset_iff.mpr (fun _ hy => b _ hy) h.mem_closure

theorem approx (h : W.Visible A X) :
    ∃ v : ℕ → W.G.Cut, (∀ n, W.Reg A (v n)) ∧ Tendsto v atTop (𝓝 X) :=
  mem_closure_iff_seq_limit.mp h.mem_closure

theorem unary {F : W.G.Cut → W.G.Cut} (h : W.Visible A X) (c : Continuous F)
    (r : ∀ ⦃U⦄, W.Reg A U → W.Reg B (F U)) : W.Visible B (F X) :=
  h.induction ((W.isClosed_visible B).preimage c) (fun _ u => (r u).visible)

theorem binary {F : W.G.Cut → W.G.Cut → W.G.Cut}
    (h : W.Visible A X) (k : W.Visible B Y) (c : Continuous (Function.uncurry F))
    (r : ∀ ⦃U V⦄, W.Reg A U → W.Reg B V → W.Reg C (F U V)) :
    W.Visible C (F X Y) := by
  obtain ⟨u,hu,tu⟩ := h.approx
  obtain ⟨v,hv,tv⟩ := k.approx
  exact visible_iff.mpr (mem_closure_iff_seq_limit.mpr
    ⟨fun n => F (u n) (v n), fun n => r (hu n) (hv n),
     (c.tendsto (X,Y)).comp (tu.prodMk_nhds tv)⟩)

theorem sup (h : W.Visible A X) (k : W.Visible A Y) : W.Visible A (X ⊔ Y) :=
  h.binary k (continuous_fst.sup continuous_snd) (fun _ _ => Reg.sup)

theorem inf (h : W.Visible A X) (k : W.Visible A Y) : W.Visible A (X ⊓ Y) :=
  h.binary k (continuous_fst.inf continuous_snd) (fun _ _ => Reg.inf)

variable [W.Strict]
theorem mul (h : W.Visible A X) (k : W.Visible B Y) :
    W.Visible (A * B) (X * Y) := by
  -- Missing: `ContinuousMul W.G.Cut` instance (source
  -- `Cat/Length/ProductTopology.lean`, not in seed).
  sorry

end Visible
section
variable [W.Strict] {f : W.G.Arr}
theorem Rational.visible_map (h : W.Rational A B f) (x : W.Visible A X) :
    W.Visible B (f.map X) :=
  x.unary f.continuous_map (fun _ => h.reg_map)

theorem Rational.visible_comap (h : W.Rational A B f) (y : W.Visible B Y) :
    W.Visible A (f.comap Y) :=
  y.unary f.continuous_comap (fun _ => h.reg_comap)

theorem Integral.visible_map (h : W.Integral A B f) (x : W.Visible A X) :
    W.Visible B (f.map X) := h.rational.visible_map x

theorem Integral.visible_comap (h : W.Integral A B f) (y : W.Visible B Y) :
    W.Visible A (f.comap Y) := h.rational.visible_comap y

/-- Actions of visible generic arrows, i.e. arrows with visible graph. -/
theorem visible_map (on : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (W.η.ob A) (W.η.ob B))
    (g : W.Visible (A ⊞ B) f.graph) (x : W.Visible A X) :
    W.Visible B (f.map X) := by
  have b : W.Bundle B := (W.bundle_plus.mp g.bundle).2
  rw [f.map_via_graph,on.src,on.tgt]
  exact (W.integral_snd x.bundle b).visible_map
    (g.inf ((W.integral_fst x.bundle b).visible_comap x))

theorem visible_comap (on : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (W.η.ob A) (W.η.ob B))
    (g : W.Visible (A ⊞ B) f.graph) (y : W.Visible B Y) :
    W.Visible A (f.comap Y) := by
  have a := (W.bundle_plus.mp g.bundle).1
  rw [f.comap_via_graph,on.src,on.tgt]
  exact (W.integral_fst a y.bundle).visible_map
    (g.inf ((W.integral_snd a y.bundle).visible_comap y))

end
variable (W) [W.Metric]
end Conjectures.Bsd.SeedC03.Coh

/-! ### Source: `C03/Loc/Shift.lean` -/

namespace Conjectures.Bsd.SeedC03.Coh.Place
open Sheet Sheet.Arr Sheet.Ob
variable {W : Coh} (v : W.Place) (s t : ℝ)
variable {A B : W.C.Ob} {f g : W.C.Arr} {U V : W.C.Cut}
@[simp] theorem bundle_line : W.Bundle (v.line t) := (v.isLine _).bundle

@[simp] theorem eta_line : W.η.ob (v.line t) = 1 := (v.isLine _).eta

/-! ## Action laws -/

@[simp] theorem shift_zero (A) : v.shift 0 A = A := by
  rw [shift, v.zero, one_mul]

theorem shift_add (A) :
    v.shift (s+t) A = v.shift s (v.shift t A) := by
  rw [shift, v.add, mul_assoc]; rfl

@[simp] theorem shift_neg_shift (A) :
    v.shift (-t) (v.shift t A) = A := by
  rw [← shift_add, neg_add_cancel, shift_zero]

theorem shift_mul (A B : W.C.Ob) :
    v.shift t (A * B) = v.shift t A * B :=
  (mul_assoc ..).symm

@[simp] theorem shiftArr_zero (f) : v.shiftArr 0 f = f := by
  rw [shiftArr, v.zero, id_one, one_mul]

theorem shiftArr_add (f) :
    v.shiftArr (s+t) f = v.shiftArr s (v.shiftArr t f) := by
  rw [shiftArr, v.add, id_mul, mul_assoc]; rfl

@[simp] theorem shiftArr_neg_shift (f) :
    v.shiftArr (-t) (v.shiftArr t f) = f := by
  rw [← shiftArr_add, neg_add_cancel, shiftArr_zero]

@[simp] theorem shiftCut_zero (U) : v.shiftCut 0 U = U := by
  rw [shiftCut, v.zero, full_one, one_mul]

theorem shiftCut_add (U) :
    v.shiftCut (s+t) U = v.shiftCut s (v.shiftCut t U) := by
  rw [shiftCut, v.add, full_mul, mul_assoc]; rfl

@[simp] theorem shiftCut_neg_shift (U) :
    v.shiftCut (-t) (v.shiftCut t U) = U := by
  rw [← shiftCut_add, neg_add_cancel, shiftCut_zero]

@[simp] theorem shiftCut_shift_neg (U) :
    v.shiftCut t (v.shiftCut (-t) U) = U := by
  rw [← shiftCut_add, add_neg_cancel, shiftCut_zero]

@[simp] theorem src_shiftArr (f) : (v.shiftArr t f).src = v.shift t f.src :=
  src_mul ..

theorem shiftCut_full (A : W.C.Ob) :
    v.shiftCut t A.full = (v.shift t A).full :=
  (full_mul ..).symm

theorem shiftCut_le_full (h : U ≤ A.full) :
    v.shiftCut t U ≤ (v.shift t A).full :=
  Cut.mul_le_full le_rfl h

@[simp] theorem bundle_shift :
    W.Bundle (v.shift t A) ↔ W.Bundle A := by
  refine ⟨fun h => ?_, fun h => (v.bundle_line t).mul h⟩
  rw [← v.shift_neg_shift t A]
  exact (v.bundle_line _).mul h

@[simp] theorem shiftArr_zero_arr (A B : W.C.Ob) :
    v.shiftArr t (A.zero B) = (v.shift t A).zero (v.shift t B) :=
  mul_zero_arr ..

theorem shiftCut_mono : Monotone (v.shiftCut t) :=
  fun _ _ h => mul_le_mul_right h _

@[simp] theorem shiftCut_le_shiftCut :
    v.shiftCut t U ≤ v.shiftCut t V ↔ U ≤ V := by
  refine ⟨fun h => ?_, fun h => v.shiftCut_mono _ h⟩
  simpa only [shiftCut_neg_shift] using v.shiftCut_mono (-t) h

theorem shiftCut_inf (U V : W.C.Cut) :
    v.shiftCut t (U ⊓ V) = v.shiftCut t U ⊓ v.shiftCut t V := by
  apply le_antisymm
  · rw [le_inf_iff, shiftCut_le_shiftCut, shiftCut_le_shiftCut]
    exact ⟨inf_le_left, inf_le_right⟩
  rw [← v.shiftCut_le_shiftCut (-t), shiftCut_neg_shift, le_inf_iff,
    ← v.shiftCut_le_shiftCut t, shiftCut_shift_neg]
  refine ⟨inf_le_left, ?_⟩
  rw [← v.shiftCut_le_shiftCut t, shiftCut_shift_neg]
  exact inf_le_right

theorem shiftCut_map (f : W.C.Arr) (U : W.C.Cut) :
    v.shiftCut t (f.map U) = (v.shiftArr t f).map (v.shiftCut t U) := by
  rw [← map_inf_src (v.shiftArr ..), src_shiftArr, ← shiftCut_full, ← shiftCut_inf,
    ← map_inf_src f]
  exact (map_id_mul le_rfl inf_le_right).symm

private theorem shiftCut_comap_le (f : W.C.Arr) (U : W.C.Cut) :
    v.shiftCut t (f.comap U) ≤ (v.shiftArr t f).comap (v.shiftCut t U) := by
  refine (Arr.map_le_iff_le_comap (f := v.shiftArr t f)
    (U := v.shiftCut t (f.comap U)) (V := v.shiftCut t U) ?_).mp ?_
  · rw [src_shiftArr, ← shiftCut_full]
    exact v.shiftCut_mono _ (Arr.comap_le_full f U)
  · rw [← shiftCut_map, shiftCut_le_shiftCut, Arr.map_comap]
    exact inf_le_right

theorem shiftCut_comap (f : W.C.Arr) (U : W.C.Cut) :
    v.shiftCut t (f.comap U) = (v.shiftArr t f).comap (v.shiftCut t U) := by
  apply le_antisymm (v.shiftCut_comap_le ..)
  rw [← v.shiftCut_le_shiftCut (-t), shiftCut_neg_shift]
  refine le_trans (v.shiftCut_comap_le ..) ?_
  rw [shiftArr_neg_shift, shiftCut_neg_shift]

theorem shiftCut_mul (U V : W.C.Cut) :
    v.shiftCut t (U * V) = v.shiftCut t U * V :=
  (mul_assoc ..).symm

@[simp] theorem shiftCut_bot : v.shiftCut t ⊥ = ⊥ :=
  Cut.mul_bot_cut _

/-- Missing: source `Loc/Twist.lean` `mul_shiftCut`/`shiftCut_comm`
(needs central line, not in seed). -/
theorem mul_shiftCut (X Y : W.C.Cut) :
    v.shiftCut t (X * Y) = X * v.shiftCut t Y := by sorry
theorem shiftCut_comm (w : W.Place) (s : ℝ) (X : W.C.Cut) :
    v.shiftCut t (w.shiftCut s X) = w.shiftCut s (v.shiftCut t X) := by
  sorry
theorem shiftCut_mul_shiftCut (s : ℝ) (X Y : W.C.Cut) :
    v.shiftCut t X * v.shiftCut s Y = v.shiftCut (t + s) (X * Y) := by
  rw [← shiftCut_mul, ← mul_shiftCut, ← shiftCut_add]

end Conjectures.Bsd.SeedC03.Coh.Place

/-! ### Source: `C03/Loc/Step.lean` -/

namespace Conjectures.Bsd.SeedC03.Coh.Place
open Sheet Sheet.Arr Sheet.Ob
set_option linter.unusedSectionVars false
variable {W : Coh} [W.Strict] (v : W.Place)
variable (s t h : ℝ) {A B : W.C.Ob}
variable {s t h}
theorem shift_mono (p : s ≤ t) (a : W.Bundle A) :
    W.Below (v.shift s A) (v.shift t A) :=
  (v.mono p).mul a.below

theorem step_eq_incl (p : s ≤ t) (a : W.Bundle A) :
    v.step s t A = W.incl (v.shift s A) (v.shift t A) := by
  rw [shift, shift, (v.mono p).incl_mul a.below, W.incl_self a]
  rfl

theorem below_incoming (p : 0 ≤ h) (a : W.Bundle A) :
    W.Below (v.shift (-h) A) A := by
  simpa only [shift_zero] using v.shift_mono (neg_nonpos.mpr p) a

theorem below_outgoing (p : 0 ≤ h) (a : W.Bundle A) :
    W.Below A (v.shift h A) := by
  simpa only [shift_zero] using v.shift_mono p a

end Conjectures.Bsd.SeedC03.Coh.Place

/-! ### Missing Loc API (source `C03/Loc/{Strict,Window,Reduction,
Subdivision,Red}.lean` and `C03/Coh/{Line,LineSat}.lean`)

These files were not extracted, but Twist/ShiftSat/Lattice use them.
Statements are copied from source; real proofs where support API
suffices, otherwise `sorry` (noted at each). -/

namespace Conjectures.Bsd.SeedC03.Coh.Place
open Sheet Sheet.Arr Sheet.Ob
variable {W : Coh} [W.Strict] (v : W.Place) (t : ℝ) {A B : W.C.Ob}
  {U : W.C.Cut}

/-- Missing: source `Loc/Strict.lean` (needs `shiftMap`
StrictAdd/StrictTag/StrictSub/StrictQuot instances, not in seed). -/
theorem shift_plus (A B : W.C.Ob) :
    v.shift t (A ⊞ B) = v.shift t A ⊞ v.shift t B := by sorry
theorem shift_tag (A : W.C.Ob) (r : ℝ) :
    v.shift t (A.tag r) = (v.shift t A).tag r := by sorry
theorem shift_quot (u : U ≤ A.full) :
    v.shift t (A.quot U) = (v.shift t A).quot (v.shiftCut t U) := by
  sorry
theorem shift_sub (A : W.C.Ob) (U : W.C.Cut) (u : U ≤ A.full) :
    v.shift t (A.sub U) = (v.shift t A).sub (v.shiftCut t U) := by
  sorry

end Conjectures.Bsd.SeedC03.Coh.Place

namespace Conjectures.Bsd.SeedC03.Coh.Line
open Sheet
variable {W : Coh} {L A B : W.C.Ob}

/-- Missing: source `Coh/Line.lean` (needs `Line.r`/`r_mul`,
`Coh.d_mul`/`charge_full_mul` in line form, not in seed). -/
theorem tor_mul (h : W.Line L) : W.Tor (L * A) ↔ W.Tor A := by sorry
theorem d_mul (h : W.Line L) (A : W.C.Ob) :
    W.d (L * A) = W.d A + W.d L * W.r A := by sorry
theorem charge_full_mul (h : W.Line L) {U : W.C.Cut}
    (u : U ≤ A.full) :
    W.charge (L.full * U) =
      W.charge U + W.d L * Conjectures.Bsd.SeedC03.HeckeWeil.AR.len
        (W.η.cut U) := by sorry

variable [W.Strict] {g : W.G.Arr} {X : W.G.Cut}

theorem eta_ob (h : W.Line L) (A : W.C.Ob) :
    W.η.ob (L * A) = W.η.ob A := by
  rw [W.η.ob_mulT, h.eta, one_mul]

theorem integral (h : W.Line L) (i : W.Integral A B g) :
    W.Integral (L * A) (L * B) g := by
  have p := (W.integral_id h.bundle).mul i
  rwa [h.eta, Ob.id_one, one_mul] at p

/-- Missing: source `Coh/Line.lean` (needs `Isom.mul`/`isom_id`,
not in seed). -/
theorem isom (h : W.Line L) (i : W.Isom A B g) :
    W.Isom (L * A) (L * B) g := by sorry

theorem below (h : W.Line L) (i : W.Below A B) :
    W.Below (L * A) (L * B) :=
  h.bundle.below.mul i

theorem lift_mul (h : W.Line L) (i : W.Integral A B g) :
    W.lift (L * A) (L * B) g = L.id * W.lift A B g := by
  have p := (W.integral_id h.bundle).lift_mul i
  rwa [W.lift_id h.bundle, h.eta, Ob.id_one, one_mul] at p

/-- Missing: source `Coh/LineSat.lean` (needs `Line.bundle_mul`,
`Reg.sat_full_mul`/`deg_full_mul`, not in seed). -/
theorem host_mul (h : W.Line L) :
    W.Host (L * A) X ↔ W.Host A X := by sorry
theorem reg (h : W.Line L) (x : W.Reg A X) :
    W.Reg (L * A) X := by sorry
theorem visible (h : W.Line L) (x : W.Visible A X) :
    W.Visible (L * A) X := by sorry
theorem rational (h : W.Line L) (k : W.Rational A B g) :
    W.Rational (L * A) (L * B) g := by sorry
theorem comm (h : W.Line L) (k : W.Comm A B) :
    W.Comm (L * A) (L * B) := by sorry
theorem deg_mul (h : W.Line L) (x : W.Reg A X) :
    W.deg (L * A) X = W.deg A X + W.d L *
      Conjectures.Bsd.SeedC03.HeckeWeil.AR.len X := by sorry
theorem formGap_mul (h : W.Line L) (k : W.Comm A B) :
    W.formGap (L * A) (L * B) = W.formGap A B := by sorry

end Conjectures.Bsd.SeedC03.Coh.Line

namespace Conjectures.Bsd.SeedC03.Coh.Place
open Sheet
variable {W : Coh} [W.Strict] (v : W.Place) {A B : W.C.Ob}

/-- Missing: source `Loc/Reduction.lean` (needs
`incoming_eq_incl`, not in seed). -/
theorem reduce_eq_bandProj {h : ℝ} (p : 0 ≤ h) (a : W.Bundle A) :
    v.reduce h A = W.bandProj (v.shift (-h) A) A := by sorry

/-- Missing: source `Loc/Subdivision.lean` (needs
`reduce_reduce_of_le`, not in seed). -/
theorem down_reduce {h k : ℝ} (p : 0 ≤ h) (le : h ≤ k)
    (A : W.C.Ob) :
    v.down k h A ⊚ v.reduce k A = v.reduce h A := by sorry

/-- Missing: source `Loc/Red.lean` (needs `mul_reduce`, not in
seed). -/
theorem reduce_shift (h : ℝ) (w : W.Place) (t : ℝ) (A : W.C.Ob) :
    v.reduce h (w.shift t A) = w.shiftArr t (v.reduce h A) := by
  sorry

/-- Missing: source `Loc/Reduction.lean` endpoint lemmas (not simp /
not exported in seed; `simpa`/`simp` goals in Lattice/Spec needed
them). -/
@[simp] theorem src_reduce (h : ℝ) (A : W.C.Ob) :
    (v.reduce h A).src = A := by sorry
@[simp] theorem tgt_reduce (h : ℝ) (A : W.C.Ob) :
    (v.reduce h A).tgt = v.red h A := by sorry

/-- Missing: source `Loc/Subdivision.lean` endpoint lemmas. -/
@[simp] theorem src_down (h k : ℝ) (A : W.C.Ob) :
    (v.down h k A).src = v.red h A := by sorry
theorem tgt_down {h k : ℝ} (p : 0 ≤ h) (le : h ≤ k) (A : W.C.Ob) :
    (v.down k h A).tgt = v.red h A := by sorry

/-- Missing: source `Loc/Red.lean` (needs `tapeProj` API /
`mul_eq_comp`+`reduce_mul`+`mul_reduce`, not in seed). -/
theorem map_reduce (h : ℝ) {U : W.C.Cut} (u : U ≤ A.full) :
    (v.reduce h A).map U = (v.tape h).full * U := by sorry
theorem im_redArr (h : ℝ) {f : W.C.Arr} (t : f.tgt = B) :
    (v.redArr h f).im = (v.reduce h B).map f.im := by sorry
theorem reduce_mul_reduce (h : ℝ) (A B : W.C.Ob) :
    v.reduce h A * v.reduce h B = v.reduce h (A * B) := by sorry

/-- Missing: source `Loc/{Red,Reduction,Killed}.lean` (needs
`tapeProj`/central tape/`power` API, not in seed). -/
theorem redArr_on (h : ℝ) {f : W.C.Arr}
    (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B) :
    Conjectures.Bsd.SeedC03.Sheet.Arr.On (v.redArr h f)
      (v.red h A) (v.red h B) := by sorry
@[simp] theorem redArr_id (h : ℝ) (A : W.C.Ob) :
    v.redArr h A.id = (v.red h A).id := by sorry
theorem redArr_reduce (h : ℝ) {f : W.C.Arr}
    (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B) :
    v.redArr h f ⊚ v.reduce h A = v.reduce h B ⊚ f := by sorry
theorem map_redArr_reduce (h : ℝ) {f : W.C.Arr}
    (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B)
    (U : W.C.Cut) :
    (v.redArr h f).map ((v.reduce h A).map U) =
      (v.reduce h B).map (f.map U) := by
  rw [← Arr.map_comp, v.redArr_reduce h hf, Arr.map_comp]
theorem redArr_redArr_of_le {h k : ℝ} (p : 0 ≤ k) (le : k ≤ h)
    (f : W.C.Arr) :
    v.redArr k (v.redArr h f) = v.redArr k f := by sorry
theorem reduce_reduce_of_le {h k : ℝ} (p : 0 ≤ k) (le : k ≤ h)
    (A : W.C.Ob) :
    v.reduce k (v.red h A) ⊚ v.reduce h A = v.reduce k A := by sorry
theorem killed_red {h : ℝ} (p : 0 ≤ h) (A : W.C.Ob) :
    v.Killed h (v.red h A) := by sorry
theorem tor_red {h : ℝ} (p : 0 ≤ h) (A : W.C.Ob) :
    W.Tor (v.red h A) := by sorry
theorem local_red {h : ℝ} (p : 0 ≤ h) (A : W.C.Ob) :
    v.Local (v.red h A) :=
  ⟨h, v.killed_red p A⟩
theorem d_red {h : ℝ} (p : 0 ≤ h) (a : W.Bundle A) :
    W.d (v.red h A) = v.weight * h * W.r A := by sorry
theorem red_eq_right (h : ℝ) (A : W.C.Ob) :
    v.red h A = A * v.tape h := by sorry
/-- Source `Loc/Reduction.lean` `central_tape` +
`Cat/Tensor/Central.lean` `Central.full_comm`; `Central` itself
is not in the seed, so the cut form is stated directly. -/
theorem tape_full_comm (h : ℝ) (U : W.C.Cut) :
    (v.tape h).full * U = U * (v.tape h).full := by sorry
theorem Killed.reduce_eq {v : W.Place} {h : ℝ} (a : v.Killed h A) :
    v.reduce h A = A.id := by sorry
theorem Killed.tape_mul {v : W.Place} {h : ℝ} (a : v.Killed h A)
    {U : W.C.Cut} (u : U ≤ A.full) :
    (v.tape h).full * U = U := by
  rw [← v.map_reduce h u, a.reduce_eq, Ob.map_id, inf_of_le_left u]
theorem ker_reduce (h : ℝ) (A : W.C.Ob) :
    (v.reduce h A).ker = v.power h A := by sorry
theorem power_le (h : ℝ) (A : W.C.Ob) :
    v.power h A ≤ A.full := by sorry
theorem power_one_mul (h : ℝ) (A : W.C.Ob) :
    v.power h 1 * A.full = v.power h A := by sorry
theorem power_one_mul_le (h : ℝ) (U : W.C.Cut) :
    v.power h 1 * U ≤ U :=
  calc v.power h 1 * U ≤ 1 * U :=
        mul_le_mul_left ((v.power_le h 1).trans_eq Ob.full_one) _
    _ = U := one_mul _

/-- Missing: source `Loc/Window.lean` (needs `red_shift`/
`reduce_shift`/`down_shift`/`up_shift`/`step_eq_incl` window
forms, not in seed). -/
theorem win_eq_red (l u : ℝ) (A : W.C.Ob) :
    v.win l u A = v.red (u - l) (v.shift u A) := by sorry
theorem winArr_eq_redArr (l u : ℝ) (f : W.C.Arr) :
    v.winArr l u f = v.redArr (u - l) (v.shiftArr u f) := by sorry
theorem winProj_eq_reduce (l u : ℝ) (A : W.C.Ob) :
    v.winProj l u A = v.reduce (u - l) (v.shift u A) := by sorry
theorem winProj_eq_bandProj {l u : ℝ} (p : l ≤ u)
    (a : W.Bundle A) :
    v.winProj l u A = W.bandProj (v.shift l A) (v.shift u A) := by
  sorry
theorem win_eq_band {l u : ℝ} (p : l ≤ u) (a : W.Bundle A) :
    v.win l u A = W.band (v.shift l A) (v.shift u A) := by sorry
theorem winDown_eq_down (i j k : ℝ) (A : W.C.Ob) :
    v.winDown i j k A = v.down (k - i) (k - j) (v.shift k A) := by
  sorry
theorem winUp_winProj (i j k : ℝ) (A : W.C.Ob) :
    v.winUp i j k A ⊚ v.winProj i j A =
      v.winProj i k A ⊚ v.step j k A := by sorry
theorem epi_winProj (l u : ℝ) (A : W.C.Ob) :
    (v.winProj l u A).Epi := by sorry
/-- Missing: source `Loc/Reduction.lean` `epi_reduce`
(needs `tapeProj`/`Epi.mul_id`, not in seed; the seed name
`epi_reduce`, if present, does not have the source
`(v) (h) (A)` shape -- `(v.epi_reduce (h := h) (A := A)).map_comap`
elaborated to a metavariable in run 51627179755). -/
theorem epi_reduce_aux (h : ℝ) (A : W.C.Ob) :
    (v.reduce h A).Epi := by sorry
theorem src_winDown (i j k : ℝ) (A : W.C.Ob) :
    (v.winDown i j k A).src = v.win i k A := by sorry
@[simp] theorem src_winProj (l u : ℝ) (A : W.C.Ob) :
    (v.winProj l u A).src = v.shift u A := by sorry
@[simp] theorem tgt_winProj (l u : ℝ) (A : W.C.Ob) :
    (v.winProj l u A).tgt = v.win l u A := by sorry
@[simp] theorem src_winUp (i j k : ℝ) (A : W.C.Ob) :
    (v.winUp i j k A).src = v.win i j A := by sorry
@[simp] theorem tgt_winUp (i j k : ℝ) (A : W.C.Ob) :
    (v.winUp i j k A).tgt = v.win i k A := by sorry
theorem exact_winUp_winDown {i j k : ℝ} (p : i ≤ j) (q : j ≤ k)
    (A : W.C.Ob) :
    Exact (v.winUp i j k A) (v.winDown i j k A) := by sorry

end Conjectures.Bsd.SeedC03.Coh.Place

/-! ### Source: `C03/Loc/Twist.lean` -/

namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Sheet.Arr Sheet.Ob Cut Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W : Coh} (v : W.Place) (t : ℝ) {A B : W.C.Ob}
theorem Bundle.shift (a : W.Bundle A) : W.Bundle (v.shift t A) :=
  (v.bundle_shift t).mpr a

namespace Place
@[simp] theorem tor_shift : W.Tor (v.shift t A) ↔ W.Tor A :=
  (v.isLine t).tor_mul

theorem d_shift (A) :
    W.d (v.shift t A) = W.d A + v.weight * t * W.r A := by
  rw [shift, (v.isLine t).d_mul, v.d_line]

theorem charge_shiftCut {U} (u : U ≤ A.full) :
    W.charge (v.shiftCut t U) =
      W.charge U + v.weight * t * len (W.η.cut U) := by
  rw [shiftCut, (v.isLine t).charge_full_mul u, v.d_line]

end Place
namespace Tor
theorem shift (a : W.Tor A) : W.Tor (v.shift t A) :=
  (v.tor_shift t).mpr a

theorem d_shift (a : W.Tor A) : W.d (v.shift t A) = W.d A := by
  rw [v.d_shift, a.r_eq, mul_zero, add_zero]

theorem charge_shiftCut (a : W.Tor A) {U} (u : U ≤ A.full) :
    W.charge (v.shiftCut t U) = W.charge U := by
  rw [v.charge_shiftCut t u, a.cut u]
  simp

end Tor
variable [W.Strict] {g : W.G.Arr}
theorem Integral.shift (h : W.Integral A B g) :
    W.Integral (v.shift t A) (v.shift t B) g :=
  (v.isLine t).integral h

theorem Isom.shift (h : W.Isom A B g) :
    W.Isom (v.shift t A) (v.shift t B) g :=
  (v.isLine t).isom h

theorem Below.shift (h : W.Below A B) :
    W.Below (v.shift t A) (v.shift t B) :=
  (v.isLine t).below h

namespace Place
theorem integral_shift :
    W.Integral (v.shift t A) (v.shift t B) g ↔ W.Integral A B g :=
  ⟨fun h => by simpa only [shift_neg_shift] using h.shift v (-t), fun h => h.shift v t⟩

@[simp] theorem eta_shift (A) :
    W.η.ob (v.shift t A) = W.η.ob A :=
  (v.isLine t).eta_ob _

theorem lift_shift (A B g) :
    W.lift (v.shift t A) (v.shift t B) g = v.shiftArr t (W.lift A B g) := by
  by_cases h : W.Integral A B g
  · exact (v.isLine t).lift_mul h
  rw [lift, dite_eq_right (mt (v.integral_shift t).mp h), lift, dite_eq_right h, shiftArr_zero_arr]

/-- Missing: source `Loc/Twist.lean` `central_line`/`shift_eq_right`
via `Line.central` and `Sheet.Ob.Central.mul_comm`
(`Cat/Tensor/Central.lean`), neither in the seed. -/
theorem shift_eq_right (X : W.C.Ob) :
    v.shift t X = X * (v.line t) := by sorry

theorem mul_shift (X Y : W.C.Ob) :
    v.shift t (X * Y) = X * v.shift t Y := by
  rw [shift_eq_right, shift_eq_right, mul_assoc]

theorem shift_comm (w : W.Place) (s) (X) :
    v.shift t (w.shift s X) = w.shift s (v.shift t X) := by
  rw [w.shift_eq_right, shift_mul, w.shift_eq_right]

theorem shift_mul_shift (s) (X Y : W.C.Ob) :
    v.shift t X * v.shift s Y = v.shift (t+s) (X * Y) := by
  rw [← shift_mul, ← mul_shift, ← shift_add]

end Place
end Conjectures.Bsd.SeedC03.Coh

/-! ### Source: `C03/Loc/ShiftSat.lean` -/

namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Sheet.Arr Sheet.Ob Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W : Coh} [W.Strict] (v : W.Place) (t : ℝ)
theorem Host.shift (h : W.Host A X) :
    W.Host (v.shift t A) X :=
  (v.isLine t).host_mul.mpr h

theorem Reg.shift (h : W.Reg A X) :
    W.Reg (v.shift t A) X :=
  (v.isLine t).reg h

theorem Visible.shift (h : W.Visible A X) :
    W.Visible (v.shift t A) X :=
  (v.isLine t).visible h

theorem Rational.shift (h : W.Rational A B g) :
    W.Rational (v.shift t A) (v.shift t B) g :=
  (v.isLine t).rational h

theorem Comm.shift (h : W.Comm A B) :
    W.Comm (v.shift t A) (v.shift t B) :=
  (v.isLine t).comm h

theorem Saturated.shift (h : W.Saturated A U) :
    W.Saturated (v.shift t A) (v.shiftCut t U) where
  le := v.shiftCut_le_full t h.le
  bundle := by rw [← v.shift_quot t h.le, v.bundle_shift]; exact h.bundle

namespace Place
theorem deg_shift (x : W.Reg A X) :
    W.deg (v.shift t A) X = W.deg A X + v.weight * t * len X := by
  rw [shift, (v.isLine t).deg_mul x, v.d_line]

theorem formGap_shift (h : W.Comm A B) :
    W.formGap (v.shift t A) (v.shift t B) = W.formGap A B :=
  (v.isLine t).formGap_mul h

end Place
end Conjectures.Bsd.SeedC03.Coh

/-! ### Source: `C03/Loc/Lattice.lean` -/

namespace Conjectures.Bsd.SeedC03.Coh.Place
open Sheet Sheet.Arr Sheet.Ob
set_option linter.unusedSectionVars false
variable {W : Coh} [W.Strict] (v : W.Place) {A B C D : W.C.Ob}
  {l u l' u' : ℝ}
theorem bound_shift (a : W.Bundle A) (t) :
    v.Bound t t A (v.shift t A) :=
  ⟨le_rfl, a, (a.shift v t).below, (a.shift v t).below⟩

namespace Bound
variable {v} (b : v.Bound l u A B)
include b
theorem left : W.Bundle A := b.bundle

theorem right : W.Bundle B := b.hi.left

theorem eta : W.η.ob B = W.η.ob A := by
  rw [b.hi.eta, eta_shift]

theorem r : W.r B = W.r A :=
  congrArg Ob.rk b.eta

theorem lat : v.Lat A B := ⟨l, u, b⟩

theorem widen (p : l' ≤ l) (q : u ≤ u') : v.Bound l' u' A B :=
  ⟨p.trans (b.le.trans q), b.bundle, (v.shift_mono p b.bundle).trans b.lo,
    b.hi.trans (v.shift_mono q b.bundle)⟩

theorem symm : v.Bound (-u) (-l) B A where
  le := neg_le_neg b.le
  bundle := b.right
  lo := by simpa using b.hi.shift v (-u)
  hi := by simpa using b.lo.shift v (-l)

theorem trans (d : v.Bound l' u' B C) :
    v.Bound (l+l') (u+u') A C where
  le := add_le_add b.le d.le
  bundle := b.bundle
  lo := by rw [add_comm, shift_add]; exact (b.lo.shift v l').trans d.lo
  hi := by rw [add_comm, shift_add]; exact d.hi.trans (b.hi.shift v u')

theorem shift_right (t) :
    v.Bound (l+t) (u+t) A (v.shift t B) :=
  b.trans (v.bound_shift b.right t)

theorem shift (w : W.Place) (t) :
    v.Bound l u (w.shift t A) (w.shift t B) where
  le := b.le
  bundle := b.bundle.shift w t
  lo := by rw [shift_comm]; exact b.lo.shift w t
  hi := by rw [shift_comm]; exact b.hi.shift w t

theorem mul (d : v.Bound l' u' C D) :
    v.Bound (l+l') (u+u') (A * C) (B * D) where
  le := add_le_add b.le d.le
  bundle := b.bundle.mul d.bundle
  lo := by rw [← shift_mul_shift]; exact b.lo.mul d.lo
  hi := by rw [← shift_mul_shift]; exact b.hi.mul d.hi

theorem plus (d : v.Bound l u C D) :
    v.Bound l u (A ⊞ C) (B ⊞ D) where
  le := b.le
  bundle := b.bundle.plus d.bundle
  lo := by rw [shift_plus]; exact b.lo.plus d.lo
  hi := by rw [shift_plus]; exact b.hi.plus d.hi

theorem tag (r) : v.Bound l u (A.tag r) (B.tag r) where
  le := b.le
  bundle := b.bundle.tag _
  lo := by rw [shift_tag]; exact b.lo.tag _
  hi := by rw [shift_tag]; exact b.hi.tag _

end Bound
theorem lat_shift (a : W.Bundle A) (t) : v.Lat A (v.shift t A) :=
  (v.bound_shift a t).lat

namespace Lat
variable {v} (b : v.Lat A B)
include b
theorem bound : ∃ l u, v.Bound l u A B := b

theorem left : W.Bundle A := by obtain ⟨_,_,h⟩ := b; exact h.left

theorem right : W.Bundle B := by obtain ⟨_,_,h⟩ := b; exact h.right

theorem eta : W.η.ob B = W.η.ob A := by obtain ⟨_,_,h⟩ := b; exact h.eta

theorem r : W.r B = W.r A := congrArg Ob.rk b.eta

theorem symm : v.Lat B A := by
  obtain ⟨_,_,h⟩ := b
  exact h.symm.lat

theorem trans (c : v.Lat B C) : v.Lat A C := by
  obtain ⟨_,_,h⟩ := b
  obtain ⟨_,_,k⟩ := c
  exact (h.trans k).lat

theorem shift_right (t) : v.Lat A (v.shift t B) :=
  b.trans (v.lat_shift b.right t)

theorem shift (w : W.Place) (t) : v.Lat (w.shift t A) (w.shift t B) := by
  obtain ⟨_,_,h⟩ := b
  exact (h.shift w t).lat

theorem common (d : v.Lat C D) :
    ∃ l u, v.Bound l u A B ∧ v.Bound l u C D := by
  obtain ⟨l,u,h⟩ := b
  obtain ⟨l',u',k⟩ := d
  exact ⟨min l l', max u u', h.widen (min_le_left ..) (le_max_left ..),
    k.widen (min_le_right ..) (le_max_right ..)⟩

theorem mul (d : v.Lat C D) : v.Lat (A * C) (B * D) := by
  obtain ⟨_,_,h,k⟩ := b.common d
  exact (h.mul k).lat

theorem plus (d : v.Lat C D) : v.Lat (A ⊞ C) (B ⊞ D) := by
  obtain ⟨_,_,h,k⟩ := b.common d
  exact (h.plus k).lat

theorem tag (r) : v.Lat (A.tag r) (B.tag r) := by
  obtain ⟨_,_,h⟩ := b
  exact (h.tag r).lat

/-- Larger and smaller lattices bound an interval of lattices. -/
theorem between (d : v.Lat A D) (lo : W.Below B C) (hi : W.Below C D) :
    v.Lat A C := by
  obtain ⟨l,u,h,k⟩ := b.common d
  exact ⟨l,u,h.le,h.bundle,h.lo.trans lo,hi.trans k.hi⟩

end Lat
variable {h : ℝ} {U V : W.C.Cut}
theorem modifCut_mul (h) (b : W.Below B A) (d : W.Below D C) :
    v.modifCut h (A * C) (B * D) = v.modifCut h A B * v.modifCut h C D := by
  unfold modifCut
  rw [b.incl_mul d, im_mul, ← reduce_mul_reduce,
    Arr.map_mul_cut
      (by simpa [src_reduce] using
        Conjectures.Bsd.SeedC03.Coh.Below.im_le B A)
      (by simpa [src_reduce] using
        Conjectures.Bsd.SeedC03.Coh.Below.im_le D C)]

theorem modif_shift (h) (w : W.Place) (t) (A U) :
    v.modif h (w.shift t A) (w.shiftCut t U) = w.shift t (v.modif h A U) := by
  unfold modif
  rw [reduce_shift,
    w.shift_sub t A ((v.reduce h A).comap U)
      (by simpa [src_reduce] using Arr.comap_le_full (v.reduce h A) U),
    shiftCut_comap]

section
variable (p : 0 ≤ h) (a : W.Bundle A)
include p a
theorem modif_eq_bandForm (U) :
    v.modif h A U = W.bandForm (v.shift (-h) A) A U := by
  rw [modif, v.reduce_eq_bandProj p a, bandForm]

theorem fullCut_modif (U) :
    W.FullCut A ((v.reduce h A).comap U) := by
  rw [v.reduce_eq_bandProj p a]
  exact (v.below_incoming p a).fullCut_band _

theorem im_modif (U) :
    (W.incl (v.modif h A U) A).im = (v.reduce h A).comap U :=
  (v.fullCut_modif p a U).im_incl

theorem modif_below (U) :
    W.Below (v.modif h A U) A :=
  (v.fullCut_modif p a U).below

theorem below_modif (U) :
    W.Below (v.shift (-h) A) (v.modif h A U) := by
  rw [v.modif_eq_bandForm p a]
  exact (v.below_incoming p a).bandForm_left _

theorem bound_modif (U) :
    v.Bound (-h) 0 A (v.modif h A U) :=
  ⟨neg_nonpos.mpr p, a, v.below_modif p a U, by
    rw [shift_zero]; exact v.modif_below p a U⟩

theorem modifCut_modif (u : U ≤ (v.red h A).full) :
    v.modifCut h A (v.modif h A U) = U := by
  rw [modifCut, v.im_modif p a,
    (v.epi_reduce_aux h A).map_comap (V := U) (by simpa [tgt_reduce] using u)]

end
theorem below_modif_iff (p : 0 ≤ h) (b : W.Below B A) (U) :
    W.Below B (v.modif h A U) ↔ v.modifCut h A B ≤ U := by
  rw [b.below_iff (v.modif_below p b.right U), v.im_modif p b.right,
    modifCut,
    (Arr.map_le_iff_le_comap (f := v.reduce h A)
      (U := (W.incl B A).im) (V := U)
      (by simpa [src_reduce] using
        Conjectures.Bsd.SeedC03.Coh.Below.im_le B A)).symm]

theorem integral_modif_iff {g} (p : 0 ≤ h) (i : W.Integral A B g)
    (u : U ≤ (v.red h A).full) (V) :
    W.Integral (v.modif h A U) (v.modif h B V) g ↔
      (v.redArr h (W.lift A B g)).map U ≤ V := by
  unfold modif
  rw [(v.fullCut_modif p i.left U).integral_iff
      (v.fullCut_modif p i.right V) i,
    ← Arr.map_le_iff_le_comap (f := v.reduce h B)
      (U := (W.lift A B g).map ((v.reduce h A).comap U)) (V := V)
      (by simpa [src_reduce] using Arr.map_le_full (W.lift A B g) ((v.reduce h A).comap U)),
    ← v.map_redArr_reduce h (W.lift_on ..),
    (v.epi_reduce_aux h A).map_comap (by simpa [tgt_reduce] using u)]

theorem modif_mul_le (p : 0 ≤ h) (a : W.Bundle A) (b : W.Bundle B)
    (u : U ≤ (v.red h A).full) (w : V ≤ (v.red h B).full) :
    W.Below (v.modif h A U * v.modif h B V) (v.modif h (A * B) (U * V)) := by
  have i := v.modif_below p a U
  have j := v.modif_below p b V
  rw [v.below_modif_iff p (i.mul j), v.modifCut_mul h i j,
      v.modifCut_modif p a u, v.modifCut_modif p b w]

theorem modif_down {k} (p : 0 ≤ h) (le : h ≤ k) (A U) :
    v.modif k A ((v.down k h A).comap U) = v.modif h A U := by
  unfold modif
  rw [← comap_comp
      (show (v.reduce k A).tgt = (v.down k h A).src by
        rw [tgt_reduce, src_down]) U,
    v.down_reduce p le]

section
variable (l u)
theorem latticeOf_eq_modif (A U) :
    v.latticeOf l u A U = v.modif (u-l) (v.shift u A) U := by
  rw [latticeOf, winProj_eq_reduce, modif]

theorem latticeCut_eq_modifCut (A B) :
    v.latticeCut l u A B = v.modifCut (u-l) (v.shift u A) B := by
  rw [latticeCut, winProj_eq_reduce, modifCut]

theorem shift_latticeOf (t) (A U) :
    v.shift t (v.latticeOf l u A U) = v.latticeOf (l+t) (u+t) A (v.shiftCut t U) := by
  rw [latticeOf_eq_modif, ← modif_shift, latticeOf_eq_modif,
      ← shift_add, add_comm t u, add_sub_add_right_eq_sub]

end
theorem latticeOf_neg_zero (h A U) : v.latticeOf (-h) 0 A U = v.modif h A U := by
  simp [latticeOf_eq_modif]

theorem latticeCut_neg_zero (h A B) : v.latticeCut (-h) 0 A B = v.modifCut h A B := by
  simp [latticeCut_eq_modifCut]

section
variable (p : l ≤ u) (a : W.Bundle A)
include p a
theorem latticeOf_eq_bandForm (U) :
    v.latticeOf l u A U = W.bandForm (v.shift l A) (v.shift u A) U := by
  rw [latticeOf, winProj_eq_bandProj v p a, bandForm]

theorem latticeCut_eq_bandCut (B) :
    v.latticeCut l u A B = W.bandCut (v.shift l A) (v.shift u A) B := by
  rw [latticeCut, winProj_eq_bandProj v p a, bandCut]

theorem bound_latticeOf (U) :
    v.Bound l u A (v.latticeOf l u A U) := by
  have b := v.shift_mono p a
  rw [v.latticeOf_eq_bandForm p a]
  exact ⟨p,a,b.bandForm_left _, b.bandForm_right _⟩

theorem latticeCut_latticeOf (s : U ≤ (v.win l u A).full) :
    v.latticeCut l u A (v.latticeOf l u A U) = U := by
  rw [latticeCut_eq_modifCut, latticeOf_eq_modif]
  rw [win_eq_red] at s
  exact v.modifCut_modif (sub_nonneg.mpr p) (a.shift v _) s

theorem im_latticeOf (U) :
    (W.incl (v.latticeOf l u A U) (v.shift u A)).im = (v.winProj l u A).comap U := by
  rw [v.latticeOf_eq_bandForm p a, (v.shift_mono p a).im_bandForm, v.winProj_eq_bandProj p a]

theorem d_latticeOf (s : U ≤ (v.win l u A).full) :
    W.d (v.latticeOf l u A U) = W.d (v.shift l A) + W.charge U := by
  rw [v.latticeOf_eq_bandForm p a]
  rw [v.win_eq_band p a] at s
  exact (v.shift_mono p a).d_bandForm s

theorem latticeOf_mono (d : U ≤ V) :
    W.Below (v.latticeOf l u A U) (v.latticeOf l u A V) := by
  rw [v.latticeOf_eq_bandForm p a, v.latticeOf_eq_bandForm p a]
  exact (v.shift_mono p a).bandForm_mono d

theorem latticeOf_bot : v.latticeOf l u A ⊥ = v.shift l A := by
  rw [v.latticeOf_eq_bandForm p a, (v.shift_mono p a).bandForm_bot]

theorem latticeOf_full : v.latticeOf l u A (v.win l u A).full = v.shift u A := by
  rw [v.latticeOf_eq_bandForm p a, v.win_eq_band p a, (v.shift_mono p a).bandForm_full]

end
namespace Bound
variable {v} (b : v.Bound l u A B)
include b
theorem latticeOf_latticeCut : v.latticeOf l u A (v.latticeCut l u A B) = B := by
  rw [v.latticeOf_eq_bandForm b.le b.bundle, v.latticeCut_eq_bandCut b.le b.bundle]
  exact b.lo.bandForm_bandCut b.hi

theorem comap_latticeCut :
    (v.winProj l u A).comap (v.latticeCut l u A B) = (W.incl B (v.shift u A)).im := by
  rw [← v.im_latticeOf b.le b.bundle, b.latticeOf_latticeCut]

theorem charge_latticeCut :
    W.charge (v.latticeCut l u A B) = W.d B - W.d (v.shift l A) := by
  rw [v.latticeCut_eq_bandCut b.le b.bundle, b.lo.charge_bandCut b.hi]

theorem latticeCut_inj (c : v.Bound l u A C) :
    v.latticeCut l u A B = v.latticeCut l u A C ↔ B = C :=
  ⟨fun e => by rw [← b.latticeOf_latticeCut, e, c.latticeOf_latticeCut], congrArg _⟩

end Bound
theorem integral_latticeOf_iff {g} (p : l ≤ u) (i : W.Integral A B g)
    (s : U ≤ (v.win l u A).full) (V) :
    W.Integral (v.latticeOf l u A U) (v.latticeOf l u B V) g ↔
      (v.winArr l u (W.lift A B g)).map U ≤ V := by
  rw [win_eq_red] at s
  rw [latticeOf_eq_modif, latticeOf_eq_modif,
      v.integral_modif_iff (sub_nonneg.mpr p) (i.shift v u) s,
      lift_shift, winArr_eq_redArr]

theorem latticeOf_winDown {m} (p : l ≤ m) (q : m ≤ u) (A U) :
    v.latticeOf l u A ((v.winDown l m u A).comap U) = v.latticeOf m u A U := by
  rw [latticeOf_eq_modif, winDown_eq_down, latticeOf_eq_modif]
  exact v.modif_down (sub_nonneg.mpr q) (sub_le_sub_left p u) _ _

theorem winUp_latticeCut {m} (q : m ≤ u) (b : W.Below B (v.shift m A)) (l) :
    (v.winUp l m u A).map (v.latticeCut l m A B) = v.latticeCut l u A B := by
  have a := (v.bundle_shift m).mp b.right
  rw [latticeCut, ← map_comp, winUp_winProj, v.step_eq_incl q a,
       map_comp, b.im_trans (v.shift_mono q a), latticeCut]

theorem latticeOf_winUp {m} (p : l ≤ m) (q : m ≤ u) (a : W.Bundle A)
    (s : U ≤ (v.win l m A).full) :
    v.latticeOf l u A ((v.winUp l m u A).map U) = v.latticeOf l m A U := by
  have b := v.bound_latticeOf p a U
  have t := v.winUp_latticeCut q b.hi l
  rw [v.latticeCut_latticeOf p a s] at t
  rw [t, (b.widen le_rfl q).latticeOf_latticeCut]

end Conjectures.Bsd.SeedC03.Coh.Place

/-! ### Source: `C03/Loc/Spec/Basic.lean` -/

namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Ob Arr Cut Conjectures.Bsd.SeedC03.HeckeWeil.AR
set_option linter.unusedSectionVars false
variable {W : Coh} [W.Strict] {A B : W.C.Ob} {X Y : W.G.Cut} {U : W.C.Cut} {f : W.C.Arr}
  {h k : ℝ} {v : W.Place}
namespace Place.Dom
theorem inf (a : v.Dom A X) (b : v.Dom A Y) : v.Dom A (X ⊓ Y) :=
  ⟨⟨a.bundle, inf_le_left.trans a.le⟩, by
    by_cases e : v.Extended
    · exact .inl e
    · exact .inr ((a.ok.resolve_left e).inf (b.ok.resolve_left e))⟩

theorem sup (a : v.Dom A X) (b : v.Dom A Y) : v.Dom A (X ⊔ Y) :=
  ⟨⟨a.bundle, sup_le a.le b.le⟩, by
    by_cases e : v.Extended
    · exact .inl e
    · exact .inr ((a.ok.resolve_left e).sup (b.ok.resolve_left e))⟩

theorem mul (a : v.Dom A X) (b : v.Dom B Y) : v.Dom (A * B) (X * Y) :=
  ⟨a.toHost.mul b.toHost, by
    by_cases e : v.Extended
    · exact .inl e
    · exact .inr ((a.ok.resolve_left e).mul (b.ok.resolve_left e))⟩

theorem map (a : v.Dom A X) (b : W.Bundle B) (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B)) :
    v.Dom B ((W.η.arr f).map X) :=
  ⟨⟨b, by rw [← hf.tgt, ← W.η.tgt_arr]; exact Arr.map_le_full _ _⟩,
    a.ok.imp_right (fun h => h.map b hf)⟩

theorem comap (b : v.Dom B Y) (a : W.Bundle A) (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B)) :
    v.Dom A ((W.η.arr f).comap Y) :=
  ⟨⟨a, by rw [← hf.src, ← W.η.src_arr]; exact Arr.comap_le_full _ _⟩,
    b.ok.imp_right (fun h => h.comap a hf)⟩

end Place.Dom
theorem Bundle.dom_full (a : W.Bundle A) (v : W.Place) : v.Dom A (W.η.ob A).full :=
  a.reg_full.dom v

theorem Bundle.dom_bot (a : W.Bundle A) (v : W.Place) : v.Dom A ⊥ :=
  a.reg_bot.dom v

/-! ## Rational specialization -/

namespace Reg
variable (a : W.Reg A X)
include a
theorem spec_eq (v : W.Place) (p : 0 ≤ h) :
    v.spec h A X = (v.tape h).full * W.sat A X :=
  v.spec_reg p a

theorem spec_eq_reduce (v : W.Place) (p : 0 ≤ h) :
    v.spec h A X = (v.reduce h A).map (W.sat A X) := by
  rw [v.map_reduce h a.sat_le, a.spec_eq v p]

theorem im_red_inc (v : W.Place) (p : 0 ≤ h) :
    (v.redArr h (W.inc A X)).im = v.spec h A X := by
  rw [v.im_redArr h (W.tgt_inc ..), a.im_inc, a.spec_eq_reduce v p]

/-- Missing: source `Loc/Spec/Basic.lean` `mono_red_inc` (needs
`shortExact_red`, not in seed). -/
theorem mono_red_inc (v : W.Place) (h : ℝ) :
    (v.redArr h (W.inc A X)).Mono := by sorry

theorem spec_mul_killed (p : 0 ≤ h) (b : v.Killed h B) (u : U ≤ B.full) :
    v.spec h A X * U = W.sat A X * U := by
  rw [a.spec_eq v p, v.tape_full_comm, mul_assoc, b.tape_mul u]

end Reg
namespace Place
theorem spec_full (v : W.Place) (p : 0 ≤ h) (a : W.Bundle A) :
    v.spec h A (W.η.ob A).full = (v.red h A).full := by
  rw [a.reg_full.spec_eq v p, sat_full, red, full_mul]

theorem spec_bot (v : W.Place) (p : 0 ≤ h) (a : W.Bundle A) :
    v.spec h A ⊥ = ⊥ := by
  rw [a.reg_bot.spec_eq v p, a.sat_bot]
  simp

/-! ## Specialization on its domain -/

namespace Dom
theorem spec_le (a : v.Dom A X) (p : 0 ≤ h) :
    v.spec h A X ≤ (v.red h A).full := by
  rcases a.ok with e | r
  · exact e.spec_le p a.toHost
  · rw [← r.im_red_inc v p, ← (v.redArr_on h (W.inc_on A X)).tgt]
    exact Arr.im_le_full _

theorem charge_spec (a : v.Dom A X) (p : 0 ≤ h) :
    W.charge (v.spec h A X) = v.weight * h * len X := by
  rcases a.ok with e | r
  · exact e.charge_spec p a.toHost
  · rw [← r.im_red_inc v p,
      W.d_im (f := v.redArr h (W.inc A X))
        (A := v.red h (W.pre A X))
        (v.redArr_on h (W.inc_on A X)).src (r.mono_red_inc v h),
      v.d_red p r.bundle_pre, r.r_pre]

theorem map_spec (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom B Y)
    (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B)) (le : (W.η.arr f).map X ≤ Y) :
    (v.redArr h f).map (v.spec h A X) ≤ v.spec h B Y := by
  by_cases e : v.Extended
  · exact e.map_spec p a.toHost b.toHost hf le
  have r := a.ok.resolve_left e
  have s := b.ok.resolve_left e
  rw [r.spec_eq_reduce v p, s.spec_eq_reduce v p, v.map_redArr_reduce h hf]
  exact (v.reduce h B).map_mono (r.map_sat_le s hf le)

theorem mono (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom A Y) (le : X ≤ Y) :
    v.spec h A X ≤ v.spec h A Y := by
  have i : (W.η.arr A.id).map X ≤ Y := by
    rw [W.η.arr_idT, Ob.map_id, inf_of_le_left a.le]
    exact le
  have j := a.map_spec p b (by wt) i
  rwa [redArr_id, Ob.map_id, inf_of_le_left (a.spec_le p)] at j

theorem down_spec (a : v.Dom A X) (p : 0 ≤ k) (le : k ≤ h) :
    (v.down h k A).map (v.spec h A X) = v.spec k A X := by
  rcases a.ok with e | r
  · exact e.down_spec p le a.toHost
  · rw [down, r.spec_eq_reduce v (p.trans le), r.spec_eq_reduce v p,
      ← Arr.map_comp, v.reduce_reduce_of_le p le]

theorem spec_mul (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom B Y) :
    v.spec h (A * B) (X * Y) = v.spec h A X * v.spec h B Y := by
  by_cases e : v.Extended
  · exact e.spec_mul p a.toHost b.toHost
  have r := a.ok.resolve_left e
  have s := b.ok.resolve_left e
  rw [(r.mul s).spec_eq_reduce v p, r.spec_eq_reduce v p,
    s.spec_eq_reduce v p, r.sat_mul s, ← v.reduce_mul_reduce h A B,
    Arr.map_mul_cut (by simpa [src_reduce] using r.sat_le)
      (by simpa [src_reduce] using s.sat_le)]

theorem exchange (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B)
    (u : U ≤ (v.red h B).full) :
    v.spec h A X * (v.red h B).full ⊓ (v.red h A).full * U = v.spec h A X * U := by
  rcases a.ok with e | r
  · exact e.exchange p a.toHost b u
  · have t := v.killed_red p B
    rw [r.spec_mul_killed p t le_rfl, r.spec_mul_killed p t u, v.red_eq_right h A,
      full_mul, mul_assoc, t.tape_mul u]
    exact r.saturated.exchange u

theorem charge_mul (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B)
    (u : U ≤ (v.red h B).full) :
    W.charge (v.spec h A X * U) = len X * W.charge U := by
  rcases a.ok with e | r
  · exact e.charge_mul p a.toHost b u
  · rw [r.spec_mul_killed p (v.killed_red p B) u, r.saturated.charge_mul a.bundle u,
      r.eta_sat, (v.tor_red p B).cut u, Cut.len_bot, mul_zero, add_zero]

theorem spec_mul_red_full (a : v.Dom A X) (p : 0 ≤ h)
    (b : W.Bundle B) :
    v.spec h (A * B) (X * (W.η.ob B).full) =
      v.spec h A X * (v.red h B).full := by
  rw [a.spec_mul p (b.dom_full v), v.spec_full p b]

theorem spec_red_full_mul (a : v.Dom A X) (p : 0 ≤ h)
    (b : W.Bundle B) :
    v.spec h (B * A) ((W.η.ob B).full * X) =
      (v.red h B).full * v.spec h A X := by
  rw [(b.dom_full v).spec_mul p a, v.spec_full p b]

theorem spec_mul_full (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B) :
    v.spec h (A * B) (X * (W.η.ob B).full) =
      v.spec h A X * B.full := by
  rw [a.spec_mul_red_full p b, red, Ob.full_mul, ← mul_assoc,
    ← v.tape_full_comm, (v.killed_red p A).tape_mul (a.spec_le p)]

theorem spec_full_mul (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B) :
    v.spec h (B * A) ((W.η.ob B).full * X) =
      B.full * v.spec h A X := by
  rw [a.spec_red_full_mul p b, red, Ob.full_mul, v.tape_full_comm,
    mul_assoc, (v.killed_red p A).tape_mul (a.spec_le p)]

theorem shift (a : v.Dom A X) (w : W.Place) (t : ℝ) :
    v.Dom (w.shift t A) X := by
  simpa only [eta_line, full_one, one_mul, Place.shift, shiftCut] using
    ((w.bundle_line t).dom_full v).mul a

theorem spec_shift (a : v.Dom A X) (p : 0 ≤ h) (w : W.Place)
    (t : ℝ) :
    v.spec h (w.shift t A) X = w.shiftCut t (v.spec h A X) := by
  simpa only [eta_line, full_one, one_mul, Place.shift, shiftCut] using
    a.spec_full_mul p (w.bundle_line t)

theorem spec_inf_le (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom A Y) :
    v.spec h A (X ⊓ Y) ≤ v.spec h A X ⊓ v.spec h A Y :=
  le_inf ((a.inf b).mono p a inf_le_left) ((a.inf b).mono p b inf_le_right)

theorem gap_spec_le (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom A Y) :
    W.charge.gap (v.spec h A X) (v.spec h A Y) ≤
      v.weight * h * gap X Y := by
  rw [Charge.gap, gap, mul_sub, ← a.charge_spec p,
    ← (a.inf b).charge_spec p]
  exact sub_le_sub_left
    ((v.tor_red p A).charge_mono_le
      (inf_le_left.trans (a.spec_le p)) (a.spec_inf_le p b)) _

theorem le_spec_sup (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom A Y) :
    v.spec h A X ⊔ v.spec h A Y ≤ v.spec h A (X ⊔ Y) :=
  sup_le (a.mono p (a.sup b) le_sup_left) (b.mono p (a.sup b) le_sup_right)

theorem map_spec_le (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B) (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B)) :
    (v.redArr h f).map (v.spec h A X) ≤ v.spec h B ((W.η.arr f).map X) :=
  a.map_spec p (a.map b hf) hf le_rfl

theorem spec_comap_le (b : v.Dom B Y) (p : 0 ≤ h) (a : W.Bundle A) (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B)) :
    v.spec h A ((W.η.arr f).comap Y) ≤ (v.redArr h f).comap (v.spec h B Y) := by
  have c := b.comap a hf
  rw [← Arr.map_le_iff_le_comap (f := v.redArr h f)
    (U := v.spec h A ((W.η.arr f).comap Y)) (V := v.spec h B Y)
    (by rw [(v.redArr_on h hf).src]; exact c.spec_le p)]
  exact c.map_spec p b hf (by rw [Arr.map_comap]; exact inf_le_right)

end Dom
end Place
end Conjectures.Bsd.SeedC03.Coh

/-! ### Source: `C03/Loc/WinSpec.lean` -/

namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Sheet.Arr Sheet.Ob Conjectures.Bsd.SeedC03.HeckeWeil.AR

namespace Place.Dom
variable {W : Coh} [W.Strict] {v : W.Place}
  {A B : W.C.Ob} {X Y : W.G.Cut}

/-- Missing: source `Loc/WinSpec.lean` `up_spec` (needs
`incoming`/`exact_up_down`/`mono_up`, not in seed). -/
theorem up_spec {h k : ℝ} (x : v.Dom A X) (p : 0 ≤ h) (s : h ≤ k) :
    (v.up h k A).comap (v.spec k A X) =
      v.shiftCut (h - k) (v.spec h A X) := by sorry

variable {l m u : ℝ} (x : v.Dom A X)
include x

theorem winSpec_eq_spec (p : l ≤ u) :
    v.winSpec l u A X = v.spec (u - l) (v.shift u A) X :=
  (x.spec_shift (sub_nonneg.mpr p) v u).symm

theorem winSpec_le (p : l ≤ u) :
    v.winSpec l u A X ≤ (v.win l u A).full :=
  v.shiftCut_le_full u (x.spec_le (sub_nonneg.mpr p))

theorem charge_winSpec (p : l ≤ u) :
    W.charge (v.winSpec l u A X) = v.weight * (u - l) * len X := by
  rw [x.winSpec_eq_spec p, (x.shift v u).charge_spec (sub_nonneg.mpr p)]

theorem winDown_winSpec (p : l ≤ m) (q : m ≤ u) :
    (v.winDown l m u A).map (v.winSpec l u A X) =
      v.winSpec m u A X := by
  rw [v.winDown_eq_down, x.winSpec_eq_spec (p.trans q),
    x.winSpec_eq_spec q]
  exact (x.shift v u).down_spec (sub_nonneg.mpr q)
    (sub_le_sub_left p u)

theorem winUp_winSpec (p : l ≤ m) (q : m ≤ u) :
    (v.winUp l m u A).comap (v.winSpec l u A X) =
      v.winSpec l m A X := by
  unfold Place.winUp Place.winSpec
  rw [← v.shiftCut_comap,
    x.up_spec (sub_nonneg.mpr p) (sub_le_sub_right q l),
    ← v.shiftCut_add, show u + (m - l - (u - l)) = m by ring]

theorem winSpec_mono (p : l ≤ u) (y : v.Dom A Y) (le : X ≤ Y) :
    v.winSpec l u A X ≤ v.winSpec l u A Y :=
  v.shiftCut_mono u (x.mono (sub_nonneg.mpr p) y le)

theorem map_winSpec (p : l ≤ u) (y : v.Dom B Y) {f : W.C.Arr}
    (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B)
    (le : (W.η.arr f).map X ≤ Y) :
    (v.winArr l u f).map (v.winSpec l u A X) ≤
      v.winSpec l u B Y := by
  unfold Place.winArr Place.winSpec
  rw [← v.shiftCut_map]
  exact v.shiftCut_mono u (x.map_spec (sub_nonneg.mpr p) y hf le)

theorem winSpec_shift (p : l ≤ u) (w : W.Place) (t : ℝ) :
    v.winSpec l u (w.shift t A) X =
      w.shiftCut t (v.winSpec l u A X) := by
  unfold Place.winSpec
  rw [x.spec_shift (sub_nonneg.mpr p), v.shiftCut_comm]

theorem winSpec_mul_winSpec (p : l ≤ u) (y : v.Dom B Y)
    {l' u' : ℝ} (e : u' - l' = u - l) :
    v.winSpec l u A X * v.winSpec l' u' B Y =
      v.winSpec (l + u') (u + u') (A * B) (X * Y) := by
  unfold Place.winSpec
  rw [v.shiftCut_mul_shiftCut, e, add_sub_add_right_eq_sub,
    x.spec_mul (sub_nonneg.mpr p) y]

theorem winSpec_mul_full (p : l ≤ u) (b : W.Bundle B) :
    v.winSpec l u (A * B) (X * (W.η.ob B).full) =
      v.winSpec l u A X * B.full := by
  unfold Place.winSpec
  rw [x.spec_mul_full (sub_nonneg.mpr p) b, v.shiftCut_mul]

theorem winSpec_full_mul (p : l ≤ u) (b : W.Bundle B) :
    v.winSpec l u (B * A) ((W.η.ob B).full * X) =
      B.full * v.winSpec l u A X := by
  unfold Place.winSpec
  rw [x.spec_full_mul (sub_nonneg.mpr p) b, v.mul_shiftCut]

theorem gap_winSpec_le (p : l ≤ u) (y : v.Dom A Y) :
    W.charge.gap (v.winSpec l u A X) (v.winSpec l u A Y) ≤
      v.weight * (u - l) * gap X Y := by
  rw [x.winSpec_eq_spec p, y.winSpec_eq_spec p]
  exact (x.shift v u).gap_spec_le (sub_nonneg.mpr p) (y.shift v u)

end Place.Dom

namespace Place
variable {W : Coh} (v : W.Place) {l u : ℝ}

theorem shiftCut_winSpec (l u t : ℝ) (A : W.C.Ob) (X : W.G.Cut) :
    v.shiftCut t (v.winSpec l u A X) =
      v.winSpec (l + t) (u + t) A X := by
  unfold Place.winSpec
  rw [← v.shiftCut_add, add_sub_add_right_eq_sub, add_comm t u]

theorem winSpec_neg_zero (h : ℝ) (A : W.C.Ob) (X : W.G.Cut) :
    v.winSpec (-h) 0 A X = v.spec h A X := by
  simp [Place.winSpec]

variable [W.Strict] {A : W.C.Ob}

theorem winSpec_bot (p : l ≤ u) (a : W.Bundle A) :
    v.winSpec l u A ⊥ = ⊥ := by
  rw [Place.winSpec, spec_bot v (sub_nonneg.mpr p) a, v.shiftCut_bot]

theorem winSpec_full (p : l ≤ u) (a : W.Bundle A) :
    v.winSpec l u A (W.η.ob A).full = (v.win l u A).full := by
  rw [Place.winSpec, spec_full v (sub_nonneg.mpr p) a,
    v.shiftCut_full, Place.win]

end Place

namespace Reg
variable {W : Coh} [W.Strict] {A : W.C.Ob} {X : W.G.Cut}
variable (x : W.Reg A X) (v : W.Place) {l u : ℝ}
include x

theorem winSpec_eq_proj (p : l ≤ u) :
    v.winSpec l u A X =
      (v.winProj l u A).map (W.sat (v.shift u A) X) := by
  rw [(x.dom v).winSpec_eq_spec p, v.winProj_eq_reduce]
  exact (x.shift v u).spec_eq_reduce v (sub_nonneg.mpr p)

end Reg
end Conjectures.Bsd.SeedC03.Coh

/-! ### Source: `C03/Loc/Panel.lean` -/

namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Sheet.Arr Sheet.Ob Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W : Coh} [W.Strict] {A B C : W.C.Ob} {X Y : W.G.Cut}
theorem Comm.dom_iff {v : W.Place} (h : W.Comm A B) : v.Dom A X ↔ v.Dom B X :=
  ⟨fun x => ⟨h.host_iff.mp x.toHost, (or_congr Iff.rfl h.reg_iff).mp x.ok⟩,
   fun x => ⟨h.host_iff.mpr x.toHost, (or_congr Iff.rfl h.reg_iff).mpr x.ok⟩⟩

namespace Place
variable (v : W.Place) {l m u : ℝ} {U V : W.C.Cut}
theorem comm_shift_right (a : W.Bundle A) (t) :
    W.Comm A (v.shift t A) := by
  rcases le_total t 0 with p | p
  · simpa using (v.shift_mono p a).comm.symm
  · exact (v.below_outgoing p a).comm

theorem meet_shift (t) (h : W.Comm A B) :
    W.meet (v.shift t A) (v.shift t B) = v.shift t (W.meet A B) :=
  h.mul_meet (v.bundle_line t)

theorem join_shift (t) (h : W.Comm A B) :
    W.join (v.shift t A) (v.shift t B) = v.shift t (W.join A B) :=
  h.mul_join (v.bundle_line t)

namespace Bound
variable {v} (b : v.Bound l u A B)
include b
theorem comm : W.Comm A B :=
  (v.comm_shift_right b.bundle _).trans b.lo.comm

variable (c : v.Bound l u A C)
include c
theorem meet : v.Bound l u A (W.meet B C) :=
  ⟨b.le, b.bundle, b.lo.meet c.lo, b.hi.meet_below c.hi⟩

theorem join : v.Bound l u A (W.join B C) :=
  ⟨b.le, b.bundle, b.lo.trans (b.hi.comm_left c.hi).join_left, b.hi.join c.hi⟩

theorem latticeCut_join :
    v.latticeCut l u A (W.join B C) = v.latticeCut l u A B ⊔ v.latticeCut l u A C := by
  unfold latticeCut
  rw [b.hi.im_join c.hi, Arr.map_sup]

theorem latticeCut_meet :
    v.latticeCut l u A (W.meet B C) = v.latticeCut l u A B ⊓ v.latticeCut l u A C := by
  have e :
      (v.winProj l u A).comap (v.latticeCut l u A (W.meet B C)) =
      (v.winProj l u A).comap (v.latticeCut l u A B ⊓ v.latticeCut l u A C) := by
    rw [Arr.comap_inf, (b.meet c).comap_latticeCut,
      b.comap_latticeCut, c.comap_latticeCut, b.hi.im_meet c.hi]
  have hle : ∀ D : W.C.Ob,
      v.latticeCut l u A D ≤ (v.winProj l u A).tgt.full :=
    fun D => Arr.map_le_full ..
  rw [← (v.epi_winProj l u A).map_comap (hle (W.meet B C)),
      e, (v.epi_winProj l u A).map_comap (inf_le_left.trans (hle B))]

theorem gap_latticeCut :
    W.charge.gap (v.latticeCut l u A B) (v.latticeCut l u A C) = W.formGap B C := by
  rw [Charge.gap, ← b.latticeCut_meet c,
    b.charge_latticeCut, (b.meet c).charge_latticeCut,
    (b.hi.comm_left c.hi).gap_meet]
  ring

end Bound
namespace Lat
variable {v}
theorem comm (b : v.Lat A B) : W.Comm A B := by
  obtain ⟨_,_,h⟩ := b
  exact h.comm

theorem meet (b : v.Lat A B) (c : v.Lat A C) : v.Lat A (W.meet B C) := by
  obtain ⟨_,_,h,k⟩ := b.common c
  exact (h.meet k).lat

theorem join (b : v.Lat A B) (c : v.Lat A C) : v.Lat A (W.join B C) := by
  obtain ⟨_,_,h,k⟩ := b.common c
  exact (h.join k).lat

end Lat
section
variable (p : l ≤ u) (a : W.Bundle A)
  (s : U ≤ (v.win l u A).full) (t : V ≤ (v.win l u A).full)
include p a s t
theorem latticeOf_inf :
    v.latticeOf l u A (U ⊓ V) = W.meet (v.latticeOf l u A U) (v.latticeOf l u A V) := by
  apply ((v.bound_latticeOf p a _).latticeCut_inj
    ((v.bound_latticeOf p a U).meet (v.bound_latticeOf p a V))).mp
  rw [(v.bound_latticeOf p a U).latticeCut_meet (v.bound_latticeOf p a V),
    v.latticeCut_latticeOf p a (inf_le_left.trans s),
    v.latticeCut_latticeOf p a s, v.latticeCut_latticeOf p a t]

theorem latticeOf_sup :
    v.latticeOf l u A (U ⊔ V) = W.join (v.latticeOf l u A U) (v.latticeOf l u A V) := by
  apply ((v.bound_latticeOf p a _).latticeCut_inj
    ((v.bound_latticeOf p a U).join (v.bound_latticeOf p a V))).mp
  rw [(v.bound_latticeOf p a U).latticeCut_join (v.bound_latticeOf p a V),
    v.latticeCut_latticeOf p a (sup_le s t),
    v.latticeCut_latticeOf p a s, v.latticeCut_latticeOf p a t]

end
section
variable (p : l ≤ m) (q : m ≤ u) (a : W.Bundle A)
include p q a
theorem latticeOf_im_winUp :
    v.latticeOf l u A (v.winUp l m u A).im = v.shift m A := by
  have e := v.latticeOf_winUp p q a le_rfl
  rw [Arr.map_full (v.src_winUp l m u A), v.latticeOf_full p a] at e
  exact e

variable (s : U ≤ (v.win l u A).full)
include s
theorem meet_latticeOf_shift :
    W.meet (v.latticeOf l u A U) (v.shift m A) =
      v.latticeOf l m A ((v.winUp l m u A).comap U) := by
  have r := p.trans q
  rw [← v.latticeOf_im_winUp p q a,
    ← v.latticeOf_inf r a s
      (by rw [← v.tgt_winUp]; exact Arr.im_le_full _),
    inf_comm, ← Arr.map_comap,
    v.latticeOf_winUp p q a
      (by rw [← v.src_winUp]; exact Arr.comap_le_full _ _)]

theorem join_latticeOf_shift :
    W.join (v.latticeOf l u A U) (v.shift m A) =
      v.latticeOf m u A ((v.winDown l m u A).map U) := by
  have r := p.trans q
  rw [← v.latticeOf_im_winUp p q a,
      ← v.latticeOf_sup r a s
        (by rw [← v.tgt_winUp]; exact Arr.im_le_full _),
      (v.exact_winUp_winDown p q A).eq,
      ← v.latticeOf_winDown p q A ((v.winDown l m u A).map U),
      Arr.comap_map, v.src_winDown, inf_of_le_left s, sup_comm]

end
theorem panel_bot (p : l ≤ u) (a : W.Bundle A) :
    v.panel l u A ⊥ = v.shift l A := by
  rw [panel, v.winSpec_bot p a, v.latticeOf_bot p a]

theorem panel_full (p : l ≤ u) (a : W.Bundle A) :
    v.panel l u A (W.η.ob A).full = v.shift u A := by
  rw [panel, v.winSpec_full p a, v.latticeOf_full p a]

theorem panel_neg_zero (h A X) :
    v.panel (-h) 0 A X = v.modif h A (v.spec h A X) := by
  rw [panel, latticeOf_neg_zero, winSpec_neg_zero]

theorem shift_panel (l u t A X) :
    v.shift t (v.panel l u A X) = v.panel (l+t) (u+t) A X := by
  rw [panel, shift_latticeOf, shiftCut_winSpec, panel]

namespace Dom
variable {v} (x : v.Dom A X)
include x
theorem bound_panel (p : l ≤ u) :
    v.Bound l u A (v.panel l u A X) :=
  v.bound_latticeOf p x.bundle _

theorem lo_panel (p : l ≤ u) : W.Below (v.shift l A) (v.panel l u A X) :=
  (x.bound_panel p).lo

theorem hi_panel (p : l ≤ u) : W.Below (v.panel l u A X) (v.shift u A) :=
  (x.bound_panel p).hi

theorem panel_point (t) : v.panel t t A X = v.shift t A :=
  (x.hi_panel le_rfl).antisymm (x.lo_panel le_rfl)

theorem panel_eq_modif (p : l ≤ u) :
    v.panel l u A X =
      v.modif (u-l) (v.shift u A) (v.spec (u-l) (v.shift u A) X) := by
  rw [panel, latticeOf_eq_modif, x.winSpec_eq_spec p]

theorem latticeCut_panel (p : l ≤ u) :
    v.latticeCut l u A (v.panel l u A X) = v.winSpec l u A X :=
  v.latticeCut_latticeOf p x.bundle (x.winSpec_le p)

theorem d_panel (p : l ≤ u) :
    W.d (v.panel l u A X) = W.d (v.shift l A) + v.weight * (u-l) * len X := by
  rw [panel, v.d_latticeOf p x.bundle (x.winSpec_le p), x.charge_winSpec p]

theorem gap_panel_le (p : l ≤ u) (y : v.Dom A Y) :
    W.formGap (v.panel l u A X) (v.panel l u A Y) ≤
      v.weight * (u-l) * gap X Y := by
  rw [← (x.bound_panel p).gap_latticeCut (y.bound_panel p),
      x.latticeCut_panel p, y.latticeCut_panel p]
  exact x.gap_winSpec_le p y

theorem panel_meet (p : l ≤ m) (q : m ≤ u) :
    W.meet (v.panel l u A X) (v.shift m A) = v.panel l m A X := by
  rw [panel, v.meet_latticeOf_shift p q x.bundle (x.winSpec_le (p.trans q)),
      x.winUp_winSpec p q, panel]

theorem panel_join (p : l ≤ m) (q : m ≤ u) :
    W.join (v.panel l u A X) (v.shift m A) = v.panel m u A X := by
  rw [panel, v.join_latticeOf_shift p q x.bundle (x.winSpec_le (p.trans q)),
      x.winDown_winSpec p q, panel]

theorem panel_mono (p : l ≤ u) (y : v.Dom A Y) (le : X ≤ Y) :
    W.Below (v.panel l u A X) (v.panel l u A Y) :=
  v.latticeOf_mono p x.bundle (x.winSpec_mono p y le)

theorem comm_panel_shift (p : l ≤ u) (t) :
    W.Comm (v.panel l u A X) (v.shift t A) :=
  (x.bound_panel p).comm.symm.trans (v.comm_shift_right x.bundle t)

theorem panel_upper (p : l ≤ m) (q : m ≤ u) :
    W.Below (v.panel l m A X) (v.panel l u A X) := by
  rw [← x.panel_meet p q]
  exact (x.comm_panel_shift (p.trans q) _).meet_left

theorem panel_lower (p : l ≤ m) (q : m ≤ u) :
    W.Below (v.panel l u A X) (v.panel m u A X) := by
  rw [← x.panel_join p q]
  exact (x.comm_panel_shift (p.trans q) _).join_left

theorem integral_panel {g} (p : l ≤ u) (y : v.Dom B Y)
    (i : W.Integral A B g) (le : g.map X ≤ Y) :
    W.Integral (v.panel l u A X) (v.panel l u B Y) g := by
  apply (v.integral_latticeOf_iff p i (x.winSpec_le p) _).mpr
  exact x.map_winSpec p y (W.lift_on ..) (by rwa [i.eta_lift])

variable {s t : ℝ}
theorem integral_panel_eq_width {g} (p : l ≤ u) (e : t-s = u-l) (y : v.Dom B Y)
    (i : W.Integral (v.shift u A) (v.shift t B) g) (le : g.map X ≤ Y) :
    W.Integral (v.panel l u A X) (v.panel s t B Y) g := by
  have q := sub_nonneg.mpr p
  rw [x.panel_eq_modif p, y.panel_eq_modif (sub_nonneg.mp (e.symm ▸ q)), e,
    v.integral_modif_iff q i ((x.shift v u).spec_le q)]
  exact (x.shift v u).map_spec q (y.shift v t) (W.lift_on ..) (by rwa [i.eta_lift])

theorem below_panel_eq_width (p : l ≤ u) (e : t-s = u-l) (y : v.Dom B Y)
    (h : W.Below (v.shift u A) (v.shift t B)) (le : X ≤ Y) :
    W.Below (v.panel l u A X) (v.panel s t B Y) := by
  constructor
  rw [(x.hi_panel p).eta]
  apply x.integral_panel_eq_width p e y h.toIntegral
  rw [Ob.map_id]
  exact inf_le_left.trans le

theorem below_panel (p : l ≤ u) (y : v.Dom B Y) (h : W.Below A B) (le : X ≤ Y) :
    W.Below (v.panel l u A X) (v.panel l u B Y) :=
  x.below_panel_eq_width p rfl y (h.shift v u) le

/-- Product of panels of a common width is below the product-cut
panel of that same width. -/

theorem mul_panel (p : l ≤ u) (e : t-s = u-l) (y : v.Dom B Y) :
    W.Below (v.panel l u A X * v.panel s t B Y)
      (v.panel (l+t) (u+t) (A * B) (X * Y)) := by
  have q : s ≤ t := sub_nonneg.mp (e.symm ▸ sub_nonneg.mpr p)
  have x' := x.winSpec_le p
  have y' := y.winSpec_le q
  rw [win_eq_red] at x'
  rw [win_eq_red, e] at y'
  unfold panel
  rw [latticeOf_eq_modif, latticeOf_eq_modif, latticeOf_eq_modif,
      ← x.winSpec_mul_winSpec p y e, e, add_sub_add_right_eq_sub, ← shift_mul_shift]
  exact v.modif_mul_le (sub_nonneg.mpr p) (x.bundle.shift v u) (y.bundle.shift v t) x' y'

end Dom
end Place
end Conjectures.Bsd.SeedC03.Coh

/-! ### Source: `C03/Loc/J.lean` -/

namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Sheet.Arr Sheet.Ob Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W : Coh} [W.Strict] {A B C : W.C.Ob}
namespace Comm
variable (h : W.Comm A B)
include h
theorem meet_meet_of_below (k : W.Below C B) :
    W.meet (W.meet A B) C = W.meet A C := by
  have x := h.meet_right.comm_left k
  have y := h.trans k.comm.symm
  exact ((x.meet_left.trans h.meet_left).meet x.meet_right).antisymm
    ((y.meet_left.meet (y.meet_right.trans k)).meet y.meet_right)

theorem join_join_of_below (k : W.Below B C) :
    W.join (W.join A B) C = W.join A C := by
  have x := h.join_right.comm_right k
  have y := h.trans k.comm
  exact ((y.join_left.join (k.trans y.join_right)).join y.join_right).antisymm
    ((h.join_left.trans x.join_left).join x.join_right)

theorem gap_join_of_below (k : W.Below B C) :
    W.formGap (W.join A B) C = W.formGap A C := by
  rw [(h.join_right.comm_right k).gap_join, h.join_join_of_below k, (h.trans k.comm).gap_join]

end Comm
namespace Place
variable {v : W.Place} {X Y : W.G.Cut} {l u l' u' : ℝ}
namespace Dom
variable (x : v.Dom A X)
include x
private noncomputable def fee (v : W.Place) (l u : ℝ)
    (A B : W.C.Ob) (X : W.G.Cut) :=
  v.weight * u * len X - W.formGap (v.panel l u A X) B

private theorem fee_meet (b : v.Bound l u A B) :
    fee v l u A B X = v.weight * l * len X +
      (W.d (W.meet (v.panel l u A X) B) - W.d (v.shift l A)) := by
  rw [fee, ((x.hi_panel b.le).comm_left b.hi).gap_meet,
    x.d_panel b.le]
  ring

private theorem fee_lower (b : v.Bound l u A B) (p : l' ≤ l) :
    fee v l' u A B X = fee v l u A B X := by
  rw [fee, fee, ← x.panel_join p b.le, (x.comm_panel_shift (p.trans b.le) l).gap_join_of_below b.lo]

private theorem fee_upper (b : v.Bound l u A B) (p : u ≤ u') :
    fee v l u' A B X = fee v l u A B X := by
  rw [x.fee_meet (b.widen le_rfl p), x.fee_meet b, ← x.panel_meet b.le p,
    (x.comm_panel_shift (b.le.trans p) u).meet_meet_of_below b.hi]

private theorem fee_widen (b : v.Bound l u A B) (p : l' ≤ l) (q : u ≤ u') :
    fee v l' u' A B X = fee v l u A B X :=
  (x.fee_upper (b.widen p le_rfl) q).trans (x.fee_lower b p)

private theorem fee_indep (b : v.Bound l u A B) (b' : v.Bound l' u' A B) :
    fee v l u A B X = fee v l' u' A B X :=
  (x.fee_widen b (min_le_left ..) (le_max_left ..)).symm.trans
    (x.fee_widen b' (min_le_right ..) (le_max_right ..))

private theorem fee_formula (b : v.Bound l u A B) :
    fee v l u A B X / v.weight = l * len X +
      W.charge (v.winSpec l u A X ⊓ v.latticeCut l u A B) / v.weight := by
  rw [fee, ← (x.bound_panel b.le).gap_latticeCut b, x.latticeCut_panel b.le,
    Charge.gap, x.charge_winSpec b.le]
  have := v.pos
  field_simp
  ring

theorem J_eq (b : v.Bound l u A B) :
    v.J A B X = l * len X +
      W.charge (v.winSpec l u A X ⊓ v.latticeCut l u A B) / v.weight :=
  Classical.epsilon_spec (show ∃ r : ℝ, ∀ ⦃l u⦄, v.Bound l u A B →
      r = l * len X +
        W.charge (v.winSpec l u A X ⊓ v.latticeCut l u A B) / v.weight from
    ⟨fee v l u A B X / v.weight, fun _ _ b' => by
        rw [x.fee_indep b b', x.fee_formula b']⟩) b

private theorem weight_J (b : v.Bound l u A B) :
    v.weight * v.J A B X = fee v l u A B X := by
  rw [x.J_eq b, ← x.fee_formula b, mul_div_cancel₀ _ v.pos.ne']

theorem J_gap (b : v.Bound l u A B) :
    v.weight * v.J A B X = v.weight * u * len X - W.formGap (v.panel l u A X) B :=
  x.weight_J b

theorem J_meet (b : v.Bound l u A B) :
    v.weight * v.J A B X =
      v.weight * l * len X + (W.d (W.meet (v.panel l u A X) B) - W.d (v.shift l A)) :=
  (x.weight_J b).trans (x.fee_meet b)

theorem J_shift_right (b : v.Lat A B) (t) :
    v.J A (v.shift t B) X = v.J A B X + t * len X := by
  obtain ⟨l,u,b⟩ := b
  apply mul_left_cancel₀ v.pos.ne'
  rw [x.J_gap (b.shift_right t), ← v.shift_panel,
    v.formGap_shift t ((x.hi_panel b.le).comm_left b.hi),
    mul_add _ (v.J ..), x.J_gap b]
  ring

theorem J_sub_le (y : v.Dom A Y) (b : v.Bound l u A B) :
    v.J A B X - v.J A B Y ≤ u * gap X Y - l * gap Y X := by
  apply (mul_le_mul_iff_right₀ v.pos).mp
  rw [mul_sub, x.J_gap b, y.J_gap b]
  have e : len X = gap X Y - gap Y X + len Y := by
    rw [gap, gap, inf_comm]; ring
  rw [e]
  have c := (y.hi_panel b.le).comm_left (x.hi_panel b.le)
  linarith only [c.gap_triangle ((x.hi_panel b.le).comm_left b.hi), y.gap_panel_le b.le x]

theorem J_inc (y : v.Dom A Y) (b : v.Bound l u A B) (le : X ≤ Y) :
    l * (len Y - len X) ≤ v.J A B Y - v.J A B X ∧
    v.J A B Y - v.J A B X ≤ u * (len Y - len X) := by
  have e : gap X Y = 0 := by rw [gap, inf_of_le_left le, sub_self]
  have f : gap Y X = len Y - len X := by rw [gap, inf_of_le_right le]
  have h := x.J_sub_le y b
  have k := y.J_sub_le x b
  rw [e, f] at h k
  constructor <;> linarith only [h, k]

/-! ## Change of lattice -/

theorem lat (b : v.Lat A B) : v.Dom B X := b.comm.dom_iff.mp x

variable {s t : ℝ}
theorem panel_change (b : v.Lat A B) (p : l ≤ u) (q : s ≤ t)
    (lo : W.Below (v.shift l A) (v.shift s B))
    (hi : W.Below (v.shift t B) (v.shift u A)) :
    v.panel s t B X =
      W.join (W.meet (v.panel l u A X) (v.shift t B)) (v.shift s B) := by
  have y := x.lat b
  have st := v.shift_mono q y.bundle
  have bs : v.Bound l u A (v.shift s B) := ⟨p, x.bundle, lo, st.trans hi⟩
  have bt : v.Bound l u A (v.shift t B) := ⟨p, x.bundle, lo.trans st, hi⟩
  have c := (x.hi_panel p).comm_left hi
  have d := c.meet_right.comm_left st
  have le : W.Below (v.panel s t B X)
      (W.join (W.meet (v.panel l u A X) (v.shift t B)) (v.shift s B)) := by
    have e : t - (u-l) ≤ t := sub_le_self t (sub_nonneg.mpr p)
    have k := (y.below_panel_eq_width e (sub_sub_cancel _ _).symm x hi le_rfl).meet
      (y.hi_panel e)
    rcases le_total s (t-(u-l)) with h | h
    · exact ((y.panel_lower h e).trans k).trans d.join_left
    · rw [← y.panel_join h q]
      exact (k.trans d.join_left).join d.join_right
  apply le.eq_of_d
  rw [d.d_join, d.gap_meet, c.meet_meet_of_below st, y.d_panel q]
  have e := x.J_meet bs
  have f := x.J_meet bt
  rw [x.J_shift_right b] at e f
  linarith only [e, f]

end Dom
end Place
namespace Reg
variable {v : W.Place} {X : W.G.Cut} {l u : ℝ} (x : W.Reg A X)
include x
theorem deg_lat (b : v.Lat A B) : W.deg B X = W.deg A X + v.weight * v.J A B X := by
  obtain ⟨l,u,b⟩ := b
  have y := x.shift v u
  have e : W.sat B X =
      (W.incl B (v.shift u A)).comap (W.sat (v.shift u A) X) := by
    rw [← y.sat_comap (W.incl_bundle_on ..), b.hi.eta_incl,
        Ob.comap_id, b.hi.eta, inf_of_le_left y.le]
  rw [(x.dom v).J_gap b,
    ← ((x.dom v).bound_panel b.le).gap_latticeCut b,
    (x.dom v).latticeCut_panel b.le, x.winSpec_eq_proj v b.le,
    W.charge.gap_map (v.winProj l u A)
      (by rw [v.src_winProj]; exact y.sat_le) _,
    b.comap_latticeCut, Charge.gap, charge_sat,
    v.deg_shift u x, inf_comm,
    ← W.charge.comap_mono_arr b.hi.mono_incl, ← e, charge_sat]
  ring

theorem deg_modif {h} {U} (p : 0 ≤ h) (u : U ≤ (v.red h A).full) :
    W.deg (v.modif h A U) X =
      W.deg A X - W.charge.gap (v.spec h A X) U := by
  have b := v.bound_modif p x.bundle U
  rw [x.deg_lat b.lat, (x.dom v).J_gap b, ← ((x.dom v).bound_panel b.le).gap_latticeCut b,
    (x.dom v).latticeCut_panel b.le, v.winSpec_neg_zero, v.latticeCut_neg_zero,
    v.modifCut_modif p x.bundle u]
  ring

end Reg
namespace Place.Lat
variable {v : W.Place} (b : v.Lat A B)
include b
end Place.Lat
namespace Map
variable {V : Coh} [V.Strict] {F : W.Map V} {v : W.Place} {w : V.Place} {X : W.G.Cut}
end Map
end Conjectures.Bsd.SeedC03.Coh

/-! ### Source: `C03/Loc/Loss/Defs.lean` -/

namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable (W : Coh)
/-- Loss for an integral map of bundles: degree cost to saturate its image. -/
def loss (f : W.C.Arr) : ℝ :=
  W.deg f.src (W.η.arr f).ker + W.deg f.tgt (W.η.arr f).im - W.d f.src

/-- Loss between rational cuts (X in source, Y in target).
Loss of the map from X to quotient by Y. -/

def cutLoss (f : W.C.Arr) (X Y : W.G.Cut) : ℝ :=
  W.deg f.src (X ⊓ (W.η.arr f).comap Y)
    + W.deg f.tgt ((W.η.arr f).map X ⊔ Y)
    - W.deg f.src X - W.deg f.tgt Y

/-- Generically invertible integral map of bundles. -/
structure Isogeny (A B : W.C.Ob) (f : W.C.Arr) : Prop where
  source : W.Bundle A
  target : W.Bundle B
  on : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B)
  generic : (W.η.arr f).Iso

namespace Place
variable {W} (v : W.Place)
/-- Rank defect in reduction at nonnegative duration h. Includes place weight. -/
def defect (h : ℝ) (f : W.C.Arr) : ℝ :=
  v.weight * h * len (W.η.arr f) - W.charge (v.redArr h f).im

/-- Rank defect in reduction between cuts (where specialization is meaningful). -/
def cutDefect (h : ℝ) (f : W.C.Arr) (X Y : W.G.Cut) : ℝ :=
  v.weight * h * gap ((W.η.arr f).map X) Y
    - W.charge.gap ((v.redArr h f).map (v.spec h f.src X)) (v.spec h f.tgt Y)

end Place
end Conjectures.Bsd.SeedC03.Coh

/-! ### Source: `C03/Loc/Loss/Basic.lean` -/

namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable (W : Coh) {f g : W.C.Arr} {A B : W.C.Ob}
variable {W}
namespace Isogeny
variable {D E : W.C.Ob}
theorem mono (h : W.Isogeny A B f) : f.Mono :=
  h.source.mono h.on.src h.generic.mono

theorem d_le (h : W.Isogeny A B f) : W.d A ≤ W.d B :=
  h.source.d_le h.on h.generic

theorem iso (h : W.Isogeny A B f) (e : W.d B ≤ W.d A) : f.Iso :=
  h.source.iso h.on h.generic e

theorem r_eq (h : W.Isogeny A B f) : W.r A = W.r B := by
  simpa [W.η.src_arr, W.η.tgt_arr, h.on.src, h.on.tgt] using h.generic.rk_eq

theorem of_mono (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B)) (hb : W.Bundle B)
    (hm : f.Mono) (hr : W.r B ≤ W.r A) : W.Isogeny A B f :=
  ⟨hb.of_mono hf hm, hb, hf, W.eta_iso_of_mono hf hm hr⟩

theorem of_iso (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B)) (ha : W.Bundle A) (hi : f.Iso) :
    W.Isogeny A B f :=
  ⟨ha, ha.of_iso hf hi, hf, W.η.iso_arrT hi⟩

theorem id (ha : W.Bundle A) : W.Isogeny A A A.id :=
  of_iso ⟨rfl, rfl⟩ ha (by wt)

theorem comp (hg : W.Isogeny B D g) (hf : W.Isogeny A B f) :
    W.Isogeny A D (g ⊚ f) :=
  of_mono (hg.on.comp hf.on) hg.target (hg.mono.comp hf.mono
    (hf.on.tgt.trans hg.on.src.symm)) (hf.r_eq.trans hg.r_eq).ge

theorem plus (hf : W.Isogeny A B f) (hg : W.Isogeny D E g) :
    W.Isogeny (A ⊞ D) (B ⊞ E) (f ⊞ g) :=
  of_mono (hf.on.plus hg.on) (hf.target.plus hg.target) (hf.mono.plus hg.mono)
    (by simp [hf.r_eq, hg.r_eq])

theorem mul [W.Strict] (hf : W.Isogeny A B f) (hg : W.Isogeny D E g) :
    W.Isogeny (A * D) (B * E) (f * g) := by
  refine ⟨hf.source.mul hg.source, hf.target.mul hg.target, hf.on.mul hg.on, ?_⟩
  rw [W.η.arr_mulT]
  exact hf.generic.mul hg.generic

theorem map {V : Coh} [W.Strict] [V.Strict] (hf : W.Isogeny A B f) (F : W.Map V) :
    V.Isogeny (F.c.ob A) (F.c.ob B) (F.c.arr f) := by
  refine ⟨F.bundle hf.source, F.bundle hf.target, F.c.arr_on hf.on, ?_⟩
  rw [F.eta_arr]
  exact F.g.iso_arrT hf.generic

/- If a composite is an isogeny, a left or right factor that is already an isogeny
forces the other one to be so. -/

end Isogeny
end Conjectures.Bsd.SeedC03.Coh

/-! ### Source: `C03/Loc/Loss/Defect.lean` -/

namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Sheet.Arr Sheet.Ob Conjectures.Bsd.SeedC03.HeckeWeil.AR
set_option linter.unusedSectionVars false
variable {W : Coh} [W.Strict] {A B : W.C.Ob} {f : W.C.Arr}
  {X Y : W.G.Cut} {h k : ℝ}
namespace Place
variable (v : W.Place)
theorem cutDefect_eq (h : ℝ) (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B)) (X Y : W.G.Cut) :
    v.cutDefect h f X Y =
      v.weight * h * gap ((W.η.arr f).map X) Y
        - W.charge.gap ((v.redArr h f).map (v.spec h A X)) (v.spec h B Y) := by
  rw [cutDefect, hf.src, hf.tgt]

section
variable (p : 0 ≤ h) (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B)) (a : v.Dom A X) (b : v.Dom B Y)
include p hf a b
theorem cutDefect_eq_sup :
    v.cutDefect h f X Y =
      W.charge (v.spec h B ((W.η.arr f).map X ⊔ Y)) -
        W.charge ((v.redArr h f).map (v.spec h A X) ⊔ v.spec h B Y) := by
  rw [v.cutDefect_eq h hf, gap_eq_sup, mul_sub, W.charge.gap_eq_sup, b.charge_spec p,
    ((a.map b.bundle hf).sup b).charge_spec p]
  abel

theorem cutDefect_sup_le :
    (v.redArr h f).map (v.spec h A X) ⊔ v.spec h B Y ≤
      v.spec h B ((W.η.arr f).map X ⊔ Y) :=
  (sup_le_sup (a.map_spec_le p b.bundle hf) le_rfl).trans
    ((a.map b.bundle hf).le_spec_sup p b)

theorem cutDefect_eq_inf :
    v.cutDefect h f X Y =
      W.charge (v.spec h A X ⊓ (v.redArr h f).comap (v.spec h B Y)) -
        W.charge (v.spec h A (X ⊓ (W.η.arr f).comap Y)) := by
  rw [v.cutDefect_eq h hf,
    Arr.gap_map (W.η.arr f) (by rw [W.η.src_arr, hf.src]; exact a.le) Y,
    W.charge.gap_map (v.redArr h f)
      (by rw [(v.redArr_on h hf).src]; exact a.spec_le p)
      (v.spec h B Y),
    gap, Charge.gap, a.charge_spec p,
    (a.inf (b.comap a.bundle hf)).charge_spec p, mul_sub]
  abel

theorem cutDefect_inf_le :
    v.spec h A (X ⊓ (W.η.arr f).comap Y) ≤
      v.spec h A X ⊓ (v.redArr h f).comap (v.spec h B Y) :=
  (a.spec_inf_le p (b.comap a.bundle hf)).trans
    (inf_le_inf le_rfl (b.spec_comap_le p a.bundle hf))

theorem cutDefect_nonneg : 0 ≤ v.cutDefect h f X Y := by
  rw [v.cutDefect_eq_inf p hf a b, sub_nonneg]
  exact (v.tor_red p A).charge_mono_le
    (inf_le_left.trans (a.spec_le p)) (v.cutDefect_inf_le p hf a b)

end
theorem down_map_red_spec (p : 0 ≤ h) (le : h ≤ k) (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B))
    (a : v.Dom A X) :
    (v.down k h B).map ((v.redArr k f).map (v.spec k A X)) =
      (v.redArr h f).map (v.spec h A X) := by
  have t := v.redArr_reduce h (v.redArr_on k hf)
  rw [v.redArr_redArr_of_le p le] at t
  rw [← a.down_spec p le, down, down, ← Arr.map_comp, ← t, Arr.map_comp]

private theorem charge_map_bound {A} {U V : W.C.Cut} (t : W.Tor A)
    (s : f.src = A) (u : U ≤ A.full) (l : V ≤ U) :
    W.charge (f.map U) - W.charge (f.map V) ≤ W.charge U - W.charge V := by
  rw [W.charge.map_eq_gap (f := f) (U := U) (by rw [s]; exact u),
    W.charge.map_eq_gap (f := f) (U := V) (by rw [s]; exact l.trans u),
    Charge.gap, Charge.gap,
    sub_sub_sub_comm, sub_le_self_iff, sub_nonneg]
  exact t.charge_mono_le
    (inf_le_right.trans (by rw [← s]; exact Arr.ker_le_full f))
    (inf_le_inf l le_rfl)

theorem cutDefect_mono (p : 0 ≤ h) (le : h ≤ k) (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B))
    (a : v.Dom A X) (b : v.Dom B Y) :
    v.cutDefect h f X Y ≤ v.cutDefect k f X Y := by
  have q := p.trans le
  have c := (a.map b.bundle hf).sup b
  rw [v.cutDefect_eq_sup p hf a b, v.cutDefect_eq_sup q hf a b,
    ← c.down_spec p le, ← b.down_spec p le,
    ← v.down_map_red_spec p le hf a, ← Arr.map_sup]
  exact charge_map_bound (v.tor_red q B) (src_reduce ..)
    (c.spec_le q) (v.cutDefect_sup_le q hf a b)

theorem cutDefect_full_bot (p : 0 ≤ h) (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B)) (a : W.Bundle A) (b : W.Bundle B) :
    v.cutDefect h f (W.η.ob A).full ⊥ = v.defect h f := by
  rw [v.cutDefect_eq h hf, v.spec_full p a, v.spec_bot p b,
    Arr.map_full (show (W.η.arr f).src = W.η.ob A by
      rw [W.η.src_arr, hf.src]),
    Arr.map_full (v.redArr_on h hf).src]
  simp [defect, gap, Charge.gap, W.charge.zero]

theorem cutDefect_id (p : 0 ≤ h) (a : v.Dom A X) (Y : W.G.Cut) :
    v.cutDefect h A.id X Y =
      v.weight * h * gap X Y - W.charge.gap (v.spec h A X) (v.spec h A Y) := by
  rw [v.cutDefect_eq h (A := A) (B := A) ⟨rfl, rfl⟩, W.η.arr_idT, Ob.map_id,
    v.redArr_id, Ob.map_id,
    inf_of_le_left a.le, inf_of_le_left (a.spec_le p)]

/-! ## Defect for a map -/

section
variable (p : 0 ≤ h) (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B)) (a : W.Bundle A) (b : W.Bundle B)
include p hf a b
theorem defect_eq_ker :
    v.defect h f = W.charge (v.redArr h f).ker - W.charge (v.spec h A (W.η.arr f).ker) := by
  rw [← v.cutDefect_full_bot p hf a b, v.cutDefect_eq_inf p hf (a.dom_full v) (b.dom_bot v),
    v.spec_full p a, v.spec_bot p b, Arr.comap_bot, Arr.comap_bot,
    inf_of_le_right (show (v.redArr h f).ker ≤ (v.red h A).full from by
      have hker := Arr.ker_le_full (v.redArr h f)
      rwa [(v.redArr_on h hf).src] at hker),
    inf_of_le_right (show (W.η.arr f).ker ≤ (W.η.ob A).full from by
      have hker := Arr.ker_le_full (W.η.arr f)
      rwa [W.η.src_arr, hf.src] at hker)]

theorem defect_of_eta_mono (m : (W.η.arr f).Mono) :
    v.defect h f = W.charge (v.redArr h f).ker := by
  rw [v.defect_eq_ker p hf a b, m.ker, v.spec_bot p a, W.charge.zero, sub_zero]

end
end Place
namespace Isogeny
variable (hf : W.Isogeny A B f) (v : W.Place) (p : 0 ≤ h)
include hf p
theorem defect_eq_ker : v.defect h f = W.charge (v.redArr h f).ker :=
  v.defect_of_eta_mono p hf.on hf.source hf.target hf.generic.mono

end Isogeny
end Conjectures.Bsd.SeedC03.Coh

/-! ### Missing Loss API (source `C03/Loc/Loss/{CRT,Generic}.lean`,
needs `cutLoss_eq`/`map_balance`, not in seed). -/

namespace Conjectures.Bsd.SeedC03.Coh
variable (W : Coh) {A B : W.C.Ob} {f : W.C.Arr}
  {X Y K : W.C.Cut} {ι : Type*}

theorem sum_gap_map_le (s : Finset ι) (f : ι → W.C.Arr)
    (hf : ∀ i ∈ s, (f i).src = A)
    (crt : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ J, J ≤ A.full →
      (J ⊓ (f i).ker) ⊔ (J ⊓ (f j).ker) = J)
    (hX : X ≤ A.full) (hK : K ≤ X)
    (he : W.η.cut K = W.η.cut X)
    (hmap : ∀ i ∈ s, (f i).map K ≤ (f i).map Y) :
    ∑ i ∈ s, W.charge.gap ((f i).map X) ((f i).map Y)
      ≤ W.charge X - W.charge K := by sorry

theorem cutLoss_eq_sub {X Y : W.G.Cut}
    (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B)
    (hx : W.Reg A X) (hy : W.Reg B Y) :
    W.cutLoss f X Y =
      W.deg B ((W.η.arr f).map X ⊔ Y) -
        W.charge (f.map (W.sat A X) ⊔ W.sat B Y) := by sorry

end Conjectures.Bsd.SeedC03.Coh

/-! ### Source: `C03/Loc/Coprime.lean` -/

namespace Conjectures.Bsd.SeedC03.Coh.Place
open Sheet Sheet.Arr Sheet.Ob Cut
set_option linter.unusedSectionVars false
variable {W : Coh} [W.Strict] {v w : W.Place}
  {A B : W.C.Ob} {U : W.C.Cut} {h k : ℝ}
namespace Coprime
@[symm] theorem symm (c : v.Coprime w) : w.Coprime v := by
  intro _ _ p q
  rw [sup_comm, c q p]

theorem sup_mul (c : v.Coprime w) (p : 0 ≤ h) (q : 0 ≤ k) (U : W.C.Cut) :
    v.power h 1 * U ⊔ w.power k 1 * U = U := by
  rw [← sup_mul_cut, c p q, full_one, one_mul]

theorem sup (c : v.Coprime w) (p : 0 ≤ h) (q : 0 ≤ k) (A : W.C.Ob) :
    v.power h A ⊔ w.power k A = A.full := by
  rw [← power_one_mul, ← power_one_mul w, c.sup_mul p q]

theorem crt (c : v.Coprime w) (p : 0 ≤ h) (q : 0 ≤ k) (u : U ≤ A.full) :
    U ⊓ (v.reduce h A).ker ⊔ U ⊓ (w.reduce k A).ker = U := by
  rw [ker_reduce, ker_reduce, ← power_one_mul, ← power_one_mul w]
  refine le_antisymm (sup_le inf_le_left inf_le_left) ((c.sup_mul p q U).symm.trans_le ?_)
  exact sup_le_sup
    (le_inf (v.power_one_mul_le ..) (mul_le_mul_right u _))
    (le_inf (w.power_one_mul_le ..) (mul_le_mul_right u _))

theorem eq_zero (c : v.Coprime w) (a : v.Local A) (b : w.Local A) : A = 0 := by
  obtain ⟨h, a⟩ := a
  obtain ⟨k, b⟩ := b
  rw [← Ob.full_eq_bot, ← c.sup a.nonneg b.nonneg, a.power, b.power, sup_idem]

theorem ne (c : v.Coprime w) : v ≠ w := by
  rintro rfl
  have a := v.local_red (show (0:ℝ) ≤ 1 by norm_num) 1
  have d := v.d_red (h := 1) (by norm_num) W.bundle_one
  rw [c.eq_zero a a, W.d_zero, W.r_one, mul_one, mul_one] at d
  exact v.pos.ne d

end Coprime
end Conjectures.Bsd.SeedC03.Coh.Place

/- (Moved before `Loc/Loss/Sum`: Sum uses `Coprime.crt`, which
was declared after its use in run 51627179755, so dot notation
unfolded `Coprime` to a Pi type and failed.) -/

/-! ### Source: `C03/Loc/Loss/Sum.lean` -/

namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Sheet.Arr Sheet.Ob Conjectures.Bsd.SeedC03.HeckeWeil.AR
set_option linter.unusedSectionVars false
variable {W : Coh} [W.Strict] {A B : W.C.Ob} {f : W.C.Arr}
  {X Y : W.G.Cut} {h k : ℝ}
variable {ι : Type*}
section
variable (s : Finset ι) (v : ι → W.Place) (H : ι → ℝ)
  (c : (s : Set ι).Pairwise fun i j => (v i).Coprime (v j))
  (p : ∀ i ∈ s, 0 ≤ H i)
include c p
theorem sum_reduction_loss {I : W.C.Cut} (b : W.Reg B Y)
    (u : I ≤ B.full) (e : W.η.cut I = Y) :
    ∑ i ∈ s, (W.charge ((v i).spec (H i) B Y) - W.charge (((v i).reduce (H i) B).map I)) ≤
      W.deg B Y - W.charge I := by
  have le := (b.le_sat_iff u).mpr e.le
  have eq (i) (hi : i ∈ s) :
      W.charge ((v i).spec (H i) B Y) - W.charge (((v i).reduce (H i) B).map I) =
        W.charge.gap (((v i).reduce (H i) B).map (W.sat B Y)) (((v i).reduce (H i) B).map I) := by
    rw [b.spec_eq_reduce _ (p i hi), Charge.gap, inf_of_le_right (map_mono _ le)]
  rw [Finset.sum_congr rfl eq, deg]
  exact W.sum_gap_map_le s (fun i => (v i).reduce (H i) B)
    (fun i _ => by simp)
    (fun i hi j hj n _ => (c hi hj n).crt (p i hi) (p j hj)) b.sat_le le
    (e.trans b.eta_sat.symm) (fun _ _ => le_rfl)

theorem sum_cutDefect_le (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B)) (a : W.Reg A X) (b : W.Reg B Y) :
    ∑ i ∈ s, (v i).cutDefect (H i) f X Y ≤ W.cutLoss f X Y := by
  have e : W.η.cut (f.map (W.sat A X) ⊔ W.sat B Y) = (W.η.arr f).map X ⊔ Y := by
    rw [W.η.cut_sup, a.eta_map_sat hf.src, b.eta_sat]
  rw [W.cutLoss_eq_sub hf a b]
  refine Eq.trans_le (Finset.sum_congr rfl ?_) <|
    sum_reduction_loss s v H c p ((a.map b.bundle hf).sup b)
      (sup_le (by rw [← hf.tgt]; exact Arr.map_le_full _ _) b.sat_le) e
  intro i hi
  rw [(v i).cutDefect_eq_sup (p i hi) hf (a.dom _) (b.dom _),
    a.spec_eq_reduce _ (p i hi), b.spec_eq_reduce _ (p i hi),
    (v i).map_redArr_reduce _ hf, Arr.map_sup]

end
namespace Place
variable (v : W.Place)
theorem cutDefect_le_loss (p : 0 ≤ h) (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B)) (a : W.Reg A X) (b : W.Reg B Y) :
    v.cutDefect h f X Y ≤ W.cutLoss f X Y := by
  simpa using sum_cutDefect_le {()} (fun _ => v) (fun _ => h)
    (by simp) (fun _ _ => p) hf a b

open Filter Topology
noncomputable def totalCutDefect (f : W.C.Arr) (X Y : W.G.Cut) : ℝ :=
  ⨆ h : Set.Ici (0 : ℝ), v.cutDefect h f X Y

section
variable (t : f.tgt = B) (b : W.Bundle B)
include t b
end
section
variable (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B)) (a : W.Reg A X) (b : W.Reg B Y)
include hf a b
theorem cutDefect_le_total (p : 0 ≤ h) : v.cutDefect h f X Y ≤ v.totalCutDefect f X Y :=
  le_ciSup (f := fun h : Set.Ici (0 : ℝ) => v.cutDefect h f X Y)
    ⟨_, Set.forall_mem_range.mpr (fun h => v.cutDefect_le_loss h.prop hf a b)⟩ ⟨h, p⟩

theorem totalCutDefect_nonneg : 0 ≤ v.totalCutDefect f X Y :=
  (v.cutDefect_nonneg le_rfl hf (a.dom _) (b.dom _)).trans (v.cutDefect_le_total hf a b le_rfl)

theorem tendsto_cutDefect :
    Tendsto (fun h : Set.Ici (0 : ℝ) => v.cutDefect h f X Y) atTop (𝓝 (v.totalCutDefect f X Y)) :=
  tendsto_atTop_ciSup (fun h _ l => v.cutDefect_mono h.prop l hf (a.dom _) (b.dom _))
    ⟨_, Set.forall_mem_range.mpr (fun h => v.cutDefect_le_loss h.prop hf a b)⟩

end
end Place
open Filter Topology
section
variable (v : ι → W.Place) (c : Pairwise fun i j => (v i).Coprime (v j))
  (t : f.tgt = B) (b : W.Bundle B)
include c t b
end
section
variable (v : ι → W.Place) (c : Pairwise fun i j => (v i).Coprime (v j))
  (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B)) (a : W.Reg A X) (b : W.Reg B Y)
include c hf a b
theorem sum_totalCutDefect_le (s : Finset ι) :
    ∑ i ∈ s, (v i).totalCutDefect f X Y ≤ W.cutLoss f X Y :=
  le_of_tendsto' (tendsto_finsetSum s fun i _ => (v i).tendsto_cutDefect hf a b)
    (fun h => sum_cutDefect_le s v (fun _ => h) (fun _ _ _ _ n => c n)
      (fun _ _ => h.prop) hf a b)

theorem summable_totalCutDefect : Summable (fun i => (v i).totalCutDefect f X Y) :=
  summable_of_sum_le (fun i => (v i).totalCutDefect_nonneg hf a b)
    (sum_totalCutDefect_le v c hf a b)

end
end Conjectures.Bsd.SeedC03.Coh


end


/-!
# port-flag: Flag / RFlag / FreshEstimate layer for `tilt_fresh`

Adapted from openai/math (Apache-2.0),
`lean/OAI/NumberTheory/BSD/RADCOM/C03/Slope/{FlagLattice,RFlag,FlagMod,
FlagRules,FreshEstimate,Grid}.lean`, with `Comm.rFlag` from
`Slope/Anneal.lean`, `Comm.{eta,r,trans,reg_iff}`, `Below.comm`,
`Bundle.comm` from `Coh/Forms.lean`, and `deg_full` from
`Coh/Saturation.lean`.  Proof bodies are the source proofs verbatim
except where noted (own `Levels`/`Supports`, see below).

The seed `Conjectures.Bsd.ClosureExportRadcomC03ext5d` exports only
definitions (`SeedC03.Coh/Place/Deg/Simple/Flag/AR`, `anchor`, `dil`,
`InCap`, `pair`, ...), so this file *defines* `Coh.RFlag`,
`Coh.Place.flagMod`, `Coh.Place.panel`, `Coh.Place.excess` and
`Levels` inside the seed namespaces, with the source names and
signatures, so the anneal layer can use `W.RFlag`, `v.flagMod`,
`h.dil`, `a.dense_rFlag`, `c.rFlag`, `(v i).excess_nonneg`, ... as in
the source.  If the seed (or another port layer) already provides
`Place.panel`, delete the one-line definition here.

## Own `Levels` / `Supports` (source: ShaFiniteness/Flags, not local)

`Levels` is the source grid structure (`n`, `val`, `strictMono`).
`Levels.Supports g x` is a structure with fields `cap : InCap g.lo g.hi x`
and `eq` (cut constant between grid points, stated with `atCut`);
in the source `cap` is derived from the flag axioms, here it is a
field so that the only unproved content is concentrated in
`Simple.levels`.  Grid API (`lo_le`, `le_hi`, `lt_succ`, `lo_le_hi`,
`exists_Ioc`, `exists_range`, `scale`, `Supports.{gap,hi,scale}`,
`Simple.levels_cap`) is proved here.

## Gaps (`sorry`s: 3 in Levels, plus seed-API gaps below)

Seed-API gaps added after LeanCompiler run 51610253646 (102 errors,
merged lines 497-1178): the seed exports definitions only, so
`inf_le_cut_cadd`, `Coh.Integral.rational`, `Coh.Rational.comp`,
`Coh.Comm.meet_left/right`, `Coh.sat_full`, `Coh.charge_full` are
stated with source signatures and `sorry` bodies (section
`SeedGaps`), and `Bundle.comm`, `RFlag.cadd`, `Bundle.dense_rFlag`,
private `glue` have `sorry` proofs (missing `Bundle.below`,
`SimpleOn.cadd`/`IsBasisLattice`, `Coh.Forms` lattice).  Also
`Levels.Supports`/`Simple.levels(_cap)` now require `[W.Metric]`:
`X.Flag` needs `[W.G.Complete]`, supplied by the `Metric.complete`
instance; without it every `X.Flag` in those declarations failed to
synthesize `W.G.Complete` and cascaded into invalid-field errors for
the own structures `Supports`/`RFlag`/`Place.Builds`.

* `Simple.levels` — a simple flag is supported on some grid.
  Source: ShaFiniteness/Flags/{Simple,Levels,LevelsLaw}.lean (not in
  the local copy).  Needs the seed definition of `Simple`
  (source: finite range of `cut`) plus flag boundedness
  (`∃ a, anchor a ≤ x`, `∃ b, x ≤ anchor b`) to fill `cap`.
* `Levels.Supports.len_eq` — `len x = g.lo * rate X.Flag + ∑ i,
  g.jump i * len (x.atCut (g i.succ))`.  AR integral formula.
* `Levels.Supports.pair_atCut` — source `Slope/StrongTilt.lean:56`,
  via `Supports.pair_ind_eq`.  AR integral formula.

## External dependencies (seed definitions + other port layers)

Used by source name; none is proved here.  Grouped by source file.

* Seed definitions assumed: `Coh` (+ `C/G/η/Bundle/Reg/Host/deg/d/r/
  Below/Integral/Comm/Rational/Line/Dense/Strict/Metric/Place` and
  fields), `Sheet` (+ `Ob/Cut/Arr/Flag/full/bound/atCut/lFlag/rFlag/
  tensorFlag/via_lFlag/via_rFlag`), `Simple`, `anchor`, `dil`,
  `shift`, `cadd`, `indic`, `pair`, `len`, `rate`, `InCap`
  (`anchor l ≤ x ∧ x ≤ anchor u`), `Place.{weight,pos,line,shift,
  Bound,Lat,Dom,Coprime,latticeOf,winSpec,spec,red,modif,shiftCut,
  J,val,cutDefect,totalCutDefect}`.
* AR / ShaFiniteness flag lemmas: `simple_zero`, `simple_ind`,
  `Simple.dil`, `Simple.shift`, `atCut_zero`, `atCut_indic`,
  `atCut_dil`, `atCut_shift`, `atCut_anchor`, `anchor_le_iff`,
  `anchor_mono`, `anchor_zero`, `le_iff_atCut`, `atCut_antitone`,
  `inf_le_cut_cadd`, `atCut_lFlag`, `atCut_rFlag`, `Ob.atCut_lFlag`,
  `Ob.atCut_rFlag`, `Ob.full_mul`, `Ob.len_tensorFlag`,
  `X.rate_flag`, `len_shift`, `len_ind`, `ind_mono`,
  `pair_mono_diff`, `pair_anchor_left`, `sum_rises`, `gap`, `d1`,
  `InCap.{dil,mono,shift}`, `atCut_le`, `pair_dil_left`,
  `pair_anchor`, `ind_top`, `Sheet.Ob.dil_tensorFlag`,
  `Sheet.Ob.continuous_tensorFlag` (last five: expected by port-anneal),
  `Cut.dist_eq`, `IsBasisLattice`, `SimpleOn.cadd`,
  `IsBasisLattice.dense_simpleOn`, `Via.simple` (via_lFlag/via_rFlag).
* Coh lemmas (Forms/Saturation/Tensor/Integral/Rational/...):
  `Bundle.{reg_full,reg_bot,mul,below}`, `Reg.{sup,inf,mul,dom,le,
  bundle,deg_modif}`, `Below.{join,trans,eq_of_d,antisymm,deg_le,
  meet,join_left,join_right}`, `Comm.{right,left,on,toRational,
  valuation,deg_supermod,meet_left,meet_right,join_mul,mul_join,
  integral_join}`, `Forms` lattice (`Forms.val`, `inf_sup_assoc_of_le`),
  `Integral.{rational,grow}`, `Rational.comp`, `Arr.id_comp`,
  `η.ob_mulT`, `d_mul`, `sat_full`, `charge_full`, `Dense.visible`,
  `Host` constructor, `W.{meet,join}`.
* Loc lemmas (Panel/J/Loss/Shift/Lattice/Twist/Spec/...):
  `Place.{bound_shift,shift_mono,shift_zero,d_shift,deg_shift,
  join_shift,shift_panel,panel_neg_zero,comm_shift_right,pos}`,
  `Bound.{join,widen,comm,lat,lo,hi,le}`, `Lat.comm`,
  `Dom.{bound_panel,hi_panel,panel_join,panel_meet,panel_mono,
  panel_upper,panel_lower,comm_panel_shift,d_panel,panel_point,
  panel_bot,panel_full,integral_panel,below_panel,mul_panel,mul,
  spec_le,J_inc}`, `deg_lat`, `cutDefect_mono`, `cutDefect_id`,
  `cutDefect_le_total`, `summable_totalCutDefect`, and the `wt`
  tactic (proves `A.id :ₒ A ⟶ A` side goals in FreshEstimate).

Not ported (not on the tilt_fresh path): `FlagLatticeAPI`/`FlagLattice`
class, `RFlag.line`, `RFlag.flagMod_line`, `Place.flagMod_indic`,
`Map.rFlag`, `Map.Places.flagMod`, `prove_flagLattice`.
-/

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.ShaFiniteness
open Filter Topology

namespace Conjectures.Bsd.SeedC03

noncomputable section

/-! ## Levels: finite grids (source: ShaFiniteness/Flags/Levels + Slope/Grid) -/

/-- A finite strictly increasing grid `g 0 < g 1 < ... < g n`. -/
structure Levels where
  n : ℕ
  val : Fin (n + 1) → ℝ
  strictMono : StrictMono val

instance : CoeFun Levels (fun g => Fin (g.n + 1) → ℝ) := ⟨Levels.val⟩

namespace Levels

variable (g : Levels)

def lo : ℝ := g 0
def hi : ℝ := g (Fin.last g.n)
def jump (i : Fin g.n) : ℝ := g i.succ - g i.castSucc

lemma val_zero : g 0 = g.lo := rfl

lemma lo_le (i : Fin (g.n + 1)) : g.lo ≤ g i :=
  g.strictMono.monotone (Fin.zero_le i)

lemma le_hi (i : Fin (g.n + 1)) : g i ≤ g.hi :=
  g.strictMono.monotone (Fin.le_last i)

lemma lo_le_hi : g.lo ≤ g.hi := g.lo_le _

lemma lt_succ (i : Fin g.n) : g i.castSucc < g i.succ :=
  g.strictMono Fin.castSucc_lt_succ

/-- Some grid step straddles `t` (source `Levels.exists_Ioc`). -/
lemma exists_Ioc {t : ℝ} (hlo : g.lo < t) (hhi : t ≤ g.hi) :
    ∃ i : Fin g.n, g i.castSucc < t ∧ t ≤ g i.succ := by
  classical
  -- least index whose grid value is `≥ t`
  set P : ℕ → Prop := fun m => ∃ h : m < g.n + 1, t ≤ g ⟨m, h⟩ with hP
  have hex : ∃ m, P m := ⟨g.n, Nat.lt_succ_self _, hhi⟩
  set m := Nat.find hex with hm
  obtain ⟨hmn, htm⟩ : ∃ h : m < g.n + 1, t ≤ g ⟨m, h⟩ := Nat.find_spec hex
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      have h0 : (⟨m, hmn⟩ : Fin (g.n + 1)) = 0 := Fin.ext h
      rw [h0] at htm
      exact not_le.mpr hlo htm
    · exact h
  refine ⟨⟨m - 1, by omega⟩, ?_, ?_⟩
  · -- `g (m-1) < t` by minimality
    by_contra hle
    push_neg at hle
    have hP' : P (m - 1) := ⟨by omega, hle⟩
    have := Nat.find_min hex (show m - 1 < m by omega)
    exact this hP'
  · have : (⟨m - 1, by omega⟩ : Fin g.n).succ = ⟨m, hmn⟩ := by
      apply Fin.ext; simp; omega
    rw [this]; exact htm

/-- Every nonempty finite set of reals is the range of a grid
(source `Levels.exists_range`). -/
lemma exists_range {S : Set ℝ} (hfin : S.Finite) (hne : S.Nonempty) :
    ∃ g : Levels, Set.range (⇑g) = S := by
  classical
  set s := hfin.toFinset with hs
  have hcard : 0 < s.card := by
    rw [Finset.card_pos]
    obtain ⟨a, ha⟩ := hne
    exact ⟨a, by simpa [hs, Set.Finite.mem_toFinset] using ha⟩
  obtain ⟨k, hk⟩ : ∃ k, s.card = k + 1 := ⟨s.card - 1, by omega⟩
  refine ⟨⟨k, s.orderEmbOfFin hk, (s.orderEmbOfFin hk).strictMono⟩, ?_⟩
  show Set.range (⇑(s.orderEmbOfFin hk)) = S
  rw [Finset.range_orderEmbOfFin]
  simp [hs, Set.Finite.coe_toFinset]

/-- Scaling a grid (source `Slope/Grid.lean`). -/
def scale {c : ℝ} (hc : 0 < c) : Levels where
  n := g.n
  val i := c * g i
  strictMono _ _ h := mul_lt_mul_of_pos_left (g.strictMono h) hc

lemma scale_val {c : ℝ} (hc : 0 < c) (i : Fin (g.n + 1)) :
    g.scale hc i = c * g i := rfl

lemma jump_scale {c : ℝ} (hc : 0 < c) (i : Fin g.n) :
    (g.scale hc).jump i = c * g.jump i :=
  (mul_sub ..).symm

/-- `g` supports the flag `x`: `x` is capped by the grid endpoints and
its cut is constant between consecutive grid points.  In the source
`cap` is derived from the flag axioms; here it is a field (see header). -/
structure Supports {W : Coh} [W.Metric] {X : W.G.Ob} (g : Levels) (x : X.Flag) : Prop where
  cap : InCap g.lo g.hi x
  eq : ∀ ⦃s t : ℝ⦄, (∀ i, s ≤ g i ↔ t ≤ g i) → x.atCut s = x.atCut t

instance {W : Coh} [W.Metric] {X : W.G.Ob} {g : Levels} {x : X.Flag} :
    CoeFun (g.Supports x) (fun _ => ∀ ⦃s t : ℝ⦄,
      (∀ i, s ≤ g i ↔ t ≤ g i) → x.atCut s = x.atCut t) :=
  ⟨Supports.eq⟩

namespace Supports

variable {W : Coh} [W.Metric] {X : W.G.Ob} {g : Levels} {x : X.Flag}

/-- Cut is constant on a grid step (source `Supports.gap`). -/
lemma gap (h : g.Supports x) (i : Fin g.n) {t : ℝ}
    (lo : g i.castSucc < t) (hi : t ≤ g i.succ) :
    x.atCut t = x.atCut (g i.succ) := by
  apply h.eq
  intro j
  constructor
  · intro hj
    -- `g i.succ ≤ g j`, else `g j ≤ g i.castSucc < t ≤ g j`
    by_contra hlt
    push_neg at hlt
    have hji : j ≤ i.castSucc := by
      by_contra hc
      push_neg at hc
      have : i.succ ≤ j := hc
      exact not_le.mpr hlt (g.strictMono.monotone this)
    exact not_le.mpr lo (hj.trans (g.strictMono.monotone hji))
  · intro hj
    exact hi.trans hj

/-- Above the grid the cut is bottom (source `Supports.hi`). -/
lemma hi (h : g.Supports x) {t : ℝ} (ht : g.hi < t) :
    x.atCut t = ⊥ := by
  have hle := (Sheet.le_iff_atCut.mp h.cap.2) t
  rw [Sheet.atCut_anchor, if_neg (not_le.mpr ht)] at hle
  exact le_antisymm hle bot_le

/-- Scaling a supported flag (source `Slope/Grid.lean`, `Supports.scale`;
cap transport uses `InCap.dil`). -/
lemma scale (h : g.Supports x) {c : ℝ} (hc : 0 < c) :
    (g.scale hc).Supports (dil c x) where
  cap := h.cap.dil hc.le
  eq := by
    intro s t heq
    rw [Sheet.atCut_dil hc, Sheet.atCut_dil hc]
    apply h.eq
    intro i
    rw [div_le_iff₀' hc, div_le_iff₀' hc]
    exact heq i

/-- GAP (AR integral formula): length of a supported flag. -/
lemma len_eq (h : g.Supports x) :
    len x = g.lo * rate X.Flag +
      ∑ i : Fin g.n, g.jump i * len (x.atCut (g i.succ)) := by
  sorry

/-- GAP (AR integral formula; source `Slope/StrongTilt.lean:56`). -/
lemma pair_atCut (h : g.Supports x) (U : Set.Iic X.full) :
    pair x (indic U) =
      g.lo * len U.val + ∑ i, g.jump i * len (U.val ⊓ x.atCut (g i.succ)) := by
  sorry

end Supports
end Levels

/-- GAP (source ShaFiniteness/Flags): a simple flag is supported on
some grid.  Needs the seed `Simple` definition and flag boundedness. -/
lemma ShaFiniteness.Simple.levels {W : Coh} [W.Metric] {X : W.G.Ob} {x : X.Flag} (hx : Simple x) :
    ∃ g : Levels, g.Supports x := by
  sorry

/-- Refining the grid to prescribed endpoints (source `Slope/Grid.lean`,
`Simple.levels_cap`, adapted to `atCut` and the `Supports` structure). -/
lemma ShaFiniteness.Simple.levels_cap {W : Coh} [W.Metric] {X : W.G.Ob} {x : X.Flag}
    (hx : Simple x) {a b : ℝ} (hab : a ≤ b) (h : InCap a b x) :
    ∃ g : Levels, g.lo = a ∧ g.hi = b ∧ g.Supports x := by
  obtain ⟨g, hg⟩ := ShaFiniteness.Simple.levels hx
  let S := insert a (insert b (Set.range (⇑g) ∩ Set.Icc a b))
  have sub : S ⊆ Set.Icc a b :=
    Set.insert_subset_iff.mpr ⟨Set.left_mem_Icc.mpr hab,
      Set.insert_subset_iff.mpr ⟨Set.right_mem_Icc.mpr hab, Set.inter_subset_right⟩⟩
  have fin : S.Finite :=
    (((Set.finite_range _).inter_of_left _).insert b).insert a
  obtain ⟨k, hk⟩ := Levels.exists_range fin (Set.insert_nonempty ..)
  have mem (i) : k i ∈ S := hk ▸ Set.mem_range_self i
  obtain ⟨i, hi⟩ : a ∈ Set.range (⇑k) := by rw [hk]; exact Or.inl rfl
  obtain ⟨j, hj⟩ : b ∈ Set.range (⇑k) := by rw [hk]; exact Or.inr (Or.inl rfl)
  have hlo : k.lo = a :=
    le_antisymm ((k.lo_le i).trans_eq hi) (sub (mem 0)).1
  have hhi : k.hi = b :=
    le_antisymm (sub (mem _)).2 (hj ▸ k.le_hi j)
  refine ⟨k, hlo, hhi, ⟨?_, ?_⟩⟩
  · rwa [hlo, hhi]
  · intro s t heq
    have low : s ≤ a ↔ t ≤ a := by rw [← hi]; exact heq i
    have high : s ≤ b ↔ t ≤ b := by rw [← hj]; exact heq j
    by_cases la : s ≤ a
    · have full_le : ∀ {u : ℝ}, u ≤ a → X.full ≤ x.atCut u := by
        intro u hu
        have hle := Sheet.atCut_antitone x hu
        have e : x.atCut a = X.full :=
          congrArg Subtype.val (anchor_le_iff.mp h.1)
        rwa [e] at hle
      rw [le_antisymm (x.atCut_le s) (full_le la),
        le_antisymm (x.atCut_le t) (full_le (low.mp la))]
    by_cases lb : s ≤ b
    swap
    · have e1 : x.atCut s = ⊥ := by
        have hle := (Sheet.le_iff_atCut.mp h.2) s
        rw [Sheet.atCut_anchor, if_neg (not_le.mpr (not_le.mp lb))] at hle
        exact le_antisymm hle bot_le
      have e2 : x.atCut t = ⊥ := by
        have hle := (Sheet.le_iff_atCut.mp h.2) t
        rw [Sheet.atCut_anchor,
          if_neg (not_le.mpr (not_le.mp (mt high.mpr lb)))] at hle
        exact le_antisymm hle bot_le
      rw [e1, e2]
    apply hg.eq
    intro p
    rcases le_total (g p) a with e | e
    · exact iff_of_false (fun l => la (l.trans e)) (fun l => la (low.mpr (l.trans e)))
    rcases le_total b (g p) with f | f
    · exact iff_of_true (lb.trans f) ((high.mp lb).trans f)
    obtain ⟨p', he⟩ : g p ∈ Set.range (⇑k) := by
      rw [hk]
      exact Or.inr (Or.inr ⟨Set.mem_range_self p, e, f⟩)
    rw [← he]
    exact heq p'

open Sheet

/-- Source `Slope/RFlag.lean:13` (outside `Coh` so the name is
`Sheet.Ob.mul_le_tensorFlag`).  Uses `Sheet.inf_le_cut_cadd` from
port-support (flags implicit, `s t` explicit). -/
theorem Sheet.Ob.mul_le_tensorFlag {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length]
    [C.ProductLength] [C.Complete] (X Y : C.Ob) (x : X.Flag) (y : Y.Flag) (s t : ℝ) :
    x.atCut s * y.atCut t ≤ (X.tensorFlag Y x y).atCut (s+t) := by
  have h : (X.lFlag Y x).atCut s ⊓ (X.rFlag Y y).atCut t ≤
      (X.tensorFlag Y x y).atCut (s+t) :=
    Sheet.inf_le_cut_cadd s t
  rw [Ob.atCut_lFlag, Ob.atCut_rFlag] at h
  apply le_trans _ h
  exact le_inf (mul_le_mul' le_rfl (y.atCut_le _)) (mul_le_mul' (x.atCut_le _) le_rfl)


namespace Coh

open Sheet

variable (W : Coh) [W.Metric] {X : W.G.Ob}


/-- Rational finite flag. The generic fibre `X` of `A` is allowed
as an independent parameter to avoid casts (e.g. on products). -/
structure RFlag (A : W.C.Ob) (x : X.Flag) : Prop where
  bundle : W.Bundle A
  eta : W.η.ob A = X
  simple : Simple x
  reg (t : ℝ) : W.Reg A (x.atCut t)

variable {W}

/-- Integer and real scores are treated uniformly. For a flag x on A with
scores ≥ l this sums, over s ≥ l, the lattices given by the specialization
of the upper cut at s in the window [l,s]. -/
def Place.flagMod (v : W.Place) (A : W.C.Ob) (x : X.Flag) : W.C.Ob :=
  have : Nonempty W.C.Ob := ⟨A⟩
  Classical.epsilon fun B =>
    v.Lat A B ∧
    W.d B = W.d A + v.weight * len x ∧
    ∀ ⦃l s : ℝ⦄, anchor l ≤ x → l ≤ s →
      W.Below (v.latticeOf l s A (v.winSpec l s A (x.atCut s))) B

-- `Coh.Integral.rational`, `Coh.Rational.comp`, `Coh.Comm.meet_left/right`,
-- `Coh.sat_full`, `Coh.charge_full`, `Coh.Comm.eta/r/trans/reg_iff`,
-- `Coh.deg_full`, `Coh.Below.comm`, `Coh.Bundle.comm` are provided by
-- port-support; the duplicate copies formerly here were deleted
-- (run 51627179755: already declared).

/-! ## Rational flags (source `Slope/RFlag.lean`) -/

section RFlagBasic

variable {Y : W.G.Ob} {A B : W.C.Ob} {x : X.Flag} {y : Y.Flag}

lemma Bundle.rFlag_zero (a : W.Bundle A) (he : W.η.ob A = X) :
    W.RFlag A (0 : X.Flag) where
  bundle := a
  eta := he
  simple := simple_zero
  reg t := by
    subst X
    rw [atCut_zero]
    split
    · exact a.reg_full
    · exact a.reg_bot

lemma rFlag_indic (U : Set.Iic X.full) (h : W.Reg A U) (e : W.η.ob A = X) :
    W.RFlag A (indic U) where
  bundle := h.bundle
  eta := e
  simple := simple_ind _
  reg t := by
    subst X
    rw [atCut_indic]
    split_ifs
    · exact h.bundle.reg_full
    · exact h
    · exact h.bundle.reg_bot

lemma RFlag.dil (h : W.RFlag A x) {t : ℝ} (ht : 0 ≤ t) : W.RFlag A (dil t x) := by
  rcases ht.eq_or_lt with e | ht
  · subst t
    simpa using h.bundle.rFlag_zero h.eta
  exact ⟨h.bundle, h.eta, h.simple.dil _, fun s => by rw [atCut_dil ht]; exact h.reg _⟩

lemma RFlag.shift (h : W.RFlag A x) (t : ℝ) : W.RFlag A (shift x t) :=
  ⟨h.bundle, h.eta, h.simple.shift _, fun s => by rw [atCut_shift]; exact h.reg _⟩

lemma RFlag.cadd (h : W.RFlag A x) {x' : X.Flag} (h' : W.RFlag A x') :
    W.RFlag A (cadd x x') := by
  -- GAP: source proof via `SimpleOn.cadd` + `IsBasisLattice`
  -- (ShaFiniteness/Flags/SimpleDensity), neither exported by the seed
  -- (log: unknown `SimpleOn.cadd`, function expected at
  -- `IsBasisLattice`).  Porting them is required to remove this.
  sorry

lemma Bundle.dense_rFlag [W.Dense] (a : W.Bundle A) (he : W.η.ob A = X) :
    _root_.Dense {x : X.Flag | W.RFlag A x} := by
  -- GAP: source proof via `IsBasisLattice.dense_simpleOn` +
  -- `Dense.visible`; the basis-lattice API is not exported (see above).
  sorry

variable [W.Strict]

lemma RFlag.lFlag (h : W.RFlag A x) (b : W.Bundle B) (he : W.η.ob B = Y) :
    W.RFlag (A * B) (X.lFlag Y x) where
  bundle := h.bundle.mul b
  eta := by rw [W.η.ob_mulT, h.eta, he]
  simple := (X.via_lFlag Y).simple h.simple
  reg t := by subst Y; rw [Ob.atCut_lFlag]; exact (h.reg t).mul b.reg_full

lemma RFlag.rFlag (h : W.RFlag B y) (a : W.Bundle A) (he : W.η.ob A = X) :
    W.RFlag (A * B) (X.rFlag Y y) where
  bundle := a.mul h.bundle
  eta := by rw [W.η.ob_mulT, he, h.eta]
  simple := (X.via_rFlag Y).simple h.simple
  reg t := by subst X; rw [Ob.atCut_rFlag]; exact a.reg_full.mul (h.reg t)

lemma RFlag.tensor (h : W.RFlag A x) (k : W.RFlag B y) :
    W.RFlag (A * B) (X.tensorFlag Y x y) :=
  (h.lFlag k.bundle k.eta).cadd (k.rFlag h.bundle h.eta)

end RFlagBasic

section FlagMod

variable [W.Strict] {A B : W.C.Ob} {x : X.Flag}

/-- Source `Slope/Anneal.lean:31`. -/
lemma Comm.rFlag (c : W.Comm A B) (h : W.RFlag A x) : W.RFlag B x where
  bundle := c.right
  eta := c.eta.symm.trans h.eta
  simple := h.simple
  reg t := c.reg_iff.mp (h.reg t)

/-! ## Modification by a rational flag (source `Slope/FlagMod.lean`) -/

-- `Coh.Place.panel` is provided by port-support (same definition);
-- the duplicate copy formerly here was deleted (already declared).

-- (variables {W} [W.Strict] [W.Metric] {X} {A} already in scope)

private lemma glue {b p m : W.C.Ob} (h : W.Below b m) (k : W.Comm p m)
    (l : W.Below (W.meet p m) b) :
    W.meet (W.join p b) m = b ∧ W.join (W.join p b) m = W.join p m := by
  -- GAP: source proof via the `W.Forms m` lattice (`Coh/Component.lean`:
  -- `Forms`, `Forms.base`, ValLat instance), not exported by the seed
  -- (log: invalid field `Forms`, unknown `Forms.base`).
  sorry



namespace Place

/-- Successive stages of the lattice construction over a grid. -/
structure Builds (v : W.Place) (A : W.C.Ob) (x : X.Flag) (g : Levels)
    (B : Fin (g.n+1) → W.C.Ob) : Prop where
  rflag : W.RFlag A x
  supports : g.Supports x
  start : B 0 = v.shift g.lo A
  step (i : Fin g.n) :
    B i.succ = W.join (v.panel g.lo (g i.succ) A (x.atCut (g i.succ))) (B i.castSucc)

variable {g : Levels}

omit [W.Strict] in
lemma builds_exists (v : W.Place) (h : W.RFlag A x) (hg : g.Supports x) :
    ∃ B, v.Builds A x g B :=
  ⟨Fin.induction (v.shift g.lo A)
    (fun i => W.join (v.panel g.lo (g i.succ) A (x.atCut (g i.succ)))),
   h, hg, rfl, fun _ => Fin.induction_succ ..⟩

namespace Builds
variable {v : W.Place} {B : Fin (g.n + 1) → W.C.Ob} (h : v.Builds A x g B)
include h

omit [W.Strict] in
private lemma dom (t) : v.Dom A (x.atCut t) := (h.rflag.reg t).dom v

lemma bound (i) : v.Bound g.lo (g i) A (B i) := by
  induction i using Fin.induction with
  | zero => rw [h.start]; exact v.bound_shift h.rflag.bundle _
  | succ i ih =>
    rw [h.step]
    exact ((h.dom _).bound_panel (g.lo_le _)).join
      (ih.widen le_rfl (g.lt_succ i).le)

private lemma step_comm (i : Fin g.n) :
    W.Comm (v.panel g.lo (g i.succ) A (x.atCut (g i.succ))) (B i.castSucc) :=
  ((h.dom _).bound_panel (g.lo_le _)).comm.symm.trans (h.bound _).comm

lemma mono {i j} (le : i ≤ j) : W.Below (B i) (B j) := by
  let b : _ → W.Forms A := fun i => ⟨B i, (h.bound i).comm⟩
  have hm : Monotone b := by
    apply Fin.monotone_iff_le_succ.mpr
    intro k
    change W.Below (B _) (B _)
    rw [h.step k]
    exact (h.step_comm k).join_right
  exact hm le

lemma generated (i) :
    W.Below (v.panel g.lo (g i) A (x.atCut (g i))) (B i) := by
  cases i using Fin.cases with
  | zero => rw [h.start]; exact (h.dom _).hi_panel le_rfl
  | succ i => rw [h.step]; exact (h.step_comm i).join_left

/-- Grades by modularity. -/
lemma grades (i : Fin g.n) :
    W.meet (B i.succ) (v.shift (g i.castSucc) A) = B i.castSucc ∧
    W.join (B i.succ) (v.shift (g i.castSucc) A) =
      v.panel (g i.castSucc) (g i.succ) A (x.atCut (g i.succ)) := by
  have st := (g.lt_succ i).le
  rw [h.step, ← (h.dom _).panel_join (g.lo_le i.castSucc) st]
  apply glue (h.bound _).hi ((h.dom _).comm_panel_shift (g.lo_le _) _)
  rw [(h.dom _).panel_meet (g.lo_le _) st]
  exact ((h.dom _).panel_mono (g.lo_le _) (h.dom _) (Sheet.atCut_antitone x st)).trans
    (h.generated _)

lemma d_step (i : Fin g.n) : W.d (B i.succ) - W.d (B i.castSucc) =
    v.weight * (g.jump i * len (x.atCut (g i.succ))) := by
  have val := ((h.bound i.succ).comm.symm.trans
    (v.comm_shift_right h.rflag.bundle (g i.castSucc))).valuation
  rw [(h.grades i).1, (h.grades i).2, (h.dom _).d_panel (g.lt_succ i).le] at val
  unfold Levels.jump
  linear_combination -val

lemma d_last : W.d (B (.last _)) = W.d A + v.weight * len x := by
  have e := sum_rises (fun i => W.d (B i))
  simp only [h.d_step, ← Finset.mul_sum, h.start, d_shift] at e
  have r : rate X.Flag = W.r A := by rw [X.rate_flag, ← h.rflag.eta]; rfl
  have ll : len x = g.lo * W.r A + ∑ i : Fin g.n, g.jump i * len (x.atCut (g i.succ)) := by
    rw [← r]
    exact h.supports.len_eq
  rw [ll]
  linear_combination -e

private lemma contains_base {t : ℝ} (le : g.lo ≤ t) :
    W.Below (v.panel g.lo t A (x.atCut t)) (B (.last _)) := by
  rcases le.eq_or_lt with e | ht
  · subst t
    exact ((h.dom _).hi_panel le_rfl).trans (h.bound _).lo
  rcases le_or_gt t g.hi with ht' | ht'
  · obtain ⟨i,lo,hi⟩ := g.exists_Ioc ht ht'
    have eq : x.atCut t = x.atCut (g i.succ) :=
      h.supports.gap i lo hi
    rw [eq]
    exact (((h.dom _).panel_upper le hi).trans (h.generated _)).trans
      (h.mono (Fin.le_last _))
  · have eq : x.atCut t = ⊥ := h.supports.hi ht'
    rw [eq, v.panel_bot le h.rflag.bundle]
    exact (h.bound _).lo

lemma contains {l t : ℝ} (lo : anchor l ≤ x) (le : l ≤ t) :
    W.Below (v.panel l t A (x.atCut t)) (B (.last _)) := by
  rcases le_total l g.lo with e | e
  · rcases le_total t g.lo with f | f
    · exact (((h.dom _).hi_panel le).trans (v.shift_mono f h.rflag.bundle)).trans
        (h.bound _).lo
    · exact ((h.dom _).panel_lower e f).trans (h.contains_base f)
  have eq : x.atCut l = (W.η.ob A).full := by
    rw [h.rflag.eta]
    exact congrArg Subtype.val (anchor_le_iff.mp lo)
  have b := h.contains_base e
  rw [eq, v.panel_full e h.rflag.bundle] at b
  rw [← (h.dom _).panel_join e le]
  exact (h.contains_base (e.trans le)).join b

private lemma join_closure (P : W.C.Ob → Prop)
    (gen : ∀ i, P (v.panel g.lo (g i) A (x.atCut (g i))))
    (join : ∀ ⦃C D⦄, W.Comm C D → P C → P D → P (W.join C D))
    (j) : P (B j) := by
  induction j using Fin.induction with
  | zero =>
    have p := gen 0
    rw [Levels.val_zero, (h.dom _).panel_point] at p
    rwa [h.start]
  | succ j ih =>
    rw [h.step]
    exact join (h.step_comm j) (gen _) ih

lemma last : B (.last _) = v.flagMod A x := by
  have spec : v.Lat A (v.flagMod A x) ∧
      W.d (v.flagMod A x) = W.d A + v.weight * len x ∧
      ∀ ⦃l t : ℝ⦄, anchor l ≤ x → l ≤ t →
      W.Below (v.panel l t A (x.atCut t)) (v.flagMod A x) := by
    let P (L) := v.Lat A L ∧ W.d L = W.d A + v.weight * len x ∧
      ∀ ⦃l t : ℝ⦄, anchor l ≤ x → l ≤ t →
      W.Below (v.panel l t A (x.atCut t)) L
    exact Classical.epsilon_spec (show ∃ L, P L from
      ⟨_, (h.bound (.last _)).lat, h.d_last, fun _ _ => h.contains⟩)
  exact (h.join_closure (fun L => W.Below L (v.flagMod A x))
    (fun i => spec.2.2 h.supports.cap.1 (g.lo_le i))
    (fun _ _ _ => Below.join) _).eq_of_d (spec.2.1.trans h.d_last.symm).le

end Builds
end Place

namespace RFlag

variable (h : W.RFlag A x) (v : W.Place) {l u : ℝ}
include h

lemma bound (le : l ≤ u) (cap : InCap l u x) : v.Bound l u A (v.flagMod A x) := by
  obtain ⟨g,rfl,rfl,hg⟩ := ShaFiniteness.Simple.levels_cap h.simple le cap
  obtain ⟨B,b⟩ := v.builds_exists h hg
  rw [← b.last]
  exact b.bound _

lemma lattice : v.Lat A (v.flagMod A x) := by
  obtain ⟨g,hg⟩ := ShaFiniteness.Simple.levels h.simple
  exact (h.bound v g.lo_le_hi hg.cap).lat

lemma d : W.d (v.flagMod A x) = W.d A + v.weight * len x := by
  obtain ⟨g,hg⟩ := ShaFiniteness.Simple.levels h.simple
  obtain ⟨B,b⟩ := v.builds_exists h hg
  rw [← b.last]
  exact b.d_last

lemma contains (lo : anchor l ≤ x) {t : ℝ} (le : l ≤ t) :
    W.Below (v.panel l t A (x.atCut t)) (v.flagMod A x) := by
  obtain ⟨g,hg⟩ := ShaFiniteness.Simple.levels h.simple
  obtain ⟨B,b⟩ := v.builds_exists h hg
  rw [← b.last]
  exact b.contains lo le

lemma join_closure (le : l ≤ u) (cap : InCap l u x)
    {P : W.C.Ob → Prop}
    (gen : ∀ t, l ≤ t → t ≤ u → P (v.panel l t A (x.atCut t)))
    (join : ∀ ⦃C D⦄, W.Comm C D → P C → P D → P (W.join C D)) :
    P (v.flagMod A x) := by
  obtain ⟨g,rfl,rfl,hg⟩ := ShaFiniteness.Simple.levels_cap h.simple le cap
  obtain ⟨B,b⟩ := v.builds_exists h hg
  rw [← b.last]
  exact b.join_closure P (fun i => gen _ (g.lo_le i) (g.le_hi i)) join _

lemma join_closure_width (le : l ≤ u) (cap : InCap l u x)
    {w : ℝ} (hw : u-l ≤ w)
    {P : W.C.Ob → Prop}
    (gen : ∀ t, l ≤ t → t ≤ u → P (v.panel (t-w) t A (x.atCut t)))
    (join : ∀ ⦃C D⦄, W.Comm C D → P C → P D → P (W.join C D)) :
    P (v.flagMod A x) := by
  refine h.join_closure v le cap ?_ join
  intro t ht ht'
  have r : t - w ≤ l := by linarith
  have xdom := (h.reg t).dom v
  rw [← xdom.panel_join r ht]
  apply join (xdom.comm_panel_shift (r.trans ht) _) (gen t ht ht')
  have e : x.atCut l = (W.η.ob A).full := by
    rw [h.eta]
    exact congrArg Subtype.val (anchor_le_iff.mp cap.1)
  have H := gen l le_rfl le
  rwa [e, v.panel_full (by linarith) h.bundle] at H


end RFlag

end FlagMod

section FlagRules

variable [W.Strict] {Y : W.G.Ob} {A B : W.C.Ob} {x : X.Flag} {y : Y.Flag}

/-! ## Flag rules (source `Slope/FlagRules.lean`, minimal path) -/

-- (variables already in scope)

namespace RFlag

variable (h : W.RFlag A x) (k : W.RFlag B y) (v : W.Place)
include h

omit [W.Strict] in
lemma rk : X.rk = W.r A := by rw [← h.eta]; rfl

lemma score_shift (t : ℝ) :
    v.flagMod A (Conjectures.Bsd.SeedC03.HeckeWeil.AR.shift x t) =
      v.shift t (v.flagMod A x) := by
  obtain ⟨g,hg⟩ := ShaFiniteness.Simple.levels h.simple
  symm
  refine Below.eq_of_d ?_ ?_
  · refine h.join_closure v g.lo_le_hi hg.cap
      (P := fun C => W.Below (v.shift t C) _) ?_ ?_
    · intro s hs _
      rw [v.shift_panel]
      simpa only [atCut_shift, add_sub_cancel_right] using
        (h.shift t).contains v (hg.cap.shift t).1 (show g.lo+t ≤ s+t from by gcongr)
    · intro C D c b b'
      rw [← v.join_shift t c]
      exact b.join b'
  · rw [(h.shift t).d, v.d_shift, h.d, len_shift, X.rate_flag, h.rk, ← (h.lattice v).comm.r]
    exact (by ring : _ = _).le

include k

omit [W.Strict] in
private lemma caps : ∃ l u, l ≤ u ∧ InCap l u x ∧ InCap l u y := by
  obtain ⟨g,hg⟩ := ShaFiniteness.Simple.levels h.simple
  obtain ⟨g',hg'⟩ := ShaFiniteness.Simple.levels k.simple
  exact ⟨_, _, (min_le_left ..).trans (g.lo_le_hi.trans (le_max_left ..)),
    hg.cap.mono (min_le_left ..) (le_max_left ..),
    hg'.cap.mono (min_le_right ..) (le_max_right ..)⟩

lemma integral {f} (hf : W.Integral A B f)
    (le : ∀ t, f.map (x.atCut t) ≤ y.atCut t) :
    W.Integral (v.flagMod A x) (v.flagMod B y) f := by
  obtain ⟨l,u,e,cx,cy⟩ := h.caps k
  refine h.join_closure v e cx (P := fun C => W.Integral C _ f) ?_
    (fun _ _ c i j => c.integral_join.mpr ⟨i,j⟩)
  intro t ht _
  exact (((h.reg t).dom v).integral_panel ht ((k.reg t).dom v) hf (le t)).grow
    (k.contains v cy.1 ht)

lemma below (b : W.Below A B) (le : ∀ t, x.atCut t ≤ y.atCut t) :
    W.Below (v.flagMod A x) (v.flagMod B y) := by
  obtain ⟨l,u,e,cx,cy⟩ := h.caps k
  refine h.join_closure v e cx (P := fun C => W.Below C _) ?_
    (fun _ _ _ => Below.join)
  intro t ht _
  exact (((h.reg t).dom v).below_panel ht ((k.reg t).dom v) b (le t)).trans
    (k.contains v cy.1 ht)

lemma flagMod_tensor :
    v.flagMod (A * B) (X.tensorFlag Y x y) = v.flagMod A x * v.flagMod B y := by
  obtain ⟨l,u,e,cx,cy⟩ := h.caps k
  have cz : anchor (l+l) ≤ X.tensorFlag Y x y := by
    refine anchor_le_iff.mpr (top_unique ?_)
    change (X * Y).full ≤ (X.tensorFlag Y x y).atCut _
    have ex : x.atCut l = X.full :=
      congrArg Subtype.val (anchor_le_iff.mp cx.1)
    have ey : y.atCut l = Y.full :=
      congrArg Subtype.val (anchor_le_iff.mp cy.1)
    conv_lhs => rw [Ob.full_mul, ← ex, ← ey]
    exact X.mul_le_tensorFlag ..
  symm
  let w := (u-l) + (u-l)
  have hw : u-l ≤ w := by unfold w; linarith
  refine Below.eq_of_d ?_ ?_
  · refine h.join_closure_width v e cx hw (P := fun C => W.Below (C * _) _) ?_ ?_
    swap
    · intro C D c p q
      rw [← c.join_mul (k.lattice v).right]
      exact p.join q
    intro s _ hs
    have e' : s-w ≤ s := by linarith
    have dx := (h.reg s).dom v
    refine k.join_closure_width v e cy hw (P := fun C => W.Below (_ * C) _) ?_ ?_
    swap
    · intro C D c p q
      rw [← c.mul_join (dx.bound_panel e').right]
      exact p.join q
    intro t _ ht
    have dy := (k.reg t).dom v
    have dz := ((h.tensor k).reg (s+t)).dom v
    have e'' : s-w+t ≤ s+t := by linarith
    refine (dx.mul_panel e' (by ring) dy).trans ?_
    refine ((dx.mul dy).panel_mono e'' dz (X.mul_le_tensorFlag ..)).trans ?_
    exact (h.tensor k).contains v
      ((anchor_mono (by unfold w; linarith : s-w+t ≤ l+l)).trans cz) e''
  · rw [(h.tensor k).d, X.len_tensorFlag, h.rk, k.rk,
      W.d_mul h.bundle, W.d_mul (h.lattice v).right, h.d, k.d,
      ← (h.lattice v).comm.r, ← (k.lattice v).comm.r]
    exact (by ring : _ = _).le

end RFlag

lemma Place.flagMod_zero (v : W.Place) (a : W.Bundle A) (he : W.η.ob A = X) :
    v.flagMod A (0 : X.Flag) = A := by
  have h := (a.rFlag_zero he).bound v le_rfl ⟨anchor_zero.le, anchor_zero.ge⟩
  exact (h.hi.antisymm h.lo).trans (v.shift_zero A)


end FlagRules

section FreshEstimate

variable [W.Strict] {A : W.C.Ob} {x : X.Flag}

/-! ## Fresh estimate (source `Slope/FreshEstimate.lean`) -/

-- (variables already in scope)

namespace Place
variable (v : W.Place) {U Y : W.G.Cut}

lemma panel_formula (u : W.Reg A U) (y : W.Reg A Y) {l t : ℝ} (lt : l ≤ t) :
    W.deg (v.panel l t A Y) U =
      W.deg A U + v.weight * l * len U +
        v.weight * (t-l) * len (U ⊓ Y) + v.cutDefect (t-l) A.id U Y := by
  have p := sub_nonneg.mpr lt
  have u' := ((y.dom v).bound_panel (neg_nonpos.mpr p)).comm.reg_iff.mp u
  have sh := v.shift_panel (-(t-l)) 0 t A Y
  rw [zero_add, show -(t-l)+t = l by ring] at sh
  rw [← sh, v.deg_shift t u', v.panel_neg_zero,
      u.deg_modif p ((y.dom v).spec_le p),
      v.cutDefect_id p (u.dom v)]
  unfold gap; ring

lemma increment_lower (u : W.Reg A U) (y : W.Reg A Y)
    {B} {l s t : ℝ} (b : v.Bound l s A B) (st : s ≤ t) :
    v.weight * (t-s) * len (U ⊓ Y) ≤
      W.deg (W.join (v.panel l t A Y) B) U - W.deg B U := by
  have p := (y.dom v).bound_panel (b.le.trans st)
  have c := p.comm.symm.trans b.comm
  have val := c.deg_supermod (p.comm.reg_iff.mp u)
  have m := c.meet_left.meet (c.meet_right.trans b.hi)
  rw [(y.dom v).panel_meet b.le st] at m
  have w := m.deg_le (c.meet_left.reg_iff.mpr (p.comm.reg_iff.mp u))
  have d := v.cutDefect_mono (sub_nonneg.mpr b.le) (sub_le_sub_right st l)
    (f := A.id) (by wt) (u.dom v) (y.dom v)
  rw [v.panel_formula u y b.le] at w
  rw [v.panel_formula u y (b.le.trans st)] at val
  linear_combination w + val + d

lemma increment_upper (u : W.Reg A U) (y : W.Reg A Y)
    {B C} {s t : ℝ} (c : W.Comm A C) (st : s ≤ t)
    (m : W.meet C (v.shift s A) = B)
    (j : W.join C (v.shift s A) = v.panel s t A Y) :
    W.deg C U - W.deg B U - v.weight * (t-s) * len (U ⊓ Y)
      ≤ v.totalCutDefect A.id U Y := by
  have val := (c.symm.trans (v.comm_shift_right u.bundle s)).deg_supermod (c.reg_iff.mp u)
  rw [v.deg_shift s u, m, j, v.panel_formula u y st] at val
  refine le_trans ?_ (v.cutDefect_le_total (by wt) u y (sub_nonneg.mpr st))
  linear_combination val



/-- Degree excess from a single modification, compared with a tilt. -/
def excess (v : W.Place) (A : W.C.Ob) (x : X.Flag) (U : W.G.Cut) : ℝ :=
  W.deg (v.flagMod A x) U - W.deg A U - v.weight * pair x (indic (X.full.bound U))

lemma excess_bound (h : W.RFlag A x) (u : W.Reg A U)
    {g : Levels} (hg : g.Supports x) :
    0 ≤ v.excess A x U ∧
    v.excess A x U ≤
      ∑ i : Fin g.n, v.totalCutDefect A.id U (x.atCut (g i.succ)) := by
  have le : U ≤ X.full := by rw [← h.eta]; exact u.le
  obtain ⟨B,b⟩ := v.builds_exists h hg
  have e : v.excess A x U =
      ∑ i : Fin g.n, (W.deg (B i.succ) U - W.deg (B i.castSucc) U -
        v.weight * g.jump i * len (U ⊓ x.atCut (g i.succ))) := by
    have eq := hg.pair_atCut (X.full.bound U)
    rw [show (X.full.bound U).val = U from inf_eq_left.mpr le] at eq
    rw [Finset.sum_sub_distrib, sum_rises (fun i => W.deg (B i) U), b.last, b.start,
        v.deg_shift _ u, excess, eq]
    simp only [mul_assoc, ← Finset.mul_sum]
    ring
  rw [e]
  constructor
  · refine Finset.sum_nonneg fun i _ => ?_
    rw [b.step]
    exact sub_nonneg.mpr
      (v.increment_lower u (h.reg _) (b.bound i.castSucc) (g.lt_succ i).le)
  · exact Finset.sum_le_sum fun i _ =>
      v.increment_upper u (h.reg _) (b.bound i.succ).comm (g.lt_succ i).le
        (b.grades i).1 (b.grades i).2

lemma excess_nonneg (h : W.RFlag A x) (u : W.Reg A U) :
    0 ≤ v.excess A x U := by
  obtain ⟨_,hg⟩ := ShaFiniteness.Simple.levels h.simple
  exact (v.excess_bound h u hg).1

lemma excess_scale (h : W.RFlag A x) (u : W.Reg A U)
    {g : Levels} (hg : g.Supports x) {c : ℝ} (hc : 0 < c) :
    v.excess A (dil c x) U ≤
      ∑ i : Fin g.n, v.totalCutDefect A.id U (x.atCut (g i.succ)) := by
  refine (v.excess_bound (h.dil hc.le) u (hg.scale hc)).2.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [atCut_dil hc]
  have hscale : (g.scale hc).val i.succ / c = g.val i.succ :=
    mul_div_cancel_left₀ _ hc.ne'
  rw [hscale]
  rfl

lemma excess_fresh (h : W.RFlag A x) (u : W.Reg A U)
    {v : ℕ → W.Place} (fresh : Pairwise fun i j => (v i).Coprime (v j))
    {c : ℕ → ℝ} (hc : ∀ i, 0 < c i) :
    Tendsto (fun i => (v i).excess A (dil (c i) x) U) atTop (𝓝 0) := by
  obtain ⟨g,hg⟩ := ShaFiniteness.Simple.levels h.simple
  refine squeeze_zero (fun i => (v i).excess_nonneg (h.dil (hc i).le) u)
    (fun i => (v i).excess_scale h u hg (hc i)) ?_
  have hs (t : ℝ) := (summable_totalCutDefect v fresh (f := A.id)
    (by wt) u (h.reg t)).tendsto_atTop_zero
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun i (_ : (i : Fin g.n) ∈ _) => hs (g i.succ))

variable {l r : ℝ}

lemma excess_increment (h : W.RFlag A x) (le : l ≤ r) (cap : InCap l r x)
    (u : W.Reg A U) (y : W.Reg A Y) (uy : U ≤ Y) :
    |v.excess A x Y - v.excess A x U| ≤ v.weight * (r-l) * (len Y - len U) := by
  let z (Z : W.G.Cut) := indic (X.full.bound Z)
  have lenz {Z : W.G.Cut} (hZ : W.Reg A Z) : len (z Z) = len Z := by
    have e : (X.full.bound Z).val = Z := inf_eq_left.mpr (h.eta ▸ hZ.le)
    exact (len_ind (X := X.Flag) _).trans (congrArg len e)
  have zuy : z U ≤ z Y :=
    ind_mono (show U ⊓ X.full ≤ Y ⊓ X.full from inf_le_inf_right _ uy)
  have p := pair_mono_diff cap.1 zuy
  have q := pair_mono_diff cap.2 zuy
  rw [pair_anchor_left, pair_anchor_left, lenz u, lenz y] at p q
  have b := h.bound v le cap
  have jb := (u.dom v).J_inc (y.dom v) b uy
  unfold excess
  rw [y.deg_lat b.lat, u.deg_lat b.lat]
  rw [abs_le]
  have pos := v.pos
  constructor
  · linear_combination v.weight * q + v.weight * jb.1
  · linear_combination v.weight * p + v.weight * jb.2

lemma excess_lip (h : W.RFlag A x) (le : l ≤ r) (cap : InCap l r x)
    (u : W.Reg A U) (y : W.Reg A Y) :
    |v.excess A x U - v.excess A x Y| ≤ v.weight * (r-l) * dist U Y := by
  have z := u.inf y
  refine (abs_sub_le _ (v.excess A x (U ⊓ Y)) _).trans ?_
  rw [abs_sub_comm _ (v.excess A x Y)]
  refine (add_le_add (v.excess_increment h le cap z u inf_le_left)
    (v.excess_increment h le cap z y inf_le_right)).trans_eq ?_
  rw [Cut.dist_eq]
  simp only [d1, gap, inf_comm Y U]
  ring

end Place

end FreshEstimate

end Coh

end

end Conjectures.Bsd.SeedC03


open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.ShaFiniteness
open Filter Topology

/-!
# Port: Heat / Anneal / TiltCompat assembly layer for `tilt_fresh`

Adapted from openai/math (Apache-2.0),
`lean/OAI/NumberTheory/BSD/RADCOM/C03/Slope/{Heat,Anneal,TiltCompat,FreshProof}.lean`.
Proofs are copied from the source, with these changes only:

* the source annealing-system structure is renamed `Heat.Proc`
  (the source name is a banned submission token and never occurs here);
* `Anneal.walk_map` and the `Map.*` part of `FreshProof.lean` are omitted
  (not needed for `tilt_fresh`);
* namespaces are `Conjectures.Bsd.SeedC03.Heat` and
  `Conjectures.Bsd.SeedC03.Coh` (with `Coh.Anneal`, `Coh.TiltCompat.of_dense`,
  `Coh.tensor_fresh`, `Coh.tilt_fresh`), matching the seed.

## Assumed interfaces (to be provided by port-law / port-flag)

The seed exports definitions only, no lemma API.  Everything below is
written against the following interfaces.  Names are as they must resolve
after `open Conjectures.Bsd.SeedC03` (and inside `namespace …SeedC03.Coh`);
port-law / port-flag must place them accordingly (e.g. `SeedC03.SLaw.…`,
`SeedC03.Coh.RFlag`, or open their namespace at merge time).  Signatures
are the source signatures; `W : Coh`, `A B : W.C.Ob`, `X Y : W.G.Ob`,
`x : X.Flag`, `y : Y.Flag`, `v : W.Place` throughout.

### Seed definitions assumed present (not re-proved here)

`Coh`, `Sheet`, `Deg`, `SLaw`, `Coh.Place` (fields `weight`, `pos`,
`Lat`, `Coprime`), `Coh.Comm` (fields `left`, `right`), `Coh.Bundle`,
`Coh.Reg`, `Coh.deg`, `Coh.d`, `Coh.D`, `Coh.η`, `Coh.Strict`,
`Coh.Metric`, `Coh.Dense`, `Coh.TensorCompat` (field `mul`),
`Coh.TiltCompat` (field `mul`), `Sheet.Ob.Flag`, `Sheet.Ob.tensorFlag`,
`Sheet.Ob.full`, `Sheet.Ob.bound`, `Deg.tilt`, `Deg.slope`, `Deg.Reg`,
`Deg.deg`, `Deg.score`, `Deg.H`, `Deg.Opt`, `Deg.hi`, `Deg.FullOn`,
`SLaw.mass`, `SLaw.moment`, `SLaw.call`, and instances
`TopologicalSpace SLaw`, `Mul SLaw`.

### Law layer (port-law)

* `SLaw.tendsto_of_call {ι : Type*} {l : Filter ι} {f : ι → SLaw} {a : SLaw} :
    Tendsto (fun i => (f i).mass) l (𝓝 a.mass) →
    Tendsto (fun i => (f i).moment) l (𝓝 a.moment) →
    (∀ t, Tendsto (fun i => (f i).call t) l (𝓝 (a.call t))) →
    Tendsto f l (𝓝 a)`
* `SLaw.call_lip (a : SLaw) (s t : ℝ) :
    |a.call s - a.call t| ≤ a.mass * |s - t|`
* `SLaw.call_convex (a : SLaw) : ConvexOn ℝ Set.univ a.call`
* instances `T2Space SLaw` and `ContinuousMul SLaw`
  (used by `tendsto_nhds_unique_of_eventuallyEq`, `Tendsto.mul`, `mul_ext`).
* `Deg.FullOn.call {L : Type*} [ValLat L] [OrderBot L] [LenZero L]
    [MetricSpace L] [DistRank L] [IicComplete L] {D : Deg L ℝ} {u : L}
    (h : D.FullOn u) (t : ℝ) : D.slope.call t = D.H t`
* `Deg.FullOn.mass (h : D.FullOn u) : D.slope.mass = len u`
  (same context as `FullOn.call`)
* `Deg.FullOn.moment (h : D.FullOn u) : D.slope.moment = D.deg u`
  (same context)
* `Deg.FullOn.H_le_iff (h : D.FullOn u) {t z : ℝ} :
    D.H t ≤ z ↔ ∀ ⦃x : L⦄, D.Reg x → D.score t x ≤ z`
  (dot-notation parent of `FullOn` in the source is fine, as long as
  `hd.H_le_iff` / `(he i).H_le_iff` resolve with this type)
* `Deg.FullOn.score_le_H (h : D.FullOn u) (t : ℝ) {x : L} (hx : D.Reg x) :
    D.score t x ≤ D.H t`  (same dot-notation remark;
  NOT in the seed — proved in this file below, no `sorry`)
* `Deg.FullOn.score_supermod (h : D.FullOn u) {x y : L}
    (hx : D.Reg x) (hy : D.Reg y) (t : ℝ) :
    D.score t x + D.score t y ≤ D.score t (x ⊔ y) + D.score t (x ⊓ y)`
  (same dot-notation remark;
  NOT in the seed — proved in this file below via
  `PortLawAux.fullOn_score_supermodAux` + `ValLat.len_val`, no `sorry`)
* `Deg.FullOn.hi_opt (h : D.FullOn u) (t : ℝ) : D.Opt t (D.hi t)`
* `Deg.FullOn.sup (h : D.FullOn u) {x y : L} :
    D.Reg x → D.Reg y → D.Reg (x ⊔ y)` and
  `Deg.FullOn.inf (h : D.FullOn u) {x y : L} :
    D.Reg x → D.Reg y → D.Reg (x ⊓ y)`
  (structure fields via `FullOn → Good → Law` in the source)
* `Deg.FullOn.tilt {C : Sheet} [C.Length] [C.Complete] {D : Deg C.Cut ℝ}
    {U : C.Cut} (h : D.FullOn U) {ι : Type*} [Fintype ι] (x : ι → U.Flag) :
    (D.tilt x).FullOn U`
* `Deg.FullOn.continuous_slope_tilt (h : D.FullOn U) {ι : Type*} [Fintype ι] :
    Continuous (fun x : ι → U.Flag => (D.tilt x).slope)`
  (same `C`, `D`, `U` context as `FullOn.tilt`)
* `Deg.deg_tilt {C : Sheet} [C.Length] [C.Complete] (D : Deg C.Cut ℝ)
    {ι : Type*} [Fintype ι] {U : C.Cut} (x : ι → U.Flag) (X : C.Cut) :
    (D.tilt x).deg X = D.deg X + ∑ i, pair (x i) (indic (U.bound X))`
* `Deg.tilt_empty {C : Sheet} [C.Length] [C.Complete] (D : Deg C.Cut ℝ)
    {ι : Type*} [Fintype ι] [IsEmpty ι] {U : C.Cut} (x : ι → U.Flag) :
    D.tilt x = D`
* `Deg.ext {L V : Type*} {d e : Deg L V} :
    (∀ x, d.Reg x ↔ e.Reg x) → (∀ x, d.deg x = e.deg x) → d = e`,
  registered for `ext` (used in `Anneal.final_step`)
* AR classes and facts: `ValLat`, `LenZero`, `DistRank`, `IicComplete`,
  `len`, `d1`, with
  `DistRank.eq {L : Type*} [ValLat L] [PseudoMetricSpace L] [DistRank L]
      (x y : L) : dist x y = d1 x y`,
  `d1_eq_sub {L : Type*} [ValLat L] (x y : L) :
      d1 x y = len (x ⊔ y) - len (x ⊓ y)`
  (exact RHS only matters through the `linear_combination` in `Heat.step`;
  any form definitionally equal to the source one is acceptable), and
  instances making `Heat.step` applicable at `L := W.G.Cut` under
  `[W.Strict] [W.Metric]`: `ValLat W.G.Cut`, `OrderBot W.G.Cut`,
  `LenZero W.G.Cut`, `MetricSpace W.G.Cut`, `DistRank W.G.Cut`,
  `IicComplete W.G.Cut`.  Also `Nonempty W.G.Cut` (for `Deg.hi`).
* `Coh.Bundle.fullOn [W.Metric] (h : W.Bundle A) :
    (W.D A).FullOn (W.η.ob A).full`
* `Coh.Bundle.mul {A B} : W.Bundle A → W.Bundle B → W.Bundle (A * B)`
* `Coh.Bundle.comm (a : W.Bundle A) : W.Comm A A`
* `Coh.Comm.trans {A B C : W.C.Ob} : W.Comm A B → W.Comm B C → W.Comm A C`
* `Coh.Comm.eta {A B} (h : W.Comm A B) : W.η.ob A = W.η.ob B`
* `Coh.Comm.reg_iff [W.Metric] {A B} (h : W.Comm A B) {X : W.G.Cut} :
    W.Reg A X ↔ W.Reg B X`
* `Coh.D_deg (A : W.C.Ob) : (W.D A).deg = W.deg A`
* `Coh.deg_full (A : W.C.Ob) : W.deg A (W.η.ob A).full = W.d A`
* `Sheet.Map.ob_mulT` at `W.η`, under `[W.Strict]`:
  `W.η.ob_mulT (A B : W.C.Ob) : W.η.ob (A * B) = W.η.ob A * W.η.ob B`

### Flag layer (port-flag)

Definitions: `Coh.RFlag` (structure, fields `bundle : W.Bundle A`,
`eta : W.η.ob A = X`, `simple : Simple x`, `reg (t : ℝ) : W.Reg A (x.atCut t)`),
`Coh.Place.flagMod (v : W.Place) (A : W.C.Ob) (x : X.Flag) : W.C.Ob`,
`Coh.Place.excess (v : W.Place) (A : W.C.Ob) (x : X.Flag) (U : W.G.Cut) : ℝ`
with unfolding equation
`v.excess A x U = W.deg (v.flagMod A x) U - W.deg A U -
  v.weight * pair x (indic (X.full.bound U))`,
and the flag calculus `dil`, `anchor`, `indic`, `pair`, `len`, `InCap`,
`Simple`, `Levels`, `Levels.Supports`.

Lemmas (all under `[W.Strict] [W.Metric]` unless noted):

* `Coh.RFlag.dil (h : W.RFlag A x) {t : ℝ} (ht : 0 ≤ t) :
    W.RFlag A (dil t x)`
* `Coh.RFlag.tensor (h : W.RFlag A x) (k : W.RFlag B y) :
    W.RFlag (A * B) (X.tensorFlag Y x y)`
* `Coh.RFlag.lattice (h : W.RFlag A x) (v : W.Place) :
    v.Lat A (v.flagMod A x)`
* `Coh.RFlag.d (h : W.RFlag A x) (v : W.Place) :
    W.d (v.flagMod A x) = W.d A + v.weight * len x`
* `Coh.RFlag.flagMod_tensor (h : W.RFlag A x) (k : W.RFlag B y)
    (v : W.Place) :
    v.flagMod (A * B) (X.tensorFlag Y x y) =
      v.flagMod A x * v.flagMod B y`
* `Coh.Place.Lat.comm {A B : W.C.Ob} (h : v.Lat A B) : W.Comm A B`
  (dot notation `(h.lattice v).comm` must resolve)
* `Coh.Bundle.dense_rFlag [W.Dense] (a : W.Bundle A) (he : W.η.ob A = X) :
    Dense {x : X.Flag | W.RFlag A x}`
* `Coh.Place.excess_nonneg (v : W.Place) (h : W.RFlag A x)
    {U : W.G.Cut} (u : W.Reg A U) : 0 ≤ v.excess A x U`
* `Coh.Place.excess_lip (v : W.Place) (h : W.RFlag A x) {l r : ℝ}
    (le : l ≤ r) (cap : InCap l r x) {U Y : W.G.Cut}
    (u : W.Reg A U) (y : W.Reg A Y) :
    |v.excess A x U - v.excess A x Y| ≤ v.weight * (r - l) * dist U Y`
* `Coh.Place.excess_fresh (h : W.RFlag A x) {U : W.G.Cut}
    (u : W.Reg A U) {v : ℕ → W.Place}
    (fresh : Pairwise fun i j => (v i).Coprime (v j))
    {c : ℕ → ℝ} (hc : ∀ i, 0 < c i) :
    Tendsto (fun i => (v i).excess A (dil (c i) x) U) atTop (𝓝 0)`
  (called as `Place.excess_fresh h r fresh hc` inside `namespace Coh`)
* `Simple.levels {X : W.G.Ob} {x : X.Flag} (hx : Simple x) :
    ∃ g : Levels, g.Supports x`, with `Levels.lo (g : Levels) : ℝ`,
  `Levels.hi (g : Levels) : ℝ`, `Levels.lo_le_hi (g : Levels) : g.lo ≤ g.hi`,
  and `Levels.Supports.cap {g : Levels} {x : X.Flag} (hg : g.Supports x) :
    InCap g.lo g.hi x`
* `InCap.dil {l u : ℝ} {x : X.Flag} (cap : InCap l u x) {s : ℝ} (hs : 0 ≤ s) :
    InCap (s * l) (s * u) (dil s x)`
* `pair_dil_left {t : ℝ} (ht : 0 ≤ t) (x y : X.Flag) :
    pair (dil t x) y = t * pair x y`
* `pair_anchor (x : X.Flag) (t : ℝ) : pair x (anchor t) = t * len x`
  (only the instance `pair x (anchor 1) = len x` is used, in
  `Anneal.excess_full`)
* `ind_top : indic (⊤ : Set.Iic X.full) = anchor 1`
  (as used after rewriting `X.full.bound X.full = ⊤`)
* simp facts used by `Anneal.start` / `Anneal.final_step`:
  `dil 1 x = x`, and `dil 0 x` / `pair (dil 0 x) y` simplifying to `0`
  (source: the ambient simp set; names not fixed here)
* `Sheet.Ob.dil_tensorFlag (X Y : W.G.Ob) (t : ℝ) (x : X.Flag) (y : Y.Flag) :
    dil t (X.tensorFlag Y x y) = X.tensorFlag Y (dil t x) (dil t y)`
  (called as `X.dil_tensorFlag`)
* `Sheet.Ob.continuous_tensorFlag (X Y : W.G.Ob) :
    Continuous (Function.uncurry (X.tensorFlag Y))`
  (called as `Ob.continuous_tensorFlag _ _` with `open Sheet` in scope;
  if `Sheet` is not opened at merge time, qualify it there)

Status: not compiled standalone (interfaces above are not yet in the
environment); to be merged after port-law and port-flag and verified
there.  No gaps beyond the interfaces listed.
-/

noncomputable section

-- GAP: `T2Space SLaw` / `ContinuousMul SLaw` (source `LawTopology.lean`)
-- are not in the seed/port-law; needed by `mul_ext`/`tensor_fresh`.
instance : T2Space SLaw := sorry
instance : ContinuousMul SLaw := sorry

/-- Extensionality for `Deg` (no `Deg.ext` in the seed). -/
theorem Conjectures.Bsd.SeedC03.Deg.ext_aux {L V : Type*}
    {d e : Deg L V} (hreg : ∀ x, d.Reg x ↔ e.Reg x)
    (hdeg : ∀ x, d.deg x = e.deg x) : d = e := by
  cases d with
  | mk r1 d1 =>
    cases e with
    | mk r2 d2 =>
      have hr : r1 = r2 := funext fun x => propext (hreg x)
      have hd : d1 = d2 := funext hdeg
      rw [hr, hd]

-- GAP: source `Deg.FullOn.continuous_slope_tilt` (`Slope/Tilt.lean`);
-- port-law only has the conditional `continuous_slope_of_fullOnAux`.
theorem Conjectures.Bsd.SeedC03.Deg.FullOn.continuous_slope_tilt
    {C : Sheet} [C.Length] [C.Complete] {D : Deg C.Cut ℝ} {U : C.Cut}
    (h : D.FullOn U) {ι : Type*} [Fintype ι] :
    Continuous (fun x : ι → U.Flag => (D.tilt x).slope) := by
  sorry

-- GAP: source `Deg.FullOn.call/mass/moment` (`Slope/Slope.lean`) and
-- `Deg.FullOn.hi_opt` (`Slope/Attainment.lean`, via `Good.hi_opt`) are
-- not in the seed.  Port-law has only the conditional versions
-- `PortLawAux.fullOn_callAux/fullOn_massAux/fullOn_momentAux` (needing
-- `hlen_*`, `LawFactsAux` and the two H-tail limits) and
-- `PortLawAux.hi_optAux` (needing `AttainmentAux`), none of which are
-- available in the `Heat.step` context below; stated here with the
-- source signatures (context restricted to what `Heat.step` has) so
-- the dot-notation uses there resolve.
theorem Conjectures.Bsd.SeedC03.Deg.FullOn.call {L : Type*} [ValLat L]
    [OrderBot L] [MetricSpace L] {D : Deg L ℝ} {u : L}
    (h : D.FullOn u) (t : ℝ) : D.slope.call t = D.H t := by
  sorry

theorem Conjectures.Bsd.SeedC03.Deg.FullOn.mass {L : Type*} [ValLat L]
    [OrderBot L] [MetricSpace L] {D : Deg L ℝ} {u : L}
    (h : D.FullOn u) : D.slope.mass = len u := by
  sorry

theorem Conjectures.Bsd.SeedC03.Deg.FullOn.moment {L : Type*} [ValLat L]
    [OrderBot L] [MetricSpace L] {D : Deg L ℝ} {u : L}
    (h : D.FullOn u) : D.slope.moment = D.deg u := by
  sorry

theorem Conjectures.Bsd.SeedC03.Deg.FullOn.hi_opt {L : Type*} [ValLat L]
    [OrderBot L] [MetricSpace L] [Nonempty L] {D : Deg L ℝ} {u : L}
    (h : D.FullOn u) (t : ℝ) : D.Opt t (D.hi t) := by
  sorry

/-- Source `Deg.Feasible.score_le_H` / `Deg.Good.score_le_H`
(`Slope/Transform.lean`), not exported by the seed in any form
(run 51631944827: invalid field `FullOn.score_le_H` at the `H_le_iff`
and `Heat.step` uses below).  The source proof goes through
`LenZero.nonneg`, but `Heat.step` here has no `[LenZero L]`, and
`PortLawAux.fullOn_score_le_HAux` needs `∀ z, 0 ≤ len z`, which is
false without it.  Proved directly instead: on the regular locus
`⊥ ≤ y ≤ u`, so `len y` is two-sided bounded by `ValLat.len_mono`
and the score is bounded above using `h.bdd`; no `sorry`. -/
theorem Conjectures.Bsd.SeedC03.Deg.FullOn.score_le_H {L : Type*} [ValLat L]
    [OrderBot L] [MetricSpace L] {D : Deg L ℝ} {u : L}
    (h : D.FullOn u) (t : ℝ) {x : L} (hx : D.Reg x) :
    D.score t x ≤ D.H t := by
  obtain ⟨c, hc⟩ := h.bdd
  refine le_csSup ⟨c + |t| * (|len (⊥ : L)| + |len u|), ?_⟩
    (mem_image_of_mem _ hx)
  rintro _ ⟨y, hy, rfl⟩
  have hbot : len (⊥ : L) ≤ len y := ValLat.len_mono bot_le
  have htop : len y ≤ len u := ValLat.len_mono (h.le hy)
  have hlen : |len y| ≤ |len (⊥ : L)| + |len u| := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (len (⊥ : L)), le_abs_self (len u),
      abs_nonneg (len (⊥ : L)), abs_nonneg (len u)]
  have hscore : -(t * len y) ≤ |t| * (|len (⊥ : L)| + |len u|) :=
    (neg_le_abs _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hlen (abs_nonneg t))
  unfold Deg.score
  linarith [hc hy]

/-- Source `Deg.Sortable.score_supermod` (`Slope/Sorted.lean`), likewise
not exported (run 51631944827, `Heat.step` upper bound).  True proof via
the conditional `PortLawAux.fullOn_score_supermodAux`, whose
`hlen_val` hypothesis is exactly the `ValLat.len_val` field; no `sorry`. -/
theorem Conjectures.Bsd.SeedC03.Deg.FullOn.score_supermod {L : Type*}
    [ValLat L] [OrderBot L] [MetricSpace L] {D : Deg L ℝ} {u : L}
    (h : D.FullOn u) {x y : L} (hx : D.Reg x) (hy : D.Reg y) (t : ℝ) :
    D.score t x + D.score t y ≤ D.score t (x ⊔ y) + D.score t (x ⊓ y) :=
  PortLawAux.fullOn_score_supermodAux
    (fun z w => by have hv := ValLat.len_val z w; linarith) h hx hy t

/-- Source `Deg.Good.H_le_iff` (`Slope/Transform.lean`), not exported by
the seed.  Proved here from `score_le_H` (above)
plus `csSup_le`, with `⊥` witnessing nonemptiness of the regular locus;
this avoids the `hlen_nonneg`/`hlen_mono` hypotheses of
`PortLawAux.fullOn_H_le_iffAux`, which are unavailable in the
`Heat.step` context.  Stated on `FullOn` so `hd.H_le_iff` /
`(he i).H_le_iff` resolve. -/
theorem Conjectures.Bsd.SeedC03.Deg.FullOn.H_le_iff {L : Type*} [ValLat L]
    [OrderBot L] [MetricSpace L] {D : Deg L ℝ} {u : L}
    (h : D.FullOn u) {t z : ℝ} :
    D.H t ≤ z ↔ ∀ x, D.Reg x → D.score t x ≤ z := by
  refine ⟨fun k x hx ↦ (h.score_le_H t hx).trans k, fun k ↦ ?_⟩
  refine csSup_le ⟨D.score t ⊥, ⊥, h.bot, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact k x hx

-- GAP: source `Deg.FullOn.tilt` (`Slope/Tilt.lean`), not in the seed.
-- Its proof needs `Deg.Good.tilt`/`Deg.Law.tilt`, i.e. the flag-layer
-- facts `pair_supermod`, `indic_bot/inf/sup`, `continuous_indic`,
-- `abs_pair_sub_left`, `size_indic_le` and `Good.usc.plus`, none of
-- which the seed or the other port layers provide (port-law only has
-- the conditional `PortLawAux.fullOn_plusAux`, whose closedness /
-- boundedness / supermodularity inputs are exactly those facts).
-- Stated with the source signature so `(hb.bundle.fullOn' hb.eta).tilt _`
-- in `Anneal.move_step` resolves, as with `continuous_slope_tilt` above.
theorem Conjectures.Bsd.SeedC03.Deg.FullOn.tilt {C : Sheet} [C.Length]
    [C.Complete] {D : Deg C.Cut ℝ} {U : C.Cut} (h : D.FullOn U)
    {ι : Type*} [Fintype ι] (x : ι → U.Flag) :
    (D.tilt x).FullOn U := by
  sorry

namespace Conjectures.Bsd.SeedC03.Heat

/-! ## One annealing step (source: `Heat.Step`, `Heat.midpoint`, `Heat.step`) -/

/-- A step of annealing, with mass and moment preserved. -/
structure Step (δ : ℝ) (a : SLaw) (b : ℕ → SLaw) : Prop where
  mass (i) : (b i).mass = a.mass
  moment (i) : (b i).moment = a.moment
  lower (i t) : a.call t ≤ (b i).call t
  upper (t : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop,
      (b i).call t ≤ (a.call (t - 2 * δ) + a.call (t + 2 * δ)) / 2 + ε

private lemma midpoint (a : SLaw) (t δ : ℝ) :
    a.call (t - δ) + a.call (t + δ) ≤
      a.call t + (a.call (t - 2 * δ) + a.call (t + 2 * δ)) / 2 := by
  have m (s : ℝ) := (PortLawAux.call_convexAux a).2 (Set.mem_univ t) (Set.mem_univ s)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at m
  have x := m (t - 2 * δ)
  have y := m (t + 2 * δ)
  rw [show 1 / 2 * t + 1 / 2 * (t - 2 * δ) = t - δ by ring] at x
  rw [show 1 / 2 * t + 1 / 2 * (t + 2 * δ) = t + δ by ring] at y
  linear_combination x + y

theorem step {L : Type*} [ValLat L] [OrderBot L] [MetricSpace L]
    {u : L} {D : Deg L ℝ} {E : ℕ → Deg L ℝ}
    (hd : D.FullOn u) (he : ∀ i, (E i).FullOn u)
    (reg : ∀ i x, (E i).Reg x ↔ D.Reg x)
    (top : ∀ i, (E i).deg u = D.deg u)
    (g : ℕ → L → ℝ) (diff : ∀ i x, D.Reg x → (E i).deg x - D.deg x = g i x)
    (nn : ∀ i x, D.Reg x → 0 ≤ g i x)
    {δ : ℝ} (lip : ∀ i x y, D.Reg x → D.Reg y → |g i x - g i y| ≤ δ * dist x y)
    (fresh : ∀ x, D.Reg x → Tendsto (fun i => g i x) atTop (𝓝 0))
    (hdist : ∀ x y : L, dist x y = len (x ⊔ y) - len (x ⊓ y)) :
    Step δ D.slope (fun i => (E i).slope) where
  mass i := by rw [(he i).mass, hd.mass]
  moment i := by rw [(he i).moment, hd.moment, top]
  lower i t := by
    rw [hd.call, (he i).call, hd.H_le_iff]
    intro x hx
    refine le_trans ?_ ((he i).score_le_H t ((reg i x).mpr hx))
    unfold Deg.score
    linear_combination (nn i x hx) - diff i x hx
  upper t ε pos := by
    let x := D.hi t
    have hx : D.Opt t x := hd.hi_opt t
    filter_upwards [(fresh x hx.1).eventually (ge_mem_nhds pos)] with i hi
    rw [(he i).call, (he i).H_le_iff]
    intro y hy
    have y' := (reg i y).mp hy
    have l := (abs_le.mp (lip i x y hx.1 y')).1
    rw [hdist] at l
    have v := hd.score_supermod hx.1 y' t
    rw [hx.2] at v
    have m := midpoint D.slope t δ
    rw [hd.call, hd.call, hd.call t] at m
    have a := hd.score_le_H (t - δ) (hd.sup hx.1 y')
    have b := hd.score_le_H (t + δ) (hd.inf hx.1 y')
    unfold Deg.score at v a b ⊢
    change g i x ≤ ε at hi
    linear_combination v + m + a + b + l + hi + diff i y y'

/-! ## Paths and schedule filters (source: `Heat.paths`, `Heat.schedule`) -/

def paths : ℕ → Filter (List ℕ)
  | 0 => pure []
  | k + 1 => (paths k).bind fun l => atTop.map fun i => i :: l

def schedule : Filter (List ℕ) := atTop.bind paths

theorem eventually_length (k : ℕ) : ∀ᶠ l in paths k, l.length = k := by
  induction k with
  | zero => simp [paths]
  | succ k ih => simpa only [paths, eventually_bind, eventually_map,
      List.length_cons, Nat.succ.injEq, eventually_const] using ih

private lemma bind_nb {α β : Type*} (f : Filter α) (g : α → Filter β)
    [f.NeBot] (h : ∀ a, (g a).NeBot) : (f.bind g).NeBot := by
  rw [← frequently_true_iff_neBot]
  intro hn
  obtain ⟨a, ha⟩ := (eventually_bind.mp hn).exists
  have := h a
  obtain ⟨_, hb⟩ := ha.exists
  exact hb trivial

instance (k : ℕ) : (paths k).NeBot := by
  induction k with
  | zero => rw [paths]; infer_instance
  | succ k ih => rw [paths]; exact bind_nb _ _ fun _ => inferInstance

instance : schedule.NeBot := bind_nb _ _ fun _ => inferInstance

lemma schedule_length_pos : ∀ᶠ l in schedule, 0 < l.length := by
  rw [schedule, eventually_bind]
  filter_upwards [eventually_gt_atTop 0] with N hn
  exact (eventually_length N).mono fun _ h => h.symm ▸ hn

/-! ## Annealing system and its limit (source structure renamed to `Proc`) -/

/-- `f N` describes a system prepared for total length `N`. -/
structure Proc (a : SLaw) (f : ℕ → List ℕ → SLaw) (C : ℝ) : Prop where
  start : ∀ ⦃N⦄, 0 < N → f N [] = a
  step : ∀ ⦃N : ℕ⦄ ⦃l : List ℕ⦄, l.length < N →
    Step (C / N) (f N l) (fun i => f N (i :: l))

namespace Proc
variable {a : SLaw} {f : ℕ → List ℕ → SLaw} {C : ℝ}
    (p : Proc a f C) {N : ℕ}
include p

private lemma invariant (hn : 0 < N) {l : List ℕ} (le : l.length ≤ N) :
    (f N l).mass = a.mass ∧ (f N l).moment = a.moment ∧
      ∀ t, a.call t ≤ (f N l).call t := by
  induction l with
  | nil => rw [p.start hn]; exact ⟨rfl, rfl, fun _ => le_rfl⟩
  | cons i l ih =>
    have lt : l.length < N := le
    obtain ⟨m, n, h⟩ := ih lt.le
    have s := p.step lt
    exact ⟨(s.mass i).trans m, (s.moment i).trans n,
      fun t => (h t).trans (s.lower i t)⟩

private lemma quadratic (hn : 0 < N) {M t₀ b : ℝ}
    (h : ∀ t, a.call t ≤ b + M * (t - t₀) ^ 2)
    {k : ℕ} (hk : k ≤ N) (t : ℝ) :
    ∀ᶠ l in paths k, (f N l).call t ≤
      b + M * (t - t₀) ^ 2 + k * (4 * M * (C / N) ^ 2 + 1 / (N : ℝ) ^ 2) := by
  induction k generalizing t with
  | zero => simpa [paths, p.start hn] using h t
  | succ k ih =>
    have lt : k < N := hk
    rw [paths, eventually_bind]
    filter_upwards [ih lt.le (t - 2 * (C / N)), ih lt.le (t + 2 * (C / N)),
      eventually_length k] with l hl hr len
    have s := p.step (show l.length < N by omega)
    rw [eventually_map]
    filter_upwards [s.upper t (show 0 < 1 / (N : ℝ) ^ 2 by positivity)] with i hi
    push_cast
    linear_combination hi + hl / 2 + hr / 2

private lemma error (t : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, ∀ ⦃N : ℕ⦄, 0 < N →
      ∀ᶠ l in paths N, (f N l).call t ≤ a.call t + ε + K / N := by
  let M := a.mass ^ 2 / (4 * ε)
  have h (s) : a.call s ≤ a.call t + ε + M * (s - t) ^ 2 := by
    have g : a.mass * |s - t| ≤ ε + M * |s - t| ^ 2 := by
      unfold M
      field_simp
      linear_combination sq_nonneg (2 * ε - a.mass * |s - t|)
    rw [sq_abs] at g
    linear_combination g + (abs_le.mp (PortLawAux.call_lipAux a s t)).2
  refine ⟨4 * M * C ^ 2 + 1, ?_⟩
  intro N hn
  filter_upwards [p.quadratic hn h le_rfl t] with l hl
  refine hl.trans_eq ?_
  rw [sub_self]
  field_simp
  ring

theorem limit : Tendsto (fun l : List ℕ => f l.length l) schedule (𝓝 a) := by
  refine PortLawAux.tendsto_of_callAux (tendsto_const_nhds.congr' ?_)
    (tendsto_const_nhds.congr' ?_) ?_
  · exact schedule_length_pos.mono fun _ hp => (p.invariant hp le_rfl).1.symm
  · exact schedule_length_pos.mono fun _ hp => (p.invariant hp le_rfl).2.1.symm
  intro t
  rw [tendsto_order]
  constructor
  · intro x hx
    exact schedule_length_pos.mono fun _ hp =>
      hx.trans_le ((p.invariant hp le_rfl).2.2 t)
  intro x hx
  have he : 0 < (x - a.call t) / 2 := by linarith
  obtain ⟨K, hK⟩ := p.error t he
  rw [schedule, eventually_bind]
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat K).eventually (gt_mem_nhds he)]
    with N hn hN
  filter_upwards [hK hn, eventually_length N] with l hl len
  rw [len]
  exact hl.trans_lt (by change K / (N : ℝ) < _ at hN; linarith)

end Proc
end Conjectures.Bsd.SeedC03.Heat

namespace Conjectures.Bsd.SeedC03.Coh

open Sheet

variable {W : Coh} [W.Strict] [W.Metric] {A B : W.C.Ob} {X Y : W.G.Ob}
    {x : X.Flag} {y : Y.Flag}

-- `Coh.Comm.rFlag` is provided by port-flag; duplicate deleted here.

namespace Bundle

-- GAP: source `Coh.Bundle.fullOn` (`Coh/CohLaw.lean`); port-law only has
-- the conditional `PortLawAux.bundle_fullOnAux`.
theorem fullOn (ha : W.Bundle A) : (W.D A).FullOn (W.η.ob A).full := by
  sorry

theorem fullOn' (ha : W.Bundle A) (he : W.η.ob A = X) :
    (W.D A).FullOn X.full :=
  he ▸ ha.fullOn

theorem continuous_slope_tilt {ι : Type*} [Fintype ι]
    (ha : W.Bundle A) (he : W.η.ob A = X) :
    Continuous (fun x : ι → X.Flag => ((W.D A).tilt x).slope) :=
  (ha.fullOn' he).continuous_slope_tilt

end Bundle

/-! ## Anneal: simulating a tilt by lattice modifications -/

namespace Anneal

def scale (v : W.Place) (N : ℕ) := 1 / ((N : ℝ) * v.weight)

def move (x : X.Flag) (A : W.C.Ob) (v : W.Place) (N : ℕ) : W.C.Ob :=
  v.flagMod A (dil (scale v N) x)

def walk (A : W.C.Ob) (x : X.Flag) (v : ℕ → W.Place) (N : ℕ) :
    List ℕ → W.C.Ob
  | [] => A
  | i :: l => move x (walk A x v N l) (v i) N

omit [W.Strict] [W.Metric] in
lemma scale_nonneg (v : W.Place) (N : ℕ) : 0 ≤ scale v N := by
  unfold scale
  have := v.pos
  positivity

lemma move_comm (h : W.RFlag A x) (v : W.Place) (N : ℕ) :
    W.Comm A (move x A v N) :=
  ((h.dil (scale_nonneg v N)).lattice v).comm

lemma walk_comm (h : W.RFlag A x) (v : ℕ → W.Place) (N : ℕ)
    (l : List ℕ) :
    W.Comm A (walk A x v N l) := by
  induction l with
  | nil => rw [walk]; exact h.bundle.comm
  | cons i l ih =>
    rw [walk]
    exact ih.trans (move_comm (ih.rFlag h) _ _)

lemma walk_mul (h : W.RFlag A x) (k : W.RFlag B y) (v : ℕ → W.Place)
    (N : ℕ) (l : List ℕ) :
    walk (A * B) (X.tensorFlag Y x y) v N l =
      walk A x v N l * walk B y v N l := by
  induction l with
  | nil => simp [walk]
  | cons i l ih =>
    simp only [walk]
    rw [ih, move, X.dil_tensorFlag]
    exact (((walk_comm h v N l).rFlag h).dil (scale_nonneg _ _)).flagMod_tensor
      (((walk_comm k v N l).rFlag k).dil (scale_nonneg _ _)) _

variable {n : ℕ} (z : Fin (n + 1) → X.Flag)

def frac (N k : ℕ) : ℝ := ((N : ℝ) - k) / N

lemma frac_nn {N k : ℕ} (h : k ≤ N) : 0 ≤ frac N k :=
  div_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (by positivity)

def residual (N k : ℕ) : Fin (n + 1) → X.Flag :=
  Fin.cons (dil (frac N k) (z 0)) (fun i => z i.succ)

def atStep (N k : ℕ) (A : W.C.Ob) := (W.D A).tilt (residual z N k)

variable {N k : ℕ}

omit [W.Strict] in
lemma start (h : 0 < N) : atStep z N 0 A = (W.D A).tilt z := by
  have one : frac N 0 = 1 := by simp [frac, (by positivity : (N : ℝ) ≠ 0)]
  have eq : residual z N 0 = z := by
    funext i
    cases i using Fin.cases <;> simp [residual, one]
  rw [atStep, eq]

omit [W.Strict] in
lemma final_step :
    atStep z N N A = (W.D A).tilt (fun i : Fin n => z i.succ) := by
  apply Deg.ext_aux
  · intro U; rfl
  · intro U
    rw [atStep, Deg.deg_tilt, Deg.deg_tilt, Fin.sum_univ_succ]
    simp [residual, frac]

omit [W.Strict] [W.Metric] in
lemma scale_eq (v : W.Place) (N : ℕ) : v.weight * scale v N = 1 / (N : ℝ) := by
  rw [scale, ← div_div, mul_div_cancel₀ _ v.pos.ne']

omit [W.Strict] in
lemma diff (v : W.Place) (lt : k < N) (U : W.G.Cut) :
    (atStep z N (k + 1) (move (z 0) A v N)).deg U -
        (atStep z N k A).deg U =
      v.excess A (dil (scale v N) (z 0)) U := by
  simp only [atStep, Deg.deg_tilt, Fin.sum_univ_succ, residual, Fin.cons_zero,
    Fin.cons_succ, move, D_deg, Place.excess, pair_dil_left (frac_nn lt.le),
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
include fresh

lemma move_step (h : W.RFlag A (z 0)) {l u : ℝ} (le : l ≤ u)
    (cap : InCap l u (z 0)) (lt : k < N) :
    Heat.Step ((u - l) / N) (atStep z N k A).slope
      (fun i => (atStep z N (k + 1) (move (z 0) A (v i) N)).slope) := by
  have valid (j) (B) (hb : W.RFlag B (z 0)) : (atStep z N j B).FullOn X.full :=
    (hb.bundle.fullOn' hb.eta).tilt _
  have c (i) := move_comm h (v i) N
  have hd (i) := h.dil (scale_nonneg (v i) N)
  refine Heat.step (valid _ _ h) (fun i => valid _ _ ((c i).rFlag h))
    (fun i _ => (c i).reg_iff.symm) ?_
    (fun i => (v i).excess A (dil (scale (v i) N) (z 0)))
    (fun i U _ => diff z (v i) lt U) ?_ ?_ ?_ ?_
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
      unfold scale
      positivity
  · intro x y
    rw [Cut.dist_eq, d1_eq_sub]

theorem limit (h : W.RFlag A (z 0)) :
    Tendsto (fun l : List ℕ =>
      ((W.D (walk A (z 0) v l.length l)).tilt
        (fun i : Fin n => z i.succ)).slope)
      Heat.schedule (𝓝 ((W.D A).tilt z).slope) := by
  obtain ⟨g, hg⟩ := ShaFiniteness.Simple.levels h.simple
  have p : Heat.Proc ((W.D A).tilt z).slope
      (fun N l => (atStep z N l.length (walk A (z 0) v N l)).slope)
      (g.hi - g.lo) := by
    constructor
    · intro N hn
      simp only [List.length_nil, walk, start z hn]
    · intro N l lt
      simp only [walk, List.length_cons]
      exact move_step z fresh ((walk_comm h v N l).rFlag h) g.lo_le_hi hg.cap lt
  simpa only [final_step] using p.limit

end Anneal

/-! ## TiltCompat.of_dense (source: `TiltCompat.lean`) -/

namespace TiltCompat

private theorem mul_ext {ι : Type*}
    {P Q R : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace R] {t : P → Q → R} (ct : Continuous (Function.uncurry t))
    {s : Set P} {u : Set Q} (ds : _root_.Dense s) (du : _root_.Dense u)
    {f : (ι → P) → SLaw} {g : (ι → Q) → SLaw} {k : (ι → R) → SLaw}
    (cf : Continuous f) (cg : Continuous g) (ck : Continuous k)
    (h : ∀ x y, (∀ i, x i ∈ s) → (∀ i, y i ∈ u) →
      k (fun i => t (x i) (y i)) = f x * g y) (x y) :
    k (fun i => t (x i) (y i)) = f x * g y := by
  have cl : Continuous (fun z : (ι → P) × (ι → Q) =>
      k (fun i => t (z.1 i) (z.2 i))) := by
    refine ck.comp' (continuous_pi fun i => ?_)
    exact ct.comp₂ ((continuous_apply i).comp continuous_fst)
      ((continuous_apply i).comp continuous_snd)
  refine congrFun (Continuous.ext_on
    ((dense_pi Set.univ (fun _ _ => ds)).prod
      (dense_pi Set.univ (fun _ _ => du)))
    cl ((cf.comp' continuous_fst).mul (cg.comp' continuous_snd)) ?_) (x, y)
  exact fun _ hz => h _ _ (fun i => hz.1 i trivial) (fun i => hz.2 i trivial)

theorem of_dense (S : (A : W.C.Ob) → Set (W.η.ob A).Flag)
    (hd : ∀ ⦃A⦄, W.Bundle A → _root_.Dense (S A))
    (h : ∀ {A B} (_ : W.Bundle A) (_ : W.Bundle B) {n : ℕ}
      (x : Fin n → (W.η.ob A).Flag) (y : Fin n → (W.η.ob B).Flag),
      (∀ i, x i ∈ S A) → (∀ i, y i ∈ S B) →
      ((W.D (A * B)).tilt
          (fun i => (W.η.ob A).tensorFlag (W.η.ob B) (x i) (y i))).slope =
        ((W.D A).tilt x).slope * ((W.D B).tilt y).slope) :
    W.TiltCompat where
  mul {A B} ha hb {_} :=
    mul_ext (Ob.continuous_tensorFlag _ _) (hd ha) (hd hb)
      (ha.continuous_slope_tilt rfl) (hb.continuous_slope_tilt rfl)
      ((ha.mul hb).continuous_slope_tilt (W.η.ob_mulT A B)) (h ha hb)

end TiltCompat

/-! ## Fresh tensor compatibility (source: `FreshProof.lean`, section Tensor) -/

variable [W.TensorCompat] {v : ℕ → W.Place}
  (fresh : Pairwise fun i j => (v i).Coprime (v j))
include fresh

lemma tensor_fresh {X Y : W.G.Ob} {A B : W.C.Ob} (a : W.Bundle A)
    (b : W.Bundle B) {n : ℕ} {x : Fin n → X.Flag} {y : Fin n → Y.Flag}
    (hx : ∀ i, W.RFlag A (x i)) (hy : ∀ i, W.RFlag B (y i)) :
    ((W.D (A * B)).tilt (fun i => X.tensorFlag Y (x i) (y i))).slope =
      ((W.D A).tilt x).slope * ((W.D B).tilt y).slope := by
  induction n generalizing A B with
  | zero =>
    simp only [Deg.tilt_empty]
    exact TensorCompat.mul a b
  | succ n ih =>
    let z i := X.tensorFlag Y (x i) (y i)
    refine tendsto_nhds_unique_of_eventuallyEq
      (Anneal.limit z fresh ((hx 0).tensor (hy 0)))
      ((Anneal.limit x fresh (hx 0)).mul (Anneal.limit y fresh (hy 0))) ?_
    refine Eventually.of_forall fun l => ?_
    simp only [z, Anneal.walk_mul (hx 0) (hy 0)]
    have ca := Anneal.walk_comm (hx 0) v l.length l
    have cb := Anneal.walk_comm (hy 0) v l.length l
    exact ih ca.right cb.right (fun i => ca.rFlag (hx i.succ))
      (fun i => cb.rFlag (hy i.succ))

lemma tilt_fresh [W.Dense] : W.TiltCompat :=
  TiltCompat.of_dense
    (fun A => {x | W.RFlag A x})
    (fun _ a => a.dense_rFlag rfl)
    (fun a b _ _ _ hx hy => tensor_fresh fresh a b hx hy)

end Conjectures.Bsd.SeedC03.Coh

/-- Submission-shaped main theorem. -/
theorem Conjectures.Bsd.ClosureTiltFreshFixed :
    (∀ {W : Conjectures.Bsd.SeedC03.Coh} [W.Strict] [W.Metric]
      [W.TensorCompat] {v : ℕ → W.Place}
      (fresh : Pairwise fun i j => (v i).Coprime (v j)) [W.Dense],
      W.TiltCompat) := by
  intro W _ _ _ v fresh _
  exact Conjectures.Bsd.SeedC03.Coh.tilt_fresh fresh
