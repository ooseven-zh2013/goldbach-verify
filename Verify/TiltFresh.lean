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

Round 9 (LeanCompiler run 51637550971, merged law+support+flag+
anneal, 102 errors in support lines ~527-2734 after filling
sorries in the Sheet/Cat/Map/Charge layer): root causes were
(1) the local `⊚`/`⊞` notation was `infixl:80/65` instead of the
seed's `infixr:67/65`, so every unparenthesised `a * b ⊚ c * d`
and triple composition parsed differently from the source
(`comp_mul_comp`, `swap_nat`, `comp_assoc` rewrites, ...);
notation now matches the seed.  (2) Inline `rfl`/`⟨rfl, rfl⟩`
arguments for `pair_apply`/`copair_apply`/`add_apply`/
`pair_comp`/`copair_pair`/`comp_copair`/`fst|snd_comp_pair`/
`map_full`/`comap_full`/`eq_zero_iff_im` unified the two arrows
instead of their endpoints; the arrows are now pinned with named
arguments (or the source `pair_apply'` proof restored).
(3) Forward references: `Arr.pair_apply` was used by `plus_apply`
before its declaration, `map_le_iff_inf_le_comap` by `comap_map`,
and `Ob.src_id/tgt_id/src_zero/tgt_zero` were stated after their
first simp uses; blocks moved up.  (4) `Arr.copair_pair` and
`pair_zero_left/right` sat inside the `[C.Tensor]` section, so
they carried a spurious tensor instance (breaking the `Map`
use on a sheet without one); moved before the Tensor API, and
`copair_pair`'s proof restored to the source `pair_apply'`.
(5) Seed simp attributes lost in the export restored locally:
`Map.src_arr/tgt_arr/dom_zero`, `Charge.zero` (source
`Cat/Maps/Basic`, `Cat/Length`).  Plus explicit endpoint/Dom
arguments where `simp`/`..` left metavariables (`Epi/Mono.mul_flip`
swap objects, `Exact.mul_flip` `u v w f' g'`, `Iso.mul`,
`plusMul/mulPlus` distributivity, `Map.iso_arr/arr_inv` Dom side
goals via the source `<;> simp [d, e]`, `arr_pairT` section-variable
shadowing, `proj_apply_eq_zero` iff direction, `subMap_id`/
`quotMap_id` id-comp steps, `comap_mul_id`/`inf_mul_full`
`map_mul_id` pins).  No proof was reverted to `sorry`.
Errors past support line ~2734 were masked by `maxErrors`;
the notation change also affects later unparenthesised
`⊚`/`⊞` chains (now parsing as in the source).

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
`SimpleOn.cadd` (via the sorried upper bound
`cut_cadd_le_aux`), `inf_le_cut_cadd` (ShaFiniteness Flags
calculus, not in seed; `IsBasisLattice.dense_simpleOn` is
now proved by spike-sup rounding, pending compile);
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

Round 10 (LeanCompiler run 51639049514, 102 errors, support lines
1019-4961; later lines masked by maxErrors): root causes were
(1) missing `{F : C.Map D}` variable in the Map section, so every
`F.Total/PP/...` resolved to `ShaFiniteness.F.Total` and the whole
`Map.*T` family failed to declare (cascading into the Reg/FullCut
eta invalid-field errors); (2) forward references moved earlier:
`Arr.map_inf_comap`, `Arr.Mono.pair_left`, `Cut.gap_mul_right/left`,
`Coh.charge_full`, `Tor.of_mono/sub`, `FullCut.below_iff` (moved
after `Below.below_iff`); (3) missing seed API added from source:
`Arr.Epi.comap_inj`, `Sheet.EnoughFlat` class + `W.C` instance via
`exists_cover`, `Ob.id_apply_of_ne`, `Cut.le_of_inf_full_le`;
(4) seed already exports `Ob.Apart` (local def removed), and
`Ob.swap_zero_left/right` restated in apart form
(`0.swap X = (0 * X).id`) with `[C.StrictZero]` also added to
`zero_apart/apart_zero/central_zero`; (5) endpoint/bound pins:
`pair_comp`/`addator_pair`/`Bundle.ext` arrow pins, `subMap_id`/
`quotMap_id` explicit refine, plusMul/mulPlus `pair_zero`+`comp_id`
finishes, `copair_mul` side goals need `nh`, `exchange_ker`
`map_id_mul_full` bound, `comap_mul_id` src (not tgt) simp set,
`mono_mul_tgt_iff` rewritten per source (`id_mul` not `mul_id`,
`ker_id_mul`, pinned `ker_comp`/`map_inj`, `map_mul_id`+`map_full`),
`mul_comm_of_central` via `swap_conj`, `r_one` via
`η.splits.unit_iso.rk_eq` (source), `shortExact_arrT` needs `[F.PP]`,
and bound conversions (`simpa`/`rw [hf.src]`) in
`charge_lt`/`map_mono_arr`/`bundle_exact`/`integral_iff`/
`comap_bandCut`, `Integral.incl_lift` needs `Eq.symm` like
`lift_incl`. `Via.cut`: dropped the bogus `Cut.ofCuts_atCut`
rewrite; the remaining `exact inf_of_le_right ...` relies on
`ofCuts`/`atCut` definitional unfolding and may still fail (source
proof goes through `Push`, not in seed). No new sorries (still 5).

Round 11 (LeanCompiler run 51643755779, merged law590+support+
flag+anneal, 101 errors, support lines ~1649-8215, truncated by
maxErrors; static fixes only, NOT compile-verified): root causes
were (1) endpoint/bound metavariable mis-inference (`iso_into`,
`comap_id_mul`, `mul_full_eq_bot`, `compare_tgt`/`force_incl`
object pins, `map_sat_le` src/tgt transport); (2) rw pattern /
direction mismatches (`quot_full`/`sub_bot` must precede
`proj_full`/`incl_bot`, `mulPlus_nat` comp_id, `eta_cut` and
`power_le` all-occurrence rewrites, `ker_copair_id` src_id,
`incoming_eq_incl` symm, `line (-0)`, `zero_mul` on objects,
`mul_comm` on cuts via central, `a.power.le`); (3) missing
lemmas added from source (`Mono.map_le_map_iff`, `Arr.mul_comp_mul`,
`Ob.Flat.ker_id_mul`, `Ob.rk_mul`, `Bundle.eq_zero_of_tor`,
`bundle_of_full`/`bundle_zero`, `d_quot`, `Below.d_band`);
(4) forward references moved earlier (`Saturated.mul_full/full_mul`
before RatMul, reduce endpoint lemmas before `ker_reduce`,
`down_reduce` after `redArr_reduce` with a reduce-comm proof,
`Killed.red_eq'` by source `red_eq_quot` proof, `tape_mul`/
`Bundle.shift`/`tgt_winProj` inlined at first use); (5) missing
`[W.Strict]` binders (`Reg.sat_full_mul/sat_mul_full/deg_full_mul`,
`Isom.mul`), gratuitous `[C.Complete]` dropped from
`Cut.dist_mul_right/left`, explicit `v` in `Killed.mul_right/left`
breaking dot notation; (6) `Via.cut`: transplanted the needed
Push layer inside `Via` (`cutMap`, `dist_cutMap_le`,
`isFil_cutMap` anti/left/tail, then `assemble`/`cut_assemble`),
assuming seed exports `IsFil`/`assemble`/`cut_assemble`/
`isFil_cut`/`tailLen` (only `Push`/`pushF` were reported missing).
`Via.continuous_map`/`ViaGrade.len_map` sorries remain (need flag
dist/len push API). Support past the maxErrors point and
flag/anneal remain unverified. No new sorries (still 5).

Round 12 (LeanCompiler run 51647647604, merged law590+support+
flag+anneal, 31 errors all in support merged lines 2276-10781;
static fixes only, NOT compile-verified): endpoint transport in
`iso_into`; `mul_le_mul'` (not `mul_le_mul`, which needs
`MulPosMono`/`Zero` on cuts) in `comap_id_mul`/`modifCut_mul`/
`Dom.spec_mul`; `Via.isFil_cutMap` tail goals restated via `show`
in `f (x.atCut t)`/`len V`/`len U` form (the `cutMap`/`cut`/`⊤`
coercions blocked the abs rewrites) and the duplicated `len_bot`
dropped (first `rw` already rewrites both); `Via.cut`'s `cut` is
`HeckeWeil.AR.cut`, not `ShaFiniteness.cut`; `ker_copair_id`
add_comm before `neg_eq_of_add_eq_zero_left`; the gratuitous
`[C.Complete]` on `Cut.dist_mul_right/left` actually dropped now
(source `Cat/Length/Product.lean` has none), fixing
`Visible.mul`; `map_reduce` finishes via `epi_tapeProj.im` +
`full_one`/`one_mul` (the `show U = 1 * U` also rewrote the RHS);
`Killed.redArr_eq` called with explicit `v` (dot notation put the
proof in the `v` slot); `incoming_nat` via `Arr.cylinder_comm`;
`up_down` side goal via `src_shiftArr`, main goal drops the
spurious `comp_assoc` (`⊚` is already right-associated) and pins
`shiftArr_comp`'s endpoint proof; `im_up`/`tgt_winUp` close the
`line * red = shift` goal by `rfl`; `mul_up` restated in
`shiftArr` form before `up_reduce` and the flipped `show`
corrected; `step_eq_incoming` converts `1` to `line 0` before
`v.mono`; `tor_shift`/`Tor.shift` gained `[W.Strict]` (seed
`η.StrictMul` needs it; proof is now `(v.isLine t).tor_mul`);
`mono_up` transports `charge.obj (shift ..)` through `W.d`
before `Tor.d_shift`; `up_spec` drops the spurious `Ne.symm` and
pins `charge_lt`'s object to `shift (h-k) (red h A)` with
`← up_on.src` conversions; `sum_gap_map_le` uses
`Sheet.Arr.map_ker`. No new sorries (still 5).

Round 13 (LeanCompiler run 51649062112, merged law590+support+
flag+anneal, 11 errors all in support merged lines 4204-9048;
static fixes only, NOT compile-verified): (1) `Via.isFil_cutMap`
tail: unqualified `len_bot` resolved to a lemma whose `len ⊥`
pattern matches neither sheet; use `Cut.len_bot (C := D)` and
`Cut.len_bot (C := C)` (the two `⊥`s live in different sheets,
so one rewrite cannot clear both). (2) `Via.cut`: `assemble _`
in the `show`s left the flag type a metavariable (`Obj ?m`
expected, `.1` projection invalid); pin `assemble V.Flag`
(source `assemble (F L) u`). (3) `Cut.gap_mul_right/left`
carried the section `[C.Length]`/`[C.Complete]` (linter: unused,
overlapping), so `Cut.dist_mul_right/left` (no `Complete`, as in
source `Cat/Length/Product.lean`, and as `Visible.mul` needs)
could not synthesize `C.Complete`; `omit [C.Length] [C.Complete]`
on both `gap_mul` lemmas. (4) `Place.shiftArr_comp` was missing
from the port; added from source `C03/Loc/Shift.lean`
(`Arr.id_mul_comp _ e`), closing `up_down`'s rewrite chain.
No new sorries (still 5).

Round 14 (LeanCompiler run 51666868834, merged law590+support,
28 errors in support merged lines 4264-5573; static fixes only,
NOT compile-verified): all in the ShaFiniteness analytic layer.
`gap_finset_sup_le_aux` needs `classical` (`Finset.sup_insert`/
`sum_insert` want `DecidableEq ι`); `Set.finite_insert` is now
an iff, use `Set.Finite.insert`; `MeasureTheory.integral_univ`
and `integral_comp_sub_right` do not exist -- univ integral via
`simp`, translation via `integral_sub_right_eq_self` (μ pinned);
`tendsto_setIntegral_of_antitone` takes measurability before
antitonicity (bullets were swapped) and its `f`/`s` are now
pinned by a type ascription on `h`, with the empty-intersection
rewrite done by `rw` at `h` instead of `simpa [hinter]` (simp
normalised `-(n+1)` in `h` but not in `hinter`, so the rewrite
never fired; pinning also fixes the `integrableOn_call`
metavariables in `exists_call_tail_lt_aux`); `linarith [ht]`
does not unfold `t ∈ Ioi (2*b)`, extract `2*b < t` first;
`Finset.range_succ` is `Finset.range_add_one`; `if_pos ht` with
`ht : t ∈ Iic a` rewrites `if t ∈ Iic a` -- use
`if_pos (show t ≤ a from ht)`; two `exact le_rfl` after `rw`
that already closed the goal dropped; in `hcallTailBound` the
left endpoint of `Ioc ((n:ℝ)+1) b` was a metavariable in
`setIntegral_Ioc_ge_aux`/`setIntegral_union` (elaborated to a
Cauchy-unfolded `↑n+1`, so `rw [hbm]`/`rw [← hunion]` patterns
missed) -- `a`/`b` and the `IntegrableOn` set are now pinned;
final `nlinarith` in `dense_simpleOn` replaced by
`mul_le_mul hcon hcon` + `pow_two` + `linarith`.  The two
remaining `sorry`s (`Sheet.inf_le_cut_cadd`,
`cut_cadd_le_aux`) are retained: both need the integral/seen
argument recorded at their statements, not formalisable
statically at acceptable risk without a compiler.
-/

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.ShaFiniteness
open Filter Topology

local notation:50 f:51 " :ₒ " A:51 " ⟶ " B:51 => Sheet.Arr.On f A B
local infixr:67 " ⊚ " => Sheet.Arr.comp
local infixr:65 " ⊞ " => Sheet.HasPlus.plus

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
    f.comap (f.map U) = f.ker ⊔ (U ⊓ f.src.full) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, hfy⟩ := mem_map.mp hx.2
    refine Cut.mem_sup.mpr ⟨x - f.src.id y,
      mem_ker.mpr ⟨Cut.sub_mem _ hx.1 (f.src.id.apply_mem y), by
        show f.run (x - f.src.id y) = 0
        have hid : f.run (f.src.id y) = f.run y := C.src_rule f.good y
        rw [map_sub, hid, hfy, sub_self]⟩,
      f.src.id y, ⟨C.adm_closed U.adm f.src y hy, f.src.id.apply_mem y⟩,
      sub_add_cancel x _⟩
  · refine sup_le (by rw [← comap_bot]; exact f.comap_mono bot_le) ?_
    intro x hx
    exact ⟨hx.2, mem_map.mpr ⟨x, hx.1, rfl⟩⟩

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

theorem Mono.map_le_map_iff (m : f.Mono) (h : U ≤ f.src.full) :
    f.map U ≤ f.map V ↔ U ≤ V := by
  rw [map_le_iff_le_comap h, comap_map, show f.ker = ⊥ from m, bot_sup_eq,
    le_inf_iff,
    and_iff_left h]
theorem Mono.ker (m : f.Mono) : f.ker = ⊥ := m
theorem Epi.im (e : f.Epi) : f.im = f.tgt.full := e
theorem Epi.map_comap (e : f.Epi) (h : V ≤ f.tgt.full) :
    f.map (f.comap V) = V := by
  rw [Conjectures.Bsd.SeedC03.Sheet.Arr.map_comap, e.im, inf_eq_right.mpr h]
theorem Iso.mono (i : f.Iso) : f.Mono := i.1
theorem Iso.epi (i : f.Iso) : f.Epi := i.2

end Arr

/-! ### Auxiliary Cat API (source `Cat/{Plus,Graph,Factor,Box,Cancel,
Tensor/Basic,Tensor/Exact,Tensor/Rectangle}`; inserted here so the
`pick`/`inv`, flatness, swap and tensor sorries below can use it.
Duplicate later copies of `zip`/`plusSwap`/`id_mem`/`id_apply`/
`id_mem_of_mem`/`map_id`/`comap_id`/`ker_id`/`im_id`/`apply_id`/
`id_apply_apply`/`comp_id`/`id_comp`/`mono_iff`/`Mono.inj`/
`epi_iff`/`Epi.surj`/`Mono.cancel`/`Epi.cancel`/`Mono.of_comp`/
`Epi.of_comp`/`Mono.ker_comp`/`Epi.im_comp`/`Mono.comp`/`Epi.comp`
are deleted.) -/

section AuxCat
variable {a b : C.Arr} {x' y' : C.El}

theorem Arr.congr_apply (h : f = g) (x : C.El) : f x = g x := h ▸ rfl

@[simp] theorem Ob.zero_apply (X Y : C.Ob) (x : C.El) : X.zero Y x = 0 := rfl

@[simp] theorem Ob.src_id (X : C.Ob) : X.id.src = X := rfl
@[simp] theorem Ob.tgt_id (X : C.Ob) : X.id.tgt = X := rfl
@[simp] theorem Ob.src_zero (X Y : C.Ob) : (X.zero Y).src = X := rfl
@[simp] theorem Ob.tgt_zero (X Y : C.Ob) : (X.zero Y).tgt = Y := rfl

theorem Ob.id_mem (X : C.Ob) (x : C.El) : X.id x ∈ X.full := X.id.apply_mem x

theorem Ob.id_apply (hx : x ∈ X.full) : X.id x = x := C.pr_self X hx

theorem Ob.id_mem_of_mem (X : C.Ob) (hx : x ∈ U) : X.id x ∈ U :=
  C.adm_closed U.adm X x hx

theorem Ob.map_id (X : C.Ob) (U : C.Cut) : X.id.map U = U ⊓ X.full := by
  apply le_antisymm
  · exact Arr.map_le_iff.mpr fun x hx => ⟨X.id_mem_of_mem hx, X.id_mem x⟩
  · intro x hx; exact Arr.mem_map.mpr ⟨x, hx.1, Ob.id_apply hx.2⟩

theorem Ob.comap_id (X : C.Ob) (U : C.Cut) : X.id.comap U = U ⊓ X.full := by
  ext x
  rw [Arr.mem_comap, Cut.mem_inf, show X.id.src = X from rfl,
    and_comm (a := x ∈ U)]
  exact and_congr_right fun hx => by rw [Ob.id_apply hx]

@[simp] theorem Ob.ker_id (X : C.Ob) : X.id.ker = ⊥ := by
  rw [Arr.ker, Ob.comap_id, bot_inf_eq]

@[simp] theorem Ob.im_id (X : C.Ob) : X.id.im = X.full := by
  rw [Arr.im, Ob.map_id, show X.id.src = X from rfl, inf_idem]

@[simp] theorem Arr.apply_id (h : f.src = X) (x : C.El) : f (X.id x) = f x :=
  h ▸ C.src_rule f.good x

@[simp] theorem Arr.id_apply_apply (h : f.tgt = X) (x : C.El) :
    X.id (f x) = f x :=
  h ▸ Ob.id_apply (f.apply_mem x)

@[simp] theorem Arr.comp_id (h : f.src = X) : f ⊚ X.id = f :=
  Arr.ext h.symm rfl (Arr.apply_id h)

@[simp] theorem Arr.id_comp (h : f.tgt = X) : X.id ⊚ f = f :=
  Arr.ext rfl h.symm (Arr.id_apply_apply h)

@[simp] theorem Arr.comp_zero (f : C.Arr) (X Y : C.Ob) :
    f ⊚ X.zero Y = X.zero f.tgt :=
  Arr.ext rfl rfl fun _ => map_zero f.run

@[simp] theorem Arr.zero_comp (X Y : C.Ob) (f : C.Arr) :
    X.zero Y ⊚ f = f.src.zero Y :=
  Arr.ext rfl rfl fun _ => rfl

theorem Arr.sub_apply (p : f.Par g) (x : C.El) :
    (f - g) x = f x - g x := by
  change (f + -g) x = _
  rw [Arr.add_apply (show f.Par (-g) from p), Arr.neg_apply, sub_eq_add_neg]

theorem Arr.add_zero_arr (f : C.Arr) (X Y : C.Ob) : f + X.zero Y = f := by
  refine Arr.ext rfl rfl fun x => ?_
  change f x + f.tgt.id ((X.zero Y) _) = _
  simp

theorem Arr.add_neg_arr (f : C.Arr) : f + -f = f.src.zero f.tgt :=
  Arr.ext rfl rfl fun x => by
    rw [Arr.add_apply (f := f) (g := -f) ⟨rfl, rfl⟩, Arr.neg_apply,
      add_neg_cancel]
    rfl

@[simp] theorem Arr.neg_comp (f g : C.Arr) : (-f) ⊚ g = -(f ⊚ g) := rfl

@[simp] theorem Arr.comp_neg (f g : C.Arr) : f ⊚ (-g) = -(f ⊚ g) :=
  Arr.ext rfl rfl fun x => map_neg f.run (g x)

theorem Arr.comp_add (h : C.Arr) (p : f.Par g) :
    h ⊚ (f + g) = h ⊚ f + h ⊚ g := by
  refine Arr.ext rfl rfl fun x => ?_
  rw [Arr.comp_apply, Arr.add_apply p, map_add,
    Arr.add_apply (f := h ⊚ f) (g := h ⊚ g) ⟨p.src, rfl⟩,
    Arr.comp_apply, Arr.comp_apply]

theorem Arr.add_comp (p : f.Par g) (h : C.Arr) :
    (f + g) ⊚ h = f ⊚ h + g ⊚ h := by
  refine Arr.ext rfl rfl fun x => ?_
  rw [Arr.comp_apply, Arr.add_apply p,
    Arr.add_apply (f := f ⊚ h) (g := g ⊚ h) ⟨rfl, p.tgt⟩,
    Arr.comp_apply, Arr.comp_apply]

theorem Arr.mem_map' :
    y ∈ f.map U ↔ ∃ x ∈ f.src.full, x ∈ U ∧ f x = y := by
  rw [Arr.mem_map]
  refine ⟨?_, by rintro ⟨x, _, hu, e⟩; exact ⟨x, hu, e⟩⟩
  rintro ⟨x, hu, rfl⟩
  exact ⟨_, f.src.id_mem x, f.src.id_mem_of_mem hu, f.apply_id rfl _⟩

theorem Arr.map_le_iff_inf_le_comap :
    f.map U ≤ V ↔ U ⊓ f.src.full ≤ f.comap V := by
  constructor
  · intro h x hx
    exact ⟨hx.2, h (Arr.mem_map_of_mem f hx.1)⟩
  · intro h y hy
    obtain ⟨x, hx, hx', rfl⟩ := Arr.mem_map'.mp hy
    exact (h (x := x) ⟨hx', hx⟩).2

theorem Arr.comap_inf_tgt (f : C.Arr) (U : C.Cut) :
    f.comap (U ⊓ f.tgt.full) = f.comap U :=
  le_antisymm (f.comap_mono inf_le_left)
    (fun x hx => ⟨hx.1, hx.2, f.apply_mem x⟩)

@[simp] theorem Arr.map_ker (f : C.Arr) : f.map f.ker = ⊥ :=
  (Arr.map_eq_bot_iff f.ker_le_full).mpr le_rfl

@[simp] theorem Arr.comap_im (f : C.Arr) : f.comap f.im = f.src.full :=
  le_antisymm (f.comap_le_full _) (fun x hx => ⟨hx, f.apply_mem_im x⟩)

@[simp] theorem Ob.map_zero_arr (X Y : C.Ob) (U : C.Cut) :
    (X.zero Y).map U = ⊥ :=
  bot_unique (Arr.map_le_iff.mpr fun _ _ => Cut.mem_bot.mpr rfl)

@[simp] theorem Ob.comap_zero_arr (X Y : C.Ob) (U : C.Cut) :
    (X.zero Y).comap U = X.full :=
  le_antisymm (Arr.comap_le_full ..) (fun _ hx => ⟨hx, U.zero_mem⟩)

@[simp] theorem Ob.ker_zero (X Y : C.Ob) : (X.zero Y).ker = X.full :=
  Ob.comap_zero_arr ..
@[simp] theorem Ob.im_zero (X Y : C.Ob) : (X.zero Y).im = ⊥ :=
  Ob.map_zero_arr ..

theorem Arr.mono_iff :
    f.Mono ↔ ∀ ⦃x : C.El⦄, x ∈ f.src.full → f x = 0 → x = 0 :=
  ⟨fun h _ hx e => by
     have hm := Arr.mem_ker.mpr ⟨hx, e⟩; rw [h] at hm
     exact Cut.mem_bot.mp hm,
   fun h => bot_unique fun _ hx => Cut.mem_bot.mpr (h hx.1 hx.2)⟩

theorem Arr.Mono.inj (m : f.Mono) (hx : x ∈ f.src.full)
    (hy : y ∈ f.src.full) (e : f x = f y) : x = y :=
  sub_eq_zero.mp (Arr.mono_iff.mp m (Cut.sub_mem _ hx hy)
    (by rw [map_sub, e, sub_self]))

theorem Arr.epi_iff :
    f.Epi ↔ ∀ ⦃y : C.El⦄, y ∈ f.tgt.full → ∃ x ∈ f.src.full, f x = y :=
  ⟨fun e _ hy => Arr.mem_im.mp (e.ge hy),
   fun h => le_antisymm f.im_le_full (fun _ hy => Arr.mem_im.mpr (h hy))⟩

theorem Arr.Epi.surj (e : f.Epi) (hy : y ∈ f.tgt.full) :
    ∃ x ∈ f.src.full, f x = y :=
  Arr.epi_iff.mp e hy

theorem Arr.Mono.cancel (m : h.Mono)
    (mf : f.tgt = h.src) (mg : g.tgt = h.src)
    (e : h ⊚ f = h ⊚ g) : f = g :=
  Arr.ext (by simpa only [Arr.src_comp] using congrArg Arr.src e)
    (mf.trans mg.symm)
    (fun x => m.inj (mf ▸ f.apply_mem x) (mg ▸ g.apply_mem x)
      (Arr.congr_apply e x))

theorem Arr.Epi.cancel (epi : h.Epi)
    (mf : h.tgt = f.src) (mg : h.tgt = g.src)
    (e : f ⊚ h = g ⊚ h) : f = g := by
  apply Arr.ext_mem ⟨mf.symm.trans mg,
    by simpa only [Arr.tgt_comp] using congrArg Arr.tgt e⟩
  rw [← mf]
  intro y hy
  obtain ⟨x, _, rfl⟩ := epi.surj hy
  exact Arr.congr_apply e x

theorem Arr.Mono.of_comp (m : (g ⊚ f).Mono) : f.Mono :=
  bot_unique ((Arr.ker_le_ker_comp g f).trans m.ker.le)

theorem Arr.Epi.of_comp (e : (g ⊚ f).Epi) : g.Epi :=
  le_antisymm g.im_le_full (e.im.ge.trans (Arr.im_comp_le_im g f))

theorem Arr.Mono.ker_comp (m : g.Mono) (mid : f.tgt = g.src) :
    (g ⊚ f).ker = f.ker := by
  rw [show (g ⊚ f).ker = f.comap g.ker from Arr.comap_comp mid ⊥, m.ker,
    Arr.comap_bot]

theorem Arr.Epi.im_comp (e : f.Epi) (mid : f.tgt = g.src) :
    (g ⊚ f).im = g.im := by
  rw [show (g ⊚ f).im = g.map f.im from Arr.map_comp .., e.im, mid,
    Arr.map_full rfl]

theorem Arr.Mono.comp (mg : g.Mono) (mf : f.Mono) (mid : f.tgt = g.src) :
    (g ⊚ f).Mono := (mg.ker_comp mid).trans mf

theorem Arr.Epi.comp (eg : g.Epi) (ef : f.Epi) (mid : f.tgt = g.src) :
    (g ⊚ f).Epi := (ef.im_comp mid).trans eg

theorem Arr.mono_of_left_inv (e : g ⊚ f = f.src.id) : f.Mono :=
  Arr.Mono.of_comp (g := g) (by rw [e]; exact Ob.ker_id _)

theorem Arr.epi_of_right_inv (e : f ⊚ g = f.tgt.id) : f.Epi :=
  Arr.Epi.of_comp (f := g) (by rw [e]; exact Ob.im_id _)

theorem Arr.eq_zero_iff_im (hf : Arr.On f X Y) :
    f = X.zero Y ↔ f.im = ⊥ := by
  constructor
  · rintro rfl; exact Ob.im_zero ..
  · intro h
    exact Arr.ext hf.src hf.tgt fun x => Cut.mem_bot.mp (h ▸ f.apply_mem_im x)

theorem Arr.eq_zero_iff_ker (hf : Arr.On f X Y) :
    f = X.zero Y ↔ f.ker = f.src.full := by
  constructor
  · rintro rfl; simp [Ob.ker_zero]
  · intro h
    refine Arr.ext hf.src hf.tgt fun x => ?_
    have hx : f.src.id x ∈ f.ker := h.symm ▸ f.src.id_mem x
    rw [← Arr.apply_id (f := f) rfl x, Ob.zero_apply]
    exact (Arr.mem_ker.mp hx).2

/-- Element of `X ⊞ Y` with given coordinates (source `Cat/Plus.lean`). -/
def Ob.zip (X Y : C.Ob) (x y : C.El) : C.El := X.inl Y x + X.inr Y y

/-- Swap of a biproduct (source `Cat/Structural/Defs.lean`). -/
def Ob.plusSwap (X Y : C.Ob) : C.Arr := (X.snd Y).pair (X.fst Y)

@[simp] theorem Ob.src_fst (X Y : C.Ob) : (X.fst Y).src = X ⊞ Y := rfl
@[simp] theorem Ob.tgt_fst (X Y : C.Ob) : (X.fst Y).tgt = X := rfl
@[simp] theorem Ob.src_snd (X Y : C.Ob) : (X.snd Y).src = X ⊞ Y := rfl
@[simp] theorem Ob.tgt_snd (X Y : C.Ob) : (X.snd Y).tgt = Y := rfl
@[simp] theorem Ob.src_inl (X Y : C.Ob) : (X.inl Y).src = X := rfl
@[simp] theorem Ob.tgt_inl (X Y : C.Ob) : (X.inl Y).tgt = X ⊞ Y := rfl
@[simp] theorem Ob.src_inr (X Y : C.Ob) : (X.inr Y).src = Y := rfl
@[simp] theorem Ob.tgt_inr (X Y : C.Ob) : (X.inr Y).tgt = X ⊞ Y := rfl

theorem Ob.fst_mem (X Y : C.Ob) (z : C.El) : X.fst Y z ∈ X.full :=
  (X.fst Y).apply_mem _
theorem Ob.snd_mem (X Y : C.Ob) (z : C.El) : X.snd Y z ∈ Y.full :=
  (X.snd Y).apply_mem _

@[simp] theorem Ob.zip_mem (X Y : C.Ob) (x y : C.El) :
    X.zip Y x y ∈ (X ⊞ Y).full :=
  Cut.add_mem _ ((X.inl Y).apply_mem _) ((X.inr Y).apply_mem _)

@[simp] theorem Ob.fst_zip (X Y : C.Ob) (x y : C.El) :
    X.fst Y (X.zip Y x y) = X.id x := C.fst_pair _ _ _ _
@[simp] theorem Ob.snd_zip (X Y : C.Ob) (x y : C.El) :
    X.snd Y (X.zip Y x y) = Y.id y := C.snd_pair _ _ _ _

@[simp] theorem Ob.zip_fst_snd (X Y : C.Ob) (z : C.El) :
    X.zip Y (X.fst Y z) (X.snd Y z) = (X ⊞ Y).id z := C.pair_fst_snd _ _ _

@[simp] theorem Ob.zip_zero_right (X Y : C.Ob) (x : C.El) :
    X.zip Y x 0 = X.inl Y x := by simp [Ob.zip]
@[simp] theorem Ob.zip_zero_left (X Y : C.Ob) (y : C.El) :
    X.zip Y 0 y = X.inr Y y := by simp [Ob.zip]

theorem Ob.zip_zero_zero (X Y : C.Ob) : X.zip Y 0 0 = 0 := by simp

@[simp] theorem Ob.id_zip (X Y : C.Ob) (x y : C.El) :
    (X ⊞ Y).id (X.zip Y x y) = X.zip Y x y :=
  Ob.id_apply (Ob.zip_mem ..)

@[simp] theorem Ob.zip_id_left (X Y : C.Ob) (x y : C.El) :
    X.zip Y (X.id x) y = X.zip Y x y := by
  rw [Ob.zip, Arr.apply_id (Ob.src_inl X Y)]; rfl
@[simp] theorem Ob.zip_id_right (X Y : C.Ob) (x y : C.El) :
    X.zip Y x (Y.id y) = X.zip Y x y := by
  rw [Ob.zip, Arr.apply_id (Ob.src_inr X Y)]; rfl

theorem Ob.zip_add (X Y : C.Ob) (x x' y y' : C.El) :
    X.zip Y (x + x') (y + y') = X.zip Y x y + X.zip Y x' y' := by
  simp only [Ob.zip, map_add]
  exact add_add_add_comm ..

theorem Ob.zip_neg (X Y : C.Ob) (x y : C.El) :
    X.zip Y (-x) (-y) = -X.zip Y x y := by
  rw [Ob.zip, Ob.zip, map_neg, map_neg, neg_add]

theorem Ob.zip_sub (X Y : C.Ob) (x x' y y' : C.El) :
    X.zip Y (x - x') (y - y') = X.zip Y x y - X.zip Y x' y' := by
  simp only [sub_eq_add_neg, Ob.zip_add, Ob.zip_neg]

@[simp] theorem Ob.fst_inl_apply (X Y : C.Ob) (x : C.El) :
    X.fst Y (X.inl Y x) = X.id x := by
  rw [← Ob.zip_zero_right, Ob.fst_zip]

@[simp] theorem Ob.fst_inl (X Y : C.Ob) : X.fst Y ⊚ X.inl Y = X.id :=
  Arr.ext rfl rfl (Ob.fst_inl_apply X Y)

@[simp] theorem Ob.fst_inr_apply (X Y : C.Ob) (x : C.El) :
    X.fst Y (X.inr Y x) = 0 := by
  rw [← Ob.zip_zero_left, Ob.fst_zip, map_zero]

@[simp] theorem Ob.fst_inr (X Y : C.Ob) : X.fst Y ⊚ X.inr Y = Y.zero X :=
  Arr.ext rfl rfl (Ob.fst_inr_apply X Y)

@[simp] theorem Ob.snd_inl_apply (X Y : C.Ob) (x : C.El) :
    X.snd Y (X.inl Y x) = 0 := by
  rw [← Ob.zip_zero_right, Ob.snd_zip, map_zero]

@[simp] theorem Ob.snd_inl (X Y : C.Ob) : X.snd Y ⊚ X.inl Y = X.zero Y :=
  Arr.ext rfl rfl (Ob.snd_inl_apply X Y)

@[simp] theorem Ob.snd_inr_apply (X Y : C.Ob) (x : C.El) :
    X.snd Y (X.inr Y x) = Y.id x := by
  rw [← Ob.zip_zero_left, Ob.snd_zip]

@[simp] theorem Ob.snd_inr (X Y : C.Ob) : X.snd Y ⊚ X.inr Y = Y.id :=
  Arr.ext rfl rfl (Ob.snd_inr_apply X Y)

theorem Ob.unzip (hz : z ∈ (X ⊞ Y).full) :
    X.zip Y (X.fst Y z) (X.snd Y z) = z := by
  rw [Ob.zip_fst_snd, Ob.id_apply hz]

theorem Ob.exists_zip (hz : z ∈ (X ⊞ Y).full) :
    ∃ x ∈ X.full, ∃ y ∈ Y.full, X.zip Y x y = z :=
  ⟨_, Ob.fst_mem .., _, Ob.snd_mem .., Ob.unzip hz⟩

theorem Ob.zip_eq_iff (hx : x ∈ X.full) (hy : y ∈ Y.full)
    (hx' : x' ∈ X.full) (hy' : y' ∈ Y.full) :
    X.zip Y x y = X.zip Y x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    constructor
    · simpa only [Ob.fst_zip, Ob.id_apply hx, Ob.id_apply hx'] using
        congrArg (X.fst Y).run h
    · simpa only [Ob.snd_zip, Ob.id_apply hy, Ob.id_apply hy'] using
        congrArg (X.snd Y).run h
  · rintro ⟨rfl, rfl⟩; rfl

@[simp] theorem Arr.src_pair (f g : C.Arr) : (f.pair g).src = f.src := rfl
@[simp] theorem Arr.tgt_pair (f g : C.Arr) :
    (f.pair g).tgt = f.tgt ⊞ g.tgt := rfl
@[simp] theorem Arr.src_copair (f g : C.Arr) :
    (f.copair g).src = f.src ⊞ g.src := rfl
@[simp] theorem Arr.tgt_copair (f g : C.Arr) : (f.copair g).tgt = f.tgt := rfl
@[simp] theorem Arr.src_plus (f g : C.Arr) :
    (f ⊞ g).src = f.src ⊞ g.src := rfl
@[simp] theorem Arr.tgt_plus (f g : C.Arr) :
    (f ⊞ g).tgt = f.tgt ⊞ g.tgt := rfl

theorem Arr.pair_apply' (f g : C.Arr) (x : C.El) :
    f.pair g x = f.tgt.zip g.tgt (f x) (g (f.src.id x)) := by
  unfold Ob.zip
  exact congrArg (_ + ·) (Arr.id_apply_apply (f := f.tgt.inr g.tgt) rfl _)

theorem Arr.copair_apply' (f g : C.Arr) (z : C.El) :
    f.copair g z = f (f.src.fst g.src z) + f.tgt.id (g (f.src.snd g.src z)) :=
  congrArg (fun t => _ + f.tgt.id (g t))
    (Arr.apply_id (f := f.src.snd g.src) rfl z)

theorem Arr.copair_apply (h : f.tgt = g.tgt) (z : C.El) :
    f.copair g z = f (f.src.fst g.src z) + g (f.src.snd g.src z) := by
  rw [Arr.copair_apply', Arr.id_apply_apply h.symm]

@[simp] theorem Arr.copair_zip (hf : f.src = X) (hg : g.src = Y)
    (h : f.tgt = g.tgt) (x y : C.El) :
    f.copair g (X.zip Y x y) = f x + g y := by
  rw [Arr.copair_apply h, hf, hg, Ob.fst_zip, Ob.snd_zip,
    Arr.apply_id hf, Arr.apply_id hg]

theorem Arr.pair_apply (h : f.src = g.src) (x : C.El) :
    f.pair g x = Ob.zip f.tgt g.tgt (f x) (g x) := by
  rw [Arr.pair_apply', Arr.apply_id h.symm]

theorem Arr.On.pair_apply (hf : Arr.On f X Y) (hg : Arr.On g X Z)
    (x : C.El) : f.pair g x = Ob.zip Y Z (f x) (g x) := by
  rw [Arr.pair_apply (hf.src.trans hg.src.symm), hf.tgt, hg.tgt]

theorem Arr.plus_apply (f g : C.Arr) (z : C.El) :
    (f ⊞ g) z =
      f.tgt.zip g.tgt (f (f.src.fst g.src z)) (g (f.src.snd g.src z)) :=
  Arr.pair_apply (f := f ⊚ f.src.fst g.src) (g := g ⊚ f.src.snd g.src) rfl z

@[simp] theorem Arr.plus_zip (hf : f.src = X) (hg : g.src = Y) (x y : C.El) :
    (f ⊞ g) (X.zip Y x y) = f.tgt.zip g.tgt (f x) (g y) := by
  rw [Arr.plus_apply, hf, hg, Ob.fst_zip, Ob.snd_zip,
    Arr.apply_id hf, Arr.apply_id hg]

theorem Arr.On.plus_zip {W : C.Ob} (hf : Arr.On f X Z)
    (hg : Arr.On g Y W) (x y : C.El) :
    (f ⊞ g) (X.zip Y x y) = Z.zip W (f x) (g y) := by
  rw [Arr.plus_zip hf.src hg.src, hf.tgt, hg.tgt]

@[simp] theorem Arr.fst_comp_pair_apply (hf : f.tgt = X) (hg : g.tgt = Y)
    (x : C.El) : X.fst Y (f.pair g x) = f x := by
  subst X Y
  simp [Arr.pair_apply']

@[simp] theorem Arr.copair_inl_apply (hf : f.src = X) (hg : g.src = Y)
    (x : C.El) : f.copair g (X.inl Y x) = f x := by
  subst X Y
  simp [Arr.copair_apply']

@[simp] theorem Arr.snd_comp_pair_apply (hf : f.tgt = X) (hg : g.tgt = Y)
    (h : f.src = g.src) (x : C.El) : X.snd Y (f.pair g x) = g x := by
  subst X Y
  rw [Arr.pair_apply']
  simp [Arr.apply_id h.symm]

@[simp] theorem Arr.copair_inr_apply (hf : f.src = X) (hg : g.src = Y)
    (h : f.tgt = g.tgt) (x : C.El) : f.copair g (X.inr Y x) = g x := by
  subst X Y
  simp [Arr.copair_apply h]

theorem Arr.copair_inl_inr (X Y : C.Ob) :
    (X.inl Y).copair (X.inr Y) = (X ⊞ Y).id := by
  refine Arr.ext rfl rfl ?_
  intro z
  rw [Arr.copair_apply (f := X.inl Y) (g := X.inr Y) rfl]
  exact Ob.zip_fst_snd ..

theorem Arr.inl_fst_add_inr_snd (X Y : C.Ob) :
    X.inl Y ⊚ X.fst Y + X.inr Y ⊚ X.snd Y = (X ⊞ Y).id := by
  refine Arr.ext rfl rfl ?_
  intro z
  rw [Arr.add_apply (f := X.inl Y ⊚ X.fst Y) (g := X.inr Y ⊚ X.snd Y)
      ⟨rfl, rfl⟩, Arr.comp_apply, Arr.comp_apply]
  exact Ob.zip_fst_snd X Y z

theorem Arr.On.pair (hf : Arr.On f X Y) (hg : Arr.On g X Z) :
    Arr.On (f.pair g) X (Y ⊞ Z) :=
  ⟨hf.src, by rw [Arr.tgt_pair, hf.tgt, hg.tgt]⟩

theorem Arr.On.copair (hf : Arr.On f X Z) (hg : Arr.On g Y Z) :
    Arr.On (f.copair g) (X ⊞ Y) Z :=
  ⟨by simp [hf.src, hg.src], hf.tgt⟩

@[simp] theorem Arr.fst_comp_pair (hf : f.tgt = X) (hg : g.tgt = Y) :
    X.fst Y ⊚ f.pair g = f :=
  Arr.ext rfl hf.symm (Arr.fst_comp_pair_apply hf hg)

@[simp] theorem Arr.snd_comp_pair (hf : f.tgt = X) (hg : g.tgt = Y)
    (h : f.src = g.src) : X.snd Y ⊚ f.pair g = g :=
  Arr.ext h hg.symm (Arr.snd_comp_pair_apply hf hg h)

@[simp] theorem Arr.copair_inl (hf : f.src = X) (hg : g.src = Y) :
    f.copair g ⊚ X.inl Y = f :=
  Arr.ext hf.symm rfl (Arr.copair_inl_apply hf hg)

@[simp] theorem Arr.copair_inr (hf : f.src = X) (hg : g.src = Y)
    (h : f.tgt = g.tgt) : f.copair g ⊚ X.inr Y = g :=
  Arr.ext hg.symm h (Arr.copair_inr_apply hf hg h)

@[simp] theorem Arr.pair_fst_snd_id (X Y : C.Ob) :
    (X.fst Y).pair (X.snd Y) = (X ⊞ Y).id := by
  refine Arr.ext rfl rfl ?_
  intro z
  rw [Arr.pair_apply (f := X.fst Y) (g := X.snd Y) rfl, Ob.tgt_fst,
    Ob.tgt_snd, Ob.zip_fst_snd]

@[simp] theorem Arr.id_plus_id (X Y : C.Ob) :
    (HasPlus.plus X.id Y.id : C.Arr) = (X ⊞ Y).id := by
  refine Arr.ext rfl rfl ?_
  intro z
  rw [Arr.plus_apply]
  simp

theorem Arr.comp_copair (a : C.Arr) (h : f.tgt = g.tgt) :
    a ⊚ f.copair g = (a ⊚ f).copair (a ⊚ g) := by
  refine Arr.ext rfl rfl ?_
  intro x
  rw [Arr.comp_apply, Arr.copair_apply h,
    Arr.copair_apply (f := a ⊚ f) (g := a ⊚ g) rfl, map_add]
  rfl

@[simp] theorem Arr.plus_pair (ha : a.tgt = f.src) (hb : b.tgt = g.src) :
    (f ⊞ g) ⊚ a.pair b = (f ⊚ a).pair (g ⊚ b) := by
  refine Arr.ext rfl rfl ?_
  intro x
  rw [Arr.comp_apply, Arr.pair_apply', Arr.pair_apply',
    Arr.plus_zip ha.symm hb.symm]
  rfl

theorem Arr.copair_eta (h : f.src = X ⊞ Y) :
    (f ⊚ X.inl Y).copair (f ⊚ X.inr Y) = f := by
  rw [← Arr.comp_copair (f := X.inl Y) (g := X.inr Y) f rfl,
    Arr.copair_inl_inr, Arr.comp_id h]


theorem Arr.pair_comp (h : f.src = g.src) (a : C.Arr) :
    f.pair g ⊚ a = (f ⊚ a).pair (g ⊚ a) := by
  refine Arr.ext rfl rfl fun x => ?_
  simp only [Arr.comp_apply, Arr.pair_apply h,
    Arr.pair_apply (show (f ⊚ a).src = (g ⊚ a).src by simp [h]),
    Arr.tgt_comp]

@[simp] theorem Arr.pair_eta (h : f.tgt = X ⊞ Y) :
    (X.fst Y ⊚ f).pair (X.snd Y ⊚ f) = f := by
  rw [← Arr.pair_comp (by simp) f, Arr.pair_fst_snd_id, Arr.id_comp h]

theorem Arr.map_inf_src (f : C.Arr) (U : C.Cut) :
    f.map (U ⊓ f.src.full) = f.map U :=
  le_antisymm (f.map_mono inf_le_left)
    (fun _ hy => by
      obtain ⟨x, hx, rfl⟩ := Arr.mem_map.mp hy
      exact Arr.mem_map.mpr ⟨f.src.id x,
        ⟨Ob.id_mem_of_mem _ hx, Ob.id_mem _ _⟩, Arr.apply_id rfl x⟩)

theorem Arr.Mono.map_inf (m : f.Mono) (U V : C.Cut) :
    f.map (U ⊓ V) = f.map U ⊓ f.map V := by
  apply le_antisymm (le_inf (f.map_mono inf_le_left) (f.map_mono inf_le_right))
  rintro y ⟨⟨x, hx, rfl⟩, x', hx', hxx'⟩
  have e : f.src.id x = f.src.id x' :=
    m.inj (Ob.id_mem _ _) (Ob.id_mem _ _)
      (by rw [Arr.apply_id rfl, Arr.apply_id rfl]; exact hxx'.symm)
  exact Arr.mem_map.mpr ⟨f.src.id x,
    ⟨Ob.id_mem_of_mem _ hx, by rw [e]; exact Ob.id_mem_of_mem _ hx'⟩,
    Arr.apply_id rfl x⟩

theorem Arr.ker_le_comap (f : C.Arr) (V : C.Cut) : f.ker ≤ f.comap V := by
  rw [← Arr.comap_bot]; exact f.comap_mono bot_le

theorem Arr.tgt_plus_ext (hf : f.tgt = X ⊞ Y) (hg : g.tgt = X ⊞ Y)
    (h : X.fst Y ⊚ f = X.fst Y ⊚ g) (k : X.snd Y ⊚ f = X.snd Y ⊚ g) :
    f = g := by
  have e1 : (X.fst Y ⊚ f).pair (X.snd Y ⊚ f) = f := by
    rw [← Arr.pair_comp (by simp) f, Arr.pair_fst_snd_id, Arr.id_comp hf]
  have e2 : (X.fst Y ⊚ g).pair (X.snd Y ⊚ g) = g := by
    rw [← Arr.pair_comp (by simp) g, Arr.pair_fst_snd_id, Arr.id_comp hg]
  rw [← e1, ← e2, h, k]

theorem Arr.src_plus_ext (hf : f.src = X ⊞ Y) (hg : g.src = X ⊞ Y)
    (h : f ⊚ X.inl Y = g ⊚ X.inl Y) (k : f ⊚ X.inr Y = g ⊚ X.inr Y) :
    f = g :=
  (Arr.copair_eta hf).symm.trans
    ((congrArg₂ _ h k).trans (Arr.copair_eta hg))

theorem Arr.ext_zip (hf : Arr.On f (X ⊞ Y) Z) (hg : Arr.On g (X ⊞ Y) Z)
    (he : ∀ x ∈ X.full, ∀ y ∈ Y.full,
      f (X.zip Y x y) = g (X.zip Y x y)) : f = g := by
  refine Arr.ext (by rw [hf.src, hg.src]) (by rw [hf.tgt, hg.tgt]) fun x => ?_
  rw [← Arr.apply_id hf.src x, ← Arr.apply_id hg.src x, ← Ob.zip_fst_snd]
  exact he _ (Ob.fst_mem ..) _ (Ob.snd_mem ..)

theorem Ob.zip_eq_zero_iff (hx : x ∈ X.full) (hy : y ∈ Y.full) :
    X.zip Y x y = 0 ↔ x = 0 ∧ y = 0 := by
  simpa [Ob.zip_zero_zero] using
    Ob.zip_eq_iff hx hy (X.full.zero_mem) (Y.full.zero_mem)

@[simp] theorem Ob.src_plusSwap (X Y : C.Ob) :
    (X.plusSwap Y).src = X ⊞ Y := rfl
@[simp] theorem Ob.tgt_plusSwap (X Y : C.Ob) :
    (X.plusSwap Y).tgt = Y ⊞ X := rfl

@[simp] theorem Ob.plusSwap_zip (X Y : C.Ob) (x y : C.El) :
    X.plusSwap Y (X.zip Y x y) = Y.zip X y x := by
  rw [Ob.plusSwap, Arr.pair_apply (f := X.snd Y) (g := X.fst Y) rfl,
    Ob.tgt_snd, Ob.tgt_fst, Ob.snd_zip, Ob.fst_zip, Ob.zip_id_left,
    Ob.zip_id_right]

@[simp] theorem Ob.plusSwap_plusSwap (X Y : C.Ob) :
    Y.plusSwap X ⊚ X.plusSwap Y = (X ⊞ Y).id := by
  refine Arr.ext_zip ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ?_
  intros x _ y _
  rw [Arr.comp_apply, Ob.plusSwap_zip, Ob.plusSwap_zip, Ob.id_zip]

@[simp] theorem Ob.iso_plusSwap (X Y : C.Ob) : (X.plusSwap Y).Iso :=
  ⟨Arr.mono_of_left_inv (Ob.plusSwap_plusSwap X Y),
   Arr.epi_of_right_inv (Ob.plusSwap_plusSwap Y X)⟩

theorem Arr.On.plusSwap_pair (hf : Arr.On f Z X) (hg : Arr.On g Z Y) :
    X.plusSwap Y ⊚ f.pair g = g.pair f := by
  refine Arr.ext (by simp [hf.src, hg.src]) (by simp [hf.tgt, hg.tgt])
    (fun z => ?_)
  rw [Arr.comp_apply, hf.pair_apply hg, Ob.plusSwap_zip, hg.pair_apply hf]

/-! Graph API (source `Cat/Graph.lean`). -/

theorem Cut.le_of_zip (hu : U ≤ (X ⊞ Y).full)
    (h : ∀ x ∈ X.full, ∀ y ∈ Y.full,
      X.zip Y x y ∈ U → X.zip Y x y ∈ V) : U ≤ V := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Ob.exists_zip (hu hz)
  exact h _ hx _ hy hz

theorem Cut.ext_zip (hu : U ≤ (X ⊞ Y).full) (hv : V ≤ (X ⊞ Y).full)
    (h : ∀ x ∈ X.full, ∀ y ∈ Y.full,
      X.zip Y x y ∈ U ↔ X.zip Y x y ∈ V) : U = V :=
  le_antisymm (Cut.le_of_zip hu fun _ hx _ hy => (h _ hx _ hy).mp)
    (Cut.le_of_zip hv fun _ hx _ hy => (h _ hx _ hy).mpr)

theorem Arr.mem_graph : z ∈ f.graph ↔ z ∈ (f.src ⊞ f.tgt).full ∧
    f (f.src.fst f.tgt z) = f.src.snd f.tgt z := by
  change (∃ x ∈ f.src.full, f.src.id.pair f x = z) ↔ _
  constructor
  · rintro ⟨x, _, rfl⟩
    rw [Arr.pair_apply (f := f.src.id) (g := f) rfl]
    refine ⟨Ob.zip_mem .., ?_⟩
    rw [Ob.tgt_id, Ob.fst_zip, Ob.snd_zip, Arr.apply_id (f := f) rfl,
      Arr.apply_id (f := f) rfl, Arr.id_apply_apply (f := f) rfl]
  · rintro ⟨hz, he⟩
    refine ⟨_, Ob.fst_mem _ f.tgt z, ?_⟩
    rw [Arr.pair_apply (f := f.src.id) (g := f) rfl, he, Ob.tgt_id,
      Ob.zip_id_left, Ob.unzip hz]

theorem Arr.On.mem_graph (hf : Arr.On f X Y) :
    z ∈ f.graph ↔ z ∈ (X ⊞ Y).full ∧ f (X.fst Y z) = X.snd Y z := by
  rw [Arr.mem_graph, hf.src, hf.tgt]

theorem Arr.graph_le_full (f : C.Arr) : f.graph ≤ (f.src ⊞ f.tgt).full :=
  fun _ hz => (Arr.mem_graph.mp hz).1

theorem Arr.On.zip_mem_graph (hf : Arr.On f X Y) (hy : y ∈ Y.full) :
    X.zip Y x y ∈ f.graph ↔ f x = y := by
  rw [hf.mem_graph, and_iff_right (Ob.zip_mem ..), Ob.fst_zip, Ob.snd_zip,
    Arr.apply_id hf.src, Ob.id_apply hy]

theorem Arr.zip_mem_graph (hy : y ∈ f.tgt.full) :
    Ob.zip f.src f.tgt x y ∈ f.graph ↔ f x = y :=
  f.on_self.zip_mem_graph hy

theorem Arr.On.mem_graph_apply (hf : Arr.On f X Y) (x : C.El) :
    X.zip Y x (f x) ∈ f.graph :=
  (hf.zip_mem_graph (hf.apply_mem _)).mpr rfl

@[simp] theorem Arr.mem_graph_apply (f : C.Arr) (x : C.El) :
    Ob.zip f.src f.tgt x (f x) ∈ f.graph := f.on_self.mem_graph_apply x

theorem Ob.exists_arr (X Y : C.Ob) (hu : U ≤ (X ⊞ Y).full)
    (hg : ∀ x ∈ X.full, ∃! y, y ∈ Y.full ∧ X.zip Y x y ∈ U) :
    ∃ f, Arr.On f X Y ∧ f.graph = U := by
  have h (x : C.El) : ∃! y, y ∈ Y.full ∧ X.zip Y x y ∈ U := by
    simpa only [Ob.zip_id_left] using hg _ (X.id_mem x)
  let val (x : C.El) := (h x).exists.choose
  have mem (x : C.El) : val x ∈ Y.full := (h x).exists.choose_spec.1
  have zipval (x : C.El) : X.zip Y x (val x) ∈ U :=
    (h x).exists.choose_spec.2
  have uniq {x y : C.El} (hy : y ∈ Y.full) (e : X.zip Y x y ∈ U) :
      val x = y :=
    (h x).unique ⟨mem _, zipval _⟩ ⟨hy, e⟩
  let g : C.El →+ C.El := {
    toFun := val
    map_zero' := uniq (Cut.zero_mem _) (by simp)
    map_add' := fun x x' => uniq (Cut.add_mem _ (mem x) (mem x')) (by
      rw [Ob.zip_add]
      exact U.add_mem (zipval x) (zipval x'))
  }
  have good : g ∈ C.arrows X Y := by
    refine C.graph_rule X Y g ?_ mem ?_
    · intro x
      exact uniq (x := X.id x) (mem x) (by rw [Ob.zip_id_left]; exact zipval x)
    · have e : (C.fiber X).map (C.inl X Y + (C.inr X Y).comp g) = U.sg := by
        ext z
        change (∃ x ∈ X.full, X.zip Y x (val x) = z) ↔ z ∈ U
        constructor
        · rintro ⟨x, _, rfl⟩
          exact zipval x
        · intro hz
          obtain ⟨x, hx, y, hy, rfl⟩ := Ob.exists_zip (hu hz)
          exact ⟨x, hx, by rw [uniq hy hz]⟩
      rw [e]
      exact U.adm
  let f : C.Arr := ⟨X, Y, g, good⟩
  have hf : Arr.On f X Y := ⟨rfl, rfl⟩
  refine ⟨f, hf, Cut.ext_zip (fun _ hz => (Arr.mem_graph.mp hz).1) hu ?_⟩
  intro x _ y hy
  rw [hf.zip_mem_graph hy]
  exact ⟨fun e => e ▸ zipval x, uniq hy⟩

/-! Box API (source `Cat/Box.lean`). -/

theorem Ob.mem_box_iff_exists :
    z ∈ X.box Y U V ↔ ∃ x ∈ U, ∃ y ∈ V, X.zip Y x y = z := by
  rw [Ob.box, Cut.mem_sup]
  simp only [Arr.mem_map]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩

theorem Ob.zip_mem_box_of_mem (X Y : C.Ob) (hx : x ∈ U) (hy : y ∈ V) :
    X.zip Y x y ∈ X.box Y U V :=
  Ob.mem_box_iff_exists.mpr ⟨x, hx, y, hy, rfl⟩

theorem Ob.mem_box :
    z ∈ X.box Y U V ↔
      z ∈ (X ⊞ Y).full ∧ X.fst Y z ∈ U ∧ X.snd Y z ∈ V := by
  constructor
  · rw [Ob.mem_box_iff_exists]
    rintro ⟨x, hx, y, hy, rfl⟩
    rw [Ob.fst_zip, Ob.snd_zip]
    exact ⟨Ob.zip_mem .., X.id_mem_of_mem hx, Y.id_mem_of_mem hy⟩
  · rintro ⟨hz, hx, hy⟩
    exact Ob.mem_box_iff_exists.mpr ⟨_, hx, _, hy, Ob.unzip hz⟩

theorem Ob.box_le_full (X Y : C.Ob) (U V : C.Cut) :
    X.box Y U V ≤ (X ⊞ Y).full :=
  fun _ h => (Ob.mem_box.mp h).1

theorem Ob.box_eq (X Y : C.Ob) (U V : C.Cut) :
    X.box Y U V = (X.fst Y).comap U ⊓ (X.snd Y).comap V := by
  ext z
  rw [Ob.mem_box, Cut.mem_inf, Arr.mem_comap, Arr.mem_comap, Ob.src_fst,
    Ob.src_snd, and_and_and_comm, and_self]

theorem Ob.box_inf (X Y : C.Ob) (U U' V V' : C.Cut) :
    X.box Y (U ⊓ U') (V ⊓ V') = X.box Y U V ⊓ X.box Y U' V' := by
  simp only [Ob.box_eq, Arr.comap_inf]
  exact inf_inf_inf_comm ..

theorem Ob.box_sup (X Y : C.Ob) (U U' V V' : C.Cut) :
    X.box Y (U ⊔ U') (V ⊔ V') = X.box Y U V ⊔ X.box Y U' V' := by
  simp only [Ob.box, Arr.map_sup]
  exact sup_sup_sup_comm ..

@[simp] theorem Ob.box_bot_bot (X Y : C.Ob) : X.box Y ⊥ ⊥ = ⊥ := by
  simp [Ob.box]

@[simp] theorem Ob.box_full_full (X Y : C.Ob) :
    X.box Y X.full Y.full = (X ⊞ Y).full := by
  rw [Ob.box_eq, Arr.comap_full (f := X.fst Y) (X := X) rfl,
    Arr.comap_full (f := X.snd Y) (X := Y) rfl, Ob.src_fst, Ob.src_snd,
    inf_idem]

theorem Ob.box_bot_right (X Y : C.Ob) (U : C.Cut) :
    X.box Y U ⊥ = (X.inl Y).map U := by simp [Ob.box]
theorem Ob.box_bot_left (X Y : C.Ob) (V : C.Cut) :
    X.box Y ⊥ V = (X.inr Y).map V := by simp [Ob.box]

theorem Ob.box_full_right (X Y : C.Ob) (U : C.Cut) :
    X.box Y U Y.full = (X.fst Y).comap U := by
  rw [Ob.box_eq, Arr.comap_full (f := X.snd Y) (X := Y) rfl, Ob.src_snd,
    inf_eq_left]
  exact Arr.comap_le_full (X.fst Y) _

theorem Ob.box_full_left (X Y : C.Ob) (V : C.Cut) :
    X.box Y X.full V = (X.snd Y).comap V := by
  rw [Ob.box_eq, Arr.comap_full (f := X.fst Y) (X := X) rfl, Ob.src_fst,
    inf_eq_right]
  exact Arr.comap_le_full (X.snd Y) _

theorem Ob.map_fst_box (X Y : C.Ob) (U V : C.Cut) :
    (X.fst Y).map (X.box Y U V) = U ⊓ X.full := by
  simp [Ob.box, Arr.map_sup, ← Arr.map_comp, Ob.map_id]

theorem Ob.comap_inl_box (X Y : C.Ob) (U V : C.Cut) :
    (X.inl Y).comap (X.box Y U V) = U ⊓ X.full := by
  rw [Ob.box_eq, Arr.comap_inf, ← Arr.comap_comp rfl,
    ← Arr.comap_comp rfl, Ob.fst_inl, Ob.snd_inl, Ob.comap_id,
    Ob.comap_zero_arr, inf_eq_left.mpr inf_le_right]

@[simp] theorem Ob.mono_inl (X Y : C.Ob) : (X.inl Y).Mono :=
  Arr.mono_of_left_inv (Ob.fst_inl ..)
@[simp] theorem Ob.epi_fst (X Y : C.Ob) : (X.fst Y).Epi :=
  Arr.epi_of_right_inv (Ob.fst_inl ..)

@[simp] theorem Ob.ker_inl (X Y : C.Ob) : (X.inl Y).ker = ⊥ :=
  Ob.mono_inl X Y
@[simp] theorem Ob.im_fst (X Y : C.Ob) : (X.fst Y).im = X.full :=
  Ob.epi_fst X Y

theorem Ob.map_snd_box (X Y : C.Ob) (U V : C.Cut) :
    (X.snd Y).map (X.box Y U V) = V ⊓ Y.full := by
  simp [Ob.box, Arr.map_sup, ← Arr.map_comp, Ob.map_id]

theorem Ob.comap_inr_box (X Y : C.Ob) (U V : C.Cut) :
    (X.inr Y).comap (X.box Y U V) = V ⊓ Y.full := by
  rw [Ob.box_eq, Arr.comap_inf, ← Arr.comap_comp rfl,
    ← Arr.comap_comp rfl, Ob.snd_inr, Ob.fst_inr, Ob.comap_id,
    Ob.comap_zero_arr, inf_eq_right.mpr inf_le_right]

@[simp] theorem Ob.mono_inr (X Y : C.Ob) : (X.inr Y).Mono :=
  Arr.mono_of_left_inv (Ob.snd_inr ..)
@[simp] theorem Ob.epi_snd (X Y : C.Ob) : (X.snd Y).Epi :=
  Arr.epi_of_right_inv (Ob.snd_inr ..)

@[simp] theorem Ob.ker_inr (X Y : C.Ob) : (X.inr Y).ker = ⊥ :=
  Ob.mono_inr X Y
@[simp] theorem Ob.im_snd (X Y : C.Ob) : (X.snd Y).im = Y.full :=
  Ob.epi_snd X Y

theorem Ob.im_inl (X Y : C.Ob) : (X.inl Y).im = X.box Y X.full ⊥ :=
  (Ob.box_bot_right ..).symm
theorem Ob.ker_snd (X Y : C.Ob) : (X.snd Y).ker = X.box Y X.full ⊥ :=
  (Ob.box_full_left ..).symm

theorem Ob.shortExact_inl_snd (X Y : C.Ob) :
    ShortExact (X.inl Y) (X.snd Y) where
  mid := rfl
  eq := (Ob.im_inl ..).trans (Ob.ker_snd ..).symm
  mono := Ob.mono_inl ..
  epi := Ob.epi_snd ..

theorem Ob.im_inr (X Y : C.Ob) : (X.inr Y).im = X.box Y ⊥ Y.full :=
  (Ob.box_bot_left ..).symm
theorem Ob.ker_fst (X Y : C.Ob) : (X.fst Y).ker = X.box Y ⊥ Y.full :=
  (Ob.box_full_right ..).symm

theorem Ob.shortExact_inr_fst (X Y : C.Ob) :
    ShortExact (X.inr Y) (X.fst Y) where
  mid := rfl
  eq := (Ob.im_inr ..).trans (Ob.ker_fst ..).symm
  mono := Ob.mono_inr ..
  epi := Ob.epi_fst ..

theorem Ob.disjoint_im_inl_inr (X Y : C.Ob) :
    Disjoint (X.inl Y).im (X.inr Y).im := by
  rw [disjoint_iff, Ob.im_inl, Ob.im_inr, ← Ob.box_inf]
  simp

theorem Ob.le_box_iff {W : C.Cut} (hw : W ≤ (X ⊞ Y).full) :
    W ≤ X.box Y U V ↔ (X.fst Y).map W ≤ U ∧ (X.snd Y).map W ≤ V := by
  rw [Ob.box_eq, le_inf_iff, Arr.map_le_iff_le_comap hw,
    Arr.map_le_iff_le_comap hw]

theorem Ob.box_le_box_iff {W T : C.Cut} (hu : U ≤ X.full)
    (hv : V ≤ Y.full) :
    X.box Y U V ≤ X.box Y W T ↔ U ≤ W ∧ V ≤ T := by
  rw [Ob.le_box_iff (Ob.box_le_full ..), Ob.map_fst_box, Ob.map_snd_box,
    inf_eq_left.mpr hu, inf_eq_left.mpr hv]

theorem Ob.box_inj {W T : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full)
    (hw : W ≤ X.full) (ht : T ≤ Y.full) :
    X.box Y U V = X.box Y W T ↔ U = W ∧ V = T := by
  rw [le_antisymm_iff, Ob.box_le_box_iff hu hv, Ob.box_le_box_iff hw ht,
    and_and_and_comm, ← le_antisymm_iff, ← le_antisymm_iff]

theorem Arr.comap_pair_box (hf : f.tgt = X) (hg : g.tgt = Y)
    (h : f.src = g.src) (U V : C.Cut) :
    (f.pair g).comap (X.box Y U V) = f.comap U ⊓ g.comap V := by
  subst X Y
  rw [Ob.box_eq, Arr.comap_inf, ← Arr.comap_comp rfl,
    ← Arr.comap_comp rfl, Arr.fst_comp_pair rfl rfl,
    Arr.snd_comp_pair rfl rfl h]

theorem Arr.ker_pair (h : f.src = g.src) :
    (f.pair g).ker = f.ker ⊓ g.ker := by
  simpa using Arr.comap_pair_box rfl rfl h ⊥ ⊥

theorem Arr.map_copair_box (hf : f.src = X) (hg : g.src = Y)
    (h : f.tgt = g.tgt) (U V : C.Cut) :
    (f.copair g).map (X.box Y U V) = f.map U ⊔ g.map V := by
  rw [Ob.box, Arr.map_sup, ← Arr.map_comp, ← Arr.map_comp,
    Arr.copair_inl hf hg, Arr.copair_inr hf hg h]

theorem Arr.im_copair (h : f.tgt = g.tgt) :
    (f.copair g).im = f.im ⊔ g.im := by
  rw [Arr.im, Arr.src_copair, ← Ob.box_full_full,
    Arr.map_copair_box rfl rfl h]
  rfl

theorem Arr.map_plus_box (hf : f.src = X) (hg : g.src = Y) (U V : C.Cut) :
    (f ⊞ g).map (X.box Y U V) = f.tgt.box g.tgt (f.map U) (g.map V) := by
  rw [Ob.box, Arr.map_sup, ← Arr.map_comp, ← Arr.map_comp,
    show (f ⊞ g) ⊚ X.inl Y = f.tgt.inl g.tgt ⊚ f from
      Arr.ext hf.symm rfl (fun x => by
        simp [Arr.comp_apply, Arr.plus_apply, hf, hg]),
    show (f ⊞ g) ⊚ X.inr Y = f.tgt.inr g.tgt ⊚ g from
      Arr.ext hg.symm rfl (fun x => by
        simp [Arr.comp_apply, Arr.plus_apply, hf, hg]),
    Arr.map_comp, Arr.map_comp, Ob.box]

theorem Arr.comap_plus_box (hf : f.tgt = X) (hg : g.tgt = Y)
    (U V : C.Cut) :
    (f ⊞ g).comap (X.box Y U V) = f.src.box g.src (f.comap U) (g.comap V) := by
  subst X Y
  rw [Ob.box_eq, Arr.comap_inf, ← Arr.comap_comp rfl,
    ← Arr.comap_comp rfl,
    show f.tgt.fst g.tgt ⊚ (f ⊞ g) = f ⊚ f.src.fst g.src from
      Arr.ext rfl rfl (fun x => by simp [Arr.comp_apply, Arr.plus_apply]),
    show f.tgt.snd g.tgt ⊚ (f ⊞ g) = g ⊚ f.src.snd g.src from
      Arr.ext rfl rfl (fun x => by simp [Arr.comp_apply, Arr.plus_apply]),
    Arr.comap_comp rfl, Arr.comap_comp rfl, Ob.box_eq]

theorem Arr.im_plus (f g : C.Arr) :
    (f ⊞ g).im = f.tgt.box g.tgt f.im g.im := by
  rw [Arr.im, Arr.src_plus, ← Ob.box_full_full, Arr.map_plus_box rfl rfl]
  rfl

theorem Arr.ker_plus (f g : C.Arr) :
    (f ⊞ g).ker = f.src.box g.src f.ker g.ker := by
  rw [Arr.ker, ← Ob.box_bot_bot f.tgt g.tgt, Arr.comap_plus_box rfl rfl]
  rfl

@[simp] theorem Arr.mono_plus : (f ⊞ g).Mono ↔ f.Mono ∧ g.Mono := by
  rw [Arr.Mono, Arr.ker_plus, ← Ob.box_bot_bot f.src g.src,
    Ob.box_inj f.ker_le_full g.ker_le_full bot_le bot_le]
  rfl

@[simp] theorem Arr.epi_plus : (f ⊞ g).Epi ↔ f.Epi ∧ g.Epi := by
  rw [Arr.Epi, Arr.im_plus, Arr.tgt_plus, ← Ob.box_full_full,
    Ob.box_inj f.im_le_full g.im_le_full le_rfl le_rfl]
  rfl

theorem Arr.Mono.plus (hf : f.Mono) (hg : g.Mono) : (f ⊞ g).Mono :=
  Arr.mono_plus.mpr ⟨hf, hg⟩
theorem Arr.Epi.plus (hf : f.Epi) (hg : g.Epi) : (f ⊞ g).Epi :=
  Arr.epi_plus.mpr ⟨hf, hg⟩
theorem Arr.Iso.plus (hf : f.Iso) (hg : g.Iso) : (f ⊞ g).Iso :=
  ⟨hf.mono.plus hg.mono, hf.epi.plus hg.epi⟩

theorem Arr.Epi.copair_right (hg : g.Epi) (h : f.tgt = g.tgt) :
    (f.copair g).Epi :=
  Arr.Epi.of_comp (f := f.src.inr g.src) (by rwa [Arr.copair_inr rfl rfl h])

theorem Arr.map_via_graph (f : C.Arr) (U : C.Cut) :
    f.map U = (f.src.snd f.tgt).map
      (f.graph ⊓ (f.src.fst f.tgt).comap U) := by
  rw [Arr.graph, ← Arr.map_comap, ← Arr.map_comp,
    ← Arr.comap_comp rfl,
    Arr.snd_comp_pair (f := f.src.id) (g := f) (X := f.src) (Y := f.tgt)
      rfl rfl rfl,
    Arr.fst_comp_pair (f := f.src.id) (g := f) (X := f.src) (Y := f.tgt)
      rfl rfl, Ob.comap_id, Arr.map_inf_src]

theorem Arr.comap_via_graph (f : C.Arr) (V : C.Cut) :
    f.comap V = (f.src.fst f.tgt).map
      (f.graph ⊓ (f.src.snd f.tgt).comap V) := by
  rw [Arr.graph, ← Arr.map_comap, ← Arr.map_comp,
    ← Arr.comap_comp rfl,
    Arr.snd_comp_pair (f := f.src.id) (g := f) (X := f.src) (Y := f.tgt)
      rfl rfl rfl,
    Arr.fst_comp_pair (f := f.src.id) (g := f) (X := f.src) (Y := f.tgt)
      rfl rfl, Ob.map_id,
    inf_eq_left.mpr (Arr.comap_le_full ..)]


/-! Factorisation API (source `Cat/{Sub,Factor,FactorIso,SubMap}`).
`pick`/`into`/`outOf`/`inv`/`subMap`/`quotMap` and the `Iso.inv`
cluster are moved here from below, signatures unchanged. -/

noncomputable def Arr.pick (X Y : C.Ob) (P : C.Arr → Prop) : C.Arr := by
  classical
  exact if h : ∃! f, Arr.On f X Y ∧ P f
    then h.exists.choose else X.zero Y

theorem Arr.pick_on (X Y : C.Ob) (P : C.Arr → Prop) :
    Arr.On (Arr.pick X Y P) X Y := by
  unfold Arr.pick
  split
  next h => exact h.exists.choose_spec.1
  exact ⟨rfl, rfl⟩

theorem Arr.pick_spec {P : C.Arr → Prop}
    (h : ∃! f, Arr.On f X Y ∧ P f) : P (Arr.pick X Y P) := by
  unfold Arr.pick
  rw [dite_eq_left h]
  exact h.exists.choose_spec.2

noncomputable def Arr.into (f i : C.Arr) : C.Arr :=
  Arr.pick f.src i.src (fun g => i ⊚ g = f)

noncomputable def Arr.outOf (f p : C.Arr) : C.Arr :=
  Arr.pick p.tgt f.tgt (fun g => g ⊚ p = f)

noncomputable def Arr.inv (f : C.Arr) : C.Arr := f.tgt.id.into f

@[simp] theorem Arr.src_into (f i : C.Arr) : (f.into i).src = f.src :=
  (Arr.pick_on ..).src
@[simp] theorem Arr.tgt_into (f i : C.Arr) : (f.into i).tgt = i.src :=
  (Arr.pick_on ..).tgt
@[simp] theorem Arr.src_outOf (f p : C.Arr) : (f.outOf p).src = p.tgt :=
  (Arr.pick_on ..).src
@[simp] theorem Arr.tgt_outOf (f p : C.Arr) : (f.outOf p).tgt = f.tgt :=
  (Arr.pick_on ..).tgt
@[simp] theorem Arr.src_inv (f : C.Arr) : f.inv.src = f.tgt := Arr.src_into ..
@[simp] theorem Arr.tgt_inv (f : C.Arr) : f.inv.tgt = f.src := Arr.tgt_into ..

noncomputable def Arr.subMap [C.Reg] (f : C.Arr) (U V : C.Cut) : C.Arr :=
  (f ⊚ f.src.incl U).into (f.tgt.incl V)

noncomputable def Arr.quotMap [C.Coker] (f : C.Arr) (U V : C.Cut) : C.Arr :=
  (f.tgt.proj V ⊚ f).outOf (f.src.proj U)

@[simp] theorem Arr.src_subMap [C.Reg] (f : C.Arr) (U V : C.Cut) :
    (f.subMap U V).src = f.src.sub U := Arr.src_into ..
@[simp] theorem Arr.tgt_subMap [C.Reg] (f : C.Arr) (U V : C.Cut) :
    (f.subMap U V).tgt = f.tgt.sub V := Arr.tgt_into ..
@[simp] theorem Arr.src_quotMap [C.Coker] (f : C.Arr) (U V : C.Cut) :
    (f.quotMap U V).src = f.src.quot U := Arr.src_outOf ..
@[simp] theorem Arr.tgt_quotMap [C.Coker] (f : C.Arr) (U V : C.Cut) :
    (f.quotMap U V).tgt = f.tgt.quot V := Arr.tgt_outOf ..

theorem Arr.comp_into {i : C.Arr} (m : i.Mono) (t : f.tgt = i.tgt)
    (h : f.im ≤ i.im) : i ⊚ f.into i = f := by
  apply Arr.pick_spec (P := fun g => i ⊚ g = f)
  let R := (f.copair (-i)).ker
  have mem {x y : C.El} : Ob.zip f.src i.src x y ∈ R ↔ f x = i y := by
    simp [R, Arr.mem_ker, t, ← sub_eq_add_neg, sub_eq_zero]
  have total (x : C.El) :
      ∃! y, y ∈ i.src.full ∧ Ob.zip f.src i.src x y ∈ R := by
    obtain ⟨y, hy, e⟩ := Arr.mem_im.mp (h (f.apply_mem_im x))
    exact ⟨y, ⟨hy, mem.mpr e.symm⟩,
      fun _ hy' => m.inj hy'.1 hy ((mem.mp hy'.2).symm.trans e.symm)⟩
  obtain ⟨g, hg, he⟩ := Ob.exists_arr f.src i.src
    (by simpa [R] using Arr.ker_le_full (f.copair (-i))) (fun x _ => total x)
  have eq : i ⊚ g = f := by
    refine Arr.ext hg.src t.symm (fun x => ?_)
    exact (mem.mp (he ▸ hg.mem_graph_apply x)).symm
  exact ⟨g, ⟨hg, eq⟩, fun _ h => m.cancel h.1.tgt hg.tgt (h.2.trans eq.symm)⟩

theorem Arr.into_eq {i : C.Arr} (m : i.Mono) (mid : g.tgt = i.src)
    (e : i ⊚ g = f) : f.into i = g := by
  subst f
  exact m.cancel (Arr.tgt_into ..) mid
    (Arr.comp_into m rfl (Arr.im_comp_le_im ..))

theorem Arr.iso_into {f i : C.Arr} (a : f.Mono) (m : i.Mono)
    (t : f.tgt = i.tgt) (h : f.im = i.im) : (f.into i).Iso := by
  have sq := Arr.comp_into m t h.le
  constructor
  · apply Arr.Mono.of_comp (g := i)
    rw [sq]; exact a
  · rw [Arr.Epi, Arr.tgt_into]
    apply (m.map_inj (U := (f.into i).im) (V := i.src.full)
      (by rw [← Arr.tgt_into]; exact Arr.im_le_full _) le_rfl).mp
    rw [← Arr.im_comp, sq, h, Arr.map_full rfl]

theorem Arr.exists_comp_eq_iff (m : g.Mono) (t : f.tgt = g.tgt) :
    (∃ a, Arr.On a f.src g.src ∧ g ⊚ a = f) ↔ f.im ≤ g.im := by
  constructor
  · rintro ⟨a, _, rfl⟩; exact Arr.im_comp_le_im ..
  · intro h; exact ⟨_, by simp, Arr.comp_into m t h⟩

theorem Arr.outOf_comp (e : g.Epi) (s : f.src = g.src)
    (h : g.ker ≤ f.ker) : f.outOf g ⊚ g = f := by
  apply Arr.pick_spec (P := fun a => a ⊚ g = f)
  let R := (g.pair f).im
  have mem (x : C.El) : Ob.zip g.tgt f.tgt (g x) (f x) ∈ R := by
    simpa only [Arr.pair_apply s.symm] using (g.pair f).apply_mem_im x
  have total (y : C.El) (hy : y ∈ g.tgt.full) :
      ∃! z, z ∈ f.tgt.full ∧ Ob.zip g.tgt f.tgt y z ∈ R := by
    obtain ⟨x, hx, rfl⟩ := e.surj hy
    refine ⟨f x, ⟨f.apply_mem x, mem x⟩, ?_⟩
    rintro z ⟨hz, hz'⟩
    obtain ⟨x', hx', eq⟩ := Arr.mem_im.mp hz'
    rw [Arr.pair_apply s.symm,
      Ob.zip_eq_iff (g.apply_mem x') (f.apply_mem x') hy hz] at eq
    have hk : x' - x ∈ g.ker :=
      Arr.mem_ker.mpr ⟨Cut.sub_mem _ hx' hx,
        by rw [map_sub, eq.1, sub_self]⟩
    simpa only [map_sub, eq.2, sub_eq_zero] using
      (Arr.mem_ker.mp (h hk)).2
  obtain ⟨a, ha, he⟩ := Ob.exists_arr g.tgt f.tgt
    (Arr.im_le_full (g.pair f)) total
  have eq : a ⊚ g = f :=
    Arr.ext s.symm ha.tgt fun x =>
      (ha.zip_mem_graph (f.apply_mem x)).mp (he.symm ▸ mem x)
  exact ⟨a, ⟨ha, eq⟩,
    fun _ h => e.cancel h.1.src.symm ha.src.symm (h.2.trans eq.symm)⟩

theorem Arr.outOf_eq {p : C.Arr} (e : p.Epi) (mid : p.tgt = g.src)
    (he : g ⊚ p = f) : f.outOf p = g := by
  subst f
  exact e.cancel (Arr.src_outOf ..).symm mid
    (Arr.outOf_comp e rfl (Arr.ker_le_ker_comp ..))

theorem Arr.exists_eq_comp_iff (e : g.Epi) (s : f.src = g.src) :
    (∃ a, Arr.On a g.tgt f.tgt ∧ a ⊚ g = f) ↔ g.ker ≤ f.ker := by
  constructor
  · rintro ⟨a, _, rfl⟩; exact Arr.ker_le_ker_comp ..
  · intro h; exact ⟨_, by simp, Arr.outOf_comp e s h⟩

theorem Arr.Iso.comp_inv (i : f.Iso) : f ⊚ f.inv = f.tgt.id :=
  Arr.comp_into i.mono rfl (by rw [i.epi.im, Ob.im_id])

theorem Arr.Iso.inv_comp (i : f.Iso) : f.inv ⊚ f = f.src.id := by
  apply i.mono.cancel (by simp) (by simp)
  rw [← Arr.comp_assoc, i.comp_inv]
  simp

theorem Arr.Iso.inv (i : f.Iso) : f.inv.Iso := by
  refine ⟨Arr.mono_of_left_inv (g := f) ?_, Arr.epi_of_right_inv (g := f) ?_⟩
  · rw [i.comp_inv, Arr.src_inv]
  · rw [i.inv_comp, Arr.tgt_inv]

theorem Arr.Iso.inv_eq_of_right (i : f.Iso) (mid : g.tgt = f.src)
    (e : f ⊚ g = f.tgt.id) : f.inv = g := Arr.into_eq i.mono mid e

theorem Arr.Iso.inv_eq_of_left (i : f.Iso) (mid : f.tgt = g.src)
    (e : g ⊚ f = f.src.id) : f.inv = g :=
  i.epi.cancel (by simp) mid (i.inv_comp.trans e.symm)

theorem Arr.Iso.inv_inv (i : f.Iso) : f.inv.inv = f :=
  i.inv.inv_eq_of_right (by simp) (by rw [i.inv_comp, Arr.tgt_inv])

theorem Arr.Iso.inv_comp_apply (i : f.Iso) (x : C.El) :
    f.inv (f x) = f.src.id x :=
  Arr.congr_apply i.inv_comp x

theorem Arr.Iso.comp_inv_apply (i : f.Iso) (y : C.El) :
    f (f.inv y) = f.tgt.id y :=
  Arr.congr_apply i.comp_inv y

theorem Arr.Iso.inv_apply_apply (i : f.Iso) (hx : x ∈ f.src.full) :
    f.inv (f x) = x :=
  (i.inv_comp_apply x).trans (Ob.id_apply hx)

theorem Arr.Iso.apply_inv_apply (i : f.Iso) (hy : y ∈ f.tgt.full) :
    f (f.inv y) = y :=
  (i.comp_inv_apply y).trans (Ob.id_apply hy)

@[simp] theorem Ob.inv_plusSwap (X Y : C.Ob) :
    (X.plusSwap Y).inv = Y.plusSwap X :=
  (Ob.iso_plusSwap X Y).inv_eq_of_right rfl (Ob.plusSwap_plusSwap Y X)

theorem Arr.On.map_plusSwap_graph (hf : Arr.On f X Y) (hi : f.Iso) :
    (Ob.plusSwap X Y).map f.graph = f.inv.graph := by
  obtain ⟨rfl, rfl⟩ := hf
  have e : f.pair f.src.id = f.tgt.id.pair f.inv ⊚ f := by
    rw [Arr.pair_comp (f := f.tgt.id) (g := f.inv) (a := f) (by simp),
      Arr.id_comp (f := f) (X := f.tgt) rfl, hi.inv_comp]
  have hid : Arr.On f.src.id f.src f.src := ⟨rfl, rfl⟩
  rw [Arr.graph, ← Arr.im_comp, hid.plusSwap_pair f.on_self, e, Arr.im_comp,
    hi.epi.im, Arr.map_full (f := f.tgt.id.pair f.inv) (X := f.tgt) rfl,
    Arr.graph, Arr.src_inv]

/-! Reg/Coker endpoint API (source `Cat/Sub.lean`), moved up. -/

section RegAux
variable [C.Reg]

@[simp] theorem Ob.src_incl (X : C.Ob) (U : C.Cut) :
    (X.incl U).src = X.sub U := rfl
@[simp] theorem Ob.tgt_incl (X : C.Ob) (U : C.Cut) : (X.incl U).tgt = X :=
  Reg.incl_tgt ..

theorem Ob.incl_on (X : C.Ob) (U : C.Cut) :
    Arr.On (X.incl U) (X.sub U) X :=
  ⟨rfl, Ob.tgt_incl ..⟩

@[simp] theorem Ob.mono_incl (X : C.Ob) (U : C.Cut) : (X.incl U).Mono :=
  Reg.incl_mono ..

theorem Ob.im_incl_inf (X : C.Ob) (U : C.Cut) :
    (X.incl U).im = U ⊓ X.full :=
  Reg.incl_im ..

theorem Ob.im_incl (hu : U ≤ X.full) : (X.incl U).im = U :=
  (Ob.im_incl_inf ..).trans (inf_eq_left.mpr hu)

theorem Ob.le_im_incl_iff :
    W ≤ (X.incl U).im ↔ W ≤ U ∧ W ≤ X.full := by
  rw [Ob.im_incl_inf, le_inf_iff]

end RegAux

section CokerAux
variable [C.Coker]

@[simp] theorem Ob.src_proj (X : C.Ob) (U : C.Cut) : (X.proj U).src = X :=
  Coker.proj_src ..
@[simp] theorem Ob.tgt_proj (X : C.Ob) (U : C.Cut) :
    (X.proj U).tgt = X.quot U := rfl

theorem Ob.proj_on (X : C.Ob) (U : C.Cut) :
    Arr.On (X.proj U) X (X.quot U) :=
  ⟨Ob.src_proj .., rfl⟩

@[simp] theorem Ob.epi_proj (X : C.Ob) (U : C.Cut) : (X.proj U).Epi :=
  Coker.proj_epi ..

theorem Ob.ker_proj_inf (X : C.Ob) (U : C.Cut) :
    (X.proj U).ker = U ⊓ X.full :=
  Coker.proj_ker ..

theorem Ob.ker_proj (hu : U ≤ X.full) : (X.proj U).ker = U :=
  (Ob.ker_proj_inf ..).trans (inf_eq_left.mpr hu)

@[simp] theorem Ob.iso_proj_bot (X : C.Ob) : (X.proj ⊥).Iso :=
  ⟨Ob.ker_proj bot_le, Ob.epi_proj ..⟩

theorem Ob.proj_apply_eq_zero (X : C.Ob) (hx : x ∈ U) : X.proj U x = 0 := by
  have h := Arr.mem_ker (f := X.proj U) (x := X.id x)
  rw [Ob.ker_proj_inf, Ob.src_proj, Cut.mem_inf] at h
  have := (h.mp ⟨X.id_mem_of_mem hx, Ob.id_mem _ _⟩).2
  rwa [Arr.apply_id (Ob.src_proj X U)] at this

@[simp] theorem Ob.map_proj_self (X : C.Ob) (U : C.Cut) :
    (X.proj U).map U = ⊥ :=
  bot_unique (Arr.map_le_iff.mpr fun _ hx =>
    Cut.mem_bot.mpr (Ob.proj_apply_eq_zero _ hx))

end CokerAux

section StrictZeroAux
variable [C.Ab] [C.StrictZero]

theorem Ob.incl_full (X : C.Ob) : X.incl X.full = X.id :=
  StrictZero.incl_full X
theorem Ob.proj_bot (X : C.Ob) : X.proj ⊥ = X.id :=
  StrictZero.proj_bot X
theorem Ob.sub_full (X : C.Ob) : X.sub X.full = X := by
  simpa using congrArg Arr.src X.incl_full
theorem Ob.quot_bot (X : C.Ob) : X.quot ⊥ = X := by
  simpa using congrArg Arr.tgt X.proj_bot
theorem Ob.quot_full (X : C.Ob) : X.quot X.full = 0 := by
  have h : X.proj X.full = X.zero (X.quot X.full) :=
    (Arr.eq_zero_iff_ker (X.proj_on X.full)).mpr
      (by rw [Ob.ker_proj le_rfl, Ob.src_proj])
  have e := (X.epi_proj X.full).im
  rw [h, Ob.im_zero] at e
  exact StrictZero.eq_zero _ e.symm
theorem Ob.proj_full (X : C.Ob) : X.proj X.full = X.zero 0 := by
  rw [← Ob.quot_full X, Arr.eq_zero_iff_ker (X.proj_on X.full),
    Ob.ker_proj le_rfl, Ob.src_proj]
theorem Ob.sub_bot (X : C.Ob) : X.sub ⊥ = 0 := by
  have key : (X.incl ⊥).src.full = ⊥ :=
    ((X.mono_incl ⊥).map_inj le_rfl bot_le).mp
      (by rw [Arr.map_full rfl, Ob.im_incl bot_le, Arr.map_bot])
  rw [Ob.src_incl] at key
  exact StrictZero.eq_zero _ key
theorem Ob.incl_bot (X : C.Ob) : X.incl ⊥ = (0 : C.Ob).zero X := by
  rw [← Ob.sub_bot X, Arr.eq_zero_iff_im (X.incl_on ⊥),
    Ob.im_incl bot_le]

end StrictZeroAux

section AbAux
variable [C.Ab]

theorem Ob.exact_incl_proj (X : C.Ob) (U : C.Cut) :
    Exact (X.incl U) (X.proj U) :=
  ⟨by simp, by rw [Ob.im_incl_inf, Ob.ker_proj_inf]⟩
theorem Ob.shortExact (X : C.Ob) (U : C.Cut) :
    ShortExact (X.incl U) (X.proj U) :=
  ⟨Ob.exact_incl_proj X U, Ob.mono_incl X U, Ob.epi_proj X U⟩

end AbAux

/-! SubMap/quotMap API (source `Cat/SubMap.lean`, `Cat/FactorIso.lean`). -/

theorem Arr.Mono.comap_map (m : f.Mono) (h : U ≤ f.src.full) :
    f.comap (f.map U) = U :=
  Arr.comap_map_of_le (m.ker.le.trans bot_le) h

section SubMapAux
variable [C.Reg]

theorem Arr.im_comp_incl (s : f.src = X) (U : C.Cut) :
    (f ⊚ X.incl U).im = f.map U := by
  rw [Arr.im_comp, Ob.im_incl_inf, ← s, Arr.map_inf_src]

theorem Arr.incl_subMap (h : f.map U ≤ V) :
    f.tgt.incl V ⊚ f.subMap U V = f ⊚ f.src.incl U :=
  Arr.comp_into (Ob.mono_incl ..) (by simp)
    (by rw [Arr.im_comp_incl rfl, Ob.le_im_incl_iff];
        exact ⟨h, Arr.map_le_full ..⟩)

theorem Arr.subMap_eq (t : g.tgt = f.tgt.sub V)
    (sq : f.tgt.incl V ⊚ g = f ⊚ f.src.incl U) :
    f.subMap U V = g :=
  Arr.into_eq (Ob.mono_incl ..) t sq

theorem Arr.subMap_id (X : C.Ob) (U : C.Cut) :
    X.id.subMap U U = (X.sub U).id := by
  refine Arr.subMap_eq (f := X.id) (g := (X.sub U).id) rfl ?_
  show X.incl U ⊚ (X.sub U).id = X.id ⊚ X.incl U
  rw [Arr.comp_id (f := X.incl U) (X := X.sub U) rfl,
    Arr.id_comp (f := X.incl U) (X := X) (Ob.tgt_incl X U)]

theorem Arr.ker_subMap (h : f.map U ≤ V) :
    (f.subMap U V).ker = (f.src.incl U).comap f.ker := by
  rw [← (Ob.mono_incl f.tgt V).ker_comp (by simp), Arr.incl_subMap h,
    Arr.ker_comp (by simp)]

theorem Arr.im_subMap (h : f.map U ≤ V) :
    (f.subMap U V).im = (f.tgt.incl V).comap (f.map U) := by
  rw [← Arr.im_comp_incl rfl, ← Arr.incl_subMap h, Arr.im_comp]
  apply Eq.symm
  apply Arr.Mono.comap_map (Ob.mono_incl ..)
  simpa using Arr.im_le_full (f.subMap U V)

theorem Arr.Mono.subMap (m : f.Mono) (h : f.map U ≤ V) :
    (f.subMap U V).Mono := by
  unfold Arr.Mono
  rw [Arr.ker_subMap h, m.ker, Arr.comap_bot, (Ob.mono_incl ..).ker]

theorem Arr.epi_subMap (h : f.map U = V) : (f.subMap U V).Epi := by
  unfold Arr.Epi; rw [Arr.im_subMap h.le]
  have he : f.map U = (f.tgt.incl V).im :=
    h.trans (Ob.im_incl (h.ge.trans (Arr.map_le_full ..))).symm
  rw [he, Arr.comap_im, Ob.src_incl, Arr.tgt_subMap]

theorem Arr.Iso.subMap (i : f.Iso) (h : f.map U = V) :
    (f.subMap U V).Iso :=
  ⟨i.mono.subMap h.le, Arr.epi_subMap h⟩

end SubMapAux

section QuotMapAux
variable [C.Coker]

theorem Arr.ker_proj_comp (t : f.tgt = Y) (V : C.Cut) :
    (Y.proj V ⊚ f).ker = f.comap V := by
  rw [Arr.ker_comp (by simp [t]), Ob.ker_proj_inf, ← t, Arr.comap_inf_tgt]

theorem Arr.quotMap_proj (h : f.map U ≤ V) :
    f.quotMap U V ⊚ f.src.proj U = f.tgt.proj V ⊚ f :=
  Arr.outOf_comp (Ob.epi_proj ..) (by simp)
    (by rw [Arr.ker_proj_comp rfl, Ob.ker_proj_inf];
        exact Arr.map_le_iff_inf_le_comap.mp h)

theorem Arr.quotMap_eq (s : g.src = f.src.quot U)
    (sq : g ⊚ f.src.proj U = f.tgt.proj V ⊚ f) :
    f.quotMap U V = g :=
  Arr.outOf_eq (Ob.epi_proj ..) s.symm sq

theorem Arr.quotMap_id (X : C.Ob) (U : C.Cut) :
    X.id.quotMap U U = (X.quot U).id := by
  refine Arr.quotMap_eq (f := X.id) (g := (X.quot U).id) rfl ?_
  show (X.quot U).id ⊚ X.proj U = X.proj U ⊚ X.id
  rw [Arr.id_comp (f := X.proj U) (X := X.quot U) rfl,
    Arr.comp_id (f := X.proj U) (X := X) (Ob.src_proj X U)]

theorem Arr.im_quotMap (h : f.map U ≤ V) :
    (f.quotMap U V).im = (f.tgt.proj V).map f.im := by
  rw [← (Ob.epi_proj f.src U).im_comp (by simp), Arr.quotMap_proj h,
    Arr.im_comp]

theorem Arr.ker_quotMap (h : f.map U ≤ V) :
    (f.quotMap U V).ker = (f.src.proj U).map (f.comap V) := by
  rw [← Arr.ker_proj_comp rfl, ← Arr.quotMap_proj h, Arr.ker_comp (by simp)]
  apply Eq.symm
  apply Arr.Epi.map_comap (Ob.epi_proj ..)
  simpa using Arr.ker_le_full (f.quotMap U V)

theorem Arr.Epi.quotMap (e : f.Epi) (h : f.map U ≤ V) :
    (f.quotMap U V).Epi := by
  apply Arr.Epi.of_comp (f := f.src.proj U)
  rw [Arr.quotMap_proj h]
  exact (Ob.epi_proj ..).comp e (by simp)

theorem Arr.mono_quotMap (h : f.comap V = U) : (f.quotMap U V).Mono := by
  unfold Arr.Mono
  rw [Arr.ker_quotMap (by
    rw [Arr.map_le_iff_inf_le_comap, h]; exact inf_le_left), h,
    Ob.map_proj_self]

theorem Arr.Iso.quotMap_of_comap (i : f.Iso) (h : f.comap V = U) :
    (f.quotMap U V).Iso :=
  ⟨Arr.mono_quotMap h, i.epi.quotMap (by
    rw [Arr.map_le_iff_inf_le_comap, h]; exact inf_le_left)⟩

theorem Arr.Iso.quotMap (i : f.Iso) (hu : U ≤ f.src.full)
    (h : f.map U = V) : (f.quotMap U V).Iso :=
  i.quotMap_of_comap (by rw [← h]; exact Arr.Mono.comap_map i.mono hu)

end QuotMapAux

theorem Arr.ker_outOf (e : g.Epi) (s : f.src = g.src)
    (h : g.ker ≤ f.ker) : (f.outOf g).ker = g.map f.ker := by
  have k : (f.outOf g).ker ≤ g.tgt.full := by
    simpa using (f.outOf g).ker_le_full
  have a := e.map_comap k
  rw [← Arr.ker_comp (Arr.src_outOf f g).symm, Arr.outOf_comp e s h] at a
  exact a.symm

theorem Arr.im_outOf (e : g.Epi) (s : f.src = g.src)
    (h : g.ker ≤ f.ker) : (f.outOf g).im = f.im := by
  rw [← e.im_comp (Arr.src_outOf f g).symm, Arr.outOf_comp e s h]

theorem Arr.iso_outOf (a : f.Epi) (e : g.Epi) (s : f.src = g.src)
    (h : f.ker = g.ker) : (f.outOf g).Iso :=
  ⟨by rw [Arr.Mono, Arr.ker_outOf e s h.ge, h, Arr.map_ker],
   by rw [Arr.Epi, Arr.im_outOf e s h.ge, a.im, Arr.tgt_outOf]⟩

theorem Arr.comp_eq_zero_iff (mid : f.tgt = g.src) :
    g ⊚ f = f.src.zero g.tgt ↔ f.im ≤ g.ker := by
  rw [Arr.eq_zero_iff_im (f := g ⊚ f) (X := f.src) (Y := g.tgt) ⟨rfl, rfl⟩,
    Arr.im_comp,
    Arr.map_eq_bot_iff (by rw [← mid]; exact f.im_le_full)]

theorem Exact.comp (p : Exact f g) : g ⊚ f = f.src.zero g.tgt :=
  (Arr.comp_eq_zero_iff p.mid).mpr p.eq.le

theorem Arr.pair_zero_right (f : C.Arr) (X Y : C.Ob) :
    f.pair (X.zero Y) = f.tgt.inl Y ⊚ f := by
  refine Arr.ext rfl rfl ?_
  simp [Arr.pair_apply']

theorem Arr.pair_zero_left (Y : C.Ob) (h : f.src = X) :
    (X.zero Y).pair f = Y.inr f.tgt ⊚ f := by
  refine Arr.ext h.symm rfl ?_
  simp [Arr.pair_apply', h]

theorem Arr.copair_pair (ha : a.tgt = f.src) (hb : b.tgt = g.src) :
    f.copair g ⊚ a.pair b = f ⊚ a + g ⊚ b := by
  refine Arr.ext rfl rfl ?_
  intro x
  rw [Arr.comp_apply, Arr.copair_apply', Arr.pair_apply', ha, hb,
    Ob.fst_zip, Ob.snd_zip, Arr.apply_id (f := f) rfl,
    Arr.apply_id (f := g) rfl]
  rfl

/-! Tensor API (source `Cat/Tensor/{Basic,Exact,Rectangle,Wt,Plus}`,
`Cat/Structural/Defs`). -/

def Ob.plusMul [C.Tensor] (X Y Z : C.Ob) : C.Arr :=
  (X.fst Y * Z.id).pair (X.snd Y * Z.id)

def Ob.mulPlus [C.Tensor] (X Y Z : C.Ob) : C.Arr :=
  (X.id * Y.fst Z).pair (X.id * Y.snd Z)

section TensorAux
variable [C.Tensor]

theorem Ob.id_one : (1 : C.Ob).id = 1 := Tensor.id_one
theorem Ob.id_mul (X Y : C.Ob) : (X * Y).id = X.id * Y.id :=
  Tensor.id_mul ..

@[simp] theorem Arr.src_one : (1 : C.Arr).src = 1 := by
  rw [← Ob.id_one]; rfl
@[simp] theorem Arr.tgt_one : (1 : C.Arr).tgt = 1 := by
  rw [← Ob.id_one]; rfl
@[simp] theorem Arr.src_mul (f g : C.Arr) :
    (f * g).src = f.src * g.src := Tensor.src_mul ..
@[simp] theorem Arr.tgt_mul (f g : C.Arr) :
    (f * g).tgt = f.tgt * g.tgt := Tensor.tgt_mul ..

theorem Arr.Par.mul (hf : f.Par h) (hg : g.Par b) : (f * g).Par (h * b) := by
  simp [hf.src, hg.src, hf.tgt, hg.tgt]

theorem Arr.comp_mul_comp (e : g.tgt = f.src) (e' : b.tgt = a.src) :
    (f ⊚ g) * (a ⊚ b) = f * a ⊚ g * b :=
  Tensor.comp_mul_comp e e'

theorem Arr.mul_comp_mul (e : a.tgt = f.src) (e' : b.tgt = g.src) :
    (f * g) ⊚ (a * b) = (f ⊚ a) * (g ⊚ b) :=
  (Arr.comp_mul_comp e e').symm

theorem Arr.comp_mul_id (e : g.tgt = f.src) (X : C.Ob) :
    (f ⊚ g) * X.id = f * X.id ⊚ g * X.id := by
  rw [← Arr.comp_mul_comp (a := X.id) (b := X.id) e rfl,
    Arr.comp_id (f := X.id) (X := X) rfl]

theorem Arr.id_mul_comp (X : C.Ob) (e : g.tgt = f.src) :
    X.id * (f ⊚ g) = X.id * f ⊚ X.id * g := by
  rw [← Arr.comp_mul_comp (f := X.id) (g := X.id) rfl e,
    Arr.comp_id (f := X.id) (X := X) rfl]

theorem Arr.mul_eq_comp (f g : C.Arr) :
    f * g = f * g.tgt.id ⊚ f.src.id * g := by
  rw [← Arr.comp_mul_comp (f := f) (g := f.src.id) (a := g.tgt.id) (b := g)
      rfl rfl,
    Arr.comp_id (f := f) (X := f.src) rfl,
    Arr.id_comp (f := g) (X := g.tgt) rfl]

theorem Arr.mul_eq_comp' (f g : C.Arr) :
    f * g = f.tgt.id * g ⊚ f * g.src.id := by
  rw [← Arr.comp_mul_comp (f := f.tgt.id) (g := f) (a := g) (b := g.src.id)
      rfl rfl,
    Arr.id_comp (f := f) (X := f.tgt) rfl,
    Arr.comp_id (f := g) (X := g.src) rfl]

theorem Arr.cylinder_comm (f u : C.Arr) :
    f * u.tgt.id ⊚ f.src.id * u = f.tgt.id * u ⊚ f * u.src.id :=
  (Arr.mul_eq_comp ..).symm.trans (Arr.mul_eq_comp' ..)

theorem Ob.swap_on (X Y : C.Ob) : Arr.On (X.swap Y) (X * Y) (Y * X) :=
  Tensor.braid_on ..

@[simp] theorem Ob.src_swap (X Y : C.Ob) : (X.swap Y).src = X * Y :=
  (Ob.swap_on ..).src
@[simp] theorem Ob.tgt_swap (X Y : C.Ob) : (X.swap Y).tgt = Y * X :=
  (Ob.swap_on ..).tgt

@[simp] theorem Ob.swap_swap (X Y : C.Ob) :
    X.swap Y ⊚ Y.swap X = (Y * X).id :=
  Tensor.braid_braid ..

@[simp] theorem Ob.mono_swap (X Y : C.Ob) : (X.swap Y).Mono :=
  Arr.mono_of_left_inv (g := Y.swap X) (by rw [Ob.swap_swap, Ob.src_swap])
@[simp] theorem Ob.epi_swap (X Y : C.Ob) : (X.swap Y).Epi :=
  Arr.epi_of_right_inv (g := Y.swap X) (by rw [Ob.swap_swap, Ob.tgt_swap])
@[simp] theorem Ob.iso_swap (X Y : C.Ob) : (X.swap Y).Iso :=
  ⟨Ob.mono_swap .., Ob.epi_swap ..⟩

theorem Ob.enter_on [C.Tag] (X : C.Ob) (r : ℝ) :
    Arr.On (X.enter r) X (X.tag r) := Tag.enter_on X r
@[simp] theorem Ob.src_enter [C.Tag] (X : C.Ob) (r : ℝ) :
    (X.enter r).src = X := (Ob.enter_on X r).src
@[simp] theorem Ob.tgt_enter [C.Tag] (X : C.Ob) (r : ℝ) :
    (X.enter r).tgt = X.tag r := (Ob.enter_on X r).tgt
@[simp] theorem Ob.iso_enter [C.Tag] (X : C.Ob) (r : ℝ) :
    (X.enter r).Iso := Tag.enter_iso X r
@[simp] theorem Ob.mono_enter [C.Tag] (X : C.Ob) (r : ℝ) :
    (X.enter r).Mono := (Ob.iso_enter X r).mono
@[simp] theorem Ob.epi_enter [C.Tag] (X : C.Ob) (r : ℝ) :
    (X.enter r).Epi := (Ob.iso_enter X r).epi

theorem Ob.swap_nat (f g : C.Arr) :
    f.tgt.swap g.tgt ⊚ f * g = g * f ⊚ f.src.swap g.src :=
  Tensor.braid_nat ..

theorem Ob.swap_conj (f g : C.Arr) :
    f.tgt.swap g.tgt ⊚ f * g ⊚ g.src.swap f.src = g * f := by
  rw [← Arr.comp_assoc, Ob.swap_nat, Arr.comp_assoc, Ob.swap_swap,
    Arr.comp_id (Arr.src_mul ..)]

theorem Arr.add_mul_arr (p : f.Par g) (h : C.Arr) :
    (f + g) * h = f * h + g * h := Tensor.add_mul p h

theorem Ob.swap_nat_of_tgt (hf : f.tgt = X) (hg : g.tgt = Y) :
    X.swap Y ⊚ f * g = g * f ⊚ f.src.swap g.src := by
  rw [← hf, ← hg, Ob.swap_nat]

theorem Arr.mul_add_arr (h : C.Arr) (p : f.Par g) :
    h * (f + g) = h * f + h * g := by
  apply (Ob.mono_swap h.tgt f.tgt).cancel (by simp) (by simp)
  rw [Arr.comp_add _ ((Arr.Par.refl h).mul p), Ob.swap_nat h f,
    Ob.swap_nat_of_tgt (f := h) (g := g) rfl p.symm.tgt,
    Ob.swap_nat_of_tgt (f := h) (g := f + g) rfl (Arr.tgt_add f g),
    Arr.add_mul_arr p, Arr.add_comp (p.mul (Arr.Par.refl h)), Arr.src_add,
    p.src]

@[simp] theorem Arr.zero_mul_arr (X Y : C.Ob) (f : C.Arr) :
    X.zero Y * f = (X * f.src).zero (Y * f.tgt) := by
  have e := Arr.add_mul_arr (Arr.Par.refl (X.zero Y)) f
  rw [Arr.add_zero_arr] at e
  refine Arr.ext (by simp) (by simp) fun x => ?_
  have h := Arr.congr_apply e x
  rw [Arr.add_apply (Arr.Par.refl _)] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

@[simp] theorem Arr.mul_zero_arr (f : C.Arr) (X Y : C.Ob) :
    f * X.zero Y = (f.src * X).zero (f.tgt * Y) := by
  rw [← Ob.swap_conj, Arr.zero_mul_arr]
  simp

@[simp] theorem Arr.neg_mul_arr (f g : C.Arr) : -f * g = -(f * g) := by
  have p : f.Par (-f) := ⟨rfl, rfl⟩
  have e := Arr.add_mul_arr p g
  rw [Arr.add_neg_arr, Arr.zero_mul_arr] at e
  refine Arr.ext (by simp) (by simp) fun x => ?_
  have h := Arr.congr_apply e.symm x
  rw [Arr.add_apply (p.mul (Arr.Par.refl g)), Ob.zero_apply] at h
  exact add_left_cancel (h.trans (add_neg_cancel _).symm)

@[simp] theorem Arr.mul_neg_arr (f g : C.Arr) : f * -g = -(f * g) := by
  rw [← Ob.swap_conj, Arr.neg_mul_arr, Arr.neg_comp, Arr.comp_neg,
    Arr.src_neg, Arr.tgt_neg, Ob.swap_conj]

theorem Arr.Epi.mul_flip (e : (f * g).Epi) : (g * f).Epi := by
  rw [← Ob.swap_conj]
  exact (Ob.epi_swap f.tgt g.tgt).comp
    (e.comp (Ob.epi_swap g.src f.src) (by simp)) (by simp)

theorem Arr.Mono.mul_flip (m : (f * g).Mono) : (g * f).Mono := by
  rw [← Ob.swap_conj]
  exact (Ob.mono_swap f.tgt g.tgt).comp
    (m.comp (Ob.mono_swap g.src f.src) (by simp)) (by simp)

theorem Exact.of_epi_epi_mono (p : Exact f g)
    {u v w f' g' : C.Arr}
    (eu : u.Epi) (ev : v.Epi) (mw : w.Mono)
    (sf : v ⊚ f = f' ⊚ u) (sg : w ⊚ g = g' ⊚ v)
    (hu : u.tgt = f'.src) (hv : v.tgt = g'.src) (hw : g.tgt = w.src) :
    Exact f' g' := by
  refine ⟨?_, ?_⟩
  · simpa only [Arr.tgt_comp, hv] using congrArg Arr.tgt sf.symm
  rw [← eu.im_comp hu, ← sf, Arr.im_comp, p.eq, ← mw.ker_comp hw, sg,
    Arr.ker_comp hv, ev.map_comap (by rw [hv]; exact Arr.ker_le_full _)]

theorem Exact.mul_flip (p : Exact (f * a) (g * b))
    (e : f.tgt = g.src) (e' : a.tgt = b.src) :
    Exact (a * f) (b * g) :=
  p.of_epi_epi_mono (u := f.src.swap a.src) (v := f.tgt.swap a.tgt)
    (w := g.tgt.swap b.tgt) (f' := a * f) (g' := b * g)
    (Ob.epi_swap ..) (Ob.epi_swap ..) (Ob.mono_swap ..)
    (Ob.swap_nat f a) (by rw [Ob.swap_nat g b]; simp [e, e'])
    (by simp) (by simp [e, e']) (by simp)

theorem Ob.Flat.exact_mul_id (h : X.Flat) (p : Exact f g) :
    Exact (f * X.id) (g * X.id) := h p

theorem Ob.Flat.exact_id_mul (h : X.Flat) (p : Exact f g) :
    Exact (X.id * f) (X.id * g) :=
  (h p).mul_flip p.mid rfl

theorem Ob.Flat.mono_mul_id {X : C.Ob} (h : X.Flat) {f : C.Arr}
    (m : f.Mono) : (f * X.id).Mono := by
  have p : Exact ((0 : C.Ob).zero f.src) f := ⟨rfl, by rw [Ob.im_zero, m.ker]⟩
  rw [Arr.Mono, ← (h p).eq, Arr.zero_mul_arr, Ob.im_zero]

theorem Ob.Flat.epi_mul_id {X : C.Ob} (h : X.Flat) {f : C.Arr}
    (e : f.Epi) : (f * X.id).Epi := by
  have p : Exact f (f.tgt.zero 0) := ⟨rfl, by rw [Ob.ker_zero, e.im]⟩
  rw [Arr.Epi, (h p).eq, Arr.zero_mul_arr, Ob.ker_zero, show X.id.src = X from rfl,
    Arr.tgt_mul, show X.id.tgt = X from rfl]

theorem Ob.Flat.mono_id_mul {X : C.Ob} (h : X.Flat) {f : C.Arr}
    (m : f.Mono) : (X.id * f).Mono :=
  (h.mono_mul_id m).mul_flip

theorem Ob.Flat.epi_id_mul {X : C.Ob} (h : X.Flat) {f : C.Arr}
    (e : f.Epi) : (X.id * f).Epi :=
  (h.epi_mul_id e).mul_flip

theorem Arr.Iso.mul (hf : f.Iso) (hg : g.Iso) : (f * g).Iso := by
  constructor
  · apply Arr.mono_of_left_inv (g := f.inv * g.inv)
    rw [← Arr.comp_mul_comp (f := f.inv) (a := g.inv) (g := f) (b := g)
        (by simp) (by simp),
      hf.inv_comp, hg.inv_comp, Arr.src_mul, Ob.id_mul]
  · apply Arr.epi_of_right_inv (g := f.inv * g.inv)
    rw [← Arr.comp_mul_comp (f := f) (a := g) (g := f.inv) (b := g.inv)
        (by simp) (by simp),
      hf.comp_inv, hg.comp_inv, Arr.tgt_mul, Ob.id_mul]

@[simp] theorem Ob.src_plusMul (X Y Z : C.Ob) :
    (Ob.plusMul X Y Z).src = (X ⊞ Y) * Z := by simp [Ob.plusMul]
@[simp] theorem Ob.tgt_plusMul (X Y Z : C.Ob) :
    (Ob.plusMul X Y Z).tgt = X * Z ⊞ Y * Z := by simp [Ob.plusMul]
@[simp] theorem Ob.src_mulPlus (X Y Z : C.Ob) :
    (Ob.mulPlus X Y Z).src = X * (Y ⊞ Z) := by simp [Ob.mulPlus]
@[simp] theorem Ob.tgt_mulPlus (X Y Z : C.Ob) :
    (Ob.mulPlus X Y Z).tgt = X * Y ⊞ X * Z := by simp [Ob.mulPlus]

@[simp] theorem Ob.fst_plusMul (X Y Z : C.Ob) :
    (X * Z).fst (Y * Z) ⊚ Ob.plusMul X Y Z = X.fst Y * Z.id := by
  rw [Ob.plusMul,
    Arr.fst_comp_pair (f := X.fst Y * Z.id) (g := X.snd Y * Z.id)
      (X := X * Z) (Y := Y * Z) (by simp) (by simp)]

@[simp] theorem Ob.snd_plusMul (X Y Z : C.Ob) :
    (X * Z).snd (Y * Z) ⊚ Ob.plusMul X Y Z = X.snd Y * Z.id := by
  rw [Ob.plusMul,
    Arr.snd_comp_pair (f := X.fst Y * Z.id) (g := X.snd Y * Z.id)
      (X := X * Z) (Y := Y * Z) (by simp) (by simp) (by simp)]

@[simp] theorem Ob.plusMul_inl (X Y Z : C.Ob) :
    Ob.plusMul X Y Z ⊚ X.inl Y * Z.id = (X * Z).inl (Y * Z) := by
  rw [Ob.plusMul,
    Arr.pair_comp (f := X.fst Y * Z.id) (g := X.snd Y * Z.id)
      (a := X.inl Y * Z.id) (by simp),
    ← Arr.comp_mul_id (f := X.fst Y) (g := X.inl Y) (X := Z) (by simp),
    ← Arr.comp_mul_id (f := X.snd Y) (g := X.inl Y) (X := Z) (by simp),
    Ob.fst_inl, Ob.snd_inl, Arr.zero_mul_arr, ← Ob.id_mul]
  rw [Arr.pair_zero_right]
  exact Arr.comp_id (by simp)

@[simp] theorem Ob.plusMul_inr (X Y Z : C.Ob) :
    Ob.plusMul X Y Z ⊚ X.inr Y * Z.id = (X * Z).inr (Y * Z) := by
  rw [Ob.plusMul,
    Arr.pair_comp (f := X.fst Y * Z.id) (g := X.snd Y * Z.id)
      (a := X.inr Y * Z.id) (by simp),
    ← Arr.comp_mul_id (f := X.fst Y) (g := X.inr Y) (X := Z) (by simp),
    ← Arr.comp_mul_id (f := X.snd Y) (g := X.inr Y) (X := Z) (by simp),
    Ob.fst_inr, Ob.snd_inr, Arr.zero_mul_arr, ← Ob.id_mul]
  simp only [Ob.src_id, Ob.tgt_id]
  rw [Arr.pair_zero_left (X := Y * Z) (Y := X * Z) (f := (Y * Z).id) rfl]
  exact Arr.comp_id (by simp)

theorem Ob.plusMul_copair (X Y Z : C.Ob) :
    Ob.plusMul X Y Z ⊚ (X.inl Y * Z.id).copair (X.inr Y * Z.id) =
      (X * Z ⊞ Y * Z).id := by
  rw [Arr.comp_copair (f := X.inl Y * Z.id) (g := X.inr Y * Z.id) _
      (by simp),
    Ob.plusMul_inl, Ob.plusMul_inr, Arr.copair_inl_inr]

theorem Ob.copair_plusMul (X Y Z : C.Ob) :
    (X.inl Y * Z.id).copair (X.inr Y * Z.id) ⊚ Ob.plusMul X Y Z =
      ((X ⊞ Y) * Z).id := by
  rw [Ob.plusMul,
    Arr.copair_pair (f := X.inl Y * Z.id) (g := X.inr Y * Z.id)
      (a := X.fst Y * Z.id) (b := X.snd Y * Z.id) (by simp) (by simp),
    ← Arr.comp_mul_id (f := X.inl Y) (g := X.fst Y) (X := Z) (by simp),
    ← Arr.comp_mul_id (f := X.inr Y) (g := X.snd Y) (X := Z) (by simp),
    ← Arr.add_mul_arr (f := X.inl Y ⊚ X.fst Y) (g := X.inr Y ⊚ X.snd Y)
      (h := Z.id) ⟨by simp, by simp⟩,
    Arr.inl_fst_add_inr_snd, ← Ob.id_mul]

@[simp] theorem Ob.mono_plusMul (X Y Z : C.Ob) : (Ob.plusMul X Y Z).Mono :=
  Arr.mono_of_left_inv ((Ob.copair_plusMul ..).trans (by rw [Ob.src_plusMul]))
@[simp] theorem Ob.epi_plusMul (X Y Z : C.Ob) : (Ob.plusMul X Y Z).Epi :=
  Arr.epi_of_right_inv ((Ob.plusMul_copair ..).trans (by rw [Ob.tgt_plusMul]))
@[simp] theorem Ob.iso_plusMul (X Y Z : C.Ob) : (Ob.plusMul X Y Z).Iso :=
  ⟨Ob.mono_plusMul .., Ob.epi_plusMul ..⟩

theorem Ob.plusMul_pair (nf : f.tgt = X) (ng : g.tgt = Y) {h : C.Arr}
    (nh : h.tgt = Z) (s : f.src = g.src) :
    Ob.plusMul X Y Z ⊚ (f.pair g) * h = (f * h).pair (g * h) := by
  rw [Ob.plusMul,
    Arr.pair_comp (f := X.fst Y * Z.id) (g := X.snd Y * Z.id)
      (a := (f.pair g) * h) (by simp),
    ← Arr.comp_mul_comp (f := X.fst Y) (a := Z.id) (g := f.pair g) (b := h)
      (by simp [nf, ng]) nh,
    ← Arr.comp_mul_comp (f := X.snd Y) (a := Z.id) (g := f.pair g) (b := h)
      (by simp [nf, ng]) nh,
    Arr.fst_comp_pair nf ng, Arr.snd_comp_pair nf ng s, Arr.id_comp nh]

theorem Ob.copair_mul (nf : f.src = X) (ng : g.src = Y) {h : C.Arr}
    (nh : h.src = Z) (t : f.tgt = g.tgt) :
    (f.copair g) * h = (f * h).copair (g * h) ⊚ Ob.plusMul X Y Z := by
  rw [Ob.plusMul,
    Arr.copair_pair (f := f * h) (g := g * h) (a := X.fst Y * Z.id)
      (b := X.snd Y * Z.id) (by simp [nf, nh]) (by simp [ng, nh]),
    ← Arr.comp_mul_comp (f := f) (a := h) (g := X.fst Y) (b := Z.id)
      nf.symm nh.symm,
    ← Arr.comp_mul_comp (f := g) (a := h) (g := X.snd Y) (b := Z.id)
      ng.symm nh.symm,
    Arr.comp_id nh,
    ← Arr.add_mul_arr (f := f ⊚ X.fst Y) (g := g ⊚ X.snd Y) (h := h)
      ⟨by simp, by simp [t]⟩,
    ← nf, ← ng]
  rfl

@[simp] theorem Ob.mulPlus_inl (X Y Z : C.Ob) :
    Ob.mulPlus X Y Z ⊚ X.id * Y.inl Z = (X * Y).inl (X * Z) := by
  rw [Ob.mulPlus,
    Arr.pair_comp (f := X.id * Y.fst Z) (g := X.id * Y.snd Z)
      (a := X.id * Y.inl Z) (by simp),
    ← Arr.comp_mul_comp (f := X.id) (a := Y.fst Z) (g := X.id)
      (b := Y.inl Z) rfl (by simp),
    ← Arr.comp_mul_comp (f := X.id) (a := Y.snd Z) (g := X.id)
      (b := Y.inl Z) rfl (by simp),
    Ob.fst_inl, Ob.snd_inl, Arr.mul_zero_arr,
    Arr.comp_id (f := X.id) (X := X) rfl, ← Ob.id_mul]
  rw [Arr.pair_zero_right]
  exact Arr.comp_id (by simp)

@[simp] theorem Ob.mulPlus_inr (X Y Z : C.Ob) :
    Ob.mulPlus X Y Z ⊚ X.id * Y.inr Z = (X * Y).inr (X * Z) := by
  rw [Ob.mulPlus,
    Arr.pair_comp (f := X.id * Y.fst Z) (g := X.id * Y.snd Z)
      (a := X.id * Y.inr Z) (by simp),
    ← Arr.comp_mul_comp (f := X.id) (a := Y.fst Z) (g := X.id)
      (b := Y.inr Z) rfl (by simp),
    ← Arr.comp_mul_comp (f := X.id) (a := Y.snd Z) (g := X.id)
      (b := Y.inr Z) rfl (by simp),
    Ob.fst_inr, Ob.snd_inr, Arr.mul_zero_arr,
    Arr.comp_id (f := X.id) (X := X) rfl, ← Ob.id_mul]
  simp only [Ob.src_id, Ob.tgt_id]
  rw [Arr.pair_zero_left (X := X * Z) (Y := X * Y) (f := (X * Z).id) rfl]
  exact Arr.comp_id (by simp)

theorem Ob.mulPlus_copair (X Y Z : C.Ob) :
    Ob.mulPlus X Y Z ⊚ (X.id * Y.inl Z).copair (X.id * Y.inr Z) =
      (X * Y ⊞ X * Z).id := by
  rw [Arr.comp_copair (f := X.id * Y.inl Z) (g := X.id * Y.inr Z) _
      (by simp),
    Ob.mulPlus_inl, Ob.mulPlus_inr, Arr.copair_inl_inr]

theorem Ob.copair_mulPlus (X Y Z : C.Ob) :
    (X.id * Y.inl Z).copair (X.id * Y.inr Z) ⊚ Ob.mulPlus X Y Z =
      (X * (Y ⊞ Z)).id := by
  rw [Ob.mulPlus,
    Arr.copair_pair (f := X.id * Y.inl Z) (g := X.id * Y.inr Z)
      (a := X.id * Y.fst Z) (b := X.id * Y.snd Z) (by simp) (by simp),
    ← Arr.id_mul_comp (X := X) (f := Y.inl Z) (g := Y.fst Z) (by simp),
    ← Arr.id_mul_comp (X := X) (f := Y.inr Z) (g := Y.snd Z) (by simp),
    ← Arr.mul_add_arr (h := X.id) (f := Y.inl Z ⊚ Y.fst Z)
      (g := Y.inr Z ⊚ Y.snd Z) ⟨by simp, by simp⟩,
    Arr.inl_fst_add_inr_snd, ← Ob.id_mul]

@[simp] theorem Ob.mono_mulPlus (X Y Z : C.Ob) : (Ob.mulPlus X Y Z).Mono :=
  Arr.mono_of_left_inv ((Ob.copair_mulPlus ..).trans (by rw [Ob.src_mulPlus]))
@[simp] theorem Ob.epi_mulPlus (X Y Z : C.Ob) : (Ob.mulPlus X Y Z).Epi :=
  Arr.epi_of_right_inv ((Ob.mulPlus_copair ..).trans (by rw [Ob.tgt_mulPlus]))
@[simp] theorem Ob.iso_mulPlus (X Y Z : C.Ob) : (Ob.mulPlus X Y Z).Iso :=
  ⟨Ob.mono_mulPlus .., Ob.epi_mulPlus ..⟩

theorem Ob.mulPlus_pair (nf : f.tgt = Y) (ng : g.tgt = Z) {h : C.Arr}
    (nh : h.tgt = X) (s : f.src = g.src) :
    Ob.mulPlus X Y Z ⊚ h * (f.pair g) = (h * f).pair (h * g) := by
  rw [Ob.mulPlus,
    Arr.pair_comp (f := X.id * Y.fst Z) (g := X.id * Y.snd Z)
      (a := h * (f.pair g)) (by simp),
    ← Arr.comp_mul_comp (f := X.id) (a := Y.fst Z) (g := h)
      (b := f.pair g) nh (by simp [nf, ng]),
    ← Arr.comp_mul_comp (f := X.id) (a := Y.snd Z) (g := h)
      (b := f.pair g) nh (by simp [nf, ng]),
    Arr.fst_comp_pair nf ng, Arr.snd_comp_pair nf ng s, Arr.id_comp nh]

theorem Ob.mulPlus_nat (h f g : C.Arr) :
    Ob.mulPlus h.tgt f.tgt g.tgt ⊚ h * (f ⊞ g) =
      (h * f ⊞ h * g) ⊚ Ob.mulPlus h.src f.src g.src := by
  show Ob.mulPlus h.tgt f.tgt g.tgt ⊚
      h * ((f ⊚ f.src.fst g.src).pair (g ⊚ f.src.snd g.src)) = _
  rw [Ob.mulPlus_pair (by simp) (by simp) rfl (by simp),
    show (h * f ⊞ h * g) ⊚ Ob.mulPlus h.src f.src g.src =
        (h * (f ⊚ f.src.fst g.src)).pair (h * (g ⊚ f.src.snd g.src)) from by
      rw [Ob.mulPlus,
        Arr.plus_pair (by simp) (by simp),
        ← Arr.comp_mul_comp (f := h) (a := f) (g := h.src.id)
          (b := f.src.fst g.src) rfl (by simp),
        ← Arr.comp_mul_comp (f := h) (a := g) (g := h.src.id)
          (b := f.src.snd g.src) rfl (by simp),
        Arr.comp_id (f := h) (X := h.src) rfl]]

theorem Ob.mulPlus_nat_on {X' Y' Z' : C.Ob} {h : C.Arr}
    (nf : Arr.On f X X') (ng : Arr.On g Y Y') (nh : Arr.On h Z Z') :
    Ob.mulPlus Z' X' Y' ⊚ h * (f ⊞ g) =
      (h * f ⊞ h * g) ⊚ Ob.mulPlus Z X Y := by
  rw [← nf.tgt, ← ng.tgt, ← nh.tgt, Ob.mulPlus_nat, nf.src, ng.src,
    nh.src]

end TensorAux

section RectangleAux
variable [C.Tensor] [C.Rectangle]

theorem Ob.full_mul (X Y : C.Ob) : (X * Y).full = X.full * Y.full :=
  Rectangle.full_mul X Y

theorem Ob.full_one : (1 : C.Ob).full = 1 := Rectangle.full_one

theorem Ob.map_swap_mul {U V : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    (X.swap Y).map (U * V) = V * U :=
  Rectangle.map_swap hu hv

@[simp] theorem Cut.bot_mul_cut (U : C.Cut) : ⊥ * U = ⊥ :=
  Rectangle.bot_mul _
@[simp] theorem Cut.mul_bot_cut (U : C.Cut) : U * ⊥ = ⊥ :=
  Rectangle.mul_bot _

theorem Cut.sup_mul_cut (U V W : C.Cut) :
    (U ⊔ V) * W = U * W ⊔ V * W := Rectangle.sup_mul ..
theorem Cut.mul_sup_cut (U V W : C.Cut) :
    U * (V ⊔ W) = U * V ⊔ U * W := Rectangle.mul_sup ..

instance : MulLeftMono C.Cut :=
  ⟨fun U _ _ h => sup_eq_right.mp ((Cut.mul_sup_cut U _ _).symm.trans
    (congrArg (U * ·) (sup_of_le_right h)))⟩

instance : MulRightMono C.Cut :=
  ⟨fun W _ _ h => sup_eq_right.mp ((Cut.sup_mul_cut _ _ W).symm.trans
    (congrArg (· * W) (sup_of_le_right h)))⟩

theorem Cut.mul_le_full {U V : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    U * V ≤ (X * Y).full := by
  rw [Ob.full_mul]
  exact mul_le_mul' hu hv

theorem Arr.map_mul_cut (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    (f * g).map (U * V) = f.map U * g.map V :=
  Rectangle.map_mul hu hv

theorem Arr.map_mul_id (hu : U ≤ f.src.full) (hv : V ≤ Y.full) :
    (f * Y.id).map (U * V) = f.map U * V := by
  rw [Arr.map_mul_cut hu hv, Ob.map_id, inf_of_le_left hv]

theorem Arr.map_id_mul (hu : U ≤ X.full) (hv : V ≤ g.src.full) :
    (X.id * g).map (U * V) = U * g.map V := by
  rw [Arr.map_mul_cut hu hv, Ob.map_id, inf_of_le_left hu]

theorem Arr.im_mul (f g : C.Arr) : (f * g).im = f.im * g.im := by
  rw [Arr.im, Arr.src_mul, Ob.full_mul, Arr.map_mul_cut le_rfl le_rfl,
    Arr.map_full rfl, Arr.map_full rfl]

theorem Arr.mul_le_comap_mul (f g : C.Arr) (U V : C.Cut) :
    f.comap U * g.comap V ≤ (f * g).comap (U * V) := by
  rw [← Arr.map_le_iff_le_comap (by
      rw [Arr.src_mul]; exact Cut.mul_le_full (Arr.comap_le_full ..) (Arr.comap_le_full ..)),
    Arr.map_mul_cut (Arr.comap_le_full ..) (Arr.comap_le_full ..),
    Arr.map_comap, Arr.map_comap]
  exact mul_le_mul' inf_le_right inf_le_right

theorem Ob.comap_swap (X Y : C.Ob) (U : C.Cut) :
    (X.swap Y).comap U = (Y.swap X).map U := by
  apply ((Ob.mono_swap X Y).map_inj (Arr.comap_le_full ..)
    ((Arr.map_le_full ..).trans (by simp))).mp
  rw [Arr.map_comap, ← Arr.map_comp, Ob.swap_swap, Ob.map_id,
    (Ob.epi_swap ..).im, Ob.tgt_swap, inf_comm]

theorem Arr.swap_map_comap_mul (f g : C.Arr) (U : C.Cut) :
    (f.src.swap g.src).map ((f * g).comap U) =
      (g * f).comap ((f.tgt.swap g.tgt).map U) := by
  rw [← Ob.comap_swap, ← Ob.comap_swap, ← Arr.comap_comp (by simp),
    ← Arr.comap_comp (by simp), Ob.swap_nat g f]

theorem Arr.swap_map_ker_mul (f g : C.Arr) :
    (f.src.swap g.src).map (f * g).ker = (g * f).ker := by
  rw [Arr.ker, Arr.swap_map_comap_mul, Arr.map_bot, Arr.comap_bot]

theorem Arr.map_id_mul_full (g : C.Arr) (hu : U ≤ X.full) :
    (X.id * g).map (U * g.src.full) = U * g.im := by
  rw [Arr.map_id_mul hu le_rfl, Arr.map_full rfl]

end RectangleAux

section RightExactAux
variable [C.Tensor] [C.Rectangle] [C.Reg] [C.RightExact]

theorem Arr.Epi.mul_id (e : f.Epi) (X : C.Ob) : (f * X.id).Epi :=
  RightExact.epi X e

theorem Arr.Epi.id_mul (e : f.Epi) (X : C.Ob) : (X.id * f).Epi :=
  (e.mul_id X).mul_flip

theorem Exact.mul_id_of_epi (p : Exact f g) (e : g.Epi) (X : C.Ob) :
    Exact (f * X.id) (g * X.id) :=
  RightExact.exact X p e

theorem Exact.id_mul_of_epi (p : Exact f g) (e : g.Epi) (X : C.Ob) :
    Exact (X.id * f) (X.id * g) :=
  (p.mul_id_of_epi e X).mul_flip p.mid rfl

theorem Arr.Epi.ker_mul_id (e : f.Epi) (X : C.Ob) :
    (f * X.id).ker = f.ker * X.full := by
  have p : Exact (f.src.incl f.ker) f :=
    ⟨Ob.tgt_incl .., Ob.im_incl f.ker_le_full⟩
  rw [← (p.mul_id_of_epi e X).eq, Arr.im_mul, p.eq, Ob.im_id]

theorem Arr.Epi.ker_id_mul (e : f.Epi) (X : C.Ob) :
    (X.id * f).ker = X.full * f.ker := by
  rw [← Arr.swap_map_ker_mul, e.ker_mul_id, show X.id.src = X from rfl,
    Ob.map_swap_mul f.ker_le_full le_rfl]

theorem Arr.Epi.exchange_ker {g : C.Arr} (e : g.Epi) (s : g.tgt.Flat)
    (hv : V ≤ Y.full) :
    g.ker * Y.full ⊓ g.src.full * V = g.ker * V := by
  obtain ⟨i, m, t, rfl⟩ : ∃ i : C.Arr, i.Mono ∧ i.tgt = Y ∧ i.im = V :=
    ⟨_, Ob.mono_incl Y V, Ob.tgt_incl .., Ob.im_incl hv⟩
  have h : g.src.full * i.im = (g.src.id * i).im := by
    rw [Arr.im_mul, Ob.im_id]
  rw [← t, ← e.ker_mul_id, h, inf_comm, ← Arr.map_comap,
    ← Arr.ker_comp (by simp), Arr.cylinder_comm g i,
    (s.mono_id_mul m).ker_comp (by simp), e.ker_mul_id,
    Arr.map_id_mul_full i (Arr.ker_le_full g)]

end RightExactAux

section FlatRectAux
variable [C.Tensor] [C.Rectangle] [C.Reg]

theorem Arr.comap_im_via_ker (t : f.tgt = g.tgt) :
    f.comap g.im = (f.src.fst g.src).map (f.copair g).ker := by
  ext x
  rw [Arr.mem_comap, Arr.mem_map]
  constructor
  · rintro ⟨hx, hy⟩
    obtain ⟨y, _, e⟩ := Arr.mem_im.mp hy
    refine ⟨Ob.zip f.src g.src x (-y), Arr.mem_ker.mpr ⟨Ob.zip_mem .., ?_⟩, ?_⟩
    · rw [Arr.copair_zip rfl rfl t, map_neg, e, add_neg_cancel]
    · rw [Ob.fst_zip, Ob.id_apply hx]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨Ob.fst_mem .., ?_⟩
    obtain ⟨_, e⟩ := Arr.mem_ker.mp hz
    rw [Arr.copair_apply t, add_eq_zero_iff_eq_neg] at e
    rw [e]
    exact Cut.neg_mem _ (Arr.apply_mem_im ..)

theorem Ob.Flat.ker_mul_id (s : Y.Flat) (f : C.Arr) :
    (f * Y.id).ker = f.ker * Y.full := by
  have p : Exact (f.src.incl f.ker) f :=
    ⟨Ob.tgt_incl .., Ob.im_incl f.ker_le_full⟩
  rw [← (s p).eq, Arr.im_mul, p.eq, Ob.im_id]

theorem Ob.Flat.ker_id_mul (s : X.Flat) (f : C.Arr) :
    (X.id * f).ker = X.full * f.ker := by
  rw [← Arr.swap_map_ker_mul, s.ker_mul_id, show X.id.src = X from rfl,
    Ob.map_swap_mul f.ker_le_full le_rfl]

theorem Ob.Flat.comap_mul_id (s : Y.Flat) (hu : U ≤ f.tgt.full) :
    (f * Y.id).comap (U * Y.full) = f.comap U * Y.full := by
  obtain ⟨g, t, rfl⟩ : ∃ g : C.Arr, g.tgt = f.tgt ∧ g.im = U :=
    ⟨_, Ob.tgt_incl .., Ob.im_incl hu⟩
  have h : g.im * Y.full = (g * Y.id).im := by rw [Arr.im_mul, Ob.im_id]
  rw [h, Arr.comap_im_via_ker t.symm,
    ← Arr.map_mul_id (f := f.src.fst g.src) (U := (f.copair g).ker)
      (V := Y.full) (Y := Y) (Arr.ker_le_full _) le_rfl,
    ← s.ker_mul_id,
    Ob.copair_mul (f := f) (g := g) (h := Y.id) (X := f.src) (Y := g.src)
      (Z := Y) rfl rfl rfl t.symm,
    show (f.src.fst g.src) * Y.id =
        (f.src * Y).fst (g.src * Y) ⊚ Ob.plusMul f.src g.src Y from
      (Ob.fst_plusMul ..).symm,
    Arr.map_comp, Arr.ker_comp (by simp),
    (Ob.epi_plusMul ..).map_comap (by
      simpa only [Ob.tgt_plusMul, Arr.src_copair, Arr.src_mul,
        Ob.src_id] using Arr.ker_le_full ((f * Y.id).copair (g * Y.id))),
    Arr.comap_im_via_ker (by simp [t])]
  rw [Arr.src_mul, Arr.src_mul, Ob.src_id]

theorem Ob.Flat.comap_id_mul (s : X.Flat) (hu : U ≤ f.tgt.full) :
    (X.id * f).comap (X.full * U) = X.full * f.comap U := by
  apply ((Ob.mono_swap X f.src).map_inj
    (U := (X.id * f).comap (X.full * U)) (V := X.full * f.comap U)
    (by simpa using Arr.comap_le_full (X.id * f) (X.full * U))
    (by rw [Ob.src_swap, Ob.full_mul]
        exact mul_le_mul' le_rfl (Arr.comap_le_full f U))).mp
  rw [show (X.swap f.src).map ((X.id * f).comap (X.full * U)) =
        (X.id.src.swap f.src).map ((X.id * f).comap (X.full * U)) from rfl,
    Arr.swap_map_comap_mul, show X.id.tgt = X from rfl,
    Ob.map_swap_mul le_rfl hu, s.comap_mul_id hu,
    Ob.map_swap_mul le_rfl (Arr.comap_le_full ..)]

theorem Ob.Flat.inf_mul_full (s : Y.Flat) (hu : U ≤ X.full)
    (hv : V ≤ X.full) :
    (U ⊓ V) * Y.full = U * Y.full ⊓ V * Y.full := by
  obtain ⟨f, t, rfl⟩ : ∃ f : C.Arr, f.tgt = X ∧ f.im = U :=
    ⟨_, Ob.tgt_incl .., Ob.im_incl hu⟩
  rw [← Arr.map_comap,
    ← Arr.map_mul_id (f := f) (U := f.comap V) (V := Y.full) (Y := Y)
      (Arr.comap_le_full ..) le_rfl,
    ← s.comap_mul_id (f := f) (U := V) (Y := Y) (by rw [t]; exact hv),
    Arr.map_comap, Arr.im_mul, Ob.im_id]

theorem Arr.inf_mul_im {g : C.Arr} (s : g.src.Flat)
    (m : (X.id * g).Mono) (hu : U ≤ X.full) (hv : V ≤ X.full) :
    (U ⊓ V) * g.im = U * g.im ⊓ V * g.im := by
  rw [← Arr.map_id_mul_full g (inf_le_left.trans hu),
    s.inf_mul_full hu hv, Arr.Mono.map_inf m, Arr.map_id_mul_full g hu,
    Arr.map_id_mul_full g hv]

end FlatRectAux

/-! Total-map API (source `Cat/Maps/{Basic,Link,Total,TotalTensor}`).
`Map.addator` is defined here (not in seed, like `zip`/`pick`). -/

section MapAux
variable {D : Sheet} (F : C.Map D) {X Y : C.Ob} {f g : C.Arr}

attribute [simp] Map.src_arr Map.tgt_arr Map.dom_zero

theorem Map.arr_id (d : F.Dom X) : F.arr X.id = (F.ob X).id :=
  F.arr_id' X d

theorem Map.arr_add (p : f.Par g) (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.arr (f + g) = F.arr f + F.arr g := F.arr_add' f g p d e

theorem Map.arr_comp (m : f.tgt = g.src)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    F.arr (g ⊚ f) = F.arr g ⊚ F.arr f := F.arr_comp' g f m d e k

theorem Map.arr_par (h : f.Par g) : (F.arr f).Par (F.arr g) := by
  simp [h.src, h.tgt]

theorem Map.arr_zero (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.zero Y) = (F.ob X).zero (F.ob Y) := by
  refine Arr.ext (by simp) (by simp) (fun x => ?_)
  have h := Arr.congr_apply (F.arr_add (Arr.Par.refl (X.zero Y)) d e) x
  rw [Arr.add_zero_arr, Arr.add_apply (Arr.Par.refl _)] at h
  simpa using h.symm

theorem Map.arr_neg (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.arr (-f) = -F.arr f := by
  refine Arr.ext (by simp) (by simp) (fun x => ?_)
  have p : f.Par (-f) := ⟨rfl, rfl⟩
  have h := Arr.congr_apply (F.arr_add p d e) x
  rw [Arr.add_neg_arr, Map.arr_zero F d e, Ob.zero_apply,
    Arr.add_apply (F.arr_par p)] at h
  rw [Arr.neg_apply]
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem Map.arr_sub (p : f.Par g) (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.arr (f - g) = F.arr f - F.arr g := by
  change F.arr (f + -g) = F.arr f + -F.arr g
  rw [F.arr_add (by simp [p.src, p.tgt]) d e,
    F.arr_neg (p.src ▸ d) (p.tgt ▸ e)]

theorem Map.iso_arr (i : f.Iso) (d : F.Dom f.src) : (F.arr f).Iso := by
  have e := F.dom_iso i d
  refine ⟨Arr.mono_of_left_inv (g := F.arr f.inv) ?_,
    Arr.epi_of_right_inv (g := F.arr f.inv) ?_⟩
  · rw [← F.arr_comp, i.inv_comp, F.arr_id d, F.src_arr] <;> simp [d, e]
  · rw [← F.arr_comp, i.comp_inv, F.arr_id e, F.tgt_arr] <;> simp [d, e]

theorem Map.arr_inv (i : f.Iso) (d : F.Dom f.src) :
    F.arr f.inv = (F.arr f).inv := by
  have e := F.dom_iso i d
  refine ((F.iso_arr i d).inv_eq_of_left (by simp) ?_).symm
  rw [← F.arr_comp, i.inv_comp, F.arr_id d, F.src_arr] <;> simp [d, e]

/-- Direct sum comparison isomorphism. -/
def Map.addator (X Y : C.Ob) : D.Arr :=
  (F.arr (X.fst Y)).pair (F.arr (X.snd Y))

@[simp] theorem Map.src_addator (X Y : C.Ob) :
    (F.addator X Y).src = F.ob (X ⊞ Y) := by simp [Map.addator]
@[simp] theorem Map.tgt_addator (X Y : C.Ob) :
    (F.addator X Y).tgt = F.ob X ⊞ F.ob Y := by simp [Map.addator]
@[simp] theorem Map.fst_addator (X Y : C.Ob) :
    (F.ob X).fst (F.ob Y) ⊚ F.addator X Y = F.arr (X.fst Y) := by
  rw [Map.addator,
    Arr.fst_comp_pair (f := F.arr (X.fst Y)) (g := F.arr (X.snd Y))
      (X := F.ob X) (Y := F.ob Y) (by simp) (by simp)]
@[simp] theorem Map.snd_addator (X Y : C.Ob) :
    (F.ob X).snd (F.ob Y) ⊚ F.addator X Y = F.arr (X.snd Y) := by
  rw [Map.addator,
    Arr.snd_comp_pair (f := F.arr (X.fst Y)) (g := F.arr (X.snd Y))
      (X := F.ob X) (Y := F.ob Y) (by simp) (by simp) (by simp)]

theorem Map.addator_inl (d : F.Dom X) (e : F.Dom Y) :
    F.addator X Y ⊚ F.arr (X.inl Y) = (F.ob X).inl (F.ob Y) := by
  refine Arr.tgt_plus_ext (X := F.ob X) (Y := F.ob Y) (by simp) rfl ?_ ?_
  · rw [← Arr.comp_assoc, Map.fst_addator,
      ← F.arr_comp (by simp) d (F.dom_plus d e) d, Ob.fst_inl,
      F.arr_id d, Ob.fst_inl]
  · rw [← Arr.comp_assoc, Map.snd_addator,
      ← F.arr_comp (by simp) d (F.dom_plus d e) e, Ob.snd_inl,
      Map.arr_zero F d e, Ob.snd_inl]

theorem Map.addator_inr (d : F.Dom X) (e : F.Dom Y) :
    F.addator X Y ⊚ F.arr (X.inr Y) = (F.ob X).inr (F.ob Y) := by
  refine Arr.tgt_plus_ext (X := F.ob X) (Y := F.ob Y) (by simp) rfl ?_ ?_
  · rw [← Arr.comp_assoc, Map.fst_addator,
      ← F.arr_comp (by simp) e (F.dom_plus d e) d, Ob.fst_inr,
      Map.arr_zero F e d, Ob.fst_inr]
  · rw [← Arr.comp_assoc, Map.snd_addator,
      ← F.arr_comp (by simp) e (F.dom_plus d e) e, Ob.snd_inr,
      F.arr_id e, Ob.snd_inr]

theorem Map.iso_addator (d : F.Dom X) (e : F.Dom Y) :
    (F.addator X Y).Iso := by
  let a := (F.arr (X.inl Y)).copair (F.arr (X.inr Y))
  refine ⟨Arr.mono_of_left_inv (g := a) ?_,
    Arr.epi_of_right_inv (g := a) ?_⟩
  · rw [Map.src_addator]
    show a ⊚ F.addator X Y = (F.ob (X ⊞ Y)).id
    unfold a Map.addator
    rw [Arr.copair_pair (by simp) (by simp),
      ← F.arr_comp (by simp) (F.dom_plus d e) d (F.dom_plus d e),
      ← F.arr_comp (by simp) (F.dom_plus d e) e (F.dom_plus d e),
      ← F.arr_add (by simp) (F.dom_plus d e) (F.dom_plus d e),
      Arr.inl_fst_add_inr_snd, F.arr_id (F.dom_plus d e)]
  · rw [Map.tgt_addator]
    show F.addator X Y ⊚ a = (F.ob X ⊞ F.ob Y).id
    unfold a
    rw [Arr.comp_copair _ (by simp), Map.addator_inl F d e,
      Map.addator_inr F d e, Arr.copair_inl_inr]

theorem Map.addator_pair (h : f.src = g.src)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    F.addator f.tgt g.tgt ⊚ F.arr (f.pair g) =
      (F.arr f).pair (F.arr g) := by
  refine Arr.tgt_plus_ext (X := F.ob f.tgt) (Y := F.ob g.tgt) (by simp) (by simp) ?_ ?_
  · rw [← Arr.comp_assoc, Map.fst_addator,
      ← F.arr_comp (f := f.pair g) (g := f.tgt.fst g.tgt) (by simp) d
        (F.dom_plus e k) e,
      Arr.fst_comp_pair rfl rfl, Arr.fst_comp_pair (by simp) (by simp)]
  · rw [← Arr.comp_assoc, Map.snd_addator,
      ← F.arr_comp (f := f.pair g) (g := f.tgt.snd g.tgt) (by simp) d
        (F.dom_plus e k) k,
      Arr.snd_comp_pair rfl rfl h, Arr.snd_comp_pair (by simp) (by simp) (by simp [h])]

section StrictAddAux
variable [F.StrictAdd]

theorem Map.arr_fst (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.fst Y) = (F.ob X).fst (F.ob Y) :=
  Map.StrictAdd.fst (F := F) X Y d e
theorem Map.arr_snd (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.snd Y) = (F.ob X).snd (F.ob Y) :=
  Map.StrictAdd.snd (F := F) X Y d e

theorem Map.addator_eq_id (d : F.Dom X) (e : F.Dom Y) :
    F.addator X Y = (F.ob X ⊞ F.ob Y).id := by
  rw [Map.addator, Map.arr_fst F d e, Map.arr_snd F d e,
    Arr.pair_fst_snd_id]

theorem Map.ob_plus (d : F.Dom X) (e : F.Dom Y) :
    F.ob (X ⊞ Y) = F.ob X ⊞ F.ob Y := by
  simpa using congrArg Arr.src (Map.arr_fst F d e)

theorem Map.arr_inl (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.inl Y) = (F.ob X).inl (F.ob Y) := by
  simpa [Map.addator_eq_id F d e, Map.ob_plus F d e] using
    Map.addator_inl F d e

theorem Map.arr_inr (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.inr Y) = (F.ob X).inr (F.ob Y) := by
  simpa [Map.addator_eq_id F d e, Map.ob_plus F d e] using
    Map.addator_inr F d e

theorem Map.arr_pair (h : f.src = g.src)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    F.arr (f.pair g) = (F.arr f).pair (F.arr g) := by
  rw [← Map.addator_pair F h d e k, Map.addator_eq_id F e k,
    Arr.id_comp (by simp [Map.ob_plus F e k])]

end StrictAddAux
end MapAux

end AuxCat

namespace Ob

@[simp] theorem full_zero : (0 : C.Ob).full = ⊥ :=
  Cut.sg_injective C.fiber_zero

theorem full_eq_bot [C.Ab] [C.StrictZero] :
    X.full = ⊥ ↔ X = 0 :=
  ⟨StrictZero.eq_zero _, fun h => h ▸ full_zero⟩

end Ob

namespace Cut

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
theorem arr_pairT [F.Total] [F.StrictAdd] {f g : C.Arr} (h : f.src = g.src) :
    F.arr (f.pair g) = (F.arr f).pair (F.arr g) :=
  F.arr_pair h (F.dom_all _) (F.dom_all _) (F.dom_all _)

/-- Missing: source `Cat/Maps` inverse transport (needs `Arr.inv` API). -/
theorem arr_invT [F.Total] {f : C.Arr} (i : f.Iso) :
    F.arr f.inv = (F.arr f).inv :=
  F.arr_inv i (F.dom_all _)

/-- Missing: rectangle transport of cuts (source `Map.Rect.split_cut`). -/
theorem cut_mul [C.Tensor] [D.Tensor] [C.Rectangle] [D.Rectangle]
    [F.Total] [F.PP] [F.Sym] [F.Rect] [F.StrictMul] {X Y : C.Ob} {U V : C.Cut}
    (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    F.cut (U * V) = F.cut U * F.cut V := by
  have h := Map.Rect.split_cut (F := F) X Y (F.dom_all X) (F.dom_all Y)
    U V hu hv
  rw [Map.StrictMul.split_id (F := F) X Y (F.dom_all X) (F.dom_all Y),
    Ob.map_id, inf_eq_left.mpr (by
      rw [← F.ob_mulT]
      exact F.cut_le_fullT (Cut.mul_le_full hu hv))] at h
  exact h

/-- Missing: plus transport of objects (source `Cat/Maps/Plus`). -/
theorem ob_plusT [F.Total] [F.StrictAdd] (X Y : C.Ob) :
    F.ob (X ⊞ Y) = F.ob X ⊞ F.ob Y :=
  F.ob_plus (F.dom_all _) (F.dom_all _)

/-- Missing: source `Cat/Maps/Total.lean` total-map variants. -/
theorem arr_zeroT [F.Total] (X Y : C.Ob) :
    F.arr (X.zero Y) = (F.ob X).zero (F.ob Y) :=
  F.arr_zero (F.dom_all _) (F.dom_all _)
theorem arr_negT [F.Total] (f : C.Arr) : F.arr (-f) = -F.arr f :=
  F.arr_neg (F.dom_all _) (F.dom_all _)
theorem arr_subT [F.Total] {f g : C.Arr} (p : f.Par g) :
    F.arr (f - g) = F.arr f - F.arr g :=
  F.arr_sub p (F.dom_all _) (F.dom_all _)
theorem arr_inlT [F.Total] [F.StrictAdd] (X Y : C.Ob) :
    F.arr (X.inl Y) = (F.ob X).inl (F.ob Y) :=
  F.arr_inl (F.dom_all _) (F.dom_all _)
theorem arr_inrT [F.Total] [F.StrictAdd] (X Y : C.Ob) :
    F.arr (X.inr Y) = (F.ob X).inr (F.ob Y) :=
  F.arr_inr (F.dom_all _) (F.dom_all _)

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
@[simp] theorem mono_id (X : C.Ob) : X.id.Mono := Ob.ker_id X
@[simp] theorem epi_id (X : C.Ob) : X.id.Epi := Ob.im_id X
@[simp] theorem iso_id (X : C.Ob) : X.id.Iso := ⟨X.mono_id, X.epi_id⟩
end Ob


/-! Charge/Length API (source `Cat/Length/Basic.lean`); the later
duplicate `Charge` block is deleted. -/

attribute [simp] Charge.zero

theorem Arr.map_inf_comap (f : C.Arr) (U V : C.Cut) :
    f.map (U ⊓ f.comap V) = f.map U ⊓ V := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, -, hxV⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, hxV⟩
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨f.src.id x, ⟨Ob.id_mem_of_mem _ hx, Ob.id_mem _ _,
      by simpa using hy⟩, Arr.apply_id rfl x⟩

theorem Arr.Mono.pair_left (hf : f.Mono) (g : C.Arr) : (f.pair g).Mono :=
  Arr.Mono.of_comp (g := f.tgt.fst g.tgt)
    (by rw [Arr.fst_comp_pair rfl rfl]; exact hf)

namespace Charge
variable (q : C.Charge)

theorem full (X : C.Ob) : q X.full = q.obj X := rfl
theorem im (f : C.Arr) : q f.im = q.arr f := rfl

@[simp] theorem obj_zero : q.obj 0 = 0 := by simp [Charge.obj]
@[simp] theorem arr_zero (X Y : C.Ob) : q.arr (X.zero Y) = 0 := by
  simp [Charge.arr]
@[simp] theorem arr_id (X : C.Ob) : q.arr X.id = q.obj X := by
  simp [Charge.arr, Charge.obj]

theorem sup (h : Disjoint U V) : q (U ⊔ V) = q U + q V := by
  simpa [h.eq_bot] using q.val U V

theorem arr_add_ker (f : C.Arr) : q.arr f + q f.ker = q.obj f.src := by
  have h := q.map f (le_refl f.src.full)
  rw [inf_eq_right.mpr f.ker_le_full] at h
  exact h

theorem map_eq_gap (h : U ≤ f.src.full) :
    q (f.map U) = q.gap U f.ker :=
  eq_sub_of_add_eq (q.map f h)

theorem gap_eq_sup (U V : C.Cut) : q.gap U V = q (U ⊔ V) - q V := by
  unfold Charge.gap; linarith [q.val U V]

theorem gap_map (f : C.Arr) (h : U ≤ f.src.full) (V : C.Cut) :
    q.gap (f.map U) V = q.gap U (f.comap V) := by
  have h1 := q.map f h
  have h2 : q (f.map (U ⊓ f.comap V)) +
      q ((U ⊓ f.comap V) ⊓ f.ker) = q (U ⊓ f.comap V) :=
    q.map f (inf_le_left.trans h)
  rw [show U ⊓ f.comap V ⊓ f.ker = U ⊓ f.ker from by
    rw [inf_assoc, inf_eq_right.mpr (f.ker_le_comap V)]] at h2
  unfold Charge.gap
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

theorem arr_mono (m : f.Mono) : q.arr f = q.obj f.src :=
  q.map_mono_arr m le_rfl

theorem arr_epi (e : f.Epi) : q.arr f = q.obj f.tgt := by
  rw [Charge.arr, e.im, q.full]

theorem obj_iso (i : f.Iso) : q.obj f.src = q.obj f.tgt :=
  (q.arr_mono i.mono).symm.trans (q.arr_epi i.epi)

theorem exact (h : Exact f g) : q.obj f.tgt = q.arr f + q.arr g := by
  rw [h.mid, add_comm, ← q.arr_add_ker, ← h.eq, q.im]

theorem shortExact (h : ShortExact f g) :
    q.obj f.tgt = q.obj f.src + q.obj g.tgt := by
  rw [q.exact h.toExact, q.arr_mono h.mono, q.arr_epi h.epi]

@[simp] theorem obj_plus (X Y : C.Ob) : q.obj (X ⊞ Y) = q.obj X + q.obj Y :=
  q.shortExact (Ob.shortExact_inl_snd X Y)

theorem box (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    q (X.box Y U V) = q U + q V := by
  rw [Ob.box, q.sup ((Ob.disjoint_im_inl_inr X Y).mono
      (Arr.map_le_im ..) (Arr.map_le_im ..)),
    q.map_mono_arr (Ob.mono_inl X Y) hu,
    q.map_mono_arr (Ob.mono_inr X Y) hv]

@[simp] theorem arr_plus (f g : C.Arr) : q.arr (f ⊞ g) = q.arr f + q.arr g := by
  rw [Charge.arr, Arr.im_plus, q.box f.im_le_full g.im_le_full, q.im, q.im]

@[simp] theorem graph (f : C.Arr) : q f.graph = q.obj f.src :=
  q.arr_mono (Arr.Mono.pair_left (Ob.mono_id f.src) f)

theorem obj_sub [C.Reg] (hu : U ≤ X.full) : q.obj (X.sub U) = q U := by
  simpa [Charge.arr, Ob.im_incl hu] using
    (q.arr_mono (Ob.mono_incl X U)).symm

theorem obj_quot [C.Coker] (hu : U ≤ X.full) :
    q.obj (X.quot U) = q.obj X - q U := by
  simpa [q.arr_epi (Ob.epi_proj X U), Ob.ker_proj hu]
    using eq_sub_of_add_eq (q.arr_add_ker (X.proj U))

end Charge

section LengthAux
variable [C.Length]

@[simp] theorem Ob.rk_zero : (0 : C.Ob).rk = 0 :=
  (Length.charge C).obj_zero

@[simp] theorem Ob.len_zero (X Y : C.Ob) : len (X.zero Y) = 0 :=
  (Length.charge C).arr_zero X Y

@[simp] theorem Ob.len_id (X : C.Ob) : len X.id = Ob.rk X :=
  (Length.charge C).arr_id X

theorem Arr.len_add_ker (f : C.Arr) : len f + len f.ker = Ob.rk f.src :=
  (Length.charge C).arr_add_ker f

theorem Arr.len_map (h : U ≤ f.src.full) : len (f.map U) = gap U f.ker :=
  (Length.charge C).map_eq_gap h

theorem Arr.gap_map_aux (f : C.Arr) (h : U ≤ f.src.full) (V : C.Cut) :
    gap (f.map U) V = gap U (f.comap V) :=
  (Length.charge C).gap_map f h V

theorem Arr.len_comap (f : C.Arr) (V : C.Cut) :
    len (f.comap V) = len (f.im ⊓ V) + len f.ker :=
  (Length.charge C).comap f V

theorem Arr.Mono.len_map (m : f.Mono) (h : U ≤ f.src.full) :
    len (f.map U) = len U :=
  (Length.charge C).map_mono_arr m h

theorem Arr.Mono.len_comap (m : f.Mono) (V : C.Cut) :
    len (f.comap V) = len (f.im ⊓ V) :=
  (Length.charge C).comap_mono_arr m V

theorem Arr.Mono.len_eq (m : f.Mono) : len f = Ob.rk f.src :=
  (Length.charge C).arr_mono m

theorem Arr.Epi.len_eq (e : f.Epi) : len f = Ob.rk f.tgt :=
  (Length.charge C).arr_epi e

theorem Exact.rk_eq (h : Exact f g) : Ob.rk f.tgt = len f + len g :=
  (Length.charge C).exact h

theorem ShortExact.rk_eq (h : ShortExact f g) :
    Ob.rk f.tgt = Ob.rk f.src + Ob.rk g.tgt :=
  (Length.charge C).shortExact h

@[simp] theorem Ob.rk_plus (X Y : C.Ob) :
    Ob.rk (X ⊞ Y) = Ob.rk X + Ob.rk Y :=
  (Length.charge C).obj_plus X Y

theorem Ob.len_box (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    len (X.box Y U V) = len U + len V :=
  (Length.charge C).box hu hv

@[simp] theorem Arr.len_plus (f g : C.Arr) :
    len (f ⊞ g) = len f + len g :=
  (Length.charge C).arr_plus f g

theorem Ob.rk_sub [C.Reg] (hu : U ≤ X.full) : Ob.rk (X.sub U) = len U :=
  (Length.charge C).obj_sub hu

theorem Ob.rk_quot [C.Coker] (hu : U ≤ X.full) :
    Ob.rk (X.quot U) = Ob.rk X - len U :=
  (Length.charge C).obj_quot hu

theorem Arr.len_map_le (f : C.Arr) (U : C.Cut) :
    len (f.map U) ≤ len U := by
  rw [← Arr.map_inf_src, Arr.len_map inf_le_right, gap_eq]
  exact (sub_le_self _ (Cut.len_nonneg _)).trans (len_mono inf_le_left)

theorem Arr.len_le_src (f : C.Arr) : len f ≤ f.src.rk := f.len_map_le _

theorem Arr.len_le_tgt (f : C.Arr) : len f ≤ f.tgt.rk :=
  len_mono f.im_le_full

theorem Arr.gap_map_le (f : C.Arr) (U V : C.Cut) :
    gap (f.map U) (f.map V) ≤ gap U V := by
  rw [← f.map_inf_src U, Arr.gap_map_aux f inf_le_right]
  apply le_trans _ (gap_inf_right_le U V f.src.full)
  exact gap_anti_right _ (Arr.map_le_iff_inf_le_comap.mp le_rfl)

theorem Arr.gap_comap_le (f : C.Arr) (U V : C.Cut) :
    gap (f.comap U) (f.comap V) ≤ gap U V := by
  rw [← Arr.gap_map_aux f (Arr.comap_le_full ..), Arr.map_comap]
  exact gap_mono_left inf_le_right _

theorem Arr.dist_map_le (f : C.Arr) (U V : C.Cut) :
    dist (f.map U) (f.map V) ≤ dist U V :=
  add_le_add (f.gap_map_le U V) (f.gap_map_le V U)

theorem Arr.dist_comap_le (f : C.Arr) (U V : C.Cut) :
    dist (f.comap U) (f.comap V) ≤ dist U V :=
  add_le_add (f.gap_comap_le U V) (f.gap_comap_le V U)

theorem Arr.lipschitz_map (f : C.Arr) : LipschitzWith 1 f.map :=
  .of_dist_le_mul fun U V => by simpa using f.dist_map_le U V

theorem Arr.lipschitz_comap (f : C.Arr) : LipschitzWith 1 f.comap :=
  .of_dist_le_mul fun U V => by simpa using f.dist_comap_le U V

section RankedAux
variable [C.Ranked]

theorem Cut.len_eq_zero : len U = 0 ↔ U = ⊥ := by
  rw [← Cut.len_bot (C := C)]
  exact ⟨fun h => (eq_of_len_eq bot_le h.symm).symm, congrArg len⟩

theorem Arr.mono_of_le_aux (h : f.src.rk ≤ len f) : f.Mono := by
  rw [← f.len_add_ker, add_le_iff_nonpos_right] at h
  exact Cut.len_eq_zero.mp (le_antisymm h f.ker.len_nonneg)

theorem Arr.epi_of_le (h : f.tgt.rk ≤ len f) : f.Epi :=
  eq_of_len f.im_le_full h

end RankedAux
end LengthAux

namespace Arr

theorem Iso.comp (ig : g.Iso) (i : f.Iso) (mid : f.tgt = g.src) :
    (g ⊚ f).Iso :=
  ⟨ig.mono.comp i.mono mid, ig.epi.comp i.epi mid⟩

theorem On.plus {W : C.Ob} (hf : Arr.On f X Z) (hg : Arr.On g Y W) :
    Arr.On (f ⊞ g) (X ⊞ Y) (Z ⊞ W) := by
  simp [hf.src, hg.src, hf.tgt, hg.tgt]

theorem On.mul [C.Tensor] {W : C.Ob} (hf : Arr.On f X Z)
    (hg : Arr.On g Y W) :
    Arr.On (f * g) (X * Y) (Z * W) := by
  simp [hf.src, hg.src, hf.tgt, hg.tgt]

/-- Missing: source `Cat/Length/Basic.lean` `Iso.rk_eq` /
`Mono.iso_of_le` / `Epi.iso_of_le` / `Arr.gap_map` (needs
`Length.charge` API, not in seed). -/
theorem Iso.rk_eq [C.Length] (i : f.Iso) :
    Ob.rk f.src = Ob.rk f.tgt :=
  (Length.charge C).obj_iso i
theorem Mono.iso_of_le [C.Length] [C.Ranked] (m : f.Mono)
    (h : f.tgt.rk ≤ f.src.rk) : f.Iso :=
  ⟨m, Arr.epi_of_le (m.len_eq.symm ▸ h)⟩
theorem Epi.iso_of_le [C.Length] [C.Ranked] (e : f.Epi)
    (h : f.src.rk ≤ f.tgt.rk) : f.Iso :=
  ⟨Arr.mono_of_le_aux (e.len_eq.symm ▸ h), e⟩
theorem gap_map [C.Length] (f : C.Arr) (h : U ≤ f.src.full)
    (V : C.Cut) :
    gap (f.map U) V = gap U (f.comap V) :=
  Arr.gap_map_aux f h V

/-- Missing: source `Cat/Length/Basic.lean`. -/
theorem mono_of_le [C.Length] [C.Ranked] (h : f.src.rk ≤ len f) :
    f.Mono :=
  Arr.mono_of_le_aux h

/-! Missing Cat API used below (source noted at each). -/

/-- Missing: source `Cat/Length/Basic.lean`. -/
@[simp] theorem len_graph [C.Length] (f : C.Arr) :
    len f.graph = f.src.rk :=
  (Length.charge C).graph f

/-- Missing: source `Cat/Length/Basic.lean` continuity of map/comap. -/
theorem continuous_map [C.Length] (f : C.Arr) : Continuous f.map :=
  f.lipschitz_map.continuous
theorem continuous_comap [C.Length] (f : C.Arr) : Continuous f.comap :=
  f.lipschitz_comap.continuous

end Arr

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

/-- Source: ShaFiniteness `Flags/CutAdd.lean` `inf_le_cut_cadd`
(generic `Flags` form `cut x s ⊓ cut y t ≤ cut (cadd x y) (s + t)`,
used e.g. in `C03/Slope/RFlag.lean:18`); here specialised to
`atCut`, which is definitionally `(cut · ·).1`, and `⊓` on
`Set.Iic U` is definitionally the ambient `⊓` of the values.
CONFIRMED MISSING (probe, all namespaces): the seed does not
export `inf_le_cut_cadd`, `Simple.rec_cut_cadd`,
`le_cut_cadd_iff`, `cut_cadd_le`, or `iInf_le_cut_cadd`, and
the chord names `inf_le_cut_halfChord` / `cut_halfChord_le`
(and variants) do not exist either, although
`cadd = dil 2 (halfChord x y)`, `halfChord x y = chord x y
halfTime`, `cut_dil`, `dist_chord_le` / `dist_halfChord_le`
do.  The CAT `Space` API only gives the segment distance
inequality, which does not by itself give a cut inequality.

What is proved below (generic `ShaFiniteness` block) is the
capped case: if `anchor a ≤ x`, `anchor a ≤ y` and `a < s`,
`a < t`, the spikes `shift (dil (s - a) (ind U)) a` and
`shift (dil (t - a) (ind U)) a` for
`U = cut x s ⊓ cut y t` lie below `x` resp. `y` (cut-wise, via
`cut_shift` / `cut_dil` / `cut_ind` and antitonicity of
`cut`), their `cadd` is `shift (dil (s + t - 2a) (ind U)) (2a)`
by `cadd_shift` + `dil_add`, and its cut at `s + t` is `U`;
`cadd_mono` + `cut_mono` finish.  Simple flags are capped
(`exists_anchor_le_aux` there), so the lower bound
needed for `SimpleOn.cadd` is proved there.

For arbitrary `x y : U.Flag` there is no anchor lower bound
(e.g. Gaussian-type flags), and the spike has a finite bottom
`a` off `U`, so the capped argument only gives
`U ≤ cut (cadd (x ⊔ anchor a) (y ⊔ anchor a)) (s + t)` for
`a < min s t`.  Passing `a → -∞` needs a limit argument not
currently available statically: `gap (anchor a) x → 0`
(dominated convergence against `integral_gap_cut`), then
`gap (cut (cadd (x ⊔ anchor a) (y ⊔ anchor a)) (s + t))
(cut (cadd x y) (s + t)) → 0` via averaging
`integral_gap_cut` over `[s + t - δ, s + t]` plus left
continuity of `cut` (`isFil_cut.left`, `continuous_len`), or
else the seen/score representation (`exists_maxFlat_pair`,
`seen_cut`, `ae_cadd`, as in `C15/SumCut.lean`), which needs
`CutTheory` / `ScoreTheory` instances not exported for
`U.Flag` here.  Retained as `sorry` pending one of those. -/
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

/-- Spike below a capped flag: the flag with value `s` on `U`
and `a` off `U`, i.e. `shift (dil (s - a) (ind U)) a`, lies
below `z` provided `anchor a ≤ z` and `U ≤ cut z s`.
Cut-wise: at `u ≤ a` the spike cut is `⊤ ≤ cut z a ≤ cut z u`;
at `a < u ≤ s` it is `U ≤ cut z s ≤ cut z u`; at `u > s` it
is `⊥`. -/
private theorem shift_dil_ind_le_aux {z : X} {U : Obj X} {a s : ℝ}
    (ha : a < s) (haz : anchor a ≤ z) (hU : U ≤ cut z s) :
    shift (dil (s - a) (ind U)) a ≤ z := by
  have hpos : (0 : ℝ) < s - a := sub_pos.mpr ha
  have htop : (⊤ : Obj X) ≤ cut z a := by
    simpa [cut_anchor] using cut_mono haz a
  rw [le_iff_cut]
  intro u
  rw [cut_shift, cut_dil hpos, cut_ind]
  split_ifs with h1 h2
  · have hu : u ≤ a := by
      by_contra h
      push_neg at h
      have hpos' : (0 : ℝ) < (u - a) / (s - a) :=
        div_pos (sub_pos.mpr h) hpos
      linarith
    exact htop.trans ((isFil_cut z).anti hu)
  · have hu : u ≤ s := by
      by_contra h
      push_neg at h
      have hgt : (1 : ℝ) < (u - a) / (s - a) :=
        (one_lt_div hpos).mpr (by linarith)
      linarith
    exact hU.trans ((isFil_cut z).anti hu)
  · exact bot_le

/-- The spike `shift (dil (s - a) (ind U)) a` has cut `U` at
`s` (for `a < s`). -/
private theorem cut_shift_dil_ind_aux {U : Obj X} {a s : ℝ}
    (ha : a < s) :
    cut (shift (dil (s - a) (ind U)) a) s = U := by
  have hpos : (0 : ℝ) < s - a := sub_pos.mpr ha
  rw [cut_shift, cut_dil hpos,
    div_self (sub_ne_zero.mpr (ne_of_gt ha)), cut_ind,
    if_neg (by norm_num), if_pos le_rfl]

/-- Gap calculus on `Obj X`, from the seed `gap_eq` /
`gap_eq_sup` (modularity of `len`).  Used for the cap below
and for the rounding proof of `dense_simpleOn`. -/
private theorem gap_eq_aux (A B : Obj X) :
    gap A B = len A - len (A ⊓ B) := by rw [gap_eq]

private theorem gap_eq_sup_aux (A B : Obj X) :
    gap A B = len (A ⊔ B) - len B := by rw [gap_eq_sup]

private theorem len_sup_add_inf_aux (A B : Obj X) :
    len (A ⊔ B) + len (A ⊓ B) = len A + len B := by
  have h1 := gap_eq_aux A B
  have h2 := gap_eq_sup_aux A B
  linarith

private theorem gap_nonneg_aux (A B : Obj X) : 0 ≤ gap A B := by
  rw [gap_eq_aux]
  have h : len (A ⊓ B) ≤ len A := len_mono inf_le_left
  linarith

private theorem gap_of_le_aux {A B : Obj X} (h : A ≤ B) :
    gap A B = 0 := by
  rw [gap_eq_aux, inf_eq_left.mpr h, sub_self]

private theorem gap_bot_aux (B : Obj X) : gap (⊥ : Obj X) B = 0 :=
  gap_of_le_aux bot_le

private theorem gap_top_right_aux (A : Obj X) :
    gap A (⊤ : Obj X) = 0 :=
  gap_of_le_aux le_top

private theorem gap_anti_right_aux {A B B' : Obj X} (h : B ≤ B') :
    gap A B' ≤ gap A B := by
  rw [gap_eq_aux, gap_eq_aux]
  have hlen : len (A ⊓ B) ≤ len (A ⊓ B') :=
    len_mono (inf_le_inf le_rfl h)
  linarith

private theorem gap_triangle_aux (A B C : Obj X) :
    gap A C ≤ gap A B + gap B C := by
  have hmod := len_sup_add_inf_aux (A ⊓ B) (B ⊓ C)
  have h1 : len ((A ⊓ B) ⊔ (B ⊓ C)) ≤ len B :=
    len_mono (sup_le inf_le_right inf_le_left)
  have h2 : len ((A ⊓ B) ⊓ (B ⊓ C)) ≤ len (A ⊓ C) :=
    len_mono (inf_le_inf inf_le_left inf_le_right)
  rw [gap_eq_aux A C, gap_eq_aux A B, gap_eq_aux B C]
  linarith

private theorem gap_sup_le_aux (A B C : Obj X) :
    gap (A ⊔ B) C ≤ gap A C + gap B C := by
  have hmod1 := len_sup_add_inf_aux A B
  have hmod2 := len_sup_add_inf_aux (A ⊓ C) (B ⊓ C)
  have h1 : len ((A ⊓ C) ⊔ (B ⊓ C)) ≤ len ((A ⊔ B) ⊓ C) :=
    len_mono (sup_le (le_inf (inf_le_left.trans le_sup_left) inf_le_right)
      (le_inf (inf_le_left.trans le_sup_right) inf_le_right))
  have h2 : len ((A ⊓ C) ⊓ (B ⊓ C)) ≤ len (A ⊓ B) :=
    len_mono (inf_le_inf inf_le_left inf_le_left)
  rw [gap_eq_aux (A ⊔ B) C, gap_eq_aux A C, gap_eq_aux B C]
  linarith

private theorem gap_le_dist_aux (A B : Obj X) :
    gap A B ≤ dist A B := by
  rw [dist_eq_d1]
  simp only [d1]
  have h := gap_nonneg_aux B A
  linarith

private theorem gap_finset_sup_le_aux {ι : Type*} (s : Finset ι)
    (f : ι → Obj X) (C : Obj X) :
    gap (s.sup f) C ≤ ∑ i ∈ s, gap (f i) C := by
  classical
  induction s using Finset.induction with
  | empty => simp [gap_bot_aux]
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (gap_sup_le_aux (f a) (s.sup f) C).trans
      (add_le_add le_rfl ih)

/-- If an integrable function is constant `d` on a left
half-line, then `d = 0`. -/
private theorem eq_zero_of_integrable_const_Iic_aux {f : ℝ → ℝ}
    {a d : ℝ} (hf : Integrable f) (h : ∀ t ≤ a, f t = d) :
    d = 0 := by
  have h1 : IntegrableOn (fun _ : ℝ => d) (Set.Iic a) :=
    hf.integrableOn.congr (by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Iic]
        with t ht
      exact h t ht)
  rw [MeasureTheory.integrableOn_const_iff] at h1
  rcases h1 with h1 | h1
  · simpa using h1
  · rw [Real.volume_Iic] at h1
    exact absurd h1 (lt_irrefl _)

/-- A simple flag is capped below: `Simple z` is finiteness
of `Set.range (cut z)` in the seed (there is no
`Simple.levels` at this generic `Flags X` layer; that is
reconstructed later, for sheet flags, in `port-flag`), the
range is a finite chain, hence `cut z` is constant `w` far
left, and integrability of `gap (cut (anchor a₀) ·)
(cut z ·)` (`integrable_gap_cut`) forces `w = ⊤`. -/
private theorem exists_anchor_le_aux {z : X} (hz : Simple z) :
    ∃ a : ℝ, anchor a ≤ z := by
  classical
  have hfin : (Set.range (cut z)).Finite := hz
  have chain : ∀ {u v : Obj X}, u ∈ Set.range (cut z) →
      v ∈ Set.range (cut z) → u ≤ v ∨ v ≤ u := by
    rintro u v ⟨s, rfl⟩ ⟨t, rfl⟩
    rcases le_total s t with hst | hst
    · exact Or.inr ((isFil_cut z).anti hst)
    · exact Or.inl ((isFil_cut z).anti hst)
  obtain ⟨w, hw, hwmax⟩ := hfin.toFinset.exists_max_image
    (fun v => len v)
    ⟨cut z 0, (hfin.mem_toFinset).mpr ⟨0, rfl⟩⟩
  rw [Set.Finite.mem_toFinset] at hw
  have hwtop : ∀ v ∈ Set.range (cut z), v ≤ w := by
    intro v hv
    rcases chain hv hw with h | h
    · exact h
    · have hlen : len w = len v :=
        le_antisymm (len_mono h)
          (hwmax v ((hfin.mem_toFinset).mpr hv))
      exact (eq_of_len_eq h hlen).ge
  obtain ⟨a₀, ha₀⟩ := hw
  have hleft_const : ∀ t ≤ a₀, cut z t = w := fun t ht =>
    le_antisymm (hwtop _ ⟨t, rfl⟩)
      (ha₀ ▸ (isFil_cut z).anti ht)
  have hwtop_eq : w = ⊤ := by
    have hd : len (⊤ : Obj X) - len w = 0 := by
      apply eq_zero_of_integrable_const_Iic_aux
        (integrable_gap_cut (anchor a₀) z) (a := a₀)
      intro t ht
      rw [cut_anchor, if_pos ht, hleft_const t ht, gap_eq_aux]
      simp
    exact eq_of_len_eq le_top (by linarith)
  refine ⟨a₀, ?_⟩
  rw [le_iff_cut]
  intro t
  rw [cut_anchor]
  split_ifs with ht
  · rw [hleft_const t ht, hwtop_eq]
  · exact bot_le

/-- Lower cut bound for `cadd` for simple (hence capped)
flags, by the spike argument: with a common anchor lower
bound `a < s`, `a < t` and `U = cut x s ⊓ cut y t`, the two
spikes below `x` resp. `y` have `cadd`
`shift (dil (s + t - 2a) (ind U)) (2a)` (by `cadd_shift` and
`dil_add`), whose cut at `s + t` is `U`; conclude by
`cadd_mono` and `cut_mono`.  The cap comes from
`exists_anchor_le_aux` above (run 51663411086: the seed
`Simple x` is just `Finite ↑(Set.range (cut x))`, so
`hx.levels` does not exist at this layer).  The
arbitrary-flag form is the `sorry`d `Sheet.inf_le_cut_cadd`
above; see the limit/representation obstruction there. -/
private theorem inf_le_cut_cadd_aux (hx : Simple x) (hy : Simple y)
    (s t : ℝ) :
    cut x s ⊓ cut y t ≤ cut (cadd x y) (s + t) := by
  obtain ⟨ax, hax0⟩ := exists_anchor_le_aux hx
  obtain ⟨ay, hay0⟩ := exists_anchor_le_aux hy
  set a : ℝ := min (min ax ay) (min (s - 1) (t - 1)) with ha_def
  have hax : anchor a ≤ x :=
    (anchor_mono (le_trans (min_le_left _ _) (min_le_left _ _))).trans
      hax0
  have hay : anchor a ≤ y :=
    (anchor_mono (le_trans (min_le_left _ _) (min_le_right _ _))).trans
      hay0
  have has : a < s := by
    have h : a ≤ s - 1 :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hat : a < t := by
    have h : a ≤ t - 1 :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  set U : Obj X := cut x s ⊓ cut y t with hU
  have hx' : shift (dil (s - a) (ind U)) a ≤ x :=
    shift_dil_ind_le_aux has hax inf_le_left
  have hy' : shift (dil (t - a) (ind U)) a ≤ y :=
    shift_dil_ind_le_aux hat hay inf_le_right
  have hle := cut_mono (cadd_mono hx' hy') (s + t)
  have heq : cadd (shift (dil (s - a) (ind U)) a)
        (shift (dil (t - a) (ind U)) a) =
      shift (dil ((s + t) - 2 * a) (ind U)) (2 * a) := by
    rw [cadd_shift,
      ← dil_add (sub_nonneg.mpr has.le) (sub_nonneg.mpr hat.le) (ind U),
      show (s - a) + (t - a) = (s + t) - 2 * a by ring,
      show a + a = 2 * a by ring]
  rw [heq, cut_shift_dil_ind_aux (show 2 * a < s + t by linarith)] at hle
  exact hle

/-- Upper cut bound for `cadd` (source shape `cut_cadd_le`,
confirmed missing in the seed; the chord name
`cut_halfChord_le` also does not exist): for `s < t`,
`cut (cadd x y) t ≤ ⨆ a, cut x a ⊓ cut y (s - a)`.

Retained as `sorry`: this is the genuinely hard direction.
The dual bound `cut (cadd x y) t ≤ cut x a ⊔ cut y (t - a)`
for every `a` (which would follow from the lower bound for
negated flags) does not imply it in the modular lattice
`Obj X`: combining the grid bounds
`W ⊓ cut x tᵢ ≤ V ⊔ cut x tᵢ₊₁` (modular law, mesh `< t - s`)
into `W ≤ V` is exactly distributivity of `⊓` over `⊔`,
false for submodule-type lattices (diagonal-line example),
so a proof must use the flag structure beyond lattice +
`len`: either the seen/score representation
(`exists_maxFlat_pair`, `seen_cut`, `ae_cadd`; needs
`CutTheory` / `ScoreTheory`, cf. `C15/SumCut.lean`, where the
dual `le_cut_cadd_iff` is proved that way), or an integral
argument: with `V u = ⨆ a, cut x a ⊓ cut y (u - a) ≤
cut (cadd x y) u` (lower bound, termwise), show
`∫ u in Icc s ((s + t) / 2), len (V u)` is within `ε` of
`∫ u in Icc s ((s + t) / 2), len (cut (cadd x y) u)` via the
grid-piece lower bound
`len (V u) ≥ ∑ i, (len (cut x tᵢ ⊓ cut y (u - tᵢ)) -
len (cut x tᵢ₊₁ ⊓ cut y (u - tᵢ)))` (induction using
`len (A ⊔ B) = len A + len B - len (A ⊓ B)` from
`gap_eq` / `gap_eq_sup`) integrated against
`integral_gap_cut` / `pair_ind`, whence some
`u ∈ [s, t)` has `gap (cut (cadd x y) t) (V u)` small and
`V u ≤ V s`.  Neither route is formalisable statically
without a compiler at acceptable risk.  The squeeze proof
below is retained verbatim and uses this lemma only through
`hle_supFn`. -/
private theorem cut_cadd_le_aux (x y : X) {s t : ℝ} (hst : s < t) :
    cut (cadd x y) t ≤ ⨆ a, cut x a ⊓ cut y (s - a) := by sorry

/-- Source: ShaFiniteness `SimpleOn.cadd` (used in
`C03/Slope/RFlag.lean:71`).  The source proof goes through
`Simple.rec_cut_cadd`, confirmed missing in the seed.  The
lower cut bound is reconstructed above for simple flags by
the capped spike argument (`inf_le_cut_cadd_aux`); the upper
cut bound `cut_cadd_le_aux` is retained as `sorry` (see the
obstruction recorded there), so this lemma currently depends
on that one `sorry`.
Squeeze proof: let `T = {cut x a ⊓ cut y b}`, finite by
simplicity, every element in `S` by `infClosed`, and
`supFn s = sSup (range fun a => cut x a ⊓ cut y (s - a))`.
Then `supFn s` is a supremum of a nonempty finite subset of
`T`, hence in `S` (`SupClosed.sSup_mem`) and in the finite
candidate set `F = sSup '' 𝒫 T`.  The two cut bounds give,
for `s < t`, `cut (cadd x y) t ≤ supFn s ≤ cut (cadd x y) s`
(lower bound termwise, `a + (s - a) = s`), hence
`len (cut (cadd x y) t) ≤ len (supFn s) ≤
len (cut (cadd x y) s)` by `len_mono`.  Left continuity of
the cut (`(isFil_cut _).left`; `tendsto_cut_left` itself is
confirmed missing) plus `continuous_len` (confirmed) sends
the right side to `len (cut (cadd x y) t)` as `s ↑ t`;
since `len (supFn s)` ranges over the finite set `len '' F`,
a positive gap above `len (cut (cadd x y) t)` forces
`len (supFn s) = len (cut (cadd x y) t)` for `s` close
enough, and `eq_of_len_eq` (confirmed) with the upper bound
gives `cut (cadd x y) t = supFn s`.  That yields both
fields: membership in `S`, and `range (cut (cadd x y)) ⊆ F`
finite, i.e. simplicity.  (Stated as an auxiliary lemma so
that unqualified `cadd` in the proof is the seed `cadd`,
not `SimpleOn.cadd` itself.) -/
private theorem simpleOn_cadd_aux (hx : SimpleOn S x) (hy : SimpleOn S y)
    (hS : IsSublattice S) : SimpleOn S (cadd x y) := by
  set T : Set (Obj X) := {w | ∃ a b, w = cut x a ⊓ cut y b} with hT
  have hTfin : T.Finite := by
    have hsub : T ⊆ (fun p : Obj X × Obj X => p.1 ⊓ p.2) ''
        (Set.range (cut x) ×ˢ Set.range (cut y)) := by
      rintro w ⟨a, b, rfl⟩
      exact ⟨(cut x a, cut y b), ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩, rfl⟩
    exact (((show (Set.range (cut x)).Finite from hx.simple).prod
      (show (Set.range (cut y)).Finite from hy.simple)).image _).subset hsub
  have hTS : ∀ w ∈ T, w ∈ S := by
    rintro w ⟨a, b, rfl⟩
    exact hS.inf_mem (hx.mem a) (hy.mem b)
  set F : Set (Obj X) := sSup '' 𝒫 T with hF
  have hFfin : F.Finite := hTfin.powerset.image _
  set supFn : ℝ → Obj X :=
    fun s => sSup (Set.range fun a => cut x a ⊓ cut y (s - a)) with hsupFn
  have hsupFnF : ∀ s, supFn s ∈ F := by
    intro s
    refine ⟨Set.range fun a => cut x a ⊓ cut y (s - a), ?_, rfl⟩
    rintro w ⟨a, rfl⟩
    exact ⟨a, s - a, rfl⟩
  have hsupFnS : ∀ s, supFn s ∈ S := by
    intro s
    -- `SupClosed.sSup_mem` needs `⊥ ∈ S`, which `IsSublattice`
    -- does not give; adjoin `⊥` and use nonemptiness of the
    -- range to rule out the adjoined case.
    have hfin : (Set.range fun a => cut x a ⊓ cut y (s - a)).Finite :=
      hTfin.subset (by
        rintro w ⟨a, rfl⟩
        exact ⟨a, s - a, rfl⟩)
    have hsub : (Set.range fun a => cut x a ⊓ cut y (s - a)) ⊆ S := by
      rintro w ⟨a, rfl⟩
      exact hTS _ ⟨a, s - a, rfl⟩
    have hsupClosed : SupClosed (insert ⊥ S) := by
      intro A hA B hB
      rw [Set.mem_insert_iff] at hA hB ⊢
      rcases hA with rfl | hA <;> rcases hB with rfl | hB
      · exact Or.inl (by simp)
      · exact Or.inr (by simpa using hB)
      · exact Or.inr (by simpa using hA)
      · exact Or.inr (hS.sup_mem hA hB)
    have hmem := hsupClosed.sSup_mem hfin (Set.mem_insert ⊥ S)
      (fun w hw => Or.inr (hsub hw))
    rw [Set.mem_insert_iff] at hmem
    rcases hmem with h | h
    · have hwS : cut x 0 ⊓ cut y (s - 0) ∈ S := hsub ⟨0, rfl⟩
      have hwle : cut x 0 ⊓ cut y (s - 0) ≤
          sSup (Set.range fun a => cut x a ⊓ cut y (s - a)) :=
        le_sSup ⟨0, rfl⟩
      rw [h] at hwle
      have hbotS : (⊥ : Obj X) ∈ S := by
        rw [← bot_unique hwle]
        exact hwS
      rw [show supFn s = ⊥ from h]
      exact hbotS
    · exact h
  have hsupFn_le : ∀ s, supFn s ≤ cut (cadd x y) s := by
    intro s
    refine sSup_le ?_
    rintro w ⟨a, rfl⟩
    have h := inf_le_cut_cadd_aux hx.simple hy.simple a (s - a)
    simpa using h
  have hle_supFn : ∀ {s t : ℝ}, s < t → cut (cadd x y) t ≤ supFn s := by
    intro s t hst
    have h := cut_cadd_le_aux x y hst
    rwa [← sSup_range] at h
  have key : ∀ t, ∃ s < t, cut (cadd x y) t = supFn s := by
    intro t
    set a : ℝ := len (cut (cadd x y) t) with ha
    set L : Set ℝ := len '' F with hL
    have hLfin : L.Finite := hFfin.image _
    -- Positive gap above `a` in the finite set `L`.
    have hgap : ∃ ε > 0, ∀ l ∈ L, a < l → a + ε ≤ l := by
      set D : Set ℝ := {d | ∃ l ∈ L, a < l ∧ d = l - a} with hD
      have hDfin : D.Finite :=
        (hLfin.image fun l => l - a).subset
          (by rintro d ⟨l, hl, -, rfl⟩; exact ⟨l, hl, rfl⟩)
      by_cases hne : D.Nonempty
      · -- Minimum of the finite set `D` via its `Finset`
        -- (`Set.Finite.csInf_mem` does not exist under that
        -- name; `hDfin` has head type `Finite ↑D`).
        obtain ⟨d0, hd0⟩ := hne
        obtain ⟨m, hmD, hmmin⟩ := Finset.exists_min_image
          hDfin.toFinset id
          ⟨d0, by rwa [Set.Finite.mem_toFinset]⟩
        rw [Set.Finite.mem_toFinset] at hmD
        obtain ⟨l, -, halt, hd⟩ := hmD
        refine ⟨m, by rw [hd]; linarith, fun l' hl' halt' => ?_⟩
        have hmem : l' - a ∈ D := ⟨l', hl', halt', rfl⟩
        have hle := hmmin (l' - a) (by rwa [Set.Finite.mem_toFinset])
        simp only [id] at hle
        linarith
      · refine ⟨1, one_pos, fun l hl halt => ?_⟩
        exact absurd ⟨l - a, l, hl, halt, rfl⟩ hne
    obtain ⟨ε, hε, hε'⟩ := hgap
    have hlim : Tendsto (fun s => len (cut (cadd x y) s))
        (nhdsWithin t (Set.Iio t)) (𝓝 a) :=
      ((continuous_len.tendsto _).comp ((isFil_cut _).left t)).mono_left
        (nhdsWithin_mono t Set.Iio_subset_Iic_self)
    obtain ⟨s, hslen, hst⟩ :=
      ((hlim.eventually_lt_const (show a < a + ε by linarith)).and
        self_mem_nhdsWithin).exists
    have h1 : cut (cadd x y) t ≤ supFn s := hle_supFn hst
    have hlen1 : a ≤ len (supFn s) := len_mono h1
    have hlen2 : len (supFn s) ≤ len (cut (cadd x y) s) :=
      len_mono (hsupFn_le s)
    have hmemL : len (supFn s) ∈ L := ⟨supFn s, hsupFnF s, rfl⟩
    have heq : len (supFn s) = a := by
      by_contra hne
      have hlt : a < len (supFn s) := lt_of_le_of_ne hlen1 (Ne.symm hne)
      have hge := hε' _ hmemL hlt
      linarith
    exact ⟨s, hst, eq_of_len_eq h1 heq.symm⟩
  refine ⟨?_, fun t => ?_⟩
  · -- `range (cut (cadd x y)) ⊆ F`, finite.
    have hsub : Set.range (cut (cadd x y)) ⊆ F := by
      rintro w ⟨t, rfl⟩
      obtain ⟨s, -, hs⟩ := key t
      rw [hs]
      exact hsupFnF s
    exact hFfin.subset hsub
  · obtain ⟨s, -, hs⟩ := key t
    rw [hs]
    exact hsupFnS s

theorem SimpleOn.cadd (hx : SimpleOn S x) (hy : SimpleOn S y)
    (hS : IsSublattice S) : SimpleOn S (cadd x y) :=
  simpleOn_cadd_aux hx hy hS

/-- `SimpleOn` is closed under binary sup (seed
`Simple.sup`, `cut_sup`). -/
private theorem SimpleOn.sup_aux {u v : X} (hS : IsSublattice S)
    (hu : SimpleOn S u) (hv : SimpleOn S v) :
    SimpleOn S (u ⊔ v) :=
  ⟨hu.simple.sup hv.simple, fun t => by
    rw [cut_sup]
    exact hS.sup_mem (hu.mem t) (hv.mem t)⟩

private theorem simple_anchor_aux {a : ℝ} : Simple (anchor a : X) := by
  have hfin : (Set.range (cut (anchor a : X))).Finite := by
    apply Set.Finite.subset
      ((Set.finite_singleton (⊥ : Obj X)).insert ⊤)
    rintro w ⟨t, rfl⟩
    rw [cut_anchor]
    split_ifs <;> simp
  exact hfin

/-- Cut of a spike `shift (dil (b - a) (ind W)) a`. -/
private theorem cut_spike_aux {W : Obj X} {a b t : ℝ} (hab : a < b) :
    cut (shift (dil (b - a) (ind W)) a) t =
      if t ≤ a then ⊤ else if t ≤ b then W else ⊥ := by
  have hpos : (0 : ℝ) < b - a := sub_pos.mpr hab
  have key1 : ((t - a) / (b - a) ≤ 0) ↔ t ≤ a := by
    constructor
    · intro h
      by_contra hc
      push_neg at hc
      have hpos' : (0 : ℝ) < (t - a) / (b - a) :=
        div_pos (sub_pos.mpr hc) hpos
      linarith
    · intro h
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hpos.le
  have key2 : ((t - a) / (b - a) ≤ 1) ↔ t ≤ b := by
    rw [div_le_one hpos]
    constructor <;> intro h <;> linarith
  rw [cut_shift, cut_dil hpos, cut_ind]
  split_ifs with h1 h2 h3 h4 <;> simp_all

private theorem integral_split_aux {f : ℝ → ℝ} (hf : Integrable f)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ t, f t = (∫ t in Set.Iic a, f t) +
      (∫ t in Set.Ioc a b, f t) + (∫ t in Set.Ioi b, f t) := by
  have hdisj1 : Disjoint (Set.Iic a) (Set.Ioi a) :=
    Set.disjoint_left.mpr fun t ht1 ht2 =>
      not_lt.mpr (show t ≤ a from ht1) ht2
  have hunion1 : Set.Iic a ∪ Set.Ioi a = Set.univ := by
    ext t
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioi,
      Set.mem_univ, iff_true]
    exact le_or_gt t a
  have h1 : (∫ t, f t) =
      (∫ t in Set.Iic a, f t) + (∫ t in Set.Ioi a, f t) := by
    have huniv : (∫ t, f t) = ∫ t in Set.univ, f t := by simp
    rw [huniv, ← hunion1,
      MeasureTheory.setIntegral_union hdisj1 measurableSet_Ioi
        hf.integrableOn hf.integrableOn]
  have hdisj2 : Disjoint (Set.Ioc a b) (Set.Ioi b) :=
    Set.disjoint_left.mpr fun t ht1 ht2 => not_lt.mpr ht1.2 ht2
  have hset2 : Set.Ioc a b ∪ Set.Ioi b = Set.Ioi a := by
    ext t
    simp only [Set.mem_Ioc, Set.mem_Ioi, Set.mem_union]
    constructor
    · rintro (⟨h1, -⟩ | h)
      · exact h1
      · linarith
    · intro ht
      rcases le_or_gt t b with h | h
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr h
  have h2 : (∫ t in Set.Ioi a, f t) =
      (∫ t in Set.Ioc a b, f t) + (∫ t in Set.Ioi b, f t) := by
    rw [← hset2,
      MeasureTheory.setIntegral_union hdisj2 measurableSet_Ioi
        hf.integrableOn hf.integrableOn]
  linarith [h1, h2]

private theorem setIntegral_Ioc_grid_aux {f : ℝ → ℝ}
    (hf : Integrable f) {g : ℕ → ℝ} (hg : Monotone g) (m : ℕ) :
    ∫ t in Set.Ioc (g 0) (g m), f t =
      ∑ i ∈ Finset.range m, ∫ t in Set.Ioc (g i) (g (i + 1)), f t := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hdisj : Disjoint (Set.Ioc (g 0) (g m))
        (Set.Ioc (g m) (g (m + 1))) :=
      Set.disjoint_left.mpr fun t ht1 ht2 => not_lt.mpr ht1.2 ht2.1
    have hset : Set.Ioc (g 0) (g (m + 1)) =
        Set.Ioc (g 0) (g m) ∪ Set.Ioc (g m) (g (m + 1)) := by
      ext t
      simp only [Set.mem_Ioc, Set.mem_union]
      constructor
      · rintro ⟨h1, h2⟩
        rcases le_or_gt t (g m) with h | h
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨h, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans (hg (Nat.le_succ m))⟩
        · exact ⟨(hg (Nat.zero_le m)).trans_lt h1, h2⟩
    rw [Finset.sum_range_succ, ← ih, hset,
      MeasureTheory.setIntegral_union hdisj measurableSet_Ioc
        hf.integrableOn hf.integrableOn]

private theorem setIntegral_Ioc_le_aux {f : ℝ → ℝ} {a b C : ℝ}
    (hf : IntegrableOn f (Set.Ioc a b)) (hab : a ≤ b)
    (h : ∀ t ∈ Set.Ioc a b, f t ≤ C) :
    ∫ t in Set.Ioc a b, f t ≤ C * (b - a) := by
  have hconst : IntegrableOn (fun _ : ℝ => C) (Set.Ioc a b) := by
    rw [MeasureTheory.integrableOn_const_iff]
    right
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  calc ∫ t in Set.Ioc a b, f t
      ≤ ∫ _t in Set.Ioc a b, C :=
        MeasureTheory.setIntegral_mono_on hf hconst
          measurableSet_Ioc h
    _ = C * (b - a) := by
        rw [MeasureTheory.setIntegral_const]
        simp only [MeasureTheory.Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]
        ring

private theorem setIntegral_Ioc_ge_aux {f : ℝ → ℝ} {a b C : ℝ}
    (hf : IntegrableOn f (Set.Ioc a b)) (hab : a ≤ b)
    (h : ∀ t ∈ Set.Ioc a b, C ≤ f t) :
    C * (b - a) ≤ ∫ t in Set.Ioc a b, f t := by
  have hconst : IntegrableOn (fun _ : ℝ => C) (Set.Ioc a b) := by
    rw [MeasureTheory.integrableOn_const_iff]
    right
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  calc C * (b - a) = ∫ _t in Set.Ioc a b, C := by
        rw [MeasureTheory.setIntegral_const]
        simp only [MeasureTheory.Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]
        ring
    _ ≤ ∫ t in Set.Ioc a b, f t :=
        MeasureTheory.setIntegral_mono_on hconst hf
          measurableSet_Ioc h

private theorem indicator_Ioi_sub_aux (f : ℝ → ℝ) (a d : ℝ) :
    (Set.Ioi a).indicator (fun t => f (t - d)) =
      fun t => (Set.Ioi (a - d)).indicator f (t - d) := by
  funext t
  by_cases ht : a < t
  · rw [Set.indicator_of_mem ht,
      Set.indicator_of_mem (show a - d < t - d by linarith)]
  · rw [Set.indicator_of_notMem ht,
      Set.indicator_of_notMem (show ¬ a - d < t - d by linarith)]

private theorem integral_Ioi_sub_aux (f : ℝ → ℝ) (a d : ℝ) :
    (∫ t in Set.Ioi a, f (t - d)) =
      ∫ t in Set.Ioi (a - d), f t := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_indicator measurableSet_Ioi,
    indicator_Ioi_sub_aux]
  exact MeasureTheory.integral_sub_right_eq_self (μ := MeasureTheory.volume) _ d

private theorem integrableOn_Ioi_sub_aux {f : ℝ → ℝ} {a d : ℝ}
    (hf : IntegrableOn f (Set.Ioi (a - d))) :
    IntegrableOn (fun t => f (t - d)) (Set.Ioi a) := by
  have hf' : Integrable ((Set.Ioi (a - d)).indicator f) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioi).mpr hf
  have h2 := hf'.comp_sub_right d
  rw [← MeasureTheory.integrable_indicator_iff measurableSet_Ioi,
    indicator_Ioi_sub_aux]
  exact h2

private theorem sum_range_sub_aux (F : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range m, (F i - F (i + 1)) = F 0 - F m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Tails of integrable functions are small far out
(`tendsto_setIntegral_of_antitone` on `Iic (-(n+1))` /
`Ioi (n+1)`, whose intersections are empty). -/
private theorem exists_tail_lt_aux {f g : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, (∫ t in Set.Iic (-((n : ℝ) + 1)), f t) < ε ∧
      (∫ t in Set.Ioi ((n : ℝ) + 1), g t) < ε := by
  have hinter1 : ⋂ n : ℕ, Set.Iic (-((n : ℝ) + 1)) = ∅ := by
    ext t
    simp only [Set.mem_iInter, Set.mem_Iic,
      Set.mem_empty_iff_false, iff_false]
    intro ht
    obtain ⟨n, hn⟩ := exists_nat_gt (-t)
    have htn := ht n
    have hn' : -t < (n : ℝ) := hn
    linarith
  have hinter2 : ⋂ n : ℕ, Set.Ioi ((n : ℝ) + 1) = ∅ := by
    ext t
    simp only [Set.mem_iInter, Set.mem_Ioi,
      Set.mem_empty_iff_false, iff_false]
    intro ht
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have htn := ht n
    have hn' : t < (n : ℝ) := hn
    linarith
  have hlim1 : Tendsto
      (fun n : ℕ => ∫ t in Set.Iic (-((n : ℝ) + 1)), f t)
      atTop (𝓝 0) := by
    have h : Tendsto
        (fun n : ℕ => ∫ t in Set.Iic (-((n : ℝ) + 1)), f t)
        atTop (𝓝 (∫ t in (⋂ n : ℕ, Set.Iic (-((n : ℝ) + 1))), f t)) :=
      MeasureTheory.tendsto_setIntegral_of_antitone ?_ ?_
        ⟨0, hf.integrableOn⟩
    · rw [hinter1] at h
      simpa using h
    · intro n
      exact measurableSet_Iic
    · intro i j hij t ht
      have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      have ht' : t ≤ -((j : ℝ) + 1) := ht
      show t ≤ -((i : ℝ) + 1)
      linarith
  have hlim2 : Tendsto
      (fun n : ℕ => ∫ t in Set.Ioi ((n : ℝ) + 1), g t)
      atTop (𝓝 0) := by
    have h : Tendsto
        (fun n : ℕ => ∫ t in Set.Ioi ((n : ℝ) + 1), g t)
        atTop (𝓝 (∫ t in (⋂ n : ℕ, Set.Ioi ((n : ℝ) + 1)), g t)) :=
      MeasureTheory.tendsto_setIntegral_of_antitone ?_ ?_
        ⟨0, hg.integrableOn⟩
    · rw [hinter2] at h
      simpa using h
    · intro n
      exact measurableSet_Ioi
    · intro i j hij t ht
      have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      have ht' : (j : ℝ) + 1 < t := ht
      show (i : ℝ) + 1 < t
      linarith
  exact ((hlim1.eventually_lt_const hε).and
    (hlim2.eventually_lt_const hε)).exists

/-- Gap calculus on flags themselves (the `Obj X` versions are
`gap_eq_aux` etc. above), from the seed `gap_eq` / `gap_eq_sup`. -/
private theorem gap_eq_flag_aux (u v : X) :
    gap u v = len u - len (u ⊓ v) := by rw [gap_eq]

private theorem gap_eq_sup_flag_aux (u v : X) :
    gap u v = len (u ⊔ v) - len v := by rw [gap_eq_sup]

private theorem gap_nonneg_flag_aux (u v : X) : 0 ≤ gap u v := by
  rw [gap_eq_flag_aux]
  have h : len (u ⊓ v) ≤ len u := len_mono inf_le_left
  linarith

private theorem gap_anti_right_flag_aux {u v w : X} (h : v ≤ w) :
    gap u w ≤ gap u v := by
  rw [gap_eq_flag_aux, gap_eq_flag_aux]
  have hlen : len (u ⊓ v) ≤ len (u ⊓ w) :=
    len_mono (inf_le_inf le_rfl h)
  linarith

private theorem gap_mono_left_flag_aux {u u' v : X} (h : u ≤ u') :
    gap u v ≤ gap u' v := by
  rw [gap_eq_sup_flag_aux, gap_eq_sup_flag_aux]
  have hlen : len (u ⊔ v) ≤ len (u' ⊔ v) :=
    len_mono (sup_le_sup_right h v)
  linarith

private theorem le_shift_flag_aux (u : X) {t : ℝ} (ht : 0 ≤ t) :
    u ≤ shift u t := by
  rw [le_iff_cut]
  intro s
  rw [cut_shift]
  exact (isFil_cut u).anti (by linarith)

private theorem shift_mono_time_flag_aux (u : X) {s t : ℝ}
    (h : s ≤ t) : shift u s ≤ shift u t := by
  rw [le_iff_cut]
  intro r
  rw [cut_shift, cut_shift]
  exact (isFil_cut u).anti (by linarith)

private theorem shift_mono_flag_aux {u v : X} (h : u ≤ v) (t : ℝ) :
    shift u t ≤ shift v t := by
  rw [le_iff_cut]
  intro s
  rw [cut_shift, cut_shift]
  exact cut_mono h (s - t)

private theorem shift_anchor_eq_aux (a t : ℝ) :
    shift (anchor a : X) t = anchor (a + t) := by
  apply le_antisymm <;> rw [le_iff_cut] <;> intro s <;>
    rw [cut_shift, cut_anchor, cut_anchor] <;>
    split_ifs with h1 h2 <;>
    first
      | exact le_rfl
      | exact bot_le
      | (exfalso; linarith)

private theorem shift_shift_eq_aux (u : X) (s t : ℝ) :
    shift (shift u s) t = shift u (s + t) := by
  apply le_antisymm <;> rw [le_iff_cut] <;> intro r <;>
    rw [cut_shift, cut_shift, cut_shift,
      show r - t - s = r - (s + t) by ring]

private theorem gap_shift_flag_aux (u v : X) (t : ℝ) :
    gap (shift u t) (shift v t) = gap u v := by
  have h : gap (shift u t) (shift v t) =
      ∫ s, gap (cut u (s - t)) (cut v (s - t)) := by
    rw [← integral_gap_cut (shift u t) (shift v t)]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with s
    rw [cut_shift, cut_shift]
  have h2 := MeasureTheory.integral_sub_right_eq_self
    (μ := MeasureTheory.volume)
    (fun r => gap (cut u r) (cut v r)) t
  dsimp only at h2
  rw [h, h2, integral_gap_cut]

private theorem call_eq_flag_aux (u v : X) (t : ℝ) :
    call u v t = gap v (shift u t) := rfl

private theorem call_nonneg_flag_aux (u v : X) (t : ℝ) :
    0 ≤ call u v t := by
  rw [call_eq_flag_aux]
  exact gap_nonneg_flag_aux _ _

/-- Tails of the two `call` integrals against `anchor 0` are small
far out (`tendsto_setIntegral_of_antitone` on `Ioi (n+1)`, from
the seed `integrableOn_call`). -/
private theorem exists_call_tail_lt_aux (x : X) {η : ℝ}
    (hη : 0 < η) :
    ∃ n : ℕ, (∫ t in Set.Ioi ((n : ℝ) + 1),
        call x (anchor (0 : ℝ) : X) t) < η ∧
      (∫ t in Set.Ioi ((n : ℝ) + 1),
        call (anchor (0 : ℝ) : X) x t) < η := by
  have hinter : ⋂ n : ℕ, Set.Ioi ((n : ℝ) + 1) = ∅ := by
    ext t
    simp only [Set.mem_iInter, Set.mem_Ioi,
      Set.mem_empty_iff_false, iff_false]
    intro ht
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have htn := ht n
    have hn' : t < (n : ℝ) := hn
    linarith
  have hlim : ∀ u v : X, Tendsto
      (fun n : ℕ => ∫ t in Set.Ioi ((n : ℝ) + 1), call u v t)
      atTop (𝓝 0) := by
    intro u v
    have h : Tendsto
        (fun n : ℕ => ∫ t in Set.Ioi ((n : ℝ) + 1), call u v t)
        atTop (𝓝 (∫ t in (⋂ n : ℕ, Set.Ioi ((n : ℝ) + 1)),
          call u v t)) :=
      MeasureTheory.tendsto_setIntegral_of_antitone ?_ ?_
        ⟨0, by simpa using integrableOn_call u v 1⟩
    · rw [hinter] at h
      simpa using h
    · intro n
      exact measurableSet_Ioi
    · intro i j hij t ht
      have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      have ht' : (j : ℝ) + 1 < t := ht
      show (i : ℝ) + 1 < t
      linarith
  exact (((hlim x (anchor (0 : ℝ) : X)).eventually_lt_const hη).and
    ((hlim (anchor (0 : ℝ) : X) x).eventually_lt_const hη)).exists

/-- Area estimate: for `y` capped in `[-b, b]`, `dist x y ^ 2`
(`area_bt` / `area`) is bounded by the width `2b` times the
`d1`-gap `gap x y + gap y x` (the `call` integrand on
`(0, 2b]` is pointwise at most that) plus the two `call` tails
against `anchor 0` past `b` (for `t > 2b`,
`call x y t ≤ call x (anchor 0) (t - b)` and
`call y x t ≤ call (anchor 0) x (t - b)`). -/
private theorem dist_sq_le_aux {x y : X} {b : ℝ} (hb : 0 < b)
    (hay : anchor (-b) ≤ y) (hby : y ≤ anchor b) :
    dist x y ^ 2 ≤ 2 * (2 * b * (gap x y + gap y x) +
      (∫ t in Set.Ioi b, call x (anchor (0 : ℝ) : X) t) +
      (∫ t in Set.Ioi b, call (anchor (0 : ℝ) : X) x t)) := by
  have hint : IntegrableOn
      (fun t => call x y t + call y x t) (Set.Ioi 0) :=
    (integrableOn_call x y 0).add (integrableOn_call y x 0)
  have hsplit : (∫ t in Set.Ioi 0, call x y t + call y x t) =
      (∫ t in Set.Ioc 0 (2 * b), call x y t + call y x t) +
        ∫ t in Set.Ioi (2 * b), call x y t + call y x t := by
    have hunion : Set.Ioc 0 (2 * b) ∪ Set.Ioi (2 * b) =
        Set.Ioi 0 := by
      ext t
      simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
      constructor
      · rintro (⟨h1, -⟩ | h)
        · exact h1
        · linarith
      · intro ht
        rcases le_or_gt t (2 * b) with h | h
        · exact Or.inl ⟨ht, h⟩
        · exact Or.inr h
    rw [← hunion, MeasureTheory.setIntegral_union
      Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set fun t ht => ht.1)
      (hint.mono_set fun t ht => by
        show (0 : ℝ) < t
        have ht' : 2 * b < t := ht
        linarith)]
  have hbound1 : (∫ t in Set.Ioc 0 (2 * b),
        call x y t + call y x t) ≤
      2 * b * (gap x y + gap y x) := by
    calc (∫ t in Set.Ioc 0 (2 * b), call x y t + call y x t)
        ≤ (gap y x + gap x y) * (2 * b - 0) :=
          setIntegral_Ioc_le_aux
            (hint.mono_set fun t ht => ht.1) (by linarith)
            (fun t ht => by
              rw [call_eq_flag_aux, call_eq_flag_aux]
              exact add_le_add
                (gap_anti_right_flag_aux
                  (le_shift_flag_aux x ht.1.le))
                (gap_anti_right_flag_aux
                  (le_shift_flag_aux y ht.1.le)))
      _ = 2 * b * (gap x y + gap y x) := by ring
  have hbound2 : (∫ t in Set.Ioi (2 * b),
        call x y t + call y x t) ≤
      (∫ t in Set.Ioi b, call x (anchor (0 : ℝ) : X) t) +
        ∫ t in Set.Ioi b, call (anchor (0 : ℝ) : X) x t := by
    have hcall1 : (∫ t in Set.Ioi (2 * b), call x y t) ≤
        ∫ t in Set.Ioi b, call x (anchor (0 : ℝ) : X) t := by
      calc (∫ t in Set.Ioi (2 * b), call x y t)
          ≤ ∫ t in Set.Ioi (2 * b),
              call x (anchor (0 : ℝ) : X) (t - b) :=
            MeasureTheory.setIntegral_mono_on
              (integrableOn_call x y (2 * b))
              (integrableOn_Ioi_sub_aux
                (by simpa [show 2 * b - b = b by ring] using
                  integrableOn_call x (anchor (0 : ℝ) : X) b))
              measurableSet_Ioi
              (fun t ht => by
                rw [call_eq_flag_aux, call_eq_flag_aux]
                calc gap y (shift x t)
                    ≤ gap (anchor b : X) (shift x t) :=
                      gap_mono_left_flag_aux hby
                  _ = gap (anchor (0 : ℝ) : X) (shift x (t - b)) := by
                      have h := gap_shift_flag_aux
                        (anchor b : X) (shift x t) (-b)
                      rw [shift_anchor_eq_aux, shift_shift_eq_aux,
                        add_neg_cancel] at h
                      exact h.symm)
        _ = ∫ t in Set.Ioi b, call x (anchor (0 : ℝ) : X) t := by
            have h := integral_Ioi_sub_aux
              (call x (anchor (0 : ℝ) : X)) (2 * b) b
            rwa [show 2 * b - b = b by ring] at h
    have hcall2 : (∫ t in Set.Ioi (2 * b), call y x t) ≤
        ∫ t in Set.Ioi b, call (anchor (0 : ℝ) : X) x t := by
      calc (∫ t in Set.Ioi (2 * b), call y x t)
          ≤ ∫ t in Set.Ioi (2 * b),
              call (anchor (0 : ℝ) : X) x (t - b) :=
            MeasureTheory.setIntegral_mono_on
              (integrableOn_call y x (2 * b))
              (integrableOn_Ioi_sub_aux
                (by simpa [show 2 * b - b = b by ring] using
                  integrableOn_call (anchor (0 : ℝ) : X) x b))
              measurableSet_Ioi
              (fun t ht => by
                rw [call_eq_flag_aux, call_eq_flag_aux]
                calc gap x (shift y t)
                    ≤ gap x (anchor (t - b) : X) :=
                      gap_anti_right_flag_aux (by
                        have hanc : (anchor (t - b) : X) =
                            shift (anchor (-b) : X) t := by
                          rw [shift_anchor_eq_aux]
                          congr 1
                          ring
                        rw [hanc]
                        exact shift_mono_flag_aux hay t)
                  _ = gap x (shift (anchor (0 : ℝ) : X) (t - b)) := by
                      rw [shift_anchor_eq_aux, zero_add])
        _ = ∫ t in Set.Ioi b, call (anchor (0 : ℝ) : X) x t := by
            have h := integral_Ioi_sub_aux
              (call (anchor (0 : ℝ) : X) x) (2 * b) b
            rwa [show 2 * b - b = b by ring] at h
    calc (∫ t in Set.Ioi (2 * b), call x y t + call y x t)
        = (∫ t in Set.Ioi (2 * b), call x y t) +
            ∫ t in Set.Ioi (2 * b), call y x t :=
          MeasureTheory.integral_add
            (integrableOn_call x y (2 * b))
            (integrableOn_call y x (2 * b))
      _ ≤ (∫ t in Set.Ioi b, call x (anchor (0 : ℝ) : X) t) +
            ∫ t in Set.Ioi b, call (anchor (0 : ℝ) : X) x t :=
          add_le_add hcall1 hcall2
  have hdistEq : dist x y ^ 2 =
      2 * ∫ t in Set.Ioi 0, call x y t + call y x t := by
    rw [← area_bt, area]
  rw [hdistEq, hsplit]
  linarith [hbound1, hbound2]

/-- ShaFiniteness `IsBasisLattice.dense_simpleOn`
(source `Flags/SimpleDensity.lean`, imported by
`C03/Slope/RFlag.lean`; the seed does not export
`SimpleOn`/`IsBasisLattice` themselves, cf. the local
definitions above, so there is no seed lemma to call).
Rounding proof: fix `x` and `ε > 0`.  Take
`a = -2(n+1)`, `b = 2(n+1)` with the two `call` tails against
`anchor 0` past `n+1` below `ε^2/64`
(`exists_call_tail_lt_aux`, from `integrableOn_call`), a
uniform grid `g i = a + i * mesh` (`i ≤ m`, `g m = b`) of
mesh with `mesh * (len ⊤ - len ⊥ + 1) < ε^2/(64(b-a))`, and
`W' i ∈ S` with `dist (W' i) (cut x (g (i+1))) < δ` by
density of `S`, `(b - a) * (m + 1) * δ = ε^2/(64(b-a))`.  The
approximant is `y = anchor a ⊔ ⨆ i < m, spike i` with
`spike i = shift (dil (g (i+1) - a) (ind (W' i))) a`
(finite sup by induction, `SimpleOn.sup_aux`; no
`assemble`/`Levels.round` needed, and the `W' i` need not
be made antitone: on `(g k, g (k+1)]`,
`W' k ≤ cut y t`, giving the `gap (cut x t) (cut y t)`
bound by antitonicity of `gap` in its second argument,
while `gap (cut y t) (cut x t)` is bounded by the sum
over `i` of `gap (cut (spike i) t) (cut x t) ≤ δ` via
`gap_sup_le_aux` / `gap_finset_sup_le_aux`, the terms
with `i < k` vanishing and those with `i ≥ k` using
`gap_triangle_aux` and `cut x (g (i+1)) ≤ cut x t`).
Distance is the cone/area metric, not `gap x y + gap y x`:
`dist_sq_le_aux` bounds `dist x y ^ 2` by twice the width
`b - a` times `gap x y + gap y x` plus the two `call` tails.
Each gap is the integral of the cut gaps
(`integral_gap_cut`), split as `Iic a` / `Ioc a b` / `Ioi b`
(`integral_split_aux`); the middle piece splits over the
grid (`setIntegral_Ioc_grid_aux`), where
`gap (cut x t) (cut y t) ≤
(len (cut x (g k)) - len (cut x (g (k+1)))) + δ`
telescopes, and the tails are `0` in one direction and
`gap (anchor a) x` resp. `gap x (anchor b)` in the other
(`cut y = ⊤` on `Iic a`, `cut y = ⊥` on `Ioi b`), each
`(b-a)` times those being at most `4` times a chosen `call`
tail by antitonicity of `call` in its time argument.
Total `dist x y ^ 2 < ε^2`.
Gap calculus is `gap_eq_aux` / `gap_triangle_aux` /
`gap_sup_le_aux` above, from seed `gap_eq`/`gap_eq_sup`
modularity. -/
theorem IsBasisLattice.dense_simpleOn (h : IsBasisLattice S)
    (hd : Dense S) : Dense {x : X | SimpleOn S x} := by
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨n, htailCall1, htailCall2⟩ :=
    exists_call_tail_lt_aux x
      (show (0 : ℝ) < ε ^ 2 / 64 by
        exact div_pos (pow_pos hε 2) (by norm_num))
  set a : ℝ := -(2 * ((n : ℝ) + 1)) with ha_def
  set b : ℝ := 2 * ((n : ℝ) + 1) with hb_def
  have hb0 : (0 : ℝ) < b := by
    rw [hb_def]
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have ha0 : a < 0 := by
    rw [ha_def]
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have ha_eq : a = -b := by rw [ha_def, hb_def]
  have hab : a < b := by linarith
  have hab_sub : (0 : ℝ) < b - a := sub_pos.mpr hab
  set C : ℝ := len (⊤ : Obj X) - len (⊥ : Obj X) + 1 with hC_def
  have hC : (0 : ℝ) < C := by
    have hlen : len (⊥ : Obj X) ≤ len (⊤ : Obj X) :=
      len_mono bot_le
    rw [hC_def]
    linarith
  obtain ⟨k, hk⟩ := exists_nat_gt
    ((b - a) * C / (ε ^ 2 / (64 * (b - a))))
  set m : ℕ := k + 1 with hm_def
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    rw [hm_def]
    exact_mod_cast Nat.succ_pos k
  set mesh : ℝ := (b - a) / (m : ℝ) with hmesh_def
  have hmeshpos : (0 : ℝ) < mesh := div_pos hab_sub hmpos
  have hmeshC : mesh * C < ε ^ 2 / (64 * (b - a)) := by
    rw [hmesh_def, div_mul_eq_mul_div, div_lt_iff₀ hmpos]
    have hk' : (b - a) * C / (ε ^ 2 / (64 * (b - a))) < (m : ℝ) :=
      lt_of_lt_of_le hk (by
        rw [hm_def]
        exact_mod_cast Nat.le_succ k)
    rw [div_lt_iff₀ (show (0 : ℝ) < ε ^ 2 / (64 * (b - a)) by
      exact div_pos (pow_pos hε 2) (mul_pos (by norm_num) hab_sub))]
      at hk'
    linarith [hk']
  have hmm : (m : ℝ) * mesh = b - a := by
    rw [hmesh_def]
    field_simp [ne_of_gt hmpos]
  set g : ℕ → ℝ := fun i => a + (i : ℝ) * mesh with hg_def
  have hg0 : g 0 = a := by simp [hg_def]
  have hgm : g m = b := by
    show a + (m : ℝ) * mesh = b
    rw [hmm]
    ring
  have hgmono : Monotone g := by
    intro i j hij
    show a + (i : ℝ) * mesh ≤ a + (j : ℝ) * mesh
    have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    have hmul := mul_le_mul_of_nonneg_right hij' hmeshpos.le
    linarith
  have hgstep : ∀ i, g (i + 1) - g i = mesh := by
    intro i
    show (a + ((i + 1 : ℕ) : ℝ) * mesh) - (a + (i : ℝ) * mesh) = mesh
    push_cast
    ring
  have hga : ∀ i, a ≤ g i := by
    intro i
    show a ≤ a + (i : ℝ) * mesh
    have hmul := mul_nonneg (Nat.cast_nonneg i) hmeshpos.le
    linarith
  have hg_gt : ∀ i, a < g (i + 1) := by
    intro i
    show a < a + ((i + 1 : ℕ) : ℝ) * mesh
    have hcast : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos i
    have hmul := mul_pos hcast hmeshpos
    linarith
  set δ : ℝ := (ε ^ 2 / (64 * (b - a))) /
    ((b - a) * ((m : ℝ) + 1)) with hδ_def
  have hδpos : (0 : ℝ) < δ :=
    div_pos (div_pos (pow_pos hε 2) (mul_pos (by norm_num) hab_sub))
      (mul_pos hab_sub (by linarith [hmpos]))
  have hδbound : (b - a) * ((m : ℝ) + 1) * δ =
      ε ^ 2 / (64 * (b - a)) := by
    rw [hδ_def]
    field_simp [ne_of_gt hab_sub,
      ne_of_gt (show (0 : ℝ) < (m : ℝ) + 1 by linarith [hmpos])]
  have hWchoice : ∀ i, ∃ W ∈ S, dist W (cut x (g (i + 1))) < δ := by
    intro i
    obtain ⟨W, hWdist, hWS⟩ :=
      (Metric.dense_iff.mp hd) (cut x (g (i + 1))) δ hδpos
    exact ⟨W, hWS, Metric.mem_ball.mp hWdist⟩
  choose W' hW'S hW'dist using hWchoice
  set spike : ℕ → X :=
    fun i => shift (dil (g (i + 1) - a) (ind (W' i))) a with hspike_def
  have hspike_simpleOn : ∀ i, SimpleOn S (spike i) := by
    intro i
    refine ⟨((simple_ind (W' i)).dil _).shift _, fun t => ?_⟩
    show cut (shift (dil (g (i + 1) - a) (ind (W' i))) a) t ∈ S
    rw [cut_spike_aux (hg_gt i)]
    split_ifs with ht1 ht2
    · exact h.top_mem
    · exact hW'S i
    · exact h.bot_mem
  have hanchor_simpleOn : SimpleOn S (anchor a) :=
    ⟨simple_anchor_aux, fun t => by
      rw [cut_anchor]
      split_ifs with ht
      · exact h.top_mem
      · exact h.bot_mem⟩
  have hex : ∀ k : ℕ, ∃ y, SimpleOn S y ∧ ∀ t,
      cut y t = cut (anchor a) t ⊔
        (Finset.range k).sup (fun i => cut (spike i) t) := by
    intro k
    induction k with
    | zero =>
      exact ⟨anchor a, hanchor_simpleOn, fun t => by simp⟩
    | succ k ih =>
      obtain ⟨y, hy, hcut⟩ := ih
      refine ⟨y ⊔ spike k,
        SimpleOn.sup_aux h.toIsSublattice hy (hspike_simpleOn k),
        fun t => ?_⟩
      rw [cut_sup, hcut t, Finset.range_add_one, Finset.sup_insert,
        sup_assoc]
      congr 1
      exact sup_comm _ _
  obtain ⟨y, hy, hcuty⟩ := hex m
  refine ⟨y, ?_, hy⟩
  have hcut_top : ∀ t ≤ a, cut y t = ⊤ := by
    intro t ht
    rw [hcuty t, cut_anchor, if_pos ht]
    exact top_sup_eq _
  have hcut_bot : ∀ t, b < t → cut y t = ⊥ := by
    intro t ht
    rw [hcuty t]
    apply le_antisymm _ bot_le
    apply sup_le
    · exact le_of_eq (by
        rw [cut_anchor, if_neg (not_le.mpr (hab.trans ht))])
    · apply Finset.sup_le
      intro i hi
      rw [Finset.mem_range] at hi
      have hle : g (i + 1) ≤ b := by
        rw [← hgm]
        exact hgmono hi
      have e : cut (spike i) t = ⊥ := by
        show cut (shift (dil (g (i + 1) - a) (ind (W' i))) a) t = ⊥
        rw [cut_spike_aux (hg_gt i),
          if_neg (not_le.mpr (hab.trans ht)),
          if_neg (not_le.mpr (lt_of_le_of_lt hle ht))]
      exact le_of_eq e
  have hmid1 : ∀ k < m, ∀ t ∈ Set.Ioc (g k) (g (k + 1)),
      gap (cut x t) (cut y t) ≤
        (len (cut x (g k)) - len (cut x (g (k + 1)))) + δ := by
    intro k hk t ht
    have hta : a < t := lt_of_le_of_lt (hga k) ht.1
    have hWle : W' k ≤ cut y t := by
      have e : cut (spike k) t = W' k := by
        show cut (shift (dil (g (k + 1) - a) (ind (W' k))) a) t = W' k
        rw [cut_spike_aux (hg_gt k), if_neg (not_le.mpr hta),
          if_pos ht.2]
      calc W' k = cut (spike k) t := e.symm
        _ ≤ (Finset.range m).sup (fun i => cut (spike i) t) :=
            Finset.le_sup (f := fun i => cut (spike i) t)
              (Finset.mem_range.mpr hk)
        _ ≤ cut y t := by
            rw [hcuty t]
            exact le_sup_right
    calc gap (cut x t) (cut y t)
        ≤ gap (cut x t) (W' k) := gap_anti_right_aux hWle
      _ ≤ gap (cut x t) (cut x (g (k + 1))) +
            gap (cut x (g (k + 1))) (W' k) :=
          gap_triangle_aux _ _ _
      _ ≤ (len (cut x (g k)) - len (cut x (g (k + 1)))) + δ := by
          apply add_le_add
          · have e : gap (cut x t) (cut x (g (k + 1))) =
                len (cut x t) - len (cut x (g (k + 1))) := by
              rw [gap_eq_aux,
                inf_eq_right.mpr ((isFil_cut x).anti ht.2)]
            rw [e]
            have hlen : len (cut x t) ≤ len (cut x (g k)) :=
              len_mono ((isFil_cut x).anti ht.1.le)
            linarith
          · calc gap (cut x (g (k + 1))) (W' k)
                ≤ dist (cut x (g (k + 1))) (W' k) :=
                  gap_le_dist_aux _ _
              _ = dist (W' k) (cut x (g (k + 1))) := dist_comm _ _
              _ ≤ δ := (hW'dist k).le
  have hmid2 : ∀ k < m, ∀ t ∈ Set.Ioc (g k) (g (k + 1)),
      gap (cut y t) (cut x t) ≤ (m : ℝ) * δ := by
    intro k hk t ht
    have hta : a < t := lt_of_le_of_lt (hga k) ht.1
    have hterm : ∀ i ∈ Finset.range m,
        gap (cut (spike i) t) (cut x t) ≤ δ := by
      intro i hi
      by_cases hik : i < k
      · have e : cut (spike i) t = ⊥ := by
          show cut (shift (dil (g (i + 1) - a) (ind (W' i))) a) t = ⊥
          rw [cut_spike_aux (hg_gt i), if_neg (not_le.mpr hta),
            if_neg (not_le.mpr
              (lt_of_le_of_lt (hgmono hik) ht.1))]
        rw [e, gap_bot_aux]
        exact hδpos.le
      · have hki : k ≤ i := le_of_not_gt hik
        have hle : t ≤ g (i + 1) :=
          ht.2.trans (hgmono (Nat.succ_le_succ hki))
        have e : cut (spike i) t = W' i := by
          show cut (shift (dil (g (i + 1) - a) (ind (W' i))) a) t =
            W' i
          rw [cut_spike_aux (hg_gt i), if_neg (not_le.mpr hta),
            if_pos hle]
        rw [e]
        calc gap (W' i) (cut x t)
            ≤ gap (W' i) (cut x (g (i + 1))) +
                gap (cut x (g (i + 1))) (cut x t) :=
              gap_triangle_aux _ _ _
          _ ≤ δ + 0 :=
              add_le_add
                (le_trans (gap_le_dist_aux _ _) (hW'dist i).le)
                (le_of_eq (gap_of_le_aux
                  ((isFil_cut x).anti hle)))
          _ = δ := add_zero δ
    calc gap (cut y t) (cut x t)
        ≤ gap (cut (anchor a) t) (cut x t) +
            gap ((Finset.range m).sup
              (fun i => cut (spike i) t)) (cut x t) := by
          rw [hcuty t]
          exact gap_sup_le_aux _ _ _
      _ ≤ 0 + ∑ i ∈ Finset.range m,
            gap (cut (spike i) t) (cut x t) := by
          apply add_le_add
          · rw [cut_anchor, if_neg (not_le.mpr hta), gap_bot_aux]
          · exact gap_finset_sup_le_aux _ _ _
      _ ≤ (m : ℝ) * δ := by
          rw [zero_add]
          calc ∑ i ∈ Finset.range m,
                gap (cut (spike i) t) (cut x t)
              ≤ ∑ _i ∈ Finset.range m, δ :=
                Finset.sum_le_sum hterm
            _ = (m : ℝ) * δ := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmidInt1 :
      (∫ t in Set.Ioc a b, gap (cut x t) (cut y t)) ≤
        mesh * (len (⊤ : Obj X) - len (⊥ : Obj X)) + (b - a) * δ := by
    have hsplit :
        (∫ t in Set.Ioc a b, gap (cut x t) (cut y t)) =
          ∑ k ∈ Finset.range m,
            ∫ t in Set.Ioc (g k) (g (k + 1)),
              gap (cut x t) (cut y t) := by
      rw [← hg0, ← hgm]
      exact setIntegral_Ioc_grid_aux (integrable_gap_cut x y)
        hgmono m
    rw [hsplit]
    calc ∑ k ∈ Finset.range m,
          ∫ t in Set.Ioc (g k) (g (k + 1)), gap (cut x t) (cut y t)
        ≤ ∑ k ∈ Finset.range m,
            mesh * ((len (cut x (g k)) -
              len (cut x (g (k + 1)))) + δ) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [Finset.mem_range] at hk
          have hle := setIntegral_Ioc_le_aux
            (integrable_gap_cut x y).integrableOn
            (hgmono (Nat.le_succ k))
            (hmid1 k hk)
          rw [hgstep k, mul_comm] at hle
          exact hle
      _ = mesh * (len (cut x a) - len (cut x b)) + (b - a) * δ := by
          have hsum :
              ∑ k ∈ Finset.range m,
                  mesh * ((len (cut x (g k)) -
                    len (cut x (g (k + 1)))) + δ) =
                mesh * (∑ k ∈ Finset.range m,
                  (len (cut x (g k)) - len (cut x (g (k + 1))))) +
                  (m : ℝ) * mesh * δ := by
            simp only [mul_add, Finset.sum_add_distrib,
              ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul]
            ring
          rw [hsum,
            sum_range_sub_aux (fun i => len (cut x (g i))) m,
            hg0, hgm, hmm]
      _ ≤ mesh * (len (⊤ : Obj X) - len (⊥ : Obj X)) +
            (b - a) * δ := by
          apply add_le_add _ le_rfl
          apply mul_le_mul_of_nonneg_left _ hmeshpos.le
          have h1 : len (cut x a) ≤ len (⊤ : Obj X) :=
            len_mono le_top
          have h2 : len (⊥ : Obj X) ≤ len (cut x b) :=
            len_mono bot_le
          linarith
  have hmidInt2 :
      (∫ t in Set.Ioc a b, gap (cut y t) (cut x t)) ≤
        (b - a) * ((m : ℝ) * δ) := by
    have hsplit :
        (∫ t in Set.Ioc a b, gap (cut y t) (cut x t)) =
          ∑ k ∈ Finset.range m,
            ∫ t in Set.Ioc (g k) (g (k + 1)),
              gap (cut y t) (cut x t) := by
      rw [← hg0, ← hgm]
      exact setIntegral_Ioc_grid_aux (integrable_gap_cut y x)
        hgmono m
    rw [hsplit]
    calc ∑ k ∈ Finset.range m,
          ∫ t in Set.Ioc (g k) (g (k + 1)), gap (cut y t) (cut x t)
        ≤ ∑ _k ∈ Finset.range m, (m : ℝ) * δ * mesh := by
          apply Finset.sum_le_sum
          intro k hk
          rw [Finset.mem_range] at hk
          have hle := setIntegral_Ioc_le_aux
            (integrable_gap_cut y x).integrableOn
            (hgmono (Nat.le_succ k))
            (hmid2 k hk)
          rwa [hgstep k] at hle
      _ = (b - a) * ((m : ℝ) * δ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          linear_combination ((m : ℝ) * δ) * hmm
  have htail_f_left :
      (∫ t in Set.Iic a, gap (cut x t) (cut y t)) = 0 := by
    have e : (∫ t in Set.Iic a, gap (cut x t) (cut y t)) =
        ∫ _t in Set.Iic a, (0 : ℝ) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Iic
        (fun t ht => by
          rw [hcut_top t ht]
          exact gap_top_right_aux _)
    rw [e]
    simp
  have htail_g_right :
      (∫ t in Set.Ioi b, gap (cut y t) (cut x t)) = 0 := by
    have e : (∫ t in Set.Ioi b, gap (cut y t) (cut x t)) =
        ∫ _t in Set.Ioi b, (0 : ℝ) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
        (fun t ht => by
          rw [hcut_bot t ht]
          exact gap_bot_aux _)
    rw [e]
    simp
  have hgapR : gap x (anchor b) =
      ∫ t in Set.Ioi b, gap (cut x t) (cut y t) := by
    have hleft : (∫ t in Set.Iic a,
        gap (cut x t) (cut (anchor b) t)) = 0 := by
      have e : (∫ t in Set.Iic a,
          gap (cut x t) (cut (anchor b) t)) =
          ∫ _t in Set.Iic a, (0 : ℝ) :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Iic
          (fun t ht => by
            rw [cut_anchor, if_pos (ht.trans hab.le)]
            exact gap_top_right_aux _)
      rw [e]
      simp
    have hmid : (∫ t in Set.Ioc a b,
        gap (cut x t) (cut (anchor b) t)) = 0 := by
      have e : (∫ t in Set.Ioc a b,
          gap (cut x t) (cut (anchor b) t)) =
          ∫ _t in Set.Ioc a b, (0 : ℝ) :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
          (fun t ht => by
            rw [cut_anchor, if_pos ht.2]
            exact gap_top_right_aux _)
      rw [e]
      simp
    have hright : (∫ t in Set.Ioi b,
        gap (cut x t) (cut (anchor b) t)) =
        ∫ t in Set.Ioi b, gap (cut x t) (cut y t) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
        (fun t ht => by
          rw [hcut_bot t ht, cut_anchor,
            if_neg (not_le.mpr ht)])
    rw [← integral_gap_cut x (anchor b),
      integral_split_aux (integrable_gap_cut x (anchor b)) hab.le]
    linarith [hleft, hmid, hright]
  have hgapL : gap (anchor a) x =
      ∫ t in Set.Iic a, gap (cut y t) (cut x t) := by
    have hleft : (∫ t in Set.Iic a,
        gap (cut (anchor a) t) (cut x t)) =
        ∫ t in Set.Iic a, gap (cut y t) (cut x t) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Iic
        (fun t ht => by
          rw [cut_anchor, if_pos (show t ≤ a from ht),
            hcut_top t ht])
    have hmid : (∫ t in Set.Ioc a b,
        gap (cut (anchor a) t) (cut x t)) = 0 := by
      have e : (∫ t in Set.Ioc a b,
          gap (cut (anchor a) t) (cut x t)) =
          ∫ _t in Set.Ioc a b, (0 : ℝ) :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
          (fun t ht => by
            rw [cut_anchor, if_neg (not_le.mpr ht.1)]
            exact gap_bot_aux _)
      rw [e]
      simp
    have hright : (∫ t in Set.Ioi b,
        gap (cut (anchor a) t) (cut x t)) = 0 := by
      have e : (∫ t in Set.Ioi b,
          gap (cut (anchor a) t) (cut x t)) =
          ∫ _t in Set.Ioi b, (0 : ℝ) :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
          (fun t ht => by
            rw [cut_anchor,
              if_neg (not_le.mpr (hab.trans ht))]
            exact gap_bot_aux _)
      rw [e]
      simp
    rw [← integral_gap_cut (anchor a) x,
      integral_split_aux (integrable_gap_cut (anchor a) x) hab.le]
    linarith [hleft, hmid, hright]
  have hgapxy : gap x y =
      (∫ t in Set.Ioc a b, gap (cut x t) (cut y t)) +
        gap x (anchor b) := by
    rw [← integral_gap_cut x y,
      integral_split_aux (integrable_gap_cut x y) hab.le]
    linarith [htail_f_left, hgapR]
  have hgapyx : gap y x =
      (∫ t in Set.Ioc a b, gap (cut y t) (cut x t)) +
        gap (anchor a) x := by
    rw [← integral_gap_cut y x,
      integral_split_aux (integrable_gap_cut y x) hab.le]
    linarith [htail_g_right, hgapL]
  have hay : anchor a ≤ y := by
    rw [le_iff_cut]
    intro t
    rw [cut_anchor]
    split_ifs with ht
    · rw [hcut_top t ht]
    · exact bot_le
  have hby : y ≤ anchor b := by
    rw [le_iff_cut]
    intro t
    rw [cut_anchor]
    split_ifs with ht
    · exact le_top
    · rw [hcut_bot t (not_le.mp ht)]
  have hcallTailBound : ∀ u v : X, Antitone (call u v) →
      (b - a) * call u v b ≤
        4 * ∫ t in Set.Ioi ((n : ℝ) + 1), call u v t := by
    intro u v hanti
    have hmR : (0 : ℝ) < (n : ℝ) + 1 := by
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hmb : (n : ℝ) + 1 < b := by
      rw [hb_def]
      linarith [hmR]
    have hge : ((n : ℝ) + 1) * call u v b ≤
        ∫ t in Set.Ioc ((n : ℝ) + 1) b, call u v t := by
      have h := setIntegral_Ioc_ge_aux (f := call u v)
        (a := (n : ℝ) + 1) (b := b) (C := call u v b)
        ((integrableOn_call u v ((n : ℝ) + 1)).mono_set
          fun t ht => ht.1)
        hmb.le (fun t ht => hanti ht.2)
      have hbm : b - ((n : ℝ) + 1) = (n : ℝ) + 1 := by
        rw [hb_def]
        ring
      rw [hbm] at h
      linarith [h]
    have hle : (∫ t in Set.Ioc ((n : ℝ) + 1) b, call u v t) ≤
        ∫ t in Set.Ioi ((n : ℝ) + 1), call u v t := by
      have hsplit : (∫ t in Set.Ioi ((n : ℝ) + 1), call u v t) =
          (∫ t in Set.Ioc ((n : ℝ) + 1) b, call u v t) +
            ∫ t in Set.Ioi b, call u v t := by
        have hunion : Set.Ioc ((n : ℝ) + 1) b ∪ Set.Ioi b =
            Set.Ioi ((n : ℝ) + 1) := by
          ext t
          simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
          constructor
          · rintro (⟨h1, -⟩ | h)
            · exact h1
            · linarith [hmb]
          · intro ht
            rcases le_or_gt t b with h | h
            · exact Or.inl ⟨ht, h⟩
            · exact Or.inr h
        have hInt : IntegrableOn (call u v)
            (Set.Ioc ((n : ℝ) + 1) b) :=
          (integrableOn_call u v ((n : ℝ) + 1)).mono_set
            fun t ht => ht.1
        rw [← hunion, MeasureTheory.setIntegral_union
          Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          hInt (integrableOn_call u v b)]
      have hnonneg : (0 : ℝ) ≤ ∫ t in Set.Ioi b, call u v t :=
        MeasureTheory.setIntegral_nonneg measurableSet_Ioi
          fun t _ => call_nonneg_flag_aux u v t
      linarith [hsplit, hnonneg]
    calc (b - a) * call u v b
        = 4 * (((n : ℝ) + 1) * call u v b) := by
          rw [ha_def, hb_def]
          ring
      _ ≤ 4 * ∫ t in Set.Ioi ((n : ℝ) + 1), call u v t := by
          linarith [hge, hle]
  have hantiR : Antitone (call (anchor (0 : ℝ) : X) x) := by
    intro s t hst
    rw [call_eq_flag_aux, call_eq_flag_aux,
      shift_anchor_eq_aux, shift_anchor_eq_aux, zero_add, zero_add]
    exact gap_anti_right_flag_aux (anchor_mono hst)
  have hantiL : Antitone (call x (anchor (0 : ℝ) : X)) := by
    intro s t hst
    rw [call_eq_flag_aux, call_eq_flag_aux]
    exact gap_anti_right_flag_aux
      (shift_mono_time_flag_aux x hst)
  have hcallR_eq : call (anchor (0 : ℝ) : X) x b =
      gap x (anchor b) := by
    rw [call_eq_flag_aux, shift_anchor_eq_aux, zero_add]
  have hcallL_eq : call x (anchor (0 : ℝ) : X) b =
      gap (anchor a) x := by
    have h := gap_shift_flag_aux (anchor (0 : ℝ) : X) (shift x b) (-b)
    rw [shift_anchor_eq_aux, shift_shift_eq_aux, zero_add,
      add_neg_cancel, shift_zero] at h
    rw [← ha_eq] at h
    rw [call_eq_flag_aux]
    exact h.symm
  have htailGapR : (b - a) * gap x (anchor b) ≤
      4 * ∫ t in Set.Ioi ((n : ℝ) + 1),
        call (anchor (0 : ℝ) : X) x t := by
    rw [← hcallR_eq]
    exact hcallTailBound _ _ hantiR
  have htailGapL : (b - a) * gap (anchor a) x ≤
      4 * ∫ t in Set.Ioi ((n : ℝ) + 1),
        call x (anchor (0 : ℝ) : X) t := by
    rw [← hcallL_eq]
    exact hcallTailBound _ _ hantiL
  have hδsum : (b - a) * δ + (b - a) * ((m : ℝ) * δ) =
      ε ^ 2 / (64 * (b - a)) := by
    linear_combination hδbound
  have hmeshC' :
      mesh * (len (⊤ : Obj X) - len (⊥ : Obj X)) ≤ mesh * C :=
    mul_le_mul_of_nonneg_left (by rw [hC_def]; linarith)
      hmeshpos.le
  have hmiddle : (b - a) *
        ((∫ t in Set.Ioc a b, gap (cut x t) (cut y t)) +
          ∫ t in Set.Ioc a b, gap (cut y t) (cut x t)) ≤
      ε ^ 2 / 32 := by
    have hsumMid : (∫ t in Set.Ioc a b, gap (cut x t) (cut y t)) +
          (∫ t in Set.Ioc a b, gap (cut y t) (cut x t)) ≤
        mesh * C + ε ^ 2 / (64 * (b - a)) := by
      linarith [hmidInt1, hmidInt2, hmeshC', hδsum]
    have heq : (b - a) * (ε ^ 2 / (64 * (b - a))) = ε ^ 2 / 64 := by
      field_simp [ne_of_gt hab_sub]
    have hmul := mul_le_mul_of_nonneg_left hsumMid hab_sub.le
    have hmul2 := mul_lt_mul_of_pos_left hmeshC hab_sub
    rw [heq] at hmul2
    have hdistrib : (b - a) * (mesh * C + ε ^ 2 / (64 * (b - a))) =
        (b - a) * (mesh * C) + ε ^ 2 / 64 := by
      rw [mul_add, heq]
    linarith [hmul, hmul2, hdistrib, pow_pos hε 2]
  have hdistSq : dist x y ^ 2 < ε ^ 2 := by
    have hay' : anchor (-b) ≤ y := by
      rwa [← ha_eq]
    have hbound := dist_sq_le_aux hb0 hay' hby
    have hba : b - a = 2 * b := by
      rw [ha_def, hb_def]
      ring
    have heq2 : 2 * b * (gap x y + gap y x) =
        (b - a) * ((∫ t in Set.Ioc a b, gap (cut x t) (cut y t)) +
          ∫ t in Set.Ioc a b, gap (cut y t) (cut x t)) +
          ((b - a) * gap x (anchor b) +
            (b - a) * gap (anchor a) x) := by
      rw [hgapxy, hgapyx, ← hba]
      ring
    have htail1' : (∫ t in Set.Ioi b,
        call x (anchor (0 : ℝ) : X) t) ≤
        ∫ t in Set.Ioi ((n : ℝ) + 1),
          call x (anchor (0 : ℝ) : X) t := by
      have hmR : (0 : ℝ) < (n : ℝ) + 1 := by
        have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      have hmb : (n : ℝ) + 1 < b := by
        rw [hb_def]
        linarith [hmR]
      have hsplit : (∫ t in Set.Ioi ((n : ℝ) + 1),
            call x (anchor (0 : ℝ) : X) t) =
          (∫ t in Set.Ioc ((n : ℝ) + 1) b,
            call x (anchor (0 : ℝ) : X) t) +
            ∫ t in Set.Ioi b, call x (anchor (0 : ℝ) : X) t := by
        have hunion : Set.Ioc ((n : ℝ) + 1) b ∪ Set.Ioi b =
            Set.Ioi ((n : ℝ) + 1) := by
          ext t
          simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
          constructor
          · rintro (⟨h1, -⟩ | h)
            · exact h1
            · linarith [hmb]
          · intro ht
            rcases le_or_gt t b with h | h
            · exact Or.inl ⟨ht, h⟩
            · exact Or.inr h
        rw [← hunion, MeasureTheory.setIntegral_union
          Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          ((integrableOn_call x (anchor (0 : ℝ) : X)
            ((n : ℝ) + 1)).mono_set fun t ht => ht.1)
          (integrableOn_call x (anchor (0 : ℝ) : X) b)]
      have hnonneg : (0 : ℝ) ≤ ∫ t in Set.Ioc ((n : ℝ) + 1) b,
          call x (anchor (0 : ℝ) : X) t :=
        MeasureTheory.setIntegral_nonneg measurableSet_Ioc
          fun t _ => call_nonneg_flag_aux _ _ _
      linarith [hsplit, hnonneg]
    have htail2' : (∫ t in Set.Ioi b,
        call (anchor (0 : ℝ) : X) x t) ≤
        ∫ t in Set.Ioi ((n : ℝ) + 1),
          call (anchor (0 : ℝ) : X) x t := by
      have hmR : (0 : ℝ) < (n : ℝ) + 1 := by
        have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      have hmb : (n : ℝ) + 1 < b := by
        rw [hb_def]
        linarith [hmR]
      have hsplit : (∫ t in Set.Ioi ((n : ℝ) + 1),
            call (anchor (0 : ℝ) : X) x t) =
          (∫ t in Set.Ioc ((n : ℝ) + 1) b,
            call (anchor (0 : ℝ) : X) x t) +
            ∫ t in Set.Ioi b, call (anchor (0 : ℝ) : X) x t := by
        have hunion : Set.Ioc ((n : ℝ) + 1) b ∪ Set.Ioi b =
            Set.Ioi ((n : ℝ) + 1) := by
          ext t
          simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
          constructor
          · rintro (⟨h1, -⟩ | h)
            · exact h1
            · linarith [hmb]
          · intro ht
            rcases le_or_gt t b with h | h
            · exact Or.inl ⟨ht, h⟩
            · exact Or.inr h
        rw [← hunion, MeasureTheory.setIntegral_union
          Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          ((integrableOn_call (anchor (0 : ℝ) : X) x
            ((n : ℝ) + 1)).mono_set fun t ht => ht.1)
          (integrableOn_call (anchor (0 : ℝ) : X) x b)]
      have hnonneg : (0 : ℝ) ≤ ∫ t in Set.Ioc ((n : ℝ) + 1) b,
          call (anchor (0 : ℝ) : X) x t :=
        MeasureTheory.setIntegral_nonneg measurableSet_Ioc
          fun t _ => call_nonneg_flag_aux _ _ _
      linarith [hsplit, hnonneg]
    linarith [hbound, heq2, hmiddle, htailGapL, htailGapR,
      htailCall1, htailCall2, htail1', htail2', pow_pos hε 2]
  rw [Metric.mem_ball, dist_comm]
  by_contra hcon
  push_neg at hcon
  have hsq : ε * ε ≤ dist x y * dist x y :=
    mul_le_mul hcon hcon hε.le (hε.le.trans hcon)
  rw [pow_two, pow_two] at hdistSq
  linarith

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

/-- Cut map induced by `f` (source `C05/Geom/Via.lean` `Via.cutMap`;
the `Push`/`pushF` layer itself is not in the seed, so the needed
`IsFil`/`assemble` argument is transplanted here). -/
def cutMap (A : Set.Iic U) : Set.Iic V := ⟨f A.1, h.le A.2⟩

theorem dist_cutMap_le (A B : Set.Iic U) :
    dist (h.cutMap A) (h.cutMap B) ≤ c * dist A B := by
  show dist (f A.1) (f B.1) ≤ c * dist A.1 B.1
  calc dist (f A.1) (f B.1)
      = gap (f A.1) (f B.1) + gap (f B.1) (f A.1) := rfl
    _ ≤ c * gap A.1 B.1 + c * gap B.1 A.1 :=
        add_le_add (h.gap_f A.2 B.2) (h.gap_f B.2 A.2)
    _ = c * dist A.1 B.1 := (mul_add c _ _).symm

theorem isFil_cutMap (x : U.Flag) :
    IsFil (fun t => h.cutMap (cut x t)) where
  anti s t hst := h.mono_f (atCut_antitone x hst) (x.atCut_le s)
  left t := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg)
      (fun s => h.dist_cutMap_le (cut x s) (cut x t)) ?_
    have hlim := tendsto_iff_dist_tendsto_zero.mp ((isFil_cut x).left t)
    simpa using hlim.const_mul c
  tail := by
    have hlen : Antitone fun t => len (h.cutMap (cut x t)) :=
      fun s t hst =>
        len_mono (h.mono_f (atCut_antitone x hst) (x.atCut_le s))
    have hmeas : AEStronglyMeasurable
        (fun t => (1 + |t|) * tailLen (fun t => h.cutMap (cut x t)) t)
        MeasureTheory.volume := by
      have htail : AEStronglyMeasurable
          (tailLen fun t => h.cutMap (cut x t)) MeasureTheory.volume := by
        unfold tailLen
        exact (hlen.measurable.sub
          ((measurable_const).ite measurableSet_Iic
            measurable_const)).aestronglyMeasurable
      exact ((measurable_const.add measurable_id.abs).aestronglyMeasurable).mul
        htail
    refine ((isFil_cut x).tail.abs.const_mul c).mono' hmeas
      (Filter.Eventually.of_forall fun t => ?_)
    have hA : x.atCut t ≤ U := x.atCut_le t
    have h1 : (0 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
    unfold tailLen total
    split_ifs with ht
    · have hg := h.gap_f le_rfl hA
      rw [h.top, gap_eq, gap_eq, inf_eq_right.mpr (h.le hA),
        inf_eq_right.mpr hA] at hg
      show ‖(1 + |t|) * (len (f (x.atCut t)) - len V)‖ ≤
        c * |(1 + |t|) * (len (x.atCut t) - len U)|
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h1,
        abs_of_nonpos (sub_nonpos.mpr (len_mono (h.le hA))),
        abs_of_nonpos (sub_nonpos.mpr (len_mono hA))]
      have := mul_le_mul_of_nonneg_left hg h1
      linarith [this]
    · have hg := h.gap_f hA bot_le
      rw [h.bot, gap_eq, gap_eq, inf_bot_eq, inf_bot_eq,
        Cut.len_bot (C := D), Cut.len_bot (C := C),
        sub_zero, sub_zero] at hg
      show ‖(1 + |t|) * (len (f (x.atCut t)) - 0)‖ ≤
        c * |(1 + |t|) * (len (x.atCut t) - 0)|
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h1,
        sub_zero, sub_zero, abs_of_nonneg (Cut.len_nonneg (f (x.atCut t))),
        abs_of_nonneg (Cut.len_nonneg (x.atCut t))]
      have := mul_le_mul_of_nonneg_left hg h1
      linarith [this]

theorem cut (x : U.Flag) (t : ℝ) : (F x).atCut t = f (x.atCut t) := by
  have e : F x = assemble V.Flag fun s =>
      h.cutMap (Conjectures.Bsd.SeedC03.HeckeWeil.AR.cut x s) := by
    rw [h.eq]
    apply Cut.ofCuts_eq
    intro s
    show f (x.atCut s) =
      (Conjectures.Bsd.SeedC03.HeckeWeil.AR.cut
        (assemble V.Flag fun s =>
          h.cutMap (Conjectures.Bsd.SeedC03.HeckeWeil.AR.cut x s)) s).1
    rw [cut_assemble (h.isFil_cutMap x)]
    rfl
  rw [e]
  show (Conjectures.Bsd.SeedC03.HeckeWeil.AR.cut
      (assemble V.Flag fun s =>
        h.cutMap (Conjectures.Bsd.SeedC03.HeckeWeil.AR.cut x s)) t).1 =
    f (x.atCut t)
  rw [cut_assemble (h.isFil_cutMap x)]
  rfl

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

/-- Push gap estimate (source `C05/Geom/Via.lean`
`Via.gap_map_le`, via `Push.gap_pushF_le` in
`C05/Geom/Push.lean`).  Transplanted proof: integrate the
cut-level estimate `gap_f` against `integral_gap_cut`.
Seed API (confirmed run 51652855767): `integral_gap_cut`
has the integral on the left,
`∫ t, gap (cut x t) (cut y t) = gap x y`, so it is rewritten
backwards; `integrable_gap_cut` as used below. -/
theorem gap_map_le (x y : U.Flag) : gap (F x) (F y) ≤ c * gap x y := by
  rw [← integral_gap_cut (F x) (F y), ← integral_gap_cut x y,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_mono (integrable_gap_cut (F x) (F y))
    ((integrable_gap_cut x y).const_mul c) (fun t => ?_)
  -- Qualify the seed `cut`: bare `cut` here resolves to `Via.cut`
  -- (current namespace shadows the opened `AR.cut`), whose first
  -- explicit argument is the `Via` hypothesis `h`.
  have e1 : Conjectures.Bsd.SeedC03.HeckeWeil.AR.cut (F x) t =
      h.cutMap (Conjectures.Bsd.SeedC03.HeckeWeil.AR.cut x t) :=
    Subtype.ext (h.cut x t)
  have e2 : Conjectures.Bsd.SeedC03.HeckeWeil.AR.cut (F y) t =
      h.cutMap (Conjectures.Bsd.SeedC03.HeckeWeil.AR.cut y t) :=
    Subtype.ext (h.cut y t)
  rw [e1, e2]
  show gap (f (x.atCut t)) (f (y.atCut t)) ≤
    c * gap (x.atCut t) (y.atCut t)
  exact h.gap_f (x.atCut_le t) (y.atCut_le t)

/-- Push call estimate (source `Via.call_map_le`). -/
theorem call_map_le (x y : U.Flag) (t : ℝ) :
    call (F x) (F y) t ≤ c * call x y t := by
  unfold call
  rw [← h.map_shift]
  exact h.gap_map_le y (shift x t)

/-- Push distance estimate (source `Via.dist_map_sq_le`, via
`Push.dist_pushF_sq_le`).  Transplanted proof: integrate
`call_map_le` against the area formula
`dist x y ^ 2 = 2 * area x y`,
`area x y = ∫ t in Ioi 0, call x y t + call y x t`
(cf. `C04/Join/FlagConeMetric.lean` `area_formula`).
Seed API (confirmed run 51652855767): `area_bt` has
`area` on the left (`2 * area x y = dist x y ^ 2` form, so
rewritten backwards to introduce `area`, then `area`
unfolds to the `Ioi 0` call integral, as in source
`C04/Join/FlagConeMetric.lean` `area_formula`), and
`integrableOn_call x y : ∀ s, IntegrableOn (call x y)
(Ioi s) volume`, so the endpoint `0` is supplied before
`.add`. -/
theorem dist_map_sq_le (x y : U.Flag) :
    dist (F x) (F y) ^ 2 ≤ c * dist x y ^ 2 := by
  calc dist (F x) (F y) ^ 2
      = 2 * ∫ t in Set.Ioi (0 : ℝ),
          (call (F x) (F y) t + call (F y) (F x) t) := by
        rw [← area_bt, area]
    _ ≤ 2 * ∫ t in Set.Ioi (0 : ℝ), c * (call x y t + call y x t) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine MeasureTheory.setIntegral_mono_on
          ((integrableOn_call (F x) (F y) 0).add
            (integrableOn_call (F y) (F x) 0))
          (((integrableOn_call x y 0).add
            (integrableOn_call y x 0)).const_mul c)
          measurableSet_Ioi (fun t _ => ?_)
        rw [mul_add]
        exact add_le_add (h.call_map_le x y t) (h.call_map_le y x t)
    _ = c * dist x y ^ 2 := by
        rw [← area_bt, area, MeasureTheory.integral_const_mul]
        ring

/-- Push Lipschitz estimate (source `Via.lipschitz_map`). -/
theorem lipschitz_map : LipschitzWith (Real.sqrt c).toNNReal F :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg c)]
    refine le_of_sq_le_sq ?_
      (mul_nonneg (Real.sqrt_nonneg c) dist_nonneg)
    rw [mul_pow, Real.sq_sqrt h.nonneg]
    exact h.dist_map_sq_le x y

/-- Source `Via.continuous_map` (via `Push.continuous_pushF`);
transplanted through `dist_map_sq_le`/`lipschitz_map` above. -/
theorem continuous_map : Continuous F := h.lipschitz_map.continuous

end Via

namespace ViaGrade

variable (h : ViaGrade c f F)
include h

/-- Source `ViaGrade.len_map` (via `Grade.len_pushF` in
`C05/Geom/Push.lean`).  Transplanted proof: by
`len_eq_cut`, `len` is the integral of `tailLen (cut ·)`;
pointwise, `tailLen (cut (F x)) t = c * tailLen (cut x) t`
because `cut (F x) t = f (x.atCut t)` (`Via.cut`),
`len (f A) = c * len A` for `A ≤ U` (`len_f`), and the
totals scale the same way (`len V = len (f U) = c * len U`).
Assumes the seed exports `len_eq_cut` (cf. `tailLen`/`total`,
already used in `Via.isFil_cutMap` above). -/
theorem len_map (x : U.Flag) : len (F x) = c * len x := by
  have htot : len V = c * len U := by
    rw [← h.top]
    exact h.len_f le_rfl
  rw [len_eq_cut (F x), len_eq_cut x,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall fun t => ?_)
  have e : cut (F x) t = h.cutMap (cut x t) :=
    Subtype.ext (h.cut x t)
  unfold tailLen total
  rw [e]
  -- Beta-reduce the `integral_const_mul` lambda first, so
  -- `split_ifs` sees (and discharges) the `if t ≤ 0` on both
  -- sides; without this the `show`s below are not defeq to
  -- the goal (run 51652855767, merged lines 4486/4490).
  dsimp only
  split_ifs
  · show len (f (x.atCut t)) - len V =
      c * (len (x.atCut t) - len U)
    rw [h.len_f (x.atCut_le t), htot]
    ring
  · show len (f (x.atCut t)) - 0 = c * (len (x.atCut t) - 0)
    rw [sub_zero, sub_zero]
    exact h.len_f (x.atCut_le t)

end ViaGrade

omit [C.Length] [C.Complete] in
theorem Cut.gap_mul_right [C.Tensor] [C.Rectangle] [C.Length]
    [C.ProductLength] {X Y : C.Ob} {U V W : C.Cut}
    (hu : U ≤ X.full) (hv : V ≤ X.full) (hw : W ≤ Y.full) :
    gap (U * W) (V * W) = gap U V * len W := by
  rw [gap_eq_sup, ← Cut.sup_mul_cut, Cut.len_mul (sup_le hu hv) hw,
    Cut.len_mul hv hw, gap_eq_sup, sub_mul]

omit [C.Length] [C.Complete] in
theorem Cut.gap_mul_left [C.Tensor] [C.Rectangle] [C.Length]
    [C.ProductLength] {X Y : C.Ob} {U V W : C.Cut}
    (hu : U ≤ X.full) (hv : V ≤ Y.full) (hw : W ≤ Y.full) :
    gap (U * V) (U * W) = len U * gap V W := by
  rw [gap_eq_sup, ← Cut.mul_sup_cut, Cut.len_mul hu (sup_le hv hw),
    Cut.len_mul hu hw, gap_eq_sup, mul_sub]

namespace Ob

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length]
  [C.ProductLength] [C.Complete] [C.Ranked] (X Y : C.Ob)

/-- Cylinder flag on the left is a `ViaEmbed` (source:
`C05/Geom/CylinderFlag.lean`; `gap_f`/`inf_f` need `FlatRects`). -/
theorem via_lFlag : ViaEmbed Y.rk (· * Y.full) (X.lFlag Y) where
  nonneg := Y.rk_nonneg
  bot := Rectangle.bot_mul _
  top := (Ob.full_mul X Y).symm
  gap_f := by
    intro A B hA hB
    rw [Cut.gap_mul_right hA hB le_rfl, Ob.len_full]
    exact le_of_eq (mul_comm _ _)
  eq _ := rfl
  len_f hu := by
    rw [Cut.len_mul hu le_rfl, Ob.len_full Y]
    ring
  inf_f := by
    intro A B hA hB
    apply eq_of_len_eq
    · exact le_inf (mul_le_mul' inf_le_left le_rfl)
        (mul_le_mul' inf_le_right le_rfl)
    · have h := Cut.gap_mul_right hA hB (le_refl Y.full)
      rw [gap_eq, gap_eq, sub_mul, ← Cut.len_mul hA le_rfl] at h
      rw [Cut.len_mul (inf_le_left.trans hA) le_rfl]
      exact (sub_right_inj.mp h).symm

/-- Cylinder flag on the right is a `ViaEmbed`. -/
theorem via_rFlag : ViaEmbed X.rk (X.full * ·) (X.rFlag Y) where
  nonneg := X.rk_nonneg
  bot := Rectangle.mul_bot _
  top := (Ob.full_mul X Y).symm
  gap_f := by
    intro A B hA hB
    rw [Cut.gap_mul_left le_rfl hA hB, Ob.len_full]
  eq _ := rfl
  len_f hu := Cut.len_mul le_rfl hu
  inf_f := by
    intro A B hA hB
    apply eq_of_len_eq
    · exact le_inf (mul_le_mul' le_rfl inf_le_left)
        (mul_le_mul' le_rfl inf_le_right)
    · have h := Cut.gap_mul_left (le_refl X.full) hA hB
      rw [gap_eq, gap_eq, mul_sub, ← Cut.len_mul le_rfl hA] at h
      rw [Cut.len_mul le_rfl (inf_le_left.trans hA)]
      exact (sub_right_inj.mp h).symm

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


namespace Conjectures.Bsd.SeedC03.Sheet
variable {C D : Sheet} {F : C.Map D} {X Y : C.Ob} {U V : C.Cut} {f g : C.Arr}

theorem Ob.inl_on (X Y : C.Ob) : Arr.On (X.inl Y) X (X ⊞ Y) :=
  ⟨Ob.src_inl X Y, Ob.tgt_inl X Y⟩

theorem Ob.inr_on (X Y : C.Ob) : Arr.On (X.inr Y) Y (X ⊞ Y) :=
  ⟨Ob.src_inr X Y, Ob.tgt_inr X Y⟩

theorem Arr.Mono.rk_le [C.Length] (m : f.Mono) : Ob.rk f.src ≤ Ob.rk f.tgt :=
  m.len_eq.symm ▸ f.len_le_tgt

theorem Arr.Epi.rk_le [C.Length] (e : f.Epi) : Ob.rk f.tgt ≤ Ob.rk f.src :=
  e.len_eq.symm ▸ f.len_le_src

theorem Cut.len_one [C.Tensor] [C.Rectangle] [C.Length]
    [C.ProductLength] : len (1 : C.Cut) = 1 :=
  ProductLength.len_one

theorem Ob.rk_one [C.Tensor] [C.Rectangle] [C.Length]
    [C.ProductLength] : Ob.rk (1 : C.Ob) = 1 := by
  rw [← Ob.len_full, Ob.full_one, Cut.len_one]

theorem Ob.rk_mul [C.Tensor] [C.Rectangle] [C.Length]
    [C.ProductLength] (X Y : C.Ob) : Ob.rk (X * Y) = Ob.rk X * Ob.rk Y := by
  rw [← Ob.len_full, Ob.full_mul, Cut.len_mul le_rfl le_rfl, Ob.len_full,
    Ob.len_full]

theorem Charge.map_proj [C.Coker] (q : C.Charge) (hu : U ≤ X.full)
    (hv : V ≤ X.full) : q ((X.proj U).map V) = q.gap V U := by
  rw [q.map_eq_gap (by simpa using hv), Ob.ker_proj hu]

theorem Map.arr_inclT [C.Reg] [D.Reg] [F.Total] [F.PP] [F.StrictSub]
    (X : C.Ob) (U : C.Cut) (u : U ≤ X.full) :
    F.arr (X.incl U) = (F.ob X).incl (F.cut U) :=
  Map.StrictSub.incl (F := F) X U (F.dom_all X) (F.dom_all _) u

theorem Map.ob_subT [C.Reg] [D.Reg] [F.Total] [F.PP] [F.StrictSub]
    (X : C.Ob) (U : C.Cut) (u : U ≤ X.full) :
    F.ob (X.sub U) = (F.ob X).sub (F.cut U) := by
  simpa using congrArg Arr.src (F.arr_inclT X U u)

theorem Map.arr_projT [C.Coker] [D.Coker] [F.Total] [F.PP]
    [F.StrictQuot] (X : C.Ob) (U : C.Cut) (u : U ≤ X.full) :
    F.arr (X.proj U) = (F.ob X).proj (F.cut U) :=
  Map.StrictQuot.proj (F := F) X U (F.dom_all X) (F.dom_all _) u

theorem Map.ob_quotT [C.Coker] [D.Coker] [F.Total] [F.PP]
    [F.StrictQuot] (X : C.Ob) (U : C.Cut) (u : U ≤ X.full) :
    F.ob (X.quot U) = (F.ob X).quot (F.cut U) := by
  simpa using congrArg Arr.tgt (F.arr_projT X U u)

theorem Map.arr_subMapT [C.Reg] [D.Reg] [F.Total] [F.PP] [F.StrictSub]
    {U V : C.Cut} (hu : U ≤ f.src.full) (hv : V ≤ f.tgt.full)
    (h : f.map U ≤ V) :
    F.arr (f.subMap U V) = (F.arr f).subMap (F.cut U) (F.cut V) := by
  apply Eq.symm
  apply Arr.subMap_eq
  · rw [F.tgt_arr, Arr.tgt_subMap, F.ob_subT f.tgt V hv, F.tgt_arr]
  · have h2 := congrArg F.arr (Arr.incl_subMap h)
    rw [F.arr_compT _ _ (by rw [Arr.tgt_subMap, Ob.src_incl]),
      F.arr_compT _ _ (by rw [Ob.tgt_incl]),
      F.arr_inclT f.tgt V hv, F.arr_inclT f.src U hu] at h2
    rw [← F.src_arr, ← F.tgt_arr] at h2
    exact h2

theorem Map.arr_quotMapT [C.Coker] [D.Coker] [F.Total] [F.PP]
    [F.StrictQuot] {U V : C.Cut} (hu : U ≤ f.src.full)
    (hv : V ≤ f.tgt.full) (h : f.map U ≤ V) :
    F.arr (f.quotMap U V) = (F.arr f).quotMap (F.cut U) (F.cut V) := by
  apply Eq.symm
  apply Arr.quotMap_eq
  · rw [F.src_arr, Arr.src_quotMap, F.ob_quotT f.src U hu, F.src_arr]
  · have h2 := congrArg F.arr (Arr.quotMap_proj h)
    rw [F.arr_compT _ _ (by rw [Ob.tgt_proj, Arr.src_quotMap]),
      F.arr_compT _ _ (by rw [Ob.src_proj]),
      F.arr_projT f.src U hu, F.arr_projT f.tgt V hv] at h2
    rw [← F.src_arr, ← F.tgt_arr] at h2
    exact h2

theorem Map.arr_copairT [F.Total] [F.StrictAdd] (h : f.tgt = g.tgt) :
    F.arr (f.copair g) = (F.arr f).copair (F.arr g) := by
  apply Arr.src_plus_ext (X := F.ob f.src) (Y := F.ob g.src)
  · rw [F.src_arr, Arr.src_copair, F.ob_plusT]
  · rw [Arr.src_copair, F.src_arr, F.src_arr]
  · rw [← F.arr_inlT, ← F.arr_compT _ _ (by rw [Ob.tgt_inl, Arr.src_copair]),
      Arr.copair_inl (f := f) (g := g) rfl rfl, F.arr_inlT,
      Arr.copair_inl (f := F.arr f) (g := F.arr g) (F.src_arr f) (F.src_arr g)]
  · rw [← F.arr_inrT, ← F.arr_compT _ _ (by rw [Ob.tgt_inr, Arr.src_copair]),
      Arr.copair_inr (f := f) (g := g) rfl rfl h, F.arr_inrT,
      Arr.copair_inr (f := F.arr f) (g := F.arr g) (F.src_arr f)
        (F.src_arr g) (by rw [F.tgt_arr, F.tgt_arr, h])]

theorem Map.arr_plusT [F.Total] [F.StrictAdd] :
    F.arr (f ⊞ g) = F.arr f ⊞ F.arr g := by
  show F.arr ((f ⊚ f.src.fst g.src).pair (g ⊚ f.src.snd g.src)) =
    (F.arr f ⊚ (F.arr f).src.fst (F.arr g).src).pair
      (F.arr g ⊚ (F.arr f).src.snd (F.arr g).src)
  rw [F.arr_pairT (by rw [Arr.src_comp, Arr.src_comp,
      Ob.src_fst, Ob.src_snd]),
    F.arr_compT _ _ (by rw [Ob.tgt_fst]), F.arr_compT _ _ (by rw [Ob.tgt_snd]),
    F.arr_fstT, F.arr_sndT, F.src_arr, F.src_arr]

theorem Map.arr_enterT [C.Tensor] [D.Tensor] [C.Tag] [D.Tag]
    [F.Total] [F.StrictTag] (X : C.Ob) (r : ℝ) :
    F.arr (X.enter r) = (F.ob X).enter r :=
  Map.StrictTag.enter (F := F) X r (F.dom_all X)

theorem Cut.dist_mul_right [C.Tensor] [C.Rectangle] [C.Length]
    [C.ProductLength] (hu : U ≤ X.full) (hv : V ≤ X.full)
    {W : C.Cut} {Y : C.Ob} (hw : W ≤ Y.full) :
    dist (U * W) (V * W) = dist U V * len W := by
  rw [dist_eq, d1_eq, Cut.gap_mul_right hu hv hw,
    Cut.gap_mul_right hv hu hw, dist_eq, d1_eq, add_mul]

theorem Cut.dist_mul_left [C.Tensor] [C.Rectangle] [C.Length]
    [C.ProductLength] (hu : U ≤ X.full) {W : C.Cut} {Y : C.Ob}
    (hv : V ≤ Y.full) (hw : W ≤ Y.full) :
    dist (U * V) (U * W) = len U * dist V W := by
  rw [dist_eq, d1_eq, Cut.gap_mul_left hu hv hw,
    Cut.gap_mul_left hu hw hv, dist_eq, d1_eq, mul_add]

theorem Arr.Epi.comap_inj (e : f.Epi) (hu : U ≤ f.tgt.full)
    (hv : V ≤ f.tgt.full) : f.comap U = f.comap V ↔ U = V :=
  ⟨fun h => by
    have h2 := congrArg f.map h
    rwa [e.map_comap hu, e.map_comap hv] at h2, fun h => h ▸ rfl⟩

theorem Arr.Epi.mono_mul_tgt_iff [C.Tensor] [C.Reg] [C.RightExact]
    [C.Rectangle] {p : C.Arr} (e : p.Epi) (m : (f * p.src.id).Mono) :
    (f * p.tgt.id).Mono ↔
      f.im * p.src.full ⊓ f.tgt.full * p.ker = f.im * p.ker := by
  rw [Arr.Mono,
    ← (e.id_mul f.src).comap_inj
      (by simpa [Arr.src_mul] using Arr.ker_le_full (f * p.tgt.id)) bot_le,
    ← Arr.ker_comp (f := f.src.id * p) (g := f * p.tgt.id) (by simp),
    Arr.cylinder_comm, Arr.ker_comp (by simp), Arr.comap_bot,
    e.ker_id_mul, e.ker_id_mul,
    ← m.map_inj (U := (f * p.src.id).comap (f.tgt.full * p.ker))
      (V := f.src.full * p.ker) (Arr.comap_le_full ..)
      (by rw [Arr.src_mul, Ob.full_mul]
          exact mul_le_mul' le_rfl (Arr.ker_le_full p)),
    Arr.map_comap, Arr.im_mul, Ob.im_id,
    Arr.map_mul_id le_rfl (Arr.ker_le_full p), Arr.map_full rfl]

theorem ShortExact.mono_tensor_descend [C.Tensor] [C.Reg]
    [C.RightExact] [C.Rectangle] (h : ShortExact f g)
    (s : g.tgt.Flat) {p : C.Arr} (e : p.Epi)
    (m : (f * p.src.id).Mono) : (f * p.tgt.id).Mono := by
  rw [e.mono_mul_tgt_iff m, h.eq, h.mid]
  exact h.epi.exchange_ker s (Arr.ker_le_full p)

theorem ShortExact.mul_id_of_cover [C.Tensor] [C.Reg] [C.RightExact]
    [C.Rectangle] (h : ShortExact f g) (s : g.tgt.Flat)
    {p : C.Arr} (e : p.Epi) (r : p.src.Flat) :
    ShortExact (f * p.tgt.id) (g * p.tgt.id) :=
  ⟨h.toExact.mul_id_of_epi h.epi _,
   h.mono_tensor_descend s e (r.mono_mul_id h.mono), h.epi.mul_id _⟩

/-- Every object has an epi from a flat object
(source `Cat/Tensor/Exact.lean`; not in seed). -/
class EnoughFlat (C : Sheet) [C.Tensor] : Prop where
  cover (X : C.Ob) : ∃ p : C.Arr, p.tgt = X ∧ p.Epi ∧ p.src.Flat

theorem ShortExact.mul_id_of_flat_tgt [C.Tensor] [C.Reg]
    [C.RightExact] [C.Rectangle] [C.EnoughFlat]
    (h : ShortExact f g) (s : g.tgt.Flat) (Y : C.Ob) :
    ShortExact (f * Y.id) (g * Y.id) := by
  obtain ⟨p, rfl, e, r⟩ := EnoughFlat.cover Y
  exact h.mul_id_of_cover s e r

theorem ShortExact.id_mul_of_flat_tgt [C.Tensor] [C.Reg]
    [C.RightExact] [C.Rectangle] [C.EnoughFlat]
    (h : ShortExact f g) (s : g.tgt.Flat) (Y : C.Ob) :
    ShortExact (Y.id * f) (Y.id * g) :=
  ⟨h.toExact.id_mul_of_epi h.epi Y,
   (h.mul_id_of_flat_tgt s Y).mono.mul_flip, h.epi.id_mul _⟩

theorem Ob.swap_mul_left [C.Tensor] (X Y Z : C.Ob) :
    (X * Y).swap Z = X.swap Z * Y.id ⊚ X.id * Y.swap Z :=
  Tensor.braid_mul X Y Z

theorem Ob.swap_mul_right [C.Tensor] (X Y Z : C.Ob) :
    X.swap (Y * Z) = Y.id * X.swap Z ⊚ X.swap Y * Z.id := by
  apply (Ob.epi_swap (Y * Z) X).cancel (by simp) (by simp [mul_assoc])
  rw [Ob.swap_swap, Ob.swap_mul_left, Arr.comp_assoc,
    ← Arr.comp_assoc (X.swap Y * Z.id), ← Arr.comp_mul_id,
    Ob.swap_swap, ← Ob.id_mul, Arr.id_comp (by simp [mul_assoc]),
    ← Arr.id_mul_comp,
    Ob.swap_swap, ← Ob.id_mul, mul_assoc]
  all_goals first | exact (mul_assoc ..).symm | simp [mul_assoc]

@[simp] theorem Ob.swap_one_left [C.Tensor] (X : C.Ob) :
    (1 : C.Ob).swap X = X.id := by
  apply (Ob.epi_swap 1 X).cancel (by simp) (by simp)
  rw [Arr.id_comp (by simp)]
  simpa only [one_mul, Ob.id_one, mul_one] using
    (Ob.swap_mul_left 1 1 X).symm

@[simp] theorem Ob.swap_one_right [C.Tensor] (X : C.Ob) :
    X.swap 1 = X.id := by
  simpa only [Ob.swap_one_left,
    Arr.comp_id (show (X.swap 1).src = X from by simp), one_mul]
    using Ob.swap_swap X 1

/-- Apart: swap is identity (source `Cat/Tensor/Basic.lean`; not in
seed). -/
-- `Ob.Apart` itself is exported by the seed.

theorem Ob.Apart.swap [C.Tensor] {X Y : C.Ob} (p : X.Apart Y) :
    X.swap Y = (X * Y).id := p

theorem Ob.Apart.eq [C.Tensor] {X Y : C.Ob} (p : X.Apart Y) :
    X * Y = Y * X := by
  simpa using congrArg Arr.tgt p.swap.symm

theorem Ob.Apart.symm [C.Tensor] {X Y : C.Ob} (p : X.Apart Y) :
    Y.Apart X := by
  have h := Ob.swap_swap X Y
  rwa [p.swap, Arr.id_comp (Ob.tgt_swap ..)] at h

@[simp] theorem Ob.one_apart [C.Tensor] (X : C.Ob) :
    (1 : C.Ob).Apart X := by simp [Ob.Apart]
@[simp] theorem Ob.apart_one [C.Tensor] (X : C.Ob) :
    X.Apart 1 := by simp [Ob.Apart]
theorem Ob.full_zero_mul [C.Ab] [C.StrictZero] [C.Tensor] (Y : C.Ob) :
    ((0 : C.Ob) * Y).full = ⊥ := by
  have e : (0 : C.Ob).id = (0 : C.Ob).zero 0 :=
    (Arr.eq_zero_iff_im ⟨rfl, rfl⟩).mpr (by simp)
  rw [← Ob.im_id, Ob.id_mul, e, Arr.zero_mul_arr, Ob.im_zero]
theorem Ob.full_mul_zero [C.Ab] [C.StrictZero] [C.Tensor] (X : C.Ob) :
    (X * (0 : C.Ob)).full = ⊥ := by
  have e : (0 : C.Ob).id = (0 : C.Ob).zero 0 :=
    (Arr.eq_zero_iff_im ⟨rfl, rfl⟩).mpr (by simp)
  rw [← Ob.im_id, Ob.id_mul, e, Arr.mul_zero_arr, Ob.im_zero]
@[simp] theorem Ob.zero_apart [C.Ab] [C.StrictZero] [C.Tensor] (X : C.Ob) :
    (0 : C.Ob).Apart X := by
  have e : (0 : C.Ob) * X = X * 0 := by
    rw [Ob.full_eq_bot.mp (Ob.full_zero_mul X),
      Ob.full_eq_bot.mp (Ob.full_mul_zero X)]
  unfold Ob.Apart
  refine Arr.On.ext (Ob.swap_on ..) ⟨rfl, e⟩ fun x hx => ?_
  rw [Ob.full_zero_mul] at hx
  rw [Cut.mem_bot.mp hx]
  simp
@[simp] theorem Ob.apart_zero [C.Ab] [C.StrictZero] [C.Tensor] (X : C.Ob) :
    X.Apart 0 := (Ob.zero_apart X).symm

theorem Ob.Apart.mul_left [C.Tensor] {X Y Z : C.Ob}
    (p : X.Apart Z) (q : Y.Apart Z) : (X * Y).Apart Z := by
  unfold Ob.Apart
  rw [Ob.swap_mul_left, p.swap, q.swap, ← Ob.id_mul, ← Ob.id_mul,
    mul_assoc, ← q.eq, Arr.id_comp (Ob.tgt_id _), mul_assoc]

theorem Ob.Apart.mul_right [C.Tensor] {X Y Z : C.Ob}
    (p : X.Apart Y) (q : X.Apart Z) : X.Apart (Y * Z) :=
  (p.symm.mul_left q.symm).symm

theorem Ob.Apart.commute_cut [C.Tensor] [C.Rectangle] {X Y : C.Ob}
    (p : X.Apart Y) {U V : C.Cut} (hu : U ≤ X.full)
    (hv : V ≤ Y.full) : U * V = V * U := by
  have h := Ob.map_swap_mul hu hv
  rwa [p.swap, Ob.map_id, inf_of_le_left (Cut.mul_le_full hu hv)] at h

/-- Central: apart from everything (source `Cat/Tensor/Basic.lean`). -/
def Ob.Central [C.Tensor] (X : C.Ob) : Prop := ∀ Y, X.Apart Y

@[simp] theorem Ob.central_one [C.Tensor] : (1 : C.Ob).Central :=
  Ob.one_apart
@[simp] theorem Ob.central_zero [C.Ab] [C.StrictZero] [C.Tensor] :
    (0 : C.Ob).Central := Ob.zero_apart

theorem Ob.Central.mul [C.Tensor] {X Y : C.Ob} (p : X.Central)
    (q : Y.Central) : (X * Y).Central :=
  fun Z => (p Z).mul_left (q Z)

theorem Arr.mul_comm_of_central [C.Tensor] {f : C.Arr}
    (s : f.src.Central) (t : f.tgt.Central) (g : C.Arr) :
    f * g = g * f := by
  rw [← Ob.swap_conj f g, (t g.tgt).swap, (s g.src).symm.swap,
    Arr.id_comp (by simp),
    Arr.comp_id (by rw [Arr.src_mul]; exact (s g.src).eq)]
theorem Arr.On.mul_comm [C.Tensor] {f : C.Arr} {X Y : C.Ob}
    (hf : Arr.On f X Y) (s : X.Central) (t : Y.Central)
    (g : C.Arr) : f * g = g * f :=
  Arr.mul_comm_of_central (hf.src.symm ▸ s) (hf.tgt.symm ▸ t) g
theorem Ob.Central.mul_comm [C.Tensor] {Z : C.Ob} (h : Z.Central)
    (X : C.Ob) : Z * X = X * Z := (h X).eq
theorem Ob.Central.id_comm [C.Tensor] {Z : C.Ob} (h : Z.Central)
    (f : C.Arr) : Z.id * f = f * Z.id :=
  Arr.On.mul_comm ⟨rfl, rfl⟩ h h f
theorem Ob.Central.swap_mul_left [C.Tensor] {Z : C.Ob} (h : Z.Central)
    (X Y : C.Ob) : (Z * X).swap Y = Z.id * X.swap Y := by
  rw [Ob.swap_mul_left, (h Y).swap, ← Ob.id_mul,
    Arr.id_comp (by simp [mul_assoc])]
theorem Ob.Central.swap_mul_right [C.Tensor] {Z : C.Ob} (h : Z.Central)
    (X Y : C.Ob) : X.swap (Z * Y) = Z.id * X.swap Y := by
  rw [Ob.swap_mul_right, (h X).symm.swap, ← Ob.id_mul, ← h.mul_comm X,
    Arr.comp_id (by simp [mul_assoc])]

theorem Ob.id_apply_of_ne {X Y : C.Ob} (h : X ≠ Y) (hx : x ∈ Y.full) :
    X.id x = 0 :=
  C.pr_ne h hx

theorem Cut.le_of_inf_full_le (h : ∀ X : C.Ob, U ⊓ X.full ≤ V) : U ≤ V := by
  obtain ⟨s, hs⟩ := C.adm_finite U.adm
  intro x hx
  rw [← hs x hx]
  exact V.sg.sum_mem fun X _ => h X ⟨Ob.id_mem_of_mem _ hx, Ob.id_mem _ _⟩

theorem Cut.exists_support (U : C.Cut) :
    ∃ s : Finset C.Ob, ∀ X, X ∈ s ↔ U ⊓ X.full ≠ ⊥ := by
  classical
  obtain ⟨s, hs⟩ := C.adm_finite U.adm
  refine ⟨s.filter fun X => U ⊓ X.full ≠ ⊥, fun X => ?_⟩
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  by_contra hn
  apply h
  apply bot_unique
  intro x hx
  rw [← hs x hx.1]
  exact Cut.mem_bot.mpr (Finset.sum_eq_zero fun Y hY =>
    Ob.id_apply_of_ne (X := Y) (Y := X) (by rintro rfl; contradiction)
      hx.2)

noncomputable def Cut.support (U : C.Cut) : Finset C.Ob :=
  (Cut.exists_support U).choose

theorem Cut.mem_support {U : C.Cut} {X : C.Ob} :
    X ∈ U.support ↔ U ⊓ X.full ≠ ⊥ :=
  (Cut.exists_support U).choose_spec X

theorem Cut.not_mem_support {U : C.Cut} {X : C.Ob} :
    X ∉ U.support ↔ U ⊓ X.full = ⊥ := by
  rw [Cut.mem_support, not_ne_iff]

theorem Cut.sup_inf_full_of_subset {U : C.Cut} {s : Finset C.Ob}
    (h : U.support ⊆ s) : (s.sup fun X => U ⊓ X.full) = U := by
  apply le_antisymm
  · exact Finset.sup_le fun _ _ => inf_le_left
  · apply Cut.le_of_inf_full_le
    intro X
    by_cases hx : X ∈ U.support
    · exact Finset.le_sup (f := fun X => U ⊓ X.full) (h hx)
    · rw [Cut.not_mem_support.mp hx]; exact bot_le

theorem Cut.sup_inf_full (U : C.Cut) :
    (U.support.sup fun X => U ⊓ X.full) = U :=
  Cut.sup_inf_full_of_subset (fun _ => id)

theorem Cut.induction_sup {P : C.Cut → Prop}
    (single : ∀ (X : C.Ob) U, U ≤ X.full → P U)
    (sup : ∀ U V, P U → P V → P (U ⊔ V)) (U : C.Cut) : P U := by
  classical
  rw [← U.sup_inf_full]
  induction U.support using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact single 0 ⊥ bot_le
  | insert X s h ih =>
    rw [Finset.sup_insert]
    exact sup _ _ (single X _ inf_le_right) ih

theorem Ob.Central.cut_comm [C.Tensor] [C.Rectangle] {Z : C.Ob}
    (h : Z.Central) {U : C.Cut} (u : U ≤ Z.full) (V : C.Cut) :
    U * V = V * U := by
  induction V using Cut.induction_sup with
  | single Y V v => exact (h Y).commute_cut u v
  | sup V W ih ih' =>
    rw [Cut.mul_sup_cut, Cut.sup_mul_cut, ih, ih']

theorem Ob.Central.full_comm [C.Tensor] [C.Rectangle] {Z : C.Ob}
    (h : Z.Central) (V : C.Cut) : Z.full * V = V * Z.full :=
  h.cut_comm le_rfl V

theorem Map.ob_tagT [C.Tensor] [D.Tensor] [C.Tag] [D.Tag]
    [F.Total] [F.StrictTag] (X : C.Ob) (r : ℝ) :
    F.ob (X.tag r) = (F.ob X).tag r := by
  simpa using congrArg Arr.tgt (F.arr_enterT X r)

theorem Ob.rk_eq_zero [C.Length] [C.Ranked] :
    Ob.rk X = 0 ↔ X.full = ⊥ := Cut.len_eq_zero

theorem Map.arr_swapT [C.Tensor] [D.Tensor] [F.Total] [F.Sym]
    [F.StrictMul] (X Y : C.Ob) :
    F.arr (X.swap Y) = (F.ob X).swap (F.ob Y) := by
  have h : (F.ob X).swap (F.ob Y) ⊚ F.split X Y =
      F.split Y X ⊚ F.arr (X.swap Y) :=
    Map.Sym.swap (F := F) X Y (F.dom_all X) (F.dom_all Y)
  rw [Map.StrictMul.split_id (F := F) X Y (F.dom_all X) (F.dom_all Y),
    Map.StrictMul.split_id (F := F) Y X (F.dom_all Y) (F.dom_all X),
    Arr.comp_id (by simp),
    Arr.id_comp (by simp [F.tgt_arr, F.ob_mulT])] at h
  exact h.symm

@[simp] theorem Ob.swap_zero_left [C.Ab] [C.StrictZero] [C.Tensor]
    (X : C.Ob) : (0 : C.Ob).swap X = ((0 : C.Ob) * X).id :=
  (Ob.zero_apart X).swap
@[simp] theorem Ob.swap_zero_right [C.Ab] [C.StrictZero] [C.Tensor]
    (X : C.Ob) : X.swap 0 = (X * 0).id :=
  (Ob.apart_zero X).swap

theorem Map.shortExact_arrT (F : C.Map D) [F.Total] [F.PP]
    (h : ShortExact f g) : ShortExact (F.arr f) (F.arr g) :=
  ⟨⟨by rw [F.tgt_arr, F.src_arr, h.mid],
    by rw [← F.cut_imT, ← F.cut_kerT, h.toExact.eq]⟩,
   F.mono_arrT h.mono, F.epi_arrT h.epi⟩

end Conjectures.Bsd.SeedC03.Sheet

/-! ## Coh prelude needed by the extraction below (duplicates in
`port-flag` to be deleted at merge; sorries here are proved in the
extraction / port-flag) -/

namespace Conjectures.Bsd.SeedC03.Coh

open Sheet

variable {W : Coh} {A B : W.C.Ob}

/-- Source `Coh/Mul.lean`: enough flat covers in `W.C`. -/
instance (W : Coh) : W.C.EnoughFlat where
  cover X := by
    obtain ⟨p, t, b, e⟩ := W.exists_cover X
    exact ⟨p, t, e, b.flat⟩

theorem Comm.eta (h : W.Comm A B) : W.η.ob A = W.η.ob B := h.on.tgt

theorem Comm.r (h : W.Comm A B) : W.r A = W.r B := by
  rw [Coh.r, Coh.r, h.eta]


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

theorem tor_iff : W.Tor A ↔ (W.η.ob A).full = ⊥ := by
  rw [Coh.Tor, ← W.rk_eta]
  exact Ob.rk_eq_zero

theorem Tor.eta (h : W.Tor A) : W.η.ob A = 0 :=
  Ob.full_eq_bot.mp (W.tor_iff.mp h)

/-- Missing: source `Coh/Basic.lean` rank/degree monotonicity
(needs `Arr.Mono.rk_le`/`Charge` API, not in seed). -/
theorem r_mono (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B)
    (m : f.Mono) : W.r A ≤ W.r B := by
  simpa only [W.η.src_arr, W.η.tgt_arr, hf.src, hf.tgt, W.rk_eta] using
    (W.η.mono_arrT m).rk_le
theorem r_epi (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B)
    (m : f.Epi) : W.r B ≤ W.r A := by
  simpa only [W.η.src_arr, W.η.tgt_arr, hf.src, hf.tgt, W.rk_eta] using
    (W.η.epi_arrT m).rk_le
theorem r_shortExact (h : ShortExact f g) :
    W.r f.tgt = W.r f.src + W.r g.tgt := by
  simpa only [W.η.src_arr, W.η.tgt_arr, W.rk_eta] using
    (W.η.shortExact_arrT h).rk_eq
theorem r_iso (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B)
    (m : f.Iso) : W.r A = W.r B :=
  (W.r_mono hf m.mono).antisymm (W.r_epi hf m.epi)
theorem r_sub_aux (h : U ≤ A.full) :
    W.r (A.sub U) = len (W.η.cut U) := by
  have m := W.η.mono_arrT (A.mono_incl U)
  rw [← Ob.im_incl h, W.η.cut_imT, Arr.len_im, m.len_eq, W.η.src_arr,
    Ob.src_incl, W.rk_eta, Ob.im_incl h]
theorem d_iso (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B)
    (i : f.Iso) : W.d A = W.d B := by
  rw [← hf.src, ← hf.tgt]
  exact W.charge.obj_iso i
theorem d_im (hf : f.src = A) (m : f.Mono) : W.charge f.im = W.d A := by
  rw [← hf]; exact W.charge.arr_mono m
theorem d_epi_eq (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B)
    (e : f.Epi) : W.d A = W.d B + W.charge f.ker := by
  have h1 := W.charge.arr_add_ker f
  have h2 := W.charge.arr_epi e
  rw [hf.src] at h1
  rw [hf.tgt] at h2
  show W.charge.obj A = W.charge.obj B + W.charge f.ker
  linarith [h1, h2]
theorem d_sub_aux (h : U ≤ A.full) : W.d (A.sub U) = W.charge U :=
  W.charge.obj_sub h
theorem tor_sub_aux (h : U ≤ A.full) :
    W.Tor (A.sub U) ↔ W.η.cut U = ⊥ := by
  rw [Coh.Tor, W.r_sub_aux h, Sheet.Cut.len_eq_zero]
theorem charge_pos (h : U ≤ A.full) (e : W.η.cut U = ⊥) (hU : U ≠ ⊥) :
    0 < W.charge U := by
  rw [← W.d_sub_aux h]
  apply W.tor_pos ((W.tor_sub_aux h).mpr e)
  intro E
  apply hU
  have h2 := Arr.map_full (A.src_incl U)
  rw [E, Arr.map_bot, Ob.im_incl h] at h2
  exact h2.symm
theorem charge_lt (l : U < V) (h : V ≤ A.full)
    (e : W.η.cut U = W.η.cut V) : W.charge U < W.charge V := by
  have u := l.le.trans h
  have ne : (A.proj U).map V ≠ ⊥ := by
    rw [Ne, Arr.map_eq_bot_iff (by simpa using h), Ob.ker_proj u]
    exact l.not_ge
  have eq : W.η.cut ((A.proj U).map V) = ⊥ := by
    rw [W.η.cut_mapT (by simpa using h), ← e,
      ← W.η.cut_mapT (by simpa using u), Ob.map_proj_self,
      W.η.cut_bot]
  have pos := W.charge_pos ((A.proj U).map_le_full V) eq ne
  rwa [W.charge.map_proj u h, Charge.gap, inf_eq_right.mpr l.le,
    sub_pos] at pos
theorem charge_le (l : U ≤ V) (h : V ≤ A.full)
    (e : W.η.cut U = W.η.cut V) : W.charge U ≤ W.charge V := by
  rcases l.eq_or_lt with rfl | lt
  · exact le_rfl
  · exact (W.charge_lt lt h e).le
theorem eq_of_charge_le (l : U ≤ V) (h : V ≤ A.full)
    (e : W.η.cut U = W.η.cut V) (h' : W.charge V ≤ W.charge U) :
    U = V :=
  l.eq_or_lt.resolve_right fun lt => h'.not_gt (W.charge_lt lt h e)
@[simp] theorem charge_full (A) : W.charge A.full = W.d A := rfl

theorem d_mono (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B)
    (m : f.Mono) (e : (W.η.arr f).Epi) : W.d A ≤ W.d B := by
  rw [← W.d_im hf.src m, ← W.charge_full, ← hf.tgt]
  apply W.charge_le f.im_le_full le_rfl
  rw [W.η.cut_imT, W.η.cut_fullT, e.im, W.η.tgt_arr]
theorem iso_of_mono (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B)
    (m : f.Mono) (e : (W.η.arr f).Epi) (h : W.d B ≤ W.d A) : f.Iso := by
  rw [← W.d_im hf.src m, ← W.charge_full, ← hf.tgt] at h
  refine ⟨m, W.eq_of_charge_le f.im_le_full le_rfl ?_ h⟩
  rw [W.η.cut_imT, W.η.cut_fullT, e.im, W.η.tgt_arr]

/-- Missing: source `Coh/Basic.lean` `r_plus`/`r_sub`/`d_sub`
(needs `r_shortExact`/`Charge.obj_sub`, not in seed) and
`Coh/Mul.lean` `charge_full_mul`/`charge_mul_full`. -/
@[simp] theorem r_plus (A B : W.C.Ob) :
    W.r (A ⊞ B) = W.r A + W.r B :=
  W.r_shortExact (A.shortExact_inl_snd B)
@[simp] theorem r_one : W.r 1 = 1 := by
  simpa only [W.η.splits.unit_on.src, W.η.splits.unit_on.tgt, W.rk_eta,
    Ob.rk_one] using W.η.splits.unit_iso.rk_eq
theorem r_sub (h : U ≤ A.full) :
    W.r (A.sub U) = len (W.η.cut U) := W.r_sub_aux h
theorem d_sub (h : U ≤ A.full) :
    W.d (A.sub U) = W.charge U := W.d_sub_aux h
theorem d_quot (h : U ≤ A.full) :
    W.d (A.quot U) = W.d A - W.charge U := W.charge.obj_quot h
theorem d_mul_comm (A B : W.C.Ob) : W.d (A * B) = W.d (B * A) :=
  W.d_iso (Ob.swap_on A B) (Ob.iso_swap A B)
theorem d_mul' (A : W.C.Ob) (b : W.Bundle B) :
    W.d (A * B) = W.r A * W.d B + W.d A * W.r B := by
  rw [W.d_mul_comm, W.d_mul b, add_comm, mul_comm (W.r B),
    mul_comm (W.d B)]
theorem charge_full_mul (a : W.Bundle A) (hu : U ≤ B.full) :
    W.charge (A.full * U) =
      W.r A * W.charge U + W.d A * len (W.η.cut U) := by
  have m := a.flat.mono_id_mul (B.mono_incl U)
  have h := W.d_im (Arr.src_mul _ _) m
  rwa [Arr.im_mul, Ob.im_id, Ob.im_incl hu, Ob.src_id, Ob.src_incl,
    W.d_mul a, W.r_sub hu, W.d_sub hu] at h
theorem charge_mul_full (hu : U ≤ A.full) (b : W.Bundle B) :
    W.charge (U * B.full) =
      len (W.η.cut U) * W.d B + W.charge U * W.r B := by
  have m := b.flat.mono_mul_id (A.mono_incl U)
  have h := W.d_im (Arr.src_mul _ _) m
  rwa [Arr.im_mul, Ob.im_id, Ob.im_incl hu, Ob.src_incl, Ob.src_id,
    W.d_mul' _ b, W.r_sub hu, W.d_sub hu] at h

theorem eta_iso_of_mono (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B)
    (m : f.Mono) (h : W.r B ≤ W.r A) :
    (W.η.arr f).Iso :=
  (W.η.mono_arrT m).iso_of_le
    (by simpa [W.η.src_arr, W.η.tgt_arr, hf.src, hf.tgt] using h)

namespace Tor
variable {W}
theorem r_eq (h : W.Tor A) : W.r A = 0 := h
theorem of_mono (h : W.Tor B) (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B)) (m : f.Mono) : W.Tor A :=
  le_antisymm ((W.r_mono hf m).trans_eq h.r_eq) (W.r_nonneg _)
theorem sub (h : W.Tor A) (U) : W.Tor (A.sub U) :=
  h.of_mono (A.incl_on U) (A.mono_incl U)
/-- Missing: source `Coh/Basic.lean` `Tor.cut` (needs `tor_sub`). -/
theorem cut (h : W.Tor A) (hu : U ≤ A.full) : W.η.cut U = ⊥ :=
  (W.tor_sub_aux hu).mp (Tor.sub h U)
/-- Source `Coh/Basic.lean` `Tor.strict` + `Cat/LocLen/Charge.lean`
`Charge.Strict.mono_le`, proved here from `charge_le`/`Tor.cut`
(the seed exports no `Charge.Strict` API). -/
theorem charge_mono_le {U V : W.C.Cut} (h : W.Tor A)
    (hu : U ≤ A.full) (hle : V ≤ U) : W.charge V ≤ W.charge U :=
  W.charge_le hle hu (by rw [h.cut (hle.trans hu), h.cut hu])
end Tor

theorem bundle_of_full (h : A.full = ⊥) : W.Bundle A :=
  (W.bundle_iff _).mpr fun _ l _ => le_bot_iff.mp (l.trans_eq h)

@[simp] theorem bundle_zero : W.Bundle 0 :=
  W.bundle_of_full (by simp)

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
    (i : (W.η.arr f).Iso) (d : W.d B ≤ W.d A) : f.Iso :=
  W.iso_of_mono hf (h.mono hf.src i.mono) i.epi d
theorem ext (h : W.Bundle B)
    (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B)
    (hg : Conjectures.Bsd.SeedC03.Sheet.Arr.On g A B)
    (e : W.η.arr f = W.η.arr g) : f = g := by
  have p := hf.par hg
  have zero : f - g = A.zero B := by
    rw [Arr.eq_zero_iff_im (f := f - g) (X := A) (Y := B)
      ⟨by rw [Arr.src_sub, hf.src], by rw [Arr.tgt_sub, hf.tgt]⟩]
    apply h.cut_eq_bot (by rw [← hf.tgt]; exact Arr.im_le_full _)
    rw [W.η.cut_imT, W.η.arr_subT p, e]
    change (W.η.arr g + -(W.η.arr g)).im = ⊥
    rw [Arr.add_neg_arr, Ob.im_zero]
  refine Arr.ext p.src p.tgt fun x => ?_
  rw [← sub_eq_zero, ← Arr.sub_apply p, zero]
  rfl

theorem d_le (h : W.Bundle A) (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On (f) (A) (B)) (i : (W.η.arr f).Iso) :
    W.d A ≤ W.d B :=
  W.d_mono hf (h.mono hf.src i.mono) i.epi

theorem eq_zero_of_tor (h : W.Bundle B)
    (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B) (t : W.Tor A) :
    f = A.zero B := by
  rw [Arr.eq_zero_iff_im hf, ← Arr.map_full hf.src]
  exact h.map_eq_bot hf.tgt (by simp [hf.src]) (t.cut le_rfl)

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

@[simp] theorem deg_full (A : W.C.Ob) :
    W.deg A (W.η.ob A).full = W.d A := by
  rw [Coh.deg, W.sat_full, W.charge_full]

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
    W.deg A X ≤ W.deg B ((W.η.arr f).map X) := by
  have h2 := W.charge_le_deg
    (show f.map (W.sat A X) ≤ B.full from
      (Arr.map_le_full f _).trans_eq (congrArg Ob.full hf.tgt))
    (h.eta_map_sat hf.src)
  rwa [W.charge.map_mono_arr m (by rw [hf.src]; exact h.saturated.le),
    W.charge_sat] at h2

theorem sat_map_of_mono (h : W.Reg A X) (hf : Arr.On f A B) (m : f.Mono)
    (k : W.Saturated B f.im) :
    W.sat B ((W.η.arr f).map X) = f.map (W.sat A X) :=
  (h.saturated.map_of_mono hf m k).sat_eq (h.eta_map_sat hf.src)

theorem deg_map_of_mono (h : W.Reg A X) (hf : Arr.On f A B) (m : f.Mono)
    (k : W.Saturated B f.im) :
    W.deg B ((W.η.arr f).map X) = W.deg A X := by
  rw [Coh.deg, h.sat_map_of_mono hf m k,
    W.charge.map_mono_arr m (by rw [hf.src]; exact h.saturated.le),
    W.charge_sat]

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
theorem bundle_exact {i j : W.C.Arr} (ex : Exact i j) (m : i.Mono)
    (l : W.Bundle i.src) (r : W.Bundle j.tgt) : W.Bundle i.tgt := by
  rw [W.bundle_iff]
  intro U u e
  have u' : U ≤ j.src.full := ex.mid ▸ u
  have le := (Arr.map_eq_bot_iff u').mp (r.map_eq_bot rfl u' e)
  rw [← ex.eq] at le
  have eq : i.comap U = ⊥ := by
    apply l.cut_eq_bot (Arr.comap_le_full i U)
    rw [W.η.cut_comapT u, e, Arr.comap_bot, (W.η.mono_arrT m).ker]
  rw [← Arr.map_comap_of_le le, eq, Arr.map_bot]

theorem bundle_shortExact {i j : W.C.Arr} (ex : ShortExact i j)
    (l : W.Bundle i.src) (r : W.Bundle j.tgt) : W.Bundle i.tgt :=
  W.bundle_exact ex.toExact ex.mono l r

theorem bundle_plus : W.Bundle (A ⊞ B) ↔ W.Bundle A ∧ W.Bundle B := by
  constructor
  · exact fun h => ⟨h.of_mono (A.inl_on B) (A.mono_inl B),
      h.of_mono (A.inr_on B) (A.mono_inr B)⟩
  · exact fun h => W.bundle_shortExact (A.shortExact_inl_snd B) h.1 h.2

theorem Bundle.plus (h : W.Bundle A) (k : W.Bundle B) :
    W.Bundle (A ⊞ B) :=
  W.bundle_plus.mpr ⟨h, k⟩

/-- Missing: source `Coh/Basic.lean` `d_plus` (needs `Charge.obj_plus`). -/
theorem d_plus (A B : W.C.Ob) : W.d (A ⊞ B) = W.d A + W.d B :=
  W.charge.obj_plus A B

/-- Missing: source `Coh/Gap.lean` (needs `Charge.gap_eq_sup`/`charge_le`). -/
theorem gap_le_gap_left (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) {Z : W.C.Cut} (l : Z ≤ U) :
    W.charge.gap Z V ≤ W.charge.gap U V := by
  rw [W.charge.gap_eq_sup, W.charge.gap_eq_sup]
  apply sub_le_sub_right
  apply W.charge_le (sup_le_sup_right l V) (sup_le u v)
  rw [W.η.cut_sup, W.η.cut_sup, sup_eq_right.mpr e,
    sup_eq_right.mpr ((W.η.cut_mono l).trans e)]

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
theorem d_pre : W.d (W.pre A X) = W.deg A X := W.d_sub h.sat_le
theorem d_post : W.d (W.post A X) = W.d A - W.deg A X :=
  W.charge.obj_quot h.sat_le
theorem r_pre : W.r (W.pre A X) =
    Conjectures.Bsd.SeedC03.HeckeWeil.AR.len X := by
  show W.r (A.sub (W.sat A X)) = _
  rw [W.r_sub h.sat_le, h.eta_sat]

variable [W.Strict]
/-- Missing: source `Coh/Interval.lean` (needs η sub/quot transport). -/
theorem eta_pre : W.η.ob (W.pre A X) = (W.η.ob A).sub X := by
  show W.η.ob (A.sub (W.sat A X)) = _
  rw [W.η.ob_subT A _ h.sat_le, h.eta_sat]
theorem eta_post : W.η.ob (W.post A X) = (W.η.ob A).quot X := by
  show W.η.ob (A.quot (W.sat A X)) = _
  rw [W.η.ob_quotT A _ h.sat_le, h.eta_sat]
theorem eta_inc : W.η.arr (W.inc A X) = (W.η.ob A).incl X := by
  show W.η.arr (A.incl (W.sat A X)) = _
  rw [W.η.arr_inclT A _ h.sat_le, h.eta_sat]
theorem eta_proj : W.η.arr (W.proj A X) = (W.η.ob A).proj X := by
  show W.η.arr (A.proj (W.sat A X)) = _
  rw [W.η.arr_projT A _ h.sat_le, h.eta_sat]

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
    W.η.arr (W.preMap j X Y) = (W.η.arr j).subMap X Y := by
  show W.η.arr (j.subMap (W.sat j.src X) (W.sat j.tgt Y)) = _
  rw [W.η.arr_subMapT (f := j) (U := W.sat j.src X)
      (V := W.sat j.tgt Y) (by rw [hf.src]; exact h.sat_le)
      (by rw [hf.tgt]; exact k.sat_le)
      (by rw [hf.src, hf.tgt]; exact h.map_sat_le k hf l),
    show W.η.cut (W.sat j.src X) = X from by rw [hf.src]; exact h.eta_sat,
    show W.η.cut (W.sat j.tgt Y) = Y from by rw [hf.tgt]; exact k.eta_sat]
theorem eta_postMap [W.Strict] {j : W.C.Arr}
    (hf : Arr.On j A B) (h : W.Reg A X) (k : W.Reg B Y)
    (l : (W.η.arr j).map X ≤ Y) :
    W.η.arr (W.postMap j X Y) = (W.η.arr j).quotMap X Y := by
  show W.η.arr (j.quotMap (W.sat j.src X) (W.sat j.tgt Y)) = _
  rw [W.η.arr_quotMapT (f := j) (U := W.sat j.src X)
      (V := W.sat j.tgt Y) (by rw [hf.src]; exact h.sat_le)
      (by rw [hf.tgt]; exact k.sat_le)
      (by rw [hf.src, hf.tgt]; exact h.map_sat_le k hf l),
    show W.η.cut (W.sat j.src X) = X from by rw [hf.src]; exact h.eta_sat,
    show W.η.cut (W.sat j.tgt Y) = Y from by rw [hf.tgt]; exact k.eta_sat]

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
theorem eta_sub (h : W.FullCut A U) : W.η.ob (A.sub U) = W.η.ob A := by
  rw [W.η.ob_subT A U h.le, h.eta, Ob.sub_full]
theorem eta_incl (h : W.FullCut A U) :
    W.η.arr (A.incl U) = (W.η.ob A).id := by
  rw [W.η.arr_inclT A U h.le, h.eta, Ob.incl_full]
theorem below (h : W.FullCut A U) : W.Below (A.sub U) A :=
  W.below (h.bundle.sub U) h.bundle (A.incl_on U)
    (by rw [h.eta_sub, h.eta_incl])
theorem incl (h : W.FullCut A U) : W.incl (A.sub U) A = A.incl U :=
  W.lift_eq (h.bundle.sub U) h.bundle (A.incl_on U)
    (by rw [h.eta_sub, h.eta_incl])
theorem im_incl (h : W.FullCut A U) : (W.incl (A.sub U) A).im = U := by
  rw [h.incl, Ob.im_incl h.le]
end FullCut

theorem Integral.incl_lift [W.Strict] {p : W.G.Arr}
    (h : W.Integral A B p) (k : W.Below B C) :
    W.incl B C ⊚ W.lift A B p = W.lift A C p := by
  apply Eq.symm
  apply W.lift_eq h.left k.right
    ((W.incl_bundle_on B C).comp (W.lift_on A B p))
  rw [W.η.arr_compT _ _ (by rw [W.tgt_lift, W.incl_src]),
    k.eta_incl, h.eta_lift, Arr.id_comp h.on.tgt]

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
theorem integral_iff [W.Strict] (k : W.Below B C)
    (i : W.Integral A C f) :
    W.Integral A B f ↔ (W.lift A C f).im ≤ (W.incl B C).im := by
  constructor
  · intro h
    rw [← h.incl_lift k]
    exact Arr.im_comp_le_im ..
  · intro le
    obtain ⟨j, on, sq⟩ := (Arr.exists_comp_eq_iff k.mono_incl
      (by simp)).mpr le
    refine W.integral i.left k.left
      ⟨by rw [on.src, W.src_lift], by rw [on.tgt, W.incl_src]⟩ ?_
    rw [← i.eta_lift, ← sq, W.η.arr_compT _ _
      (by rw [on.tgt]), k.eta_incl,
      Arr.id_comp (by rw [W.η.tgt_arr, on.tgt, W.incl_src])]
theorem below_iff [W.Strict] (h : W.Below A C) (k : W.Below B C) :
    W.Below A B ↔ (W.incl A C).im ≤ (W.incl B C).im :=
  Iff.trans ⟨Below.toIntegral, Below.mk⟩ (k.integral_iff h.toIntegral)
theorem FullCut.below_iff [W.Strict] (h : W.FullCut C U)
    (k : W.FullCut C V) :
    W.Below (C.sub U) (C.sub V) ↔ U ≤ V := by
  rw [h.below.below_iff k.below, h.im_incl, k.im_incl]
theorem integral_between [W.Strict] (h : W.Below A B)
    (k : W.Below C D) (i : W.Integral B D f) :
    W.Integral A C f ↔
      (W.lift B D f).map (W.incl A B).im ≤ (W.incl C D).im := by
  rw [k.integral_iff (i.shrink h), ← Arr.im_comp, i.lift_incl h]

end Below

/-! #### Band API (source `Coh/Band.lean`, missing extraction;
`band`/`bandProj`/`bandForm`/`bandCut` themselves are seed
definitions). -/

/-- Missing: source `Coh/Band.lean` `FullCut.integral_iff`. -/
theorem FullCut.integral_iff [W.Strict] (h : W.FullCut A U)
    (k : W.FullCut B V) {p : W.G.Arr} (i : W.Integral A B p) :
    W.Integral (A.sub U) (B.sub V) p ↔ (W.lift A B p).map U ≤ V := by
  rw [h.below.integral_between k.below i, h.im_incl, k.im_incl]

@[simp] theorem src_bandProj (A B : W.C.Ob) :
    (W.bandProj A B).src = B := B.src_proj _
@[simp] theorem tgt_bandProj (A B : W.C.Ob) :
    (W.bandProj A B).tgt = W.band A B := B.tgt_proj _
theorem epi_bandProj (A B : W.C.Ob) : (W.bandProj A B).Epi :=
  B.epi_proj _
theorem ker_bandProj (A B : W.C.Ob) :
    (W.bandProj A B).ker = (W.incl A B).im :=
  Ob.ker_proj (Below.im_le A B)
@[simp] theorem bandCut_left (A B : W.C.Ob) :
    W.bandCut A B A = ⊥ := B.map_proj_self _

namespace Below
theorem bandCut_right (h : W.Below A B) :
    W.bandCut A B B = (W.band A B).full := by
  show (W.bandProj A B).map (W.incl B B).im = _
  rw [W.incl_self h.right, Ob.im_id, Arr.map_full (W.src_bandProj A B),
    (W.epi_bandProj A B).im, W.tgt_bandProj]
theorem d_band (h : W.Below A B) : W.d (W.band A B) = W.d B - W.d A := by
  show W.d (B.quot (W.incl A B).im) = _
  rw [W.d_quot (Below.im_le A B), h.charge_im]
theorem comap_bandCut (h : W.Below A C) (k : W.Below C B) :
    (W.bandProj A B).comap (W.bandCut A B C) = (W.incl C B).im :=
  Arr.comap_map_of_le ((W.ker_bandProj A B).le.trans (h.im_mono k))
    (by rw [W.src_bandProj]; exact Below.im_le C B)
theorem im_inj [W.Strict] (h : W.Below A C) (k : W.Below B C) :
    (W.incl A C).im = (W.incl B C).im ↔ A = B :=
  ⟨fun e => ((h.below_iff k).mpr e.le).antisymm
      ((k.below_iff h).mpr e.ge),
    congrArg (fun P => (W.incl P C).im)⟩
theorem sub_im [W.Strict] (h : W.Below A B) :
    B.sub (W.incl A B).im = A :=
  (h.fullCut.below.im_inj h).mp h.fullCut.im_incl
theorem fullCut_band (h : W.Below A B) (U : W.C.Cut) :
    W.FullCut B ((W.bandProj A B).comap U) := by
  refine h.fullCut.of_le ?_ ?_
  · rw [← W.ker_bandProj]; exact Arr.ker_le_comap ..
  · have hv := Arr.comap_le_full (W.bandProj A B) U
    rwa [W.src_bandProj] at hv
theorem charge_bandCut (h : W.Below A C) (k : W.Below C B) :
    W.charge (W.bandCut A B C) = W.d C - W.d A := by
  show W.charge ((W.bandProj A B).map (W.incl C B).im) = _
  rw [W.charge.map_eq_gap
      (by rw [W.src_bandProj]; exact Below.im_le C B), W.ker_bandProj,
    Charge.gap, inf_eq_right.mpr (h.im_mono k), k.charge_im,
    (h.trans k).charge_im]
variable [W.Strict]
theorem bandForm_right (h : W.Below A B) (U : W.C.Cut) :
    W.Below (W.bandForm A B U) B :=
  (h.fullCut_band U).below
theorem im_bandForm (h : W.Below A B) (U : W.C.Cut) :
    (W.incl (W.bandForm A B U) B).im =
      (W.bandProj A B).comap U :=
  (h.fullCut_band U).im_incl
theorem bandForm_left (h : W.Below A B) (U : W.C.Cut) :
    W.Below A (W.bandForm A B U) := by
  rw [h.below_iff (h.bandForm_right U), h.im_bandForm,
    ← W.ker_bandProj]
  exact Arr.ker_le_comap ..
theorem bandCut_bandForm (h : W.Below A B)
    (u : U ≤ (W.band A B).full) :
    W.bandCut A B (W.bandForm A B U) = U := by
  show (W.bandProj A B).map (W.incl (W.bandForm A B U) B).im = U
  rw [h.im_bandForm, (W.epi_bandProj A B).map_comap u]
theorem bandForm_bandCut (h : W.Below A C) (k : W.Below C B) :
    W.bandForm A B (W.bandCut A B C) = C := by
  show B.sub ((W.bandProj A B).comap (W.bandCut A B C)) = C
  rw [h.comap_bandCut k, k.sub_im]
theorem d_bandForm (h : W.Below A B) (u : U ≤ (W.band A B).full) :
    W.d (W.bandForm A B U) = W.d A + W.charge U := by
  rw [add_comm, ← sub_eq_iff_eq_add,
    ← (h.bandForm_left U).charge_bandCut (h.bandForm_right U),
    h.bandCut_bandForm u]
theorem bandForm_bot (h : W.Below A B) :
    W.bandForm A B ⊥ = A := by
  rw [← W.bandCut_left A B, h.left.below.bandForm_bandCut h]
theorem bandForm_full (h : W.Below A B) :
    W.bandForm A B (W.band A B).full = B := by
  rw [← h.bandCut_right, h.bandForm_bandCut h.right.below]
theorem bandForm_mono (h : W.Below A B) (l : U ≤ V) :
    W.Below (W.bandForm A B U) (W.bandForm A B V) :=
  (FullCut.below_iff (h.fullCut_band U) (h.fullCut_band V)).mpr
    (Arr.comap_mono _ l)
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
theorem pair_both (h : W.Integral A B f) (k : W.Integral A D g) :
    W.Integral A (B ⊞ D) (f.pair g) ∧
      W.lift A (B ⊞ D) (f.pair g) =
        (W.lift A B f).pair (W.lift A D g) := by
  apply W.integral_and_lift h.left (h.right.plus k.right)
    (Arr.On.pair (W.lift_on A B f) (W.lift_on A D g))
  rw [W.η.arr_pairT (by rw [W.src_lift, W.src_lift]), h.eta_lift,
    k.eta_lift]
theorem pair (h : W.Integral A B f) (k : W.Integral A D g) :
    W.Integral A (B ⊞ D) (f.pair g) := (h.pair_both k).1
theorem lift_pair (h : W.Integral A B f) (k : W.Integral A D g) :
    W.lift A (B ⊞ D) (f.pair g) =
      (W.lift A B f).pair (W.lift A D g) := (h.pair_both k).2
theorem copair_both (h : W.Integral A B f) (k : W.Integral C B g) :
    W.Integral (A ⊞ C) B (f.copair g) ∧
      W.lift (A ⊞ C) B (f.copair g) =
        (W.lift A B f).copair (W.lift C B g) := by
  apply W.integral_and_lift (h.left.plus k.left) h.right
    (Arr.On.copair (W.lift_on A B f) (W.lift_on C B g))
  rw [W.η.arr_copairT (by rw [W.tgt_lift, W.tgt_lift]), h.eta_lift,
    k.eta_lift]
theorem copair (h : W.Integral A B f) (k : W.Integral C B g) :
    W.Integral (A ⊞ C) B (f.copair g) := (h.copair_both k).1
theorem lift_copair (h : W.Integral A B f) (k : W.Integral C B g) :
    W.lift (A ⊞ C) B (f.copair g) =
      (W.lift A B f).copair (W.lift C B g) := (h.copair_both k).2
theorem plus_both (h : W.Integral A B f) (k : W.Integral C D g) :
    W.Integral (A ⊞ C) (B ⊞ D) (f ⊞ g) ∧
      W.lift (A ⊞ C) (B ⊞ D) (f ⊞ g) =
        (W.lift A B f) ⊞ (W.lift C D g) := by
  apply W.integral_and_lift (h.left.plus k.left) (h.right.plus k.right)
    (Arr.On.plus (W.lift_on A B f) (W.lift_on C D g))
  rw [W.η.arr_plusT, h.eta_lift, k.eta_lift]
theorem plus (h : W.Integral A B f) (k : W.Integral C D g) :
    W.Integral (A ⊞ C) (B ⊞ D) (f ⊞ g) := (h.plus_both k).1
theorem lift_plus (h : W.Integral A B f) (k : W.Integral C D g) :
    W.lift (A ⊞ C) (B ⊞ D) (f ⊞ g) =
      (W.lift A B f) ⊞ (W.lift C D g) := (h.plus_both k).2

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
    W.Isom (A ⊞ B) (B ⊞ A) (Ob.plusSwap (W.η.ob A) (W.η.ob B)) :=
  W.isom (a.plus b) ⟨Ob.src_plusSwap A B, Ob.tgt_plusSwap A B⟩
    (Ob.iso_plusSwap A B)
    (by rw [Ob.plusSwap, Ob.plusSwap,
      W.η.arr_pairT (by rw [Ob.src_snd, Ob.src_fst]),
      W.η.arr_fstT, W.η.arr_sndT])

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
  rw [W.η.cut_imT,
    W.η.arr_pairT (by rw [W.incl_src, W.src_lift]),
    b.eta_incl, i.eta_lift, Arr.graph, i.on.src]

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

theorem Below.comm [W.Strict] {A B : W.C.Ob} (h : W.Below A B) :
    W.Comm A B := ⟨h.toIntegral.rational⟩

theorem Bundle.comm [W.Strict] {A : W.C.Ob} (a : W.Bundle A) :
    W.Comm A A := a.below.comm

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
    W.η.cut_imT, W.η.arr_pairT (by rw [hf.src, hg.src]),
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
  ext z
  rw [Arr.mem_ker, Arr.mem_graph, Arr.src_neg, Arr.tgt_neg,
    Arr.src_copair, Ob.src_id,
    Arr.copair_apply (f := f) (g := f.tgt.id) (Ob.tgt_id f.tgt).symm,
    Ob.src_id, Arr.neg_apply,
    Ob.id_apply (X := f.tgt) (x := (f.src.snd f.tgt) z)
      ((f.src.snd f.tgt).apply_mem z)]
  constructor
  · rintro ⟨hz, h⟩
    exact ⟨hz, neg_eq_of_add_eq_zero_left (by rw [add_comm]; exact h)⟩
  · rintro ⟨hz, h⟩
    exact ⟨hz, by rw [← h]; exact add_neg_cancel _⟩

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

namespace Conjectures.Bsd.SeedC03.Coh
open Sheet
variable {W : Coh} {A B : W.C.Ob} {U V : W.C.Cut}
namespace Saturated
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

end Saturated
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

theorem Below.refl (a : W.Bundle A) : W.Below A A :=
  ⟨W.integral_id a⟩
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
theorem bundle_iso {i : W.C.Arr} (hi : Arr.On i A B) (iso : i.Iso) :
    W.Bundle A ↔ W.Bundle B :=
  ⟨fun h => h.of_iso hi iso, fun h => h.of_mono hi iso.mono⟩
theorem bundle_tag (r : ℝ) : W.Bundle (A.tag r) ↔ W.Bundle A :=
  (W.bundle_iso ⟨Ob.src_enter A r, Ob.tgt_enter A r⟩
    (Ob.iso_enter A r)).symm
theorem isom_enter (ha : W.Bundle A) (r : ℝ) :
    W.Isom A (A.tag r) ((W.η.ob A).enter r) :=
  W.isom ha ⟨Ob.src_enter A r, Ob.tgt_enter A r⟩ (Ob.iso_enter A r)
    (W.η.arr_enterT A r)
theorem Isom.below_iff_left {p : W.G.Arr} (h : W.Isom B C p) :
    W.Below A B ↔ W.Integral A C p :=
  ⟨h.toIntegral.shrink, fun k => k.below h⟩
theorem Isom.below_congr {p : W.G.Arr} (h : W.Isom A B p)
    (k : W.Isom C D p) : W.Below A C ↔ W.Below B D :=
  k.below_iff_left.trans h.below_iff.symm
theorem Bundle.tag (h : W.Bundle A) (r : ℝ) :
    W.Bundle (A.tag r) := (W.bundle_tag r).mpr h
theorem Below.tag (h : W.Below A B) (r : ℝ) :
    W.Below (A.tag r) (B.tag r) := by
  refine ((W.isom_enter h.left r).below_congr ?_).mp h
  rw [h.eta]
  exact W.isom_enter h.right r

namespace Rational
variable (h : W.Rational A B f)
include h

theorem mul (k : W.Rational C D g) : W.Rational (A * C) (B * D) (f * g) :=
  (h.below.mul k.below).rational (h.integral.mul k.integral)

/-- Missing: source `Coh/RatMul.lean` (needs `plusMul_pair` API). -/
theorem sat_graph' :
    W.Saturated (A ⊞ B)
      ((W.incl (W.domain A B f) A).pair
        (W.lift (W.domain A B f) B f)).im :=
  h.sat_graph ▸ h.graph.saturated
theorem domain_mul_id (c : W.Bundle C) :
    W.domain (A * C) (B * C) (f * (W.η.ob C).id) =
      W.domain A B f * C := by
  have i := W.integral_id c
  apply (h.below.mul c.below).domain_eq (h.integral.mul i)
  rw [h.below.incl_mul c.below, W.incl_self c, h.integral.lift_mul i,
    W.lift_id c,
    ← Ob.plusMul_pair (show (W.incl (W.domain A B f) A).tgt = A from
        W.incl_tgt _ _)
      (show (W.lift (W.domain A B f) B f).tgt = B from W.tgt_lift _ _ _)
      (show C.id.tgt = C from Ob.tgt_id C)
      (by rw [W.incl_src, W.src_lift]),
    Arr.im_comp, Arr.im_mul, Ob.im_id]
  exact (h.sat_graph'.mul_full c).map_of_iso
    ⟨by simp [Ob.src_plusMul], by simp [Ob.tgt_plusMul]⟩
    (Ob.iso_plusMul _ _ _)
theorem domain_id_mul (c : W.Bundle C) :
    W.domain (C * A) (C * B) ((W.η.ob C).id * f) =
      C * W.domain A B f := by
  have i := W.integral_id c
  apply (c.below.mul h.below).domain_eq (i.mul h.integral)
  rw [c.below.incl_mul h.below, W.incl_self c, i.lift_mul h.integral,
    W.lift_id c,
    ← Ob.mulPlus_pair (show (W.incl (W.domain A B f) A).tgt = A from
        W.incl_tgt _ _)
      (show (W.lift (W.domain A B f) B f).tgt = B from W.tgt_lift _ _ _)
      (show C.id.tgt = C from Ob.tgt_id C)
      (by rw [W.incl_src, W.src_lift]),
    Arr.im_comp, Arr.im_mul, Ob.im_id]
  exact (h.sat_graph'.full_mul c).map_of_iso
    ⟨by simp [Ob.src_mulPlus], by simp [Ob.tgt_mulPlus]⟩
    (Ob.iso_mulPlus _ _ _)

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
    ShortExact (A.incl U * B.id) (A.proj U * B.id) :=
  (A.shortExact U).mul_id_of_flat_tgt
    (by rw [Ob.tgt_proj]; exact h.bundle.flat) B

theorem shortExact_mul' (h : W.Saturated B V) (A : W.C.Ob) :
    ShortExact (A.id * B.incl V) (A.id * B.proj V) :=
  (B.shortExact V).id_mul_of_flat_tgt
    (by rw [Ob.tgt_proj]; exact h.bundle.flat) A

theorem exchange (h : W.Saturated A U) (v : V ≤ B.full) :
    U * B.full ⊓ A.full * V = U * V := by
  have e := (A.epi_proj U).exchange_ker (by rw [Ob.tgt_proj]; exact h.bundle.flat) v
  rwa [Ob.ker_proj h.le, Ob.src_proj] at e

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
  rw [← Ob.im_incl h.sat_le, ← Ob.im_incl k.sat_le, ← Arr.im_mul,
    W.η.cut_imT, W.η.arr_mulT,
    W.η.arr_inclT A _ h.sat_le, W.η.arr_inclT B _ k.sat_le,
    h.eta_sat, k.eta_sat, Arr.im_mul, Ob.im_incl h.le,
    Ob.im_incl k.le]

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
  obtain ⟨u, hu, tu⟩ := h.approx
  obtain ⟨v, hv, tv⟩ := k.approx
  refine visible_iff.mpr (mem_closure_iff_seq_limit.mpr
    ⟨fun n => u n * v n, fun n => (hu n).mul (hv n), ?_⟩)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero
    (g := fun n => dist (u n) X * (W.η.ob B).rk +
      (W.η.ob A).rk * dist (v n) Y)
    (fun _ => dist_nonneg) (fun n => ?_) ?_
  · calc dist (u n * v n) (X * Y)
        ≤ dist (u n * v n) (X * v n) + dist (X * v n) (X * Y) :=
          dist_triangle _ _ _
      _ = dist (u n) X * len (v n) + len X * dist (v n) Y := by
          rw [Cut.dist_mul_right (hu n).le h.le (hv n).le,
            Cut.dist_mul_left h.le (hv n).le k.le]
      _ ≤ dist (u n) X * (W.η.ob B).rk +
            (W.η.ob A).rk * dist (v n) Y := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left
              (len_mono (hv n).le) dist_nonneg
          · exact mul_le_mul_of_nonneg_right
              (len_mono h.le) dist_nonneg
  · have h1 : Tendsto (fun n => dist (u n) X) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp tu
    have h2 : Tendsto (fun n => dist (v n) Y) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp tv
    simpa using (h1.mul_const _).add (h2.const_mul _)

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

/-! ### Roofs, compare/force, rank multiplicativity, line strictness
(source `C03/Coh/{Roof,Force,Line,LineStrict}.lean`) -/

namespace Conjectures.Bsd.SeedC03.Coh
open Sheet
variable {W : Coh} [W.Strict] {A B : W.C.Ob} {f : W.C.Arr}
  {U : W.C.Cut}
@[simp] theorem roof_tgt (A : W.C.Ob) : (W.roof A).tgt = A :=
  Strict.roof_tgt A
theorem roof_src (A : W.C.Ob) : W.Bundle (W.roof A).src :=
  Strict.roof_src A
theorem roof_epi (A : W.C.Ob) : (W.roof A).Epi := Strict.roof_epi A
theorem roof_id {A : W.C.Ob} (h : W.Bundle A) : W.roof A = A.id :=
  Strict.roof_id h
theorem roof_on (A : W.C.Ob) :
    Arr.On (W.roof A) (W.roof A).src A := ⟨rfl, W.roof_tgt A⟩
theorem roof_mul {A B : W.C.Ob} (h : ¬ W.Bundle (A * B)) :
    W.roof (A * B) = W.roof A * W.roof B := Strict.roof_mul h
theorem roof_plus (A B : W.C.Ob) :
    W.roof (A ⊞ B) = W.roof A ⊞ W.roof B := Strict.roof_plus A B
theorem roof_tag (A : W.C.Ob) (r : ℝ) :
    (W.roof (A.tag r)).src = (W.roof A).src.tag r ∧
      W.roof (A.tag r) ⊚ (W.roof A).src.enter r =
        A.enter r ⊚ W.roof A := Strict.roof_tag A r
theorem roof_quot {A : W.C.Ob} {U : W.C.Cut} (u : U ≤ A.full)
    (h : ¬ W.Bundle (A.quot U)) :
    W.roof (A.quot U) = A.proj U ⊚ W.roof A := Strict.roof_quot u h
theorem roof_sub {A : W.C.Ob} {U : W.C.Cut} (u : U ≤ A.full)
    (h : ¬ W.Bundle (A.sub U)) :
    A.incl U ⊚ W.roof (A.sub U) =
      W.roof A ⊚ (W.roof A).src.incl ((W.roof A).comap U) :=
  Strict.roof_sub u h
theorem compare (hf : Arr.On f A B) (i : f.Iso)
    (e : W.η.arr f = (W.η.ob A).id)
    (sq : ¬ W.Bundle A → f ⊚ W.roof A = W.roof B) : f = A.id := by
  obtain ⟨rfl, rfl⟩ := hf
  exact Strict.compare i e sq
theorem compare_tgt {p : W.C.Arr} (hp : Arr.On p A B) (i : p.Iso)
    (e : W.η.arr p = (W.η.ob B).id)
    (sq : ¬ W.Bundle A → p ⊚ W.roof A = W.roof B) : p = B.id := by
  have a : W.η.ob A = W.η.ob B := by
    simpa only [W.η.src_arr, hp.src, Ob.src_id] using congrArg Arr.src e
  have t := W.compare hp i (by rwa [a]) sq
  rw [← hp.tgt, t, Ob.tgt_id]
theorem Bundle.apart (ha : W.Bundle A) (hb : W.Bundle B)
    (g : (W.η.ob A).Apart (W.η.ob B)) : A.Apart B := by
  refine W.compare (Ob.swap_on A B) (Ob.iso_swap A B) ?_ fun n => ?_
  · rw [W.η.arr_swapT, g.swap, ← W.η.ob_mulT]
  · exact (n (ha.mul hb)).elim
theorem apart_of_roof_apart
    (g : (W.η.ob A).Apart (W.η.ob B))
    (k : (W.roof A).src.Apart (W.roof B).src) : A.Apart B := by
  refine W.compare (Ob.swap_on A B) (Ob.iso_swap A B) ?_ fun n => ?_
  · rw [W.η.arr_swapT, g.swap, ← W.η.ob_mulT]
  · have n' : ¬ W.Bundle (B * A) :=
      fun hb => n ((W.bundle_iso (Ob.swap_on A B)
        (Ob.iso_swap A B)).mpr hb)
    rw [W.roof_mul n, W.roof_mul n',
      Ob.swap_nat_of_tgt (W.roof_tgt A) (W.roof_tgt B),
      k.swap, k.eq, Arr.comp_id (Arr.src_mul ..)]
theorem Tor.eta_arr_zero (h : W.Tor A) (t : f.tgt = A) :
    W.η.arr f = (W.η.ob f.src).zero 0 := by
  have h0 : W.η.ob A = 0 := h.eta
  refine (Arr.eq_zero_iff_im ⟨by rw [W.η.src_arr], by
    rw [W.η.tgt_arr, t, h0]⟩).mpr ?_
  apply le_bot_iff.mp
  have hle := Arr.im_le_full (W.η.arr f)
  rwa [W.η.tgt_arr, t, h0, Ob.full_zero] at hle
theorem force_proj {p : W.C.Arr} (hp : Arr.On p A B) (e : p.Epi)
    (k : p.ker = U)
    (g : W.η.arr p = (W.η.ob A).proj (W.η.cut U))
    (r : ¬ W.Bundle B → W.roof B = p ⊚ W.roof A) :
    p = A.proj U := by
  have u : U ≤ A.full := by
    rw [← k, ← hp.src]; exact Arr.ker_le_full p
  have k' : (A.proj U).ker = p.ker := (Ob.ker_proj u).trans k.symm
  have q : Arr.On ((A.proj U).outOf p) B (A.quot U) :=
    ⟨by rw [Arr.src_outOf, hp.tgt], by rw [Arr.tgt_outOf, Ob.tgt_proj]⟩
  have hs : (A.proj U).src = p.src := by rw [Ob.src_proj, hp.src]
  have iso := Arr.iso_outOf (A.epi_proj U) e hs k'
  have sq := Arr.outOf_comp e hs k'.ge
  rw [W.compare q iso ?_ ?_, Arr.id_comp hp.tgt] at sq
  · exact sq
  · apply (W.η.epi_arrT e).cancel
      (by simp [W.η.src_arr, W.η.tgt_arr, hp.tgt])
      (by simp [W.η.tgt_arr, hp.tgt, q.tgt])
    rw [← W.η.arr_compT ((A.proj U).outOf p) p (by rw [Arr.src_outOf]),
      sq, W.η.arr_projT A U u,
      Arr.id_comp (by rw [W.η.tgt_arr, hp.tgt]), g]
  · intro h
    rw [r h, ← Arr.comp_assoc, sq,
      W.roof_quot u ((W.bundle_iso q iso).not.mp h)]
theorem force_proj_tor {p : W.C.Arr} (hp : Arr.On p A B) (e : p.Epi)
    (k : p.ker = U) (t : W.Tor B)
    (r : ¬ W.Bundle B → W.roof B = p ⊚ W.roof A) :
    p = A.proj U := by
  apply W.force_proj hp e k _ r
  rw [← k, W.η.cut_kerT, t.eta_arr_zero hp.tgt, hp.src,
    Ob.ker_zero, Ob.proj_full]
theorem force_incl {p : W.C.Arr} (hp : Arr.On p A B) (m : p.Mono)
    (k : p.im = U)
    (g : W.η.arr p = (W.η.ob B).incl (W.η.cut U))
    (r : ¬ W.Bundle A →
      p ⊚ W.roof A =
        W.roof B ⊚ (W.roof B).src.incl ((W.roof B).comap U)) :
    p = B.incl U := by
  have u : U ≤ B.full := by
    rw [← k, ← hp.tgt]; exact Arr.im_le_full p
  have k' : p.im = (B.incl U).im := k.trans (Ob.im_incl u).symm
  have q : Arr.On ((B.incl U).into p) (B.sub U) A :=
    ⟨by rw [Arr.src_into, Ob.src_incl], by rw [Arr.tgt_into, hp.src]⟩
  have iso := Arr.iso_into (Ob.mono_incl B U) m
    (by rw [Ob.tgt_incl, hp.tgt]) k'.symm
  have sq := Arr.comp_into m (by rw [hp.tgt, Ob.tgt_incl]) k'.ge
  rw [W.compare_tgt q iso ?_ ?_, Arr.comp_id hp.src] at sq
  · exact sq
  · apply (W.η.mono_arrT m).cancel
      (by simp [W.η.tgt_arr, W.η.src_arr, q.tgt, hp.src])
      (by simp [W.η.src_arr, hp.src])
    rw [← W.η.arr_compT p ((B.incl U).into p) (Arr.tgt_into _ _),
      sq, W.η.arr_inclT B U u,
      Arr.comp_id (by rw [W.η.src_arr, hp.src]), g]
  · intro h
    apply m.cancel (by simp [hp.src]) (by simp [hp.src, W.roof_tgt])
    rw [← Arr.comp_assoc, sq, W.roof_sub u h,
      r ((W.bundle_iso q iso).not.mp h)]
theorem force_enter {r : ℝ} {p : W.C.Arr} (hp : Arr.On p A B)
    (i : p.Iso) (g : W.η.arr p = (W.η.ob A).enter r)
    (s : ¬ W.Bundle A →
      (W.roof B).src = (W.roof A).src.tag r ∧
      W.roof B ⊚ (W.roof A).src.enter r = p ⊚ W.roof A) :
    p = A.enter r := by
  have t : Arr.On (p ⊚ (A.enter r).inv) (A.tag r) B :=
    ⟨by rw [Arr.src_comp, Arr.src_inv, Ob.tgt_enter],
     by rw [Arr.tgt_comp, hp.tgt]⟩
  have iso := Arr.Iso.comp i (Ob.iso_enter A r).inv
    (by rw [Arr.tgt_inv, Ob.src_enter, hp.src])
  have sq : (p ⊚ (A.enter r).inv) ⊚ A.enter r = p := by
    rw [Arr.comp_assoc, (Ob.iso_enter A r).inv_comp, Ob.src_enter,
      Arr.comp_id hp.src]
  rw [W.compare t iso ?_ ?_, Arr.id_comp (Ob.tgt_enter A r)] at sq
  · exact sq.symm
  · rw [W.η.arr_compT _ _
        (by rw [Arr.tgt_inv, Ob.src_enter, hp.src]), g,
      W.η.arr_invT (Ob.iso_enter A r), W.η.arr_enterT,
      (Ob.iso_enter (W.η.ob A) r).comp_inv, Ob.tgt_enter,
      W.η.ob_tagT]
  · intro h
    have hA : ¬ W.Bundle A :=
      fun ha => h ((W.bundle_tag r).mpr ha)
    obtain ⟨sB, eq⟩ := s hA
    obtain ⟨sA, eqA⟩ := W.roof_tag A r
    apply (Ob.epi_enter (W.roof A).src r).cancel
      (by rw [Ob.tgt_enter, Arr.src_comp, sA]) (by rw [Ob.tgt_enter, sB])
    rw [Arr.comp_assoc, eqA, ← Arr.comp_assoc, sq, eq]

end Conjectures.Bsd.SeedC03.Coh


namespace Conjectures.Bsd.SeedC03.Coh
open Sheet
variable {W : Coh} {A B : W.C.Ob} {U V : W.C.Cut}

theorem r_mul [W.Strict] (A B : W.C.Ob) :
    W.r (A * B) = W.r A * W.r B := by
  rw [← W.rk_eta, W.η.ob_mulT, Ob.rk_mul, W.rk_eta, W.rk_eta]

theorem tor_mul [W.Strict] : W.Tor (A * B) ↔ W.Tor A ∨ W.Tor B := by
  rw [Coh.Tor, W.r_mul, mul_eq_zero]
  rfl

theorem Tor.mul_right [W.Strict] {A : W.C.Ob} (a : W.Tor A)
    (B : W.C.Ob) : W.Tor (A * B) :=
  W.tor_mul.mpr (Or.inl a)

theorem Tor.mul_left [W.Strict] {B : W.C.Ob} (b : W.Tor B)
    (A : W.C.Ob) : W.Tor (A * B) :=
  W.tor_mul.mpr (Or.inr b)

theorem r_quot (h : U ≤ A.full) :
    W.r (A.quot U) = W.r A - Conjectures.Bsd.SeedC03.HeckeWeil.AR.len
      (W.η.cut U) := by
  rw [eq_sub_iff_add_eq, add_comm, ← W.r_sub h]
  simpa only [Ob.src_incl, Ob.tgt_incl, Ob.tgt_proj] using
    (W.r_shortExact (A.shortExact U)).symm

theorem tor_sub (h : U ≤ A.full) :
    W.Tor (A.sub U) ↔ W.η.cut U = ⊥ := W.tor_sub_aux h

private theorem refl_bundle [W.Strict] (b : W.Bundle B)
    (p : 0 < W.r B)
    (h : (A * B).full = ⊥) : A.full = ⊥ := by
  have t : W.Tor (A * B) :=
    W.tor_iff.mpr (by rw [← W.η.cut_fullT, h, W.η.cut_bot])
  have a := (W.tor_mul.mp t).resolve_right p.ne'
  have d : W.d (A * B) = 0 := by rw [Coh.d, h, W.charge.zero]
  rw [W.d_mul' _ b, a.r_eq, zero_mul, zero_add] at d
  exact a.full_eq_bot ((mul_eq_zero.mp d).resolve_right p.ne').le

private theorem refl_cut_bundle [W.Strict] (hu : U ≤ A.full)
    (b : W.Bundle B)
    (p : 0 < W.r B) (h : U * B.full = ⊥) : U = ⊥ := by
  have m := b.flat.mono_mul_id (A.mono_incl U)
  have e : ((A.sub U) * B).full = ⊥ := by
    apply (m.map_inj (by simp) bot_le).mp
    rw [Arr.map_full (by simp), Arr.map_bot, Arr.im_mul, Ob.im_id,
      Ob.im_incl hu, h]
  rw [← Ob.im_incl hu, ← Arr.map_full (Ob.src_incl A U),
    W.refl_bundle b p e, Arr.map_bot]

theorem mul_full_eq_bot [W.Strict] (hu : U ≤ A.full)
    (p : 0 < W.r B) :
    U * B.full = ⊥ ↔ U = ⊥ := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  obtain ⟨V, hv, t, b⟩ := W.exists_torsion B
  apply W.refl_cut_bundle hu b
  · simpa [W.r_quot hv, t]
  · rw [← Ob.tgt_proj B V, ← (B.epi_proj V).im,
      ← Arr.map_full (Ob.src_proj B V),
      ← Arr.map_id_mul hu (show B.full ≤ (B.proj V).src.full by
        rw [Ob.src_proj]), h, Arr.map_bot]

theorem mul_full_le_mul_full [W.Strict] (hu : U ≤ A.full)
    (hv : V ≤ A.full)
    (p : 0 < W.r B) : U * B.full ≤ V * B.full ↔ U ≤ V := by
  constructor
  · intro h
    have e := (A.proj V * B.id).map_mono h
    rw [Arr.map_mul_id (by rw [Ob.src_proj]; exact hu) le_rfl,
      Arr.map_mul_id (by rw [Ob.src_proj]; exact hv) le_rfl,
      Ob.map_proj_self, Cut.bot_mul_cut, le_bot_iff,
      W.mul_full_eq_bot (A := A.quot V) (Arr.map_le_full _ _) p,
      Arr.map_eq_bot_iff (by rw [Ob.src_proj]; exact hu), Ob.ker_proj hv] at e
    exact e
  · exact fun h => mul_le_mul_left h _

theorem full_mul_le_full_mul [W.Strict] (hu : U ≤ A.full)
    (hv : V ≤ A.full)
    (p : 0 < W.r B) : B.full * U ≤ B.full * V ↔ U ≤ V := by
  rw [← Arr.Mono.map_le_map_iff (B.mono_swap A)
      (by rw [Ob.src_swap]; exact Cut.mul_le_full le_rfl hu),
    Ob.map_swap_mul le_rfl hu, Ob.map_swap_mul le_rfl hv]
  exact W.mul_full_le_mul_full hu hv p

theorem full_mul_eq_bot [W.Strict] (hu : U ≤ A.full)
    (p : 0 < W.r B) :
    B.full * U = ⊥ ↔ U = ⊥ := by
  simpa using W.full_mul_le_full_mul hu bot_le p

namespace Bundle
theorem mul_flip (h : W.Bundle (A * B)) : W.Bundle (B * A) :=
  h.of_iso (Ob.swap_on A B) (Ob.iso_swap A B)
theorem of_mul_left [W.Strict] (h : W.Bundle (A * B))
    (p : 0 < W.r B) :
    W.Bundle A := by
  rw [W.bundle_iff]
  intro U hu e
  have t := (W.tor_sub hu).mpr e
  have z := h.eq_zero_of_tor (f := A.incl U * B.id)
    ⟨by simp, by simp⟩ (t.mul_right B)
  apply (W.mul_full_eq_bot hu p).mp
  rw [← Ob.im_incl hu, ← Ob.im_id B, ← Arr.im_mul, z, Ob.im_zero]
theorem of_mul_right [W.Strict] (h : W.Bundle (A * B))
    (p : 0 < W.r A) :
    W.Bundle B :=
  h.mul_flip.of_mul_left p
end Bundle

theorem Reg.sat_full_mul [W.Strict] {X : W.G.Cut} (h : W.Reg A X)
    (b : W.Bundle B) :
    W.sat (A * B) (X * (W.η.ob B).full) = W.sat A X * B.full := by
  rw [h.sat_mul b.reg_full, W.sat_full]
theorem Reg.sat_mul_full [W.Strict] {X : W.G.Cut} (h : W.Reg B X)
    (a : W.Bundle A) :
    W.sat (A * B) ((W.η.ob A).full * X) = A.full * W.sat B X := by
  rw [a.reg_full.sat_mul h, W.sat_full]
theorem Reg.deg_full_mul [W.Strict] {X : W.G.Cut} (h : W.Reg B X)
    (a : W.Bundle A) :
    W.deg (A * B) ((W.η.ob A).full * X) =
      W.r A * W.deg B X + W.d A *
        Conjectures.Bsd.SeedC03.HeckeWeil.AR.len X := by
  rw [a.reg_full.deg_mul h, W.deg_full, Ob.len_full, W.rk_eta]

theorem Isom.mul [W.Strict] {C D : W.C.Ob} {p q : W.G.Arr}
    (h : W.Isom A B p) (k : W.Isom C D q) :
    W.Isom (A * C) (B * D) (p * q) := by
  refine ⟨h.toIntegral.mul k.toIntegral, ?_⟩
  rw [h.toIntegral.lift_mul k.toIntegral]
  exact h.iso_lift.mul k.iso_lift
theorem isom_id (ha : W.Bundle A) :
    W.Isom A A (W.η.ob A).id :=
  ⟨W.integral_id ha, by rw [W.lift_id ha]; exact Ob.iso_id A⟩

end Conjectures.Bsd.SeedC03.Coh

namespace Conjectures.Bsd.SeedC03.Coh.Line
open Sheet
variable {W : Coh} {L A B : W.C.Ob}

theorem r (h : W.Line L) : W.r L = 1 := by
  rw [Coh.r, h.eta, Ob.rk_one]
theorem r_pos (h : W.Line L) : 0 < W.r L :=
  h.r.symm ▸ (zero_lt_one : (0 : ℝ) < 1)
theorem r_mul [W.Strict] (h : W.Line L) (A : W.C.Ob) :
    W.r (L * A) = W.r A := by
  rw [W.r_mul, h.r, one_mul]
theorem bundle_mul [W.Strict] (h : W.Line L) :
    W.Bundle (L * A) ↔ W.Bundle A :=
  ⟨fun b => b.of_mul_right h.r_pos, h.bundle.mul⟩
theorem tor_mul [W.Strict] (h : W.Line L) :
    W.Tor (L * A) ↔ W.Tor A := by
  simp only [Coh.Tor, h.r_mul]
theorem eta_ob [W.Strict] (h : W.Line L) (A : W.C.Ob) :
    W.η.ob (L * A) = W.η.ob A := by
  rw [W.η.ob_mulT, h.eta, one_mul]
theorem eta_arr [W.Strict] (h : W.Line L) (f : W.C.Arr) :
    W.η.arr (L.id * f) = W.η.arr f := by
  rw [W.η.arr_mulT, W.η.arr_idT, h.eta, Ob.id_one, one_mul]
theorem eta_cut [W.Strict] (h : W.Line L) {U : W.C.Cut}
    (u : U ≤ A.full) : W.η.cut (L.full * U) = W.η.cut U := by
  have e : L.full * U = (L.id * A.incl U).im := by
    rw [Arr.im_mul, Ob.im_id, Ob.im_incl u]
  rw [e, W.η.cut_imT, h.eta_arr, W.η.arr_inclT A U u,
    Ob.im_incl (W.η.cut_le_fullT u)]
theorem roof_mul [W.Strict] (h : W.Line L) (X : W.C.Ob) :
    W.roof (L * X) = L.id * W.roof X := by
  by_cases b : W.Bundle (L * X)
  · rw [W.roof_id b, W.roof_id (h.bundle_mul.mp b), Ob.id_mul]
  · rw [W.roof_mul b, W.roof_id h.bundle]
theorem central [W.Strict] (h : W.Line L) : L.Central := by
  intro X
  apply W.apart_of_roof_apart
  · rw [h.eta]; exact Ob.one_apart _
  · rw [W.roof_id h.bundle, Ob.src_id]
    apply h.bundle.apart (W.roof_src X)
    rw [h.eta]; exact Ob.one_apart _
private theorem mul_enter_bundle [W.Strict] (h : W.Line L)
    (a : W.Bundle A) (r : ℝ) :
    L.id * A.enter r = (L * A).enter r := by
  refine W.force_enter (B := L * A.tag r) ⟨by simp, by simp⟩
    ((Ob.iso_id L).mul (Ob.iso_enter A r)) ?_ fun n => ?_
  · rw [h.eta_arr, W.η.arr_enterT, h.eta_ob]
  · exact (n (h.bundle_mul.mpr a)).elim
theorem mul_enter [W.Strict] (h : W.Line L) (A : W.C.Ob) (r : ℝ) :
    L.id * A.enter r = (L * A).enter r := by
  refine W.force_enter (B := L * A.tag r) ⟨by simp, by simp⟩
    ((Ob.iso_id L).mul (Ob.iso_enter A r)) ?_ fun _ => ?_
  · rw [h.eta_arr, W.η.arr_enterT, h.eta_ob]
  · obtain ⟨s, eq⟩ := W.roof_tag A r
    have h2 := h.mul_enter_bundle (W.roof_src A) r
    rw [h.roof_mul, h.roof_mul, Arr.src_mul, Arr.src_mul, Ob.src_id, s]
    constructor
    · simpa only [Arr.tgt_mul, Ob.tgt_id, Ob.tgt_enter] using
        congrArg Arr.tgt h2
    · rw [← h2,
        ← Arr.id_mul_comp (X := L) (f := W.roof (A.tag r))
          (g := (W.roof A).src.enter r) (by rw [Ob.tgt_enter, s]),
        ← Arr.id_mul_comp (X := L) (f := A.enter r) (g := W.roof A)
          (by rw [W.roof_tgt, Ob.src_enter]), eq]
theorem mul_tag [W.Strict] (h : W.Line L) (A : W.C.Ob) (r : ℝ) :
    L * A.tag r = (L * A).tag r := by
  simpa only [Arr.tgt_mul, Ob.tgt_id, Ob.tgt_enter] using
    congrArg Arr.tgt (h.mul_enter A r)
private theorem eta_mulPlus [W.Strict] (h : W.Line L) (A B : W.C.Ob) :
    W.η.arr (Ob.mulPlus L A B) = (W.η.ob (L * A ⊞ L * B)).id := by
  rw [Ob.mulPlus, W.η.arr_pairT (by simp), h.eta_arr, h.eta_arr,
    ← W.η.arr_pairT (by simp), Arr.pair_fst_snd_id, W.η.arr_idT,
    W.η.ob_plusT, W.η.ob_plusT, h.eta_ob, h.eta_ob]
private theorem mulPlus_bundle [W.Strict] (h : W.Line L)
    (ha : W.Bundle A) (hb : W.Bundle B) :
    Ob.mulPlus L A B = (L * A ⊞ L * B).id := by
  refine W.compare_tgt (A := L * (A ⊞ B)) (B := L * A ⊞ L * B)
    ⟨by simp [Ob.src_mulPlus], by simp [Ob.tgt_mulPlus]⟩
    (Ob.iso_mulPlus L A B) (h.eta_mulPlus A B) fun n => ?_
  exact (n (h.bundle.mul (ha.plus hb))).elim
theorem mulPlus_id [W.Strict] (h : W.Line L) (A B : W.C.Ob) :
    Ob.mulPlus L A B = (L * A ⊞ L * B).id := by
  refine W.compare_tgt (A := L * (A ⊞ B)) (B := L * A ⊞ L * B)
    ⟨by simp [Ob.src_mulPlus], by simp [Ob.tgt_mulPlus]⟩
    (Ob.iso_mulPlus L A B) (h.eta_mulPlus A B) fun _ => ?_
  rw [h.roof_mul, W.roof_plus,
    Ob.mulPlus_nat_on (W.roof_on A) (W.roof_on B) (show Arr.On L.id L L from ⟨rfl, rfl⟩),
    h.mulPlus_bundle (W.roof_src A) (W.roof_src B),
    Arr.comp_id (by simp [Arr.src_plus]), W.roof_plus, h.roof_mul,
    h.roof_mul]
theorem mul_plus [W.Strict] (h : W.Line L) (A B : W.C.Ob) :
    L * (A ⊞ B) = L * A ⊞ L * B := by
  simpa only [Ob.src_mulPlus, Ob.src_id] using
    congrArg Arr.src (h.mulPlus_id A B)
theorem mul_proj [W.Strict] (h : W.Line L) {U : W.C.Cut}
    (u : U ≤ A.full) : L.id * A.proj U = (L * A).proj (L.full * U) := by
  refine W.force_proj (B := L * A.quot U) ⟨by simp, by simp⟩
    (h.bundle.flat.epi_id_mul (A.epi_proj U)) ?_ ?_ fun n => ?_
  · rw [(A.epi_proj U).ker_id_mul, Ob.ker_proj u]
  · rw [h.eta_arr, W.η.arr_projT A U u, h.eta_ob, h.eta_cut u]
  · rw [h.roof_mul,
      W.roof_quot u (fun hb => n (h.bundle_mul.mpr hb)), h.roof_mul,
      ← Arr.id_mul_comp (X := L) (f := A.proj U) (g := W.roof A)
        (by rw [W.roof_tgt, Ob.src_proj])]
theorem mul_quot [W.Strict] (h : W.Line L) {U : W.C.Cut}
    (u : U ≤ A.full) : L * A.quot U = (L * A).quot (L.full * U) := by
  simpa only [Arr.tgt_mul, Ob.tgt_id, Ob.tgt_proj] using
    congrArg Arr.tgt (h.mul_proj u)
private theorem mul_incl_of [W.Strict] (h : W.Line L) {U : W.C.Cut}
    (u : U ≤ A.full)
    (r : ¬ W.Bundle (A.sub U) →
      L.id * (W.roof A).src.incl ((W.roof A).comap U) =
        (L * (W.roof A).src).incl (L.full * (W.roof A).comap U)) :
    L.id * A.incl U = (L * A).incl (L.full * U) := by
  refine W.force_incl (A := L * A.sub U) (B := L * A) ⟨by simp, by simp⟩
    (h.bundle.flat.mono_id_mul (Ob.mono_incl A U)) ?_ ?_ fun n => ?_
  · rw [Arr.im_mul, Ob.im_incl u, Ob.im_id]
  · rw [h.eta_arr, W.η.arr_inclT A U u, h.eta_ob, h.eta_cut u]
  · have hnb : ¬ W.Bundle (A.sub U) :=
      fun hb => n (h.bundle_mul.mpr hb)
    rw [h.roof_mul, h.roof_mul, Arr.src_mul, Ob.src_id,
      h.bundle.flat.comap_id_mul (by rw [W.roof_tgt]; exact u),
      ← r hnb,
      ← Arr.id_mul_comp (X := L) (f := A.incl U)
        (g := W.roof (A.sub U)) (by rw [W.roof_tgt, Ob.src_incl]),
      ← Arr.id_mul_comp (X := L) (f := W.roof A)
        (g := (W.roof A).src.incl ((W.roof A).comap U))
        (by rw [Ob.tgt_incl]),
      W.roof_sub u hnb]
theorem mul_incl [W.Strict] (h : W.Line L) {U : W.C.Cut}
    (u : U ≤ A.full) : L.id * A.incl U = (L * A).incl (L.full * U) := by
  apply h.mul_incl_of u
  intro _
  apply h.mul_incl_of (Arr.comap_le_full _ _)
  intro n
  exact (n ((W.roof_src A).sub _)).elim
theorem mul_sub [W.Strict] (h : W.Line L) {U : W.C.Cut}
    (u : U ≤ A.full) : L * A.sub U = (L * A).sub (L.full * U) := by
  simpa only [Arr.src_mul, Ob.src_id, Ob.src_incl] using
    congrArg Arr.src (h.mul_incl u)

end Conjectures.Bsd.SeedC03.Coh.Line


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

theorem shiftArr_comp (e : f.tgt = g.src) :
    v.shiftArr t (g ⊚ f) = v.shiftArr t g ⊚ v.shiftArr t f :=
  Arr.id_mul_comp _ e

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
theorem central_line [W.Strict] (t : ℝ) : (v.line t).Central :=
  (v.isLine t).central
theorem mul_shiftCut [W.Strict] (X Y : W.C.Cut) :
    v.shiftCut t (X * Y) = X * v.shiftCut t Y := by
  show (v.line t).full * (X * Y) = X * ((v.line t).full * Y)
  rw [← mul_assoc, (v.central_line t).full_comm X, mul_assoc]
theorem shiftCut_comm [W.Strict] (w : W.Place) (s : ℝ) (X : W.C.Cut) :
    v.shiftCut t (w.shiftCut s X) = w.shiftCut s (v.shiftCut t X) := by
  show (v.line t).full * ((w.line s).full * X) =
    (w.line s).full * ((v.line t).full * X)
  rw [← mul_assoc, ← mul_assoc,
    (v.central_line t).full_comm (w.line s).full]
theorem shiftCut_mul_shiftCut [W.Strict] (s : ℝ) (X Y : W.C.Cut) :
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


namespace Conjectures.Bsd.SeedC03.Coh.Place
open Sheet
variable {W : Coh} [W.Strict] (v : W.Place) {A B : W.C.Ob}
  {f g : W.C.Arr} {U : W.C.Cut}

theorem src_incoming (h : ℝ) (A : W.C.Ob) :
    (v.incoming h A).src = v.shift (-h) A := by
  show (W.incl (v.line (-h)) 1 * A.id).src = _
  rw [Arr.src_mul, W.incl_src, Ob.src_id]
  rfl
theorem tgt_incoming (h : ℝ) (A : W.C.Ob) :
    (v.incoming h A).tgt = A := by
  show (W.incl (v.line (-h)) 1 * A.id).tgt = A
  rw [Arr.tgt_mul, W.incl_tgt, Ob.tgt_id, one_mul]
theorem incoming_on (h : ℝ) (A : W.C.Ob) :
    Arr.On (v.incoming h A) (v.shift (-h) A) A :=
  ⟨v.src_incoming h A, v.tgt_incoming h A⟩
theorem incoming_one (h : ℝ) :
    v.incoming h 1 = W.incl (v.line (-h)) 1 := by
  show W.incl (v.line (-h)) 1 * (1 : W.C.Ob).id = _
  rw [Ob.id_one, mul_one]
theorem incoming_mul (h : ℝ) (A B : W.C.Ob) :
    v.incoming h (A * B) = v.incoming h A * B.id := by
  show W.incl (v.line (-h)) 1 * (A * B).id =
    (W.incl (v.line (-h)) 1 * A.id) * B.id
  rw [Ob.id_mul, ← mul_assoc]
theorem mul_incoming (h : ℝ) (A B : W.C.Ob) :
    v.incoming h (A * B) = A.id * v.incoming h B := by
  show W.incl (v.line (-h)) 1 * (A * B).id =
    A.id * (W.incl (v.line (-h)) 1 * B.id)
  have hs : (W.incl (v.line (-h)) 1).src.Central := by
    rw [W.incl_src]; exact v.central_line (-h)
  have ht : (W.incl (v.line (-h)) 1).tgt.Central := by
    rw [W.incl_tgt]; exact Ob.central_one
  rw [Ob.id_mul, ← mul_assoc,
    Arr.mul_comm_of_central hs ht A.id, mul_assoc]
theorem eta_incoming {h : ℝ} (p : 0 ≤ h) (A : W.C.Ob) :
    W.η.arr (v.incoming h A) = (W.η.ob A).id := by
  show W.η.arr (W.incl (v.line (-h)) 1 * A.id) = _
  have e := (v.mono (neg_nonpos.mpr p)).eta_incl
  rw [v.zero] at e
  rw [W.η.arr_mulT, e, W.η.arr_idT, v.eta_line, Ob.id_one, one_mul]
theorem incoming_eq_incl {h : ℝ} (p : 0 ≤ h) (a : W.Bundle A) :
    v.incoming h A = W.incl (v.shift (-h) A) A := by
  have eη : W.η.ob (v.shift (-h) A) = W.η.ob A := by
    show W.η.ob (v.line (-h) * A) = _
    rw [W.η.ob_mulT, v.eta_line, one_mul]
  show v.incoming h A =
    W.lift (v.shift (-h) A) A (W.η.ob (v.shift (-h) A)).id
  rw [eη]
  exact (W.lift_eq ((v.bundle_line (-h)).mul a) a (v.incoming_on h A)
    (v.eta_incoming p A)).symm
theorem mono_incoming {h : ℝ} (p : 0 ≤ h) (a : W.Bundle A) :
    (v.incoming h A).Mono := by
  rw [v.incoming_eq_incl p a]
  exact (v.below_incoming p a).mono_incl

theorem power_le (h : ℝ) (A : W.C.Ob) : v.power h A ≤ A.full := by
  show (v.incoming h A).im ≤ A.full
  have hle := Arr.im_le_full (v.incoming h A)
  rwa [v.tgt_incoming] at hle
theorem power_mul (h : ℝ) (A B : W.C.Ob) :
    v.power h (A * B) = v.power h A * B.full := by
  show (v.incoming h (A * B)).im = _
  rw [v.incoming_mul, Arr.im_mul, Ob.im_id]
  rfl
theorem mul_power (h : ℝ) (A B : W.C.Ob) :
    v.power h (A * B) = A.full * v.power h B := by
  show (v.incoming h (A * B)).im = _
  rw [v.mul_incoming, Arr.im_mul, Ob.im_id]
  rfl
theorem eta_power {h : ℝ} (p : 0 ≤ h) (A : W.C.Ob) :
    W.η.cut (v.power h A) = (W.η.ob A).full := by
  show W.η.cut (v.incoming h A).im = _
  rw [W.η.cut_imT, v.eta_incoming p, Ob.im_id]

theorem Killed.tor {h : ℝ} (a : v.Killed h A) : W.Tor A := by
  rw [W.tor_iff, ← v.eta_power a.nonneg, a.power, W.η.cut_bot]
theorem map_incoming_shift (h : ℝ) (u : U ≤ A.full) :
    (v.incoming h A).map (v.shiftCut (-h) U) = v.power h 1 * U := by
  show (W.incl (v.line (-h)) 1 * A.id).map ((v.line (-h)).full * U) = _
  rw [Arr.map_mul_id (by rw [W.incl_src]) u,
    show (W.incl (v.line (-h)) 1).map (v.line (-h)).full =
      v.power h 1 from by
      rw [← v.incoming_one]
      exact Arr.map_full (by rw [v.src_incoming]; simp [shift])]
theorem power_one_mul (h : ℝ) (A : W.C.Ob) :
    v.power h 1 * A.full = v.power h A := by
  rw [← v.power_mul, one_mul]
theorem power_add {h k : ℝ} (p : 0 ≤ h) (q : 0 ≤ k) (A : W.C.Ob) :
    v.power (h + k) A = v.power h 1 * v.power k A := by
  have hincl : W.incl (v.line (-(h + k))) 1 =
      W.incl (v.line (-k)) 1 ⊚ W.incl (v.line (-(h + k)))
        (v.line (-k)) := by
    apply W.lift_eq ((v.bundle_line _)) W.bundle_one
      ⟨by rw [Arr.src_comp, W.incl_src],
       by rw [Arr.tgt_comp, W.incl_tgt]⟩
    have e1 := (v.mono (neg_nonpos.mpr q)).eta_incl
    have e2 := (v.mono (by linarith : -(h + k) ≤ -k)).eta_incl
    rw [v.zero] at e1
    rw [W.η.arr_compT _ _ (by rw [W.incl_tgt, W.incl_src]), e1, e2,
      Arr.id_comp (by rw [Ob.tgt_id, v.eta_line, v.eta_line])]
  have h1 : v.power (h + k) 1 = v.power h 1 * v.power k 1 := by
    have him : (W.incl (v.line (-(h + k))) (v.line (-k))).im =
        v.shiftCut (-k) (v.power h 1) := by
      have hline : v.line (-(h + k)) = v.line (-k) * v.line (-h) := by
        rw [← v.add]; congr 1; ring
      have hincl2 : W.incl (v.line (-(h + k))) (v.line (-k)) =
          (v.line (-k)).id * W.incl (v.line (-h)) 1 := by
        have e1 := (v.mono (neg_nonpos.mpr p)).eta_incl
        rw [v.zero] at e1
        refine W.lift_eq (v.bundle_line _) (v.bundle_line _)
          ⟨by rw [Arr.src_mul, Ob.src_id, W.incl_src, ← v.add]
              congr 1; ring,
           by rw [Arr.tgt_mul, Ob.tgt_id, W.incl_tgt, mul_one]⟩ ?_
        rw [W.η.arr_mulT, W.η.arr_idT, e1, v.eta_line, v.eta_line,
          v.eta_line, ← Ob.id_mul, one_mul]
      rw [hincl2, Arr.im_mul, Ob.im_id]
      show (v.line (-k)).full * (W.incl (v.line (-h)) 1).im = _
      rw [show (W.incl (v.line (-h)) 1).im = v.power h 1 from by
        rw [← v.incoming_one]; rfl]
      rfl
    show (v.incoming (h + k) 1).im = _
    rw [v.incoming_one, hincl, Arr.im_comp, him,
      ← v.incoming_one k, v.map_incoming_shift k (v.power_le h 1)]
    exact Ob.central_one.cut_comm (v.power_le k 1) _
  rw [← v.power_one_mul (h + k) A, h1, ← v.power_one_mul k A,
    mul_assoc]
theorem Killed.of_le {h k : ℝ} (a : v.Killed h A) (e : h ≤ k) :
    v.Killed k A := by
  refine ⟨a.nonneg.trans e, ?_⟩
  rw [← sub_add_cancel k h, v.power_add (sub_nonneg.mpr e) a.nonneg,
    a.power, Cut.mul_bot_cut]
theorem Killed.mul_right {v : W.Place} {h : ℝ} (a : v.Killed h A)
    (B : W.C.Ob) :
    v.Killed h (A * B) :=
  ⟨a.nonneg, by rw [v.power_mul, a.power, Cut.bot_mul_cut]⟩
theorem Killed.mul_left {v : W.Place} {h : ℝ} (a : v.Killed h A)
    (B : W.C.Ob) :
    v.Killed h (B * A) :=
  ⟨a.nonneg, by rw [v.mul_power, a.power, Cut.mul_bot_cut]⟩

theorem tape_eq (h : ℝ) :
    v.tape h = (1 : W.C.Ob).quot (v.power h 1) := by
  show W.band (v.line (-h)) 1 = _
  rw [Coh.band, show (W.incl (v.line (-h)) 1).im = v.power h 1 from by
    rw [← v.incoming_one]; rfl]
theorem tapeProj_eq (h : ℝ) :
    v.tapeProj h = (1 : W.C.Ob).proj (v.power h 1) := by
  show W.bandProj (v.line (-h)) 1 = _
  rw [Coh.bandProj, show (W.incl (v.line (-h)) 1).im = v.power h 1 from by
    rw [← v.incoming_one]; rfl]
theorem src_tapeProj (h : ℝ) : (v.tapeProj h).src = 1 :=
  W.src_bandProj _ _
theorem tgt_tapeProj (h : ℝ) : (v.tapeProj h).tgt = v.tape h :=
  W.tgt_bandProj _ _
theorem epi_tapeProj (h : ℝ) : (v.tapeProj h).Epi :=
  W.epi_bandProj _ _
theorem ker_tapeProj (h : ℝ) : (v.tapeProj h).ker = v.power h 1 := by
  rw [v.tapeProj_eq, Ob.ker_proj (v.power_le h 1)]
theorem map_power_one_mul (h : ℝ) (u : U ≤ f.src.full) :
    f.map (v.power h 1 * U) = v.power h 1 * f.map U := by
  simpa only [Ob.id_one, one_mul] using
    Arr.map_id_mul (v.power_le h 1) u
theorem map_power (h : ℝ) (s : f.src = A) :
    f.map (v.power h A) = v.power h 1 * f.im := by
  rw [← v.power_one_mul h A, v.map_power_one_mul h
    (by rw [s]), Arr.map_full s]
theorem map_power_of_epi (h : ℝ) (hf : Arr.On f A B) (e : f.Epi) :
    f.map (v.power h A) = v.power h B := by
  rw [v.map_power h hf.src, e.im, hf.tgt, v.power_one_mul]
theorem killed_quot_iff {h : ℝ} (p : 0 ≤ h) (u : U ≤ A.full) :
    v.Killed h (A.quot U) ↔ v.power h A ≤ U := by
  constructor
  · intro a
    rw [← Ob.ker_proj u,
      ← Arr.map_eq_bot_iff (by rw [Ob.src_proj]; exact v.power_le h A),
      v.map_power_of_epi h (A.proj_on U) (A.epi_proj U)]
    exact a.power
  · intro le
    refine ⟨p, ?_⟩
    rw [← v.map_power_of_epi h (A.proj_on U) (A.epi_proj U),
      Arr.map_eq_bot_iff (by rw [Ob.src_proj]; exact v.power_le h A),
      Ob.ker_proj u]
    exact le
theorem line_le_line_iff {s t : ℝ} :
    W.Below (v.line s) (v.line t) ↔ s ≤ t := by
  refine ⟨fun h => ?_, v.mono⟩
  have h2 := h.d_le
  rw [v.d_line, v.d_line] at h2
  exact le_of_mul_le_mul_left h2 v.pos
theorem power_of_neg {h : ℝ} (p : h < 0) (A : W.C.Ob) :
    v.power h A = ⊥ := by
  have hnb : ¬ W.Below (v.line (-h)) 1 := by
    rw [← v.zero, v.line_le_line_iff]
    exact not_le.mpr (neg_pos.mpr p)
  show (v.incoming h A).im = ⊥
  show (W.incl (v.line (-h)) 1 * A.id).im = ⊥
  have hni : ¬ W.Integral (v.line (-h)) 1
      (W.η.ob (v.line (-h))).id := fun i => hnb ⟨i⟩
  rw [Coh.incl, Coh.lift, dite_eq_right hni, Arr.zero_mul_arr,
    Ob.im_zero]
theorem killed_tape {h : ℝ} (p : 0 ≤ h) : v.Killed h (v.tape h) := by
  rw [v.tape_eq]
  exact (v.killed_quot_iff p (v.power_le h 1)).mpr le_rfl
theorem tor_tape {h : ℝ} (p : 0 ≤ h) : W.Tor (v.tape h) :=
  (v.killed_tape p).tor
theorem tape_of_neg {h : ℝ} (p : h < 0) : v.tape h = 1 := by
  rw [v.tape_eq, v.power_of_neg p 1, Ob.quot_bot]
theorem d_tape {h : ℝ} (p : 0 ≤ h) : W.d (v.tape h) = v.weight * h := by
  by_cases hh : h = 0
  · subst hh
    rw [show v.tape 0 = 0 from by
      rw [v.tape_eq, show v.power 0 1 = (1 : W.C.Ob).full from by
        show (v.incoming 0 1).im = _
        rw [v.incoming_one, neg_zero, v.zero, W.incl_self W.bundle_one,
          Ob.im_id],
        Ob.quot_full], W.d_zero, mul_zero]
  · have hpos : 0 < h := p.lt_of_ne (Ne.symm hh)
    have hband : v.tape h = W.band (v.line (-h)) 1 := rfl
    rw [hband, ← v.zero, (v.mono (neg_nonpos.mpr p)).d_band, v.d_line, v.d_line]
    ring
theorem roof_tape {h : ℝ} (p : 0 < h) :
    W.roof (v.tape h) = v.tapeProj h := by
  have n : ¬ W.Bundle (v.tape h) := by
    intro b
    have t := v.d_tape p.le
    rw [b.eq_zero (v.tor_tape p.le), W.d_zero] at t
    exact (mul_pos v.pos p).ne' t.symm
  rw [v.tape_eq] at n ⊢
  rw [W.roof_quot (v.power_le h 1) n, W.roof_id W.bundle_one,
    Arr.comp_id (by rw [Ob.src_proj]), v.tapeProj_eq]
theorem central_tape (h : ℝ) : (v.tape h).Central := by
  rcases lt_trichotomy h 0 with n | rfl | p
  · rw [v.tape_of_neg n]; exact Ob.central_one
  · rw [show v.tape 0 = 0 from by
      rw [v.tape_eq, show v.power 0 1 = (1 : W.C.Ob).full from by
        show (v.incoming 0 1).im = _
        rw [v.incoming_one, neg_zero, v.zero, W.incl_self W.bundle_one,
          Ob.im_id],
        Ob.quot_full]]
    exact Ob.central_zero
  · intro X
    apply W.apart_of_roof_apart
    · rw [(v.tor_tape p.le).eta]; exact Ob.zero_apart _
    · rw [v.roof_tape p, v.src_tapeProj]; exact Ob.one_apart _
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
    v.shift t (A ⊞ B) = v.shift t A ⊞ v.shift t B :=
  (v.isLine t).mul_plus A B
theorem shift_tag (A : W.C.Ob) (r : ℝ) :
    v.shift t (A.tag r) = (v.shift t A).tag r :=
  (v.isLine t).mul_tag A r
theorem shift_quot (u : U ≤ A.full) :
    v.shift t (A.quot U) = (v.shift t A).quot (v.shiftCut t U) :=
  (v.isLine t).mul_quot u
theorem shift_sub (A : W.C.Ob) (U : W.C.Cut) (u : U ≤ A.full) :
    v.shift t (A.sub U) = (v.shift t A).sub (v.shiftCut t U) :=
  (v.isLine t).mul_sub u

end Conjectures.Bsd.SeedC03.Coh.Place


namespace Conjectures.Bsd.SeedC03.Coh.Line
open Sheet
variable {W : Coh} {L A B : W.C.Ob}

theorem d_mul (h : W.Line L) (A : W.C.Ob) :
    W.d (L * A) = W.d A + W.d L * W.r A := by
  rw [W.d_mul h.bundle, h.r, one_mul]
theorem charge_full_mul (h : W.Line L) {U : W.C.Cut}
    (u : U ≤ A.full) :
    W.charge (L.full * U) =
      W.charge U + W.d L * Conjectures.Bsd.SeedC03.HeckeWeil.AR.len
        (W.η.cut U) := by
  rw [W.charge_full_mul h.bundle u, h.r, one_mul]
variable [W.Strict] {g : W.G.Arr} {X : W.G.Cut}

theorem integral (h : W.Line L) (i : W.Integral A B g) :
    W.Integral (L * A) (L * B) g := by
  have p := (W.integral_id h.bundle).mul i
  rwa [h.eta, Ob.id_one, one_mul] at p

/-- Missing: source `Coh/Line.lean` (needs `Isom.mul`/`isom_id`,
not in seed). -/
theorem isom (h : W.Line L) (i : W.Isom A B g) :
    W.Isom (L * A) (L * B) g := by
  have p := (W.isom_id h.bundle).mul i
  rwa [h.eta, Ob.id_one, one_mul] at p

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
    W.Host (L * A) X ↔ W.Host A X := by
  constructor
  · rintro ⟨a, x⟩
    rw [h.eta_ob] at x
    exact ⟨h.bundle_mul.mp a, x⟩
  · rintro ⟨a, x⟩
    exact ⟨h.bundle_mul.mpr a, by rwa [h.eta_ob]⟩
theorem reg (h : W.Line L) (x : W.Reg A X) :
    W.Reg (L * A) X := by
  have h2 := h.bundle.reg_full.mul x
  rwa [h.eta, Ob.full_one, one_mul] at h2
theorem sat_mul (h : W.Line L) (x : W.Reg A X) :
    W.sat (L * A) X = L.full * W.sat A X := by
  have h2 := x.sat_mul_full h.bundle
  rwa [h.eta, Ob.full_one, one_mul] at h2
theorem visible (h : W.Line L) (x : W.Visible A X) :
    W.Visible (L * A) X :=
  ⟨h.host_mul.mpr x.toHost,
    closure_mono (fun _ y => h.reg y) x.mem_closure⟩
theorem rational (h : W.Line L) (k : W.Rational A B g) :
    W.Rational (L * A) (L * B) g where
  left := h.bundle_mul.mpr k.left
  right := h.bundle_mul.mpr k.right
  on := by rw [h.eta_ob, h.eta_ob]; exact k.on
  graph := by rw [← h.mul_plus]; exact h.reg k.graph
theorem comm (h : W.Line L) (k : W.Comm A B) :
    W.Comm (L * A) (L * B) := by
  constructor
  rw [h.eta_ob]
  exact h.rational k.toRational
theorem deg_mul (h : W.Line L) (x : W.Reg A X) :
    W.deg (L * A) X = W.deg A X + W.d L *
      Conjectures.Bsd.SeedC03.HeckeWeil.AR.len X := by
  have h2 := x.deg_full_mul h.bundle
  rwa [h.eta, Ob.full_one, one_mul, h.r, one_mul] at h2
theorem pole_mul (h : W.Line L) (k : W.Rational A B g) :
    W.pole (L * A) (L * B) g = W.pole A B g := by
  rw [Coh.pole, Coh.pole, ← h.mul_plus, h.d_mul, h.deg_mul k.graph,
    Arr.len_graph, k.on.src, W.rk_eta, add_sub_add_right_eq_sub]
theorem formGap_mul (h : W.Line L) (k : W.Comm A B) :
    W.formGap (L * A) (L * B) = W.formGap A B := by
  rw [Coh.formGap, Coh.formGap, h.eta_ob, h.pole_mul k.toRational]

end Conjectures.Bsd.SeedC03.Coh.Line

namespace Conjectures.Bsd.SeedC03.Coh.Place
open Sheet
variable {W : Coh} [W.Strict] (v : W.Place) {A B : W.C.Ob}

/-- Missing: source `Loc/Reduction.lean` endpoint lemmas (not simp /
not exported in seed; `simpa`/`simp` goals in Lattice/Spec needed
them). -/
@[simp] theorem src_reduce (h : ℝ) (A : W.C.Ob) :
    (v.reduce h A).src = A := by
  show (v.tapeProj h * A.id).src = A
  rw [Arr.src_mul, v.src_tapeProj, Ob.src_id, one_mul]
@[simp] theorem tgt_reduce (h : ℝ) (A : W.C.Ob) :
    (v.reduce h A).tgt = v.red h A := by
  show (v.tapeProj h * A.id).tgt = v.tape h * A
  rw [Arr.tgt_mul, v.tgt_tapeProj, Ob.tgt_id]
theorem reduce_on (h : ℝ) (A : W.C.Ob) :
    Arr.On (v.reduce h A) A (v.red h A) :=
  ⟨v.src_reduce h A, v.tgt_reduce h A⟩
theorem epi_reduce (h : ℝ) (A : W.C.Ob) : (v.reduce h A).Epi :=
  (v.epi_tapeProj h).mul_id A
theorem exact_reduce (h : ℝ) (A : W.C.Ob) :
    Exact (v.incoming h A) (v.reduce h A) := by
  have ex := (show Exact (v.incoming h 1) (v.tapeProj h) from
    ⟨by rw [v.tgt_incoming, v.src_tapeProj],
      by rw [v.ker_tapeProj]; rfl⟩).mul_id_of_epi
    (v.epi_tapeProj h) A
  rwa [v.incoming_one] at ex
theorem shortExact_reduce {h : ℝ} (p : 0 ≤ h) (a : W.Bundle A) :
    ShortExact (v.incoming h A) (v.reduce h A) :=
  ⟨v.exact_reduce h A, v.mono_incoming p a, v.epi_reduce h A⟩

/-- Missing: source `Loc/Reduction.lean` (needs
`incoming_eq_incl`, not in seed). -/
theorem ker_reduce (h : ℝ) (A : W.C.Ob) :
    (v.reduce h A).ker = v.power h A := by
  show (v.tapeProj h * A.id).ker = _
  rw [(v.epi_tapeProj h).ker_mul_id, v.ker_tapeProj,
    v.power_one_mul]
theorem killed_red {h : ℝ} (p : 0 ≤ h) (A : W.C.Ob) :
    v.Killed h (v.red h A) := (v.killed_tape p).mul_right A
theorem tor_red {h : ℝ} (p : 0 ≤ h) (A : W.C.Ob) :
    W.Tor (v.red h A) := (v.killed_red p A).tor
theorem reduce_of_neg {h : ℝ} (p : h < 0) (A : W.C.Ob) :
    v.reduce h A = A.id := by
  show v.tapeProj h * A.id = A.id
  rw [v.tapeProj_eq, v.power_of_neg p 1, Ob.proj_bot, Ob.id_one,
    one_mul]
theorem red_of_neg {h : ℝ} (p : h < 0) (A : W.C.Ob) :
    v.red h A = A := by
  show v.tape h * A = A
  rw [v.tape_of_neg p, one_mul]
theorem d_red {h : ℝ} (p : 0 ≤ h) (a : W.Bundle A) :
    W.d (v.red h A) = v.weight * h * W.r A := by
  show W.d (v.tape h * A) = _
  rw [W.d_mul' _ a, (v.tor_tape p).r_eq, v.d_tape p]
  ring
theorem reduce_eq_proj (h : ℝ) (A : W.C.Ob) :
    v.reduce h A = A.proj (v.power h A) := by
  rcases lt_or_ge h 0 with n | p
  · rw [v.reduce_of_neg n, v.power_of_neg n, Ob.proj_bot]
  refine W.force_proj_tor (v.reduce_on h A) (v.epi_reduce h A)
    (v.ker_reduce h A) (v.tor_red p A) ?_
  intro b
  have pos : 0 < h := p.lt_of_ne (by
    rintro rfl
    apply b
    show W.Bundle (v.red 0 A)
    rw [show v.red 0 A = 0 from by
      show v.tape 0 * A = 0
      rw [show v.tape 0 = 0 from by
        rw [v.tape_eq, show v.power 0 1 = (1 : W.C.Ob).full from by
          show (v.incoming 0 1).im = _
          rw [v.incoming_one, neg_zero, v.zero, W.incl_self W.bundle_one,
          Ob.im_id],
          Ob.quot_full]]
      exact StrictZero.eq_zero _ (Ob.full_zero_mul A)]
    exact W.bundle_zero)
  show W.roof (v.red h A) = v.reduce h A ⊚ W.roof A
  show W.roof (v.tape h * A) = (v.tapeProj h * A.id) ⊚ W.roof A
  rw [W.roof_mul b, v.roof_tape pos,
    Arr.mul_eq_comp (v.tapeProj h) (W.roof A), W.roof_tgt,
    v.src_tapeProj, Ob.id_one, one_mul]
theorem red_eq_quot (h : ℝ) (A : W.C.Ob) :
    v.red h A = A.quot (v.power h A) := by
  rw [← v.tgt_reduce, v.reduce_eq_proj, Ob.tgt_proj]
theorem Killed.reduce_eq' {h : ℝ} (a : v.Killed h A) :
    v.reduce h A = A.id := by
  rw [v.reduce_eq_proj, a.power, Ob.proj_bot]
theorem reduce_eq_bandProj {h : ℝ} (p : 0 ≤ h) (a : W.Bundle A) :
    v.reduce h A = W.bandProj (v.shift (-h) A) A := by
  rw [v.reduce_eq_proj, show v.power h A =
      (W.incl (v.shift (-h) A) A).im from by
    show (v.incoming h A).im = _
    rw [v.incoming_eq_incl p a]]
  rfl

/-- Missing: source `Loc/Red.lean` (needs `mul_reduce`, not in
seed). -/
theorem mul_reduce (h : ℝ) (A B : W.C.Ob) :
    v.reduce h (A * B) = A.id * v.reduce h B := by
  show v.tapeProj h * (A * B).id = A.id * (v.tapeProj h * B.id)
  rw [Ob.id_mul, ← mul_assoc,
    (⟨v.src_tapeProj h, v.tgt_tapeProj h⟩ :
      Arr.On (v.tapeProj h) 1 (v.tape h)).mul_comm
      Ob.central_one (v.central_tape h) A.id, mul_assoc]
theorem reduce_shift (h : ℝ) (w : W.Place) (t : ℝ) (A : W.C.Ob) :
    v.reduce h (w.shift t A) = w.shiftArr t (v.reduce h A) :=
  v.mul_reduce h _ _

/-- Missing: source `Loc/Subdivision.lean` endpoint lemmas. -/
@[simp] theorem src_down (h k : ℝ) (A : W.C.Ob) :
    (v.down h k A).src = v.red h A := v.src_reduce k _
theorem Killed.red_eq' {h : ℝ} (a : v.Killed h A) :
    v.red h A = A := by
  rw [v.red_eq_quot, a.power, Ob.quot_bot]
theorem red_red_of_le {h k : ℝ} (p : 0 ≤ h) (le : h ≤ k)
    (A : W.C.Ob) : v.red h (v.red k A) = v.red h A := by
  have hcomm : v.red h (v.red k A) = v.red k (v.red h A) := by
    show v.tape h * (v.tape k * A) = v.tape k * (v.tape h * A)
    rw [← mul_assoc, ← mul_assoc, (v.central_tape h).mul_comm]
  rw [hcomm]
  exact (Killed.of_le v ((v.killed_tape p).mul_right A) le).red_eq'
theorem tgt_down {h k : ℝ} (p : 0 ≤ h) (le : h ≤ k) (A : W.C.Ob) :
    (v.down k h A).tgt = v.red h A := by
  show (v.reduce h (v.red k A)).tgt = v.red h A
  rw [v.tgt_reduce, v.red_red_of_le p le]

/-- Missing: source `Loc/Red.lean` (needs `tapeProj` API /
`mul_eq_comp`+`reduce_mul`+`mul_reduce`, not in seed). -/
theorem map_reduce (h : ℝ) {U : W.C.Cut} (u : U ≤ A.full) :
    (v.reduce h A).map U = (v.tape h).full * U := by
  show (v.tapeProj h * A.id).map U = _
  rw [show U = (1 : W.C.Cut) * U from (one_mul U).symm, ← Ob.full_one,
    Arr.map_mul_id (by simp [v.src_tapeProj]) u, Arr.map_full
    (v.src_tapeProj h), (v.epi_tapeProj h).im, v.tgt_tapeProj,
    Ob.full_one, one_mul]
theorem im_redArr (h : ℝ) {f : W.C.Arr} (t : f.tgt = B) :
    (v.redArr h f).im = (v.reduce h B).map f.im := by
  rw [v.map_reduce h (t ▸ Arr.im_le_full f)]
  show ((v.tape h).id * f).im = (v.tape h).full * f.im
  rw [Arr.im_mul, Ob.im_id]
theorem tape_full_mul_mul {h : ℝ} (p : 0 ≤ h) {U V : W.C.Cut}
    (u : U ≤ A.full) (v' : V ≤ B.full) :
    (v.tape h).full * (U * V) =
      ((v.tape h).full * U) * ((v.tape h).full * V) := by
  have hid : (v.tape h).full * (v.tape h).full = (v.tape h).full := by
    rw [← v.map_reduce h (le_refl (v.tape h).full),
      (v.killed_tape p).reduce_eq', Ob.map_id, inf_of_le_left le_rfl]
  calc (v.tape h).full * (U * V)
      = ((v.tape h).full * (v.tape h).full) * (U * V) := by rw [hid]
    _ = ((v.tape h).full * U) * ((v.tape h).full * V) := by
        conv_lhs => rw [mul_assoc, ← mul_assoc (v.tape h).full U V,
          (v.central_tape h).full_comm U,
          mul_assoc U (v.tape h).full V, ← mul_assoc]

/-- Missing: source `Loc/{Red,Reduction,Killed}.lean` (needs
`tapeProj`/central tape/`power` API, not in seed). -/
theorem redArr_on (h : ℝ) {f : W.C.Arr}
    (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B) :
    Conjectures.Bsd.SeedC03.Sheet.Arr.On (v.redArr h f)
      (v.red h A) (v.red h B) := by
  show Arr.On ((v.tape h).id * f) (v.tape h * A) (v.tape h * B)
  exact ⟨by rw [Arr.src_mul, Ob.src_id, hf.src],
    by rw [Arr.tgt_mul, Ob.tgt_id, hf.tgt]⟩
@[simp] theorem redArr_id (h : ℝ) (A : W.C.Ob) :
    v.redArr h A.id = (v.red h A).id := by
  show (v.tape h).id * A.id = (v.tape h * A).id
  rw [Ob.id_mul]
theorem redArr_reduce (h : ℝ) {f : W.C.Arr}
    (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B) :
    v.redArr h f ⊚ v.reduce h A = v.reduce h B ⊚ f := by
  show ((v.tape h).id * f) ⊚ (v.tapeProj h * A.id) =
    (v.tapeProj h * B.id) ⊚ f
  rw [Arr.mul_comp_mul (by rw [v.tgt_tapeProj, Ob.src_id])
    (by rw [Ob.tgt_id, hf.src]), Arr.id_comp (v.tgt_tapeProj h),
    Arr.comp_id hf.src, Arr.mul_eq_comp (v.tapeProj h) f,
    v.src_tapeProj, Ob.id_one, one_mul, hf.tgt]
theorem down_reduce {h k : ℝ} (p : 0 ≤ h) (le : h ≤ k)
    (A : W.C.Ob) :
    v.down k h A ⊚ v.reduce k A = v.reduce h A := by
  have e2 : v.redArr h (v.reduce k A) = v.reduce k (v.red h A) := by
    show (v.tape h).id * (v.tapeProj k * A.id) =
      v.tapeProj k * (v.tape h * A).id
    rw [Ob.id_mul, ← mul_assoc, ← mul_assoc, (v.central_tape h).id_comm]
  show v.reduce h (v.red k A) ⊚ v.reduce k A = v.reduce h A
  rw [← v.redArr_reduce h (v.reduce_on k A), e2,
    (Killed.of_le v (v.killed_red p A) le).reduce_eq',
    Arr.id_comp (v.tgt_reduce h A)]

theorem map_redArr_reduce (h : ℝ) {f : W.C.Arr}
    (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B)
    (U : W.C.Cut) :
    (v.redArr h f).map ((v.reduce h A).map U) =
      (v.reduce h B).map (f.map U) := by
  rw [← Arr.map_comp, v.redArr_reduce h hf, Arr.map_comp]
theorem Killed.redArr_eq {h : ℝ} (a : v.Killed h A)
    (b : v.Killed h B) {f : W.C.Arr}
    (hf : Arr.On f A B) : v.redArr h f = f := by
  apply (v.epi_reduce h A).cancel
    (by rw [v.tgt_reduce, (v.redArr_on h hf).src])
    (by rw [v.tgt_reduce, a.red_eq', hf.src])
  rw [v.redArr_reduce h hf, a.reduce_eq', b.reduce_eq',
    Arr.comp_id hf.src, Arr.id_comp hf.tgt]
theorem redArr_redArr_of_le {h k : ℝ} (p : 0 ≤ k) (le : k ≤ h)
    (f : W.C.Arr) :
    v.redArr k (v.redArr h f) = v.redArr k f := by
  have hcomm : v.redArr k (v.redArr h f) =
      v.redArr h (v.redArr k f) := by
    show (v.tape k).id * ((v.tape h).id * f) =
      (v.tape h).id * ((v.tape k).id * f)
    rw [← mul_assoc, ← mul_assoc, (v.central_tape k).id_comm]
  rw [hcomm]
  exact Killed.redArr_eq v
    (Killed.of_le v ((v.killed_tape p).mul_right f.src) le)
    (Killed.of_le v ((v.killed_tape p).mul_right f.tgt) le)
    (v.redArr_on k ⟨rfl, rfl⟩)
theorem reduce_reduce_of_le {h k : ℝ} (p : 0 ≤ k) (le : k ≤ h)
    (A : W.C.Ob) :
    v.reduce k (v.red h A) ⊚ v.reduce h A = v.reduce k A :=
  v.down_reduce p le A
theorem killed_red' {h : ℝ} (p : 0 ≤ h) (A : W.C.Ob) :
    v.Killed h (v.red h A) := v.killed_red p A
theorem tor_red' {h : ℝ} (p : 0 ≤ h) (A : W.C.Ob) :
    W.Tor (v.red h A) := v.tor_red p A
theorem local_red {h : ℝ} (p : 0 ≤ h) (A : W.C.Ob) :
    v.Local (v.red h A) :=
  ⟨h, v.killed_red p A⟩
theorem d_red' {h : ℝ} (p : 0 ≤ h) (a : W.Bundle A) :
    W.d (v.red h A) = v.weight * h * W.r A := v.d_red p a
theorem red_eq_right (h : ℝ) (A : W.C.Ob) :
    v.red h A = A * v.tape h := (v.central_tape h).mul_comm A
/-- Source `Loc/Reduction.lean` `central_tape` +
`Cat/Tensor/Central.lean` `Central.full_comm`; `Central` itself
is not in the seed, so the cut form is stated directly. -/
theorem tape_full_comm (h : ℝ) (U : W.C.Cut) :
    (v.tape h).full * U = U * (v.tape h).full :=
  (v.central_tape h).full_comm U
theorem Killed.reduce_eq {v : W.Place} {h : ℝ} (a : v.Killed h A) :
    v.reduce h A = A.id := a.reduce_eq'
theorem Killed.tape_mul {v : W.Place} {h : ℝ} (a : v.Killed h A)
    {U : W.C.Cut} (u : U ≤ A.full) :
    (v.tape h).full * U = U := by
  rw [← v.map_reduce h u, a.reduce_eq, Ob.map_id, inf_of_le_left u]
theorem ker_reduce' (h : ℝ) (A : W.C.Ob) :
    (v.reduce h A).ker = v.power h A := v.ker_reduce h A
theorem power_le' (h : ℝ) (A : W.C.Ob) :
    v.power h A ≤ A.full := v.power_le h A
theorem power_one_mul' (h : ℝ) (A : W.C.Ob) :
    v.power h 1 * A.full = v.power h A := v.power_one_mul h A
theorem power_one_mul_le (h : ℝ) (U : W.C.Cut) :
    v.power h 1 * U ≤ U :=
  calc v.power h 1 * U ≤ 1 * U :=
        mul_le_mul_left ((v.power_le h 1).trans_eq Ob.full_one) _
    _ = U := one_mul _

/-- Missing: source `Loc/Window.lean` (needs `red_shift`/
`reduce_shift`/`down_shift`/`up_shift`/`step_eq_incl` window
forms, not in seed). -/
theorem red_shift (h : ℝ) (w : W.Place) (t : ℝ) (A : W.C.Ob) :
    v.red h (w.shift t A) = w.shift t (v.red h A) := by
  show v.tape h * (w.line t * A) = w.line t * (v.tape h * A)
  rw [← mul_assoc, ← mul_assoc, (v.central_tape h).mul_comm]
theorem redArr_shiftArr (h : ℝ) (w : W.Place) (t : ℝ)
    (f : W.C.Arr) :
    v.redArr h (w.shiftArr t f) = w.shiftArr t (v.redArr h f) := by
  show (v.tape h).id * ((w.line t).id * f) =
    (w.line t).id * ((v.tape h).id * f)
  rw [← mul_assoc, ← mul_assoc, (v.central_tape h).id_comm]
theorem down_shift (h k : ℝ) (w : W.Place) (t : ℝ) (A : W.C.Ob) :
    v.down h k (w.shift t A) = w.shiftArr t (v.down h k A) := by
  show v.reduce k (v.red h (w.shift t A)) =
    w.shiftArr t (v.reduce k (v.red h A))
  rw [v.red_shift, v.reduce_shift]
theorem win_eq_red (l u : ℝ) (A : W.C.Ob) :
    v.win l u A = v.red (u - l) (v.shift u A) := by
  show v.shift u (v.red (u - l) A) = _
  rw [v.red_shift]
theorem winArr_eq_redArr (l u : ℝ) (f : W.C.Arr) :
    v.winArr l u f = v.redArr (u - l) (v.shiftArr u f) := by
  show v.shiftArr u (v.redArr (u - l) f) = _
  rw [v.redArr_shiftArr]
theorem winProj_eq_reduce (l u : ℝ) (A : W.C.Ob) :
    v.winProj l u A = v.reduce (u - l) (v.shift u A) := by
  show v.shiftArr u (v.reduce (u - l) A) = _
  rw [v.reduce_shift]
theorem winProj_eq_bandProj {l u : ℝ} (p : l ≤ u)
    (a : W.Bundle A) :
    v.winProj l u A = W.bandProj (v.shift l A) (v.shift u A) := by
  rw [v.winProj_eq_reduce,
    v.reduce_eq_bandProj (sub_nonneg.mpr p) ((v.bundle_shift u).mpr a)]
  congr 1
  show v.shift (-(u - l)) (v.shift u A) = v.shift l A
  rw [← v.shift_add, show -(u - l) + u = l by ring]
theorem win_eq_band {l u : ℝ} (p : l ≤ u) (a : W.Bundle A) :
    v.win l u A = W.band (v.shift l A) (v.shift u A) := by
  have e : v.win l u A = (v.winProj l u A).tgt := by
    rw [v.winProj_eq_reduce, v.tgt_reduce, v.win_eq_red]
  rw [e, v.winProj_eq_bandProj p a]
  exact W.tgt_bandProj _ _
theorem winDown_eq_down (i j k : ℝ) (A : W.C.Ob) :
    v.winDown i j k A = v.down (k - i) (k - j) (v.shift k A) := by
  show v.shiftArr k (v.down (k - i) (k - j) A) = _
  rw [v.down_shift]
theorem shiftCut_ker (t : ℝ) (f : W.C.Arr) :
    (v.shiftArr t f).ker = v.shiftCut t f.ker := by
  show ((v.line t).id * f).ker = (v.line t).full * f.ker
  rw [(v.bundle_line t).flat.ker_id_mul f]
theorem up_ker (h k : ℝ) (A : W.C.Ob) :
    (v.shiftArr (h - k) (v.reduce h A)).ker ≤
      (v.reduce k A ⊚ v.incoming (k - h) A).ker := by
  rw [v.shiftCut_ker, v.ker_reduce]
  rcases lt_or_ge h 0 with n | p
  · rw [v.power_of_neg n]
    show v.shiftCut (h - k) ⊥ ≤ _
    rw [v.shiftCut_bot]
    exact bot_le
  have d : -(k - h) = h - k := neg_sub k h
  rw [Arr.ker_comp (by rw [v.tgt_incoming, v.src_reduce]), v.ker_reduce,
    ← Arr.map_le_iff_le_comap (by
      rw [v.src_incoming, ← v.shiftCut_full, ← d]
      exact v.shiftCut_mono _ (v.power_le h A)), ← d,
    v.map_incoming_shift _ (v.power_le h A)]
  rcases lt_or_ge k h with n | le
  · rw [v.power_of_neg (sub_neg.mpr n), Cut.bot_mul_cut]
    exact bot_le
  rw [← v.power_add (sub_nonneg.mpr le) p, sub_add_cancel]
theorem up_rule (h k : ℝ) (A : W.C.Ob) :
    Arr.On (v.up h k A) (v.shift (h - k) (v.red h A)) (v.red k A) ∧
      v.up h k A ⊚ v.shiftArr (h - k) (v.reduce h A) =
        v.reduce k A ⊚ v.incoming (k - h) A := by
  unfold Place.up
  exact Classical.epsilon_spec (show ∃ f,
      Arr.On f (v.shift (h - k) (v.red h A)) (v.red k A) ∧
      f ⊚ v.shiftArr (h - k) (v.reduce h A) =
        v.reduce k A ⊚ v.incoming (k - h) A from
    ⟨_, ⟨by
        rw [Arr.src_outOf]
        show ((v.line (h - k)).id * v.reduce h A).tgt = _
        rw [Arr.tgt_mul, Ob.tgt_id, v.tgt_reduce]
        rfl,
      by rw [Arr.tgt_outOf, Arr.tgt_comp, v.tgt_reduce]⟩,
      Arr.outOf_comp (by
        show (v.shiftArr (h - k) (v.reduce h A)).Epi
        exact (v.epi_reduce h A).id_mul _)
        (by
          rw [Arr.src_comp, v.src_incoming,
            show -(k - h) = h - k by ring, v.src_shiftArr,
            v.src_reduce]) (v.up_ker h k A)⟩)
theorem up_on (h k : ℝ) (A : W.C.Ob) :
    Arr.On (v.up h k A) (v.shift (h - k) (v.red h A))
      (v.red k A) := (v.up_rule h k A).1
theorem up_reduce (h k : ℝ) (A : W.C.Ob) :
    v.up h k A ⊚ v.shiftArr (h - k) (v.reduce h A) =
      v.reduce k A ⊚ v.incoming (k - h) A := (v.up_rule h k A).2
theorem incoming_nat (h : ℝ) {f : W.C.Arr}
    (hf : Arr.On f A B) :
    v.incoming h B ⊚ v.shiftArr (-h) f = f ⊚ v.incoming h A := by
  show (W.incl (v.line (-h)) 1 * B.id) ⊚ ((v.line (-h)).id * f) =
    f ⊚ (W.incl (v.line (-h)) 1 * A.id)
  have e := Arr.cylinder_comm (W.incl (v.line (-h)) 1) f
  rw [hf.tgt, W.incl_src, W.incl_tgt, Ob.id_one, one_mul, hf.src] at e
  exact e
theorem up_down {h k : ℝ} (p : 0 ≤ h) (le : h ≤ k) (A : W.C.Ob) :
    v.up h k A ⊚ v.shiftArr (h - k) (v.down k h A) =
      v.incoming (k - h) (v.red k A) := by
  have d : -(k - h) = h - k := neg_sub k h
  apply ((v.epi_reduce k A).id_mul (v.line (h - k))).cancel
    (by rw [Arr.tgt_mul, Ob.tgt_id, v.tgt_reduce, Arr.src_comp,
        v.src_shiftArr, v.src_down]
        rfl)
    (by rw [Arr.tgt_mul, Ob.tgt_id, v.tgt_reduce, v.src_incoming,
        show -(k - h) = h - k by ring]
        rfl)
  show v.up h k A ⊚ v.shiftArr (h - k) (v.down k h A) ⊚
      v.shiftArr (h - k) (v.reduce k A) =
    v.incoming (k - h) (v.red k A) ⊚ v.shiftArr (h - k)
      (v.reduce k A)
  rw [← v.shiftArr_comp (h - k)
      (show (v.reduce k A).tgt = (v.down k h A).src by
        rw [v.tgt_reduce, v.src_down]),
    v.down_reduce p le, v.up_reduce,
    ← v.incoming_nat (k - h) (v.reduce_on k A), d]
theorem im_up {h k : ℝ} (p : 0 ≤ h) (le : h ≤ k) (A : W.C.Ob) :
    (v.up h k A).im = v.power (k - h) (v.red k A) := by
  show (v.up h k A).im = (v.incoming (k - h) (v.red k A)).im
  rw [← v.up_down p le]
  exact ((v.epi_reduce h (v.red k A)).id_mul (v.line (h - k))).im_comp
    (by rw [Arr.tgt_mul, Ob.tgt_id, v.tgt_reduce,
        (v.up_on h k A).src, v.red_red_of_le p le]; rfl) |>.symm
theorem ker_down (h k : ℝ) (A : W.C.Ob) :
    (v.down h k A).ker = v.power k (v.red h A) := v.ker_reduce k _
theorem exact_up_down {h k : ℝ} (p : 0 ≤ h) (le : h ≤ k)
    (A : W.C.Ob) :
    Exact (v.up h k A) (v.down k (k - h) A) :=
  ⟨by rw [(v.up_on h k A).tgt, v.src_down],
    (v.im_up p le A).trans (v.ker_down k (k - h) A).symm⟩
theorem mul_up (h k : ℝ) (A B : W.C.Ob) :
    v.up h k (A * B) = A.id * v.up h k B := by
  apply ((v.epi_reduce h (A * B)).id_mul (v.line (h - k))).cancel
    (by rw [Arr.tgt_mul, Ob.tgt_id, v.tgt_reduce,
        (v.up_on h k (A * B)).src]
        rfl) (by
      rw [Arr.tgt_mul, Ob.tgt_id, v.tgt_reduce, Arr.src_mul,
        Ob.src_id, (v.up_on h k B).src]
      show v.shift (h - k) (v.red h (A * B)) =
        A * v.shift (h - k) (v.red h B)
      rw [show v.red h (A * B) = A * v.red h B from by
        show v.tape h * (A * B) = A * (v.tape h * B)
        rw [← mul_assoc, ← mul_assoc, (v.central_tape h).mul_comm]]
      show v.line (h - k) * (A * v.red h B) =
        A * (v.line (h - k) * v.red h B)
      rw [← mul_assoc, ← mul_assoc, (v.central_line _).mul_comm])
  show v.up h k (A * B) ⊚ v.shiftArr (h - k) (v.reduce h (A * B)) =
    (A.id * v.up h k B) ⊚ v.shiftArr (h - k) (v.reduce h (A * B))
  rw [v.up_reduce, v.mul_reduce, v.mul_incoming, v.mul_reduce,
    show v.shiftArr (h - k) (A.id * v.reduce h B) =
      A.id * v.shiftArr (h - k) (v.reduce h B) from by
    show (v.line (h - k)).id * (A.id * v.reduce h B) =
      A.id * ((v.line (h - k)).id * v.reduce h B)
    rw [← mul_assoc, ← mul_assoc, (v.central_line _).id_comm],
    Arr.mul_comp_mul rfl (by rw [v.tgt_incoming, v.src_reduce]),
    Arr.mul_comp_mul rfl (by
      rw [(v.up_on h k B).src]
      show ((v.line (h - k)).id * v.reduce h B).tgt =
        v.shift (h - k) (v.red h B)
      rw [Arr.tgt_mul, Ob.tgt_id, v.tgt_reduce]; rfl),
    v.up_reduce]
theorem up_shift (h k : ℝ) (w : W.Place) (t : ℝ) (A : W.C.Ob) :
    v.up h k (w.shift t A) = w.shiftArr t (v.up h k A) :=
  v.mul_up h k _ _
theorem winUp_eq_up (i j k : ℝ) (A : W.C.Ob) :
    v.winUp i j k A = v.up (j - i) (k - i) (v.shift k A) := by
  show v.shiftArr k (v.up (j - i) (k - i) A) = _
  rw [v.up_shift]
theorem step_eq_incoming (j k : ℝ) (A : W.C.Ob) :
    v.step j k A = v.incoming (k - j) (v.shift k A) := by
  show W.incl (v.line j) (v.line k) * A.id =
    W.incl (v.line (-(k - j))) 1 * (v.shift k A).id
  have hincl : W.incl (v.line j) (v.line k) =
      (v.line k).id * W.incl (v.line (-(k - j))) 1 := by
    have e1 : v.line j = v.line k * v.line (-(k - j)) := by
      rw [← v.add]; congr 1; ring
    rcases le_or_gt j k with hjk | hjk
    · calc W.incl (v.line j) (v.line k)
          = W.incl (v.line k * v.line (-(k - j))) (v.line k * 1) := by
            rw [e1, mul_one]
        _ = W.incl (v.line k) (v.line k) *
              W.incl (v.line (-(k - j))) 1 :=
            (Below.refl (v.bundle_line k)).incl_mul
              (by rw [← v.zero]
                  exact v.mono (by linarith : -(k - j) ≤ 0))
        _ = (v.line k).id * W.incl (v.line (-(k - j))) 1 := by
            rw [W.incl_self (v.bundle_line k)]
    · have h1 : ¬ W.Below (v.line j) (v.line k) := by
        rw [v.line_le_line_iff]; exact not_le.mpr hjk
      have h2 : ¬ W.Below (v.line (-(k - j))) 1 := by
        rw [← v.zero, v.line_le_line_iff]
        exact not_le.mpr (by linarith)
      have z1 : W.incl (v.line j) (v.line k) =
          (v.line j).zero (v.line k) := by
        rw [Coh.incl, Coh.lift, dite_eq_right (fun i => h1 ⟨i⟩)]
      have z2 : W.incl (v.line (-(k - j))) 1 =
          (v.line (-(k - j))).zero 1 := by
        rw [Coh.incl, Coh.lift, dite_eq_right (fun i => h2 ⟨i⟩)]
      rw [z1, z2, Arr.mul_zero_arr, Ob.src_id, Ob.tgt_id, e1, mul_one]
  rw [hincl, show (v.shift k A).id = (v.line k).id * A.id from
    Ob.id_mul _ _, ← mul_assoc,
    (v.central_line k).id_comm (W.incl (v.line (-(k - j))) 1),
    mul_assoc]
theorem winUp_winProj (i j k : ℝ) (A : W.C.Ob) :
    v.winUp i j k A ⊚ v.winProj i j A =
      v.winProj i k A ⊚ v.step j k A := by
  have e := v.up_reduce (j - i) (k - i) (v.shift k A)
  rw [v.winUp_eq_up, v.winProj_eq_reduce, v.winProj_eq_reduce,
    v.step_eq_incoming,
    show v.reduce (j - i) (v.shift j A) =
        v.shiftArr (j - i - (k - i)) (v.reduce (j - i) (v.shift k A)) from by
      rw [← v.reduce_shift, ← v.shift_add,
        show j - i - (k - i) + k = j by ring],
    show k - j = k - i - (j - i) by ring]
  exact e
theorem epi_winProj (l u : ℝ) (A : W.C.Ob) :
    (v.winProj l u A).Epi := by
  rw [v.winProj_eq_reduce]
  exact v.epi_reduce _ _
/-- Missing: source `Loc/Reduction.lean` `epi_reduce`
(needs `tapeProj`/`Epi.mul_id`, not in seed; the seed name
`epi_reduce`, if present, does not have the source
`(v) (h) (A)` shape -- `(v.epi_reduce (h := h) (A := A)).map_comap`
elaborated to a metavariable in run 51627179755). -/
theorem epi_reduce_aux (h : ℝ) (A : W.C.Ob) :
    (v.reduce h A).Epi := v.epi_reduce h A
theorem src_winDown (i j k : ℝ) (A : W.C.Ob) :
    (v.winDown i j k A).src = v.win i k A := by
  rw [v.winDown_eq_down, v.src_down, v.win_eq_red]
@[simp] theorem src_winProj (l u : ℝ) (A : W.C.Ob) :
    (v.winProj l u A).src = v.shift u A := by
  rw [v.winProj_eq_reduce, v.src_reduce]
@[simp] theorem tgt_winProj (l u : ℝ) (A : W.C.Ob) :
    (v.winProj l u A).tgt = v.win l u A := by
  rw [v.winProj_eq_reduce, v.tgt_reduce, v.win_eq_red]
@[simp] theorem src_winUp (i j k : ℝ) (A : W.C.Ob) :
    (v.winUp i j k A).src = v.win i j A := by
  show ((v.line k).id * v.up (j - i) (k - i) A).src =
    v.shift j (v.red (j - i) A)
  rw [Arr.src_mul, Ob.src_id, (v.up_on (j - i) (k - i) A).src]
  show v.line k * (v.line (j - i - (k - i)) * v.red (j - i) A) =
    v.line j * v.red (j - i) A
  rw [← mul_assoc, ← v.add, show k + (j - i - (k - i)) = j by ring]
@[simp] theorem tgt_winUp (i j k : ℝ) (A : W.C.Ob) :
    (v.winUp i j k A).tgt = v.win i k A := by
  show ((v.line k).id * v.up (j - i) (k - i) A).tgt =
    v.shift k (v.red (k - i) A)
  rw [Arr.tgt_mul, Ob.tgt_id, (v.up_on (j - i) (k - i) A).tgt]
  rfl
theorem exact_winUp_winDown {i j k : ℝ} (p : i ≤ j) (q : j ≤ k)
    (A : W.C.Ob) :
    Exact (v.winUp i j k A) (v.winDown i j k A) := by
  have h1 : v.winDown i j k A =
      v.down (k - i) (k - j) (v.shift k A) := v.winDown_eq_down i j k A
  have h2 : k - j = (k - i) - (j - i) := by ring
  rw [v.winUp_eq_up, h1, h2]
  exact v.exact_up_down (sub_nonneg.mpr p)
    (sub_le_sub_right q i) (v.shift k A)

end Conjectures.Bsd.SeedC03.Coh.Place

/-! ### Source: `C03/Loc/Twist.lean` -/

namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Sheet.Arr Sheet.Ob Cut Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W : Coh} (v : W.Place) (t : ℝ) {A B : W.C.Ob}
theorem Bundle.shift (a : W.Bundle A) : W.Bundle (v.shift t A) :=
  (v.bundle_shift t).mpr a

namespace Place
@[simp] theorem tor_shift [W.Strict] : W.Tor (v.shift t A) ↔ W.Tor A :=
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
theorem shift [W.Strict] (a : W.Tor A) : W.Tor (v.shift t A) :=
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
    v.shift t X = X * (v.line t) :=
  (v.central_line t).mul_comm X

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
  rw [b.incl_mul d, Arr.im_mul, v.map_reduce h (by
      rw [Ob.full_mul]
      exact mul_le_mul' (Below.im_le B A) (Below.im_le D C)),
    v.map_reduce h (Below.im_le B A),
    v.map_reduce h (Below.im_le D C)]
  by_cases hp : 0 ≤ h
  · exact v.tape_full_mul_mul hp (Below.im_le B A) (Below.im_le D C)
  · rw [v.tape_of_neg (lt_of_not_ge hp), Ob.full_one, one_mul,
      one_mul, one_mul]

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
    (v.redArr h (W.inc A X)).Mono :=
  (ShortExact.id_mul_of_flat_tgt (A.shortExact (W.sat A X))
    a.bundle_post.flat (v.tape h)).mono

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
    s.spec_eq_reduce v p, r.sat_mul s,
    v.map_reduce h (le_trans (mul_le_mul' r.sat_le s.sat_le)
      (le_of_eq (Ob.full_mul A B).symm)),
    v.map_reduce h r.sat_le, v.map_reduce h s.sat_le,
    v.tape_full_mul_mul p r.sat_le s.sat_le]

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

theorem _root_.Conjectures.Bsd.SeedC03.Coh.Place.mono_up {h k : ℝ} (p : 0 ≤ h) (le : h ≤ k)
    (a : W.Bundle A) : (v.up h k A).Mono := by
  have ti := v.tor_red p A
  have t : W.Tor (v.up h k A).src := by
    rw [(v.up_on h k A).src]
    exact ti.shift v _
  by_contra n
  have pos := W.charge_pos (Arr.ker_le_full _) (t.cut
    (Arr.ker_le_full _)) n
  have e := W.d_epi_eq (⟨v.src_down k (k - h) A,
    v.tgt_down (sub_nonneg.mpr le) (sub_le_self _ p) A⟩ :
    Arr.On (v.down k (k - h) A) (v.red k A) (v.red (k - h) A))
    (v.epi_reduce _ _)
  rw [← (v.exact_up_down p le A).eq, Charge.im,
    v.d_red (p.trans le) a, v.d_red (sub_nonneg.mpr le) a] at e
  have f := W.charge.arr_add_ker (v.up h k A)
  have hd : W.charge.obj (v.shift (h - k) (v.red h A)) =
      v.weight * h * W.r A := by
    show W.d (v.shift (h - k) (v.red h A)) = _
    rw [ti.d_shift, v.d_red p a]
  rw [(v.up_on h k A).src, hd] at f
  linarith only [e, f, pos]
theorem _root_.Conjectures.Bsd.SeedC03.Coh.Place.redArr_incoming (h k : ℝ) (A : W.C.Ob) :
    v.redArr h (v.incoming k A) = v.incoming k (v.red h A) := by
  show (v.tape h).id * (W.incl (v.line (-k)) 1 * A.id) =
    W.incl (v.line (-k)) 1 * (v.red h A).id
  rw [← mul_assoc, (v.central_tape h).id_comm, mul_assoc,
    show (v.red h A).id = (v.tape h).id * A.id from Ob.id_mul _ _]
theorem up_spec {h k : ℝ} (x : v.Dom A X) (p : 0 ≤ h) (s : h ≤ k) :
    (v.up h k A).comap (v.spec k A X) =
      v.shiftCut (h - k) (v.spec h A X) := by
  have q := p.trans s
  have p' := sub_nonneg.mpr s
  have le : v.shiftCut (h - k) (v.spec h A X) ≤
      (v.up h k A).comap (v.spec k A X) := by
    have t := (x.shift v (-(k - h))).map_spec q x
      (v.incoming_on (k - h) A)
      (by rw [v.eta_incoming p', Ob.map_id]; exact inf_le_left)
    rw [v.redArr_incoming, x.spec_shift q, ← v.up_down p s, neg_sub,
      Arr.map_comp, ← v.shiftCut_map, x.down_spec p s] at t
    exact (Arr.map_le_iff_le_comap (by
      rw [(v.up_on h k A).src]
      exact v.shiftCut_le_full _ (x.spec_le p))).mp t
  symm
  by_contra ne
  have tor := v.tor_red p A
  have t : W.charge (v.shiftCut (h - k) (v.spec h A X)) <
      W.charge ((v.up h k A).comap (v.spec k A X)) :=
    W.charge_lt (A := v.shift (h - k) (v.red h A)) (le.lt_of_ne ne)
      (by rw [← (v.up_on h k A).src]
          exact Arr.comap_le_full _ _)
      (by rw [(tor.shift v (h - k)).cut
            (v.shiftCut_le_full _ (x.spec_le p)),
          (tor.shift v (h - k)).cut
            (by rw [← (v.up_on h k A).src]
                exact Arr.comap_le_full _ _)])
  rw [tor.charge_shiftCut v _ (x.spec_le p), x.charge_spec p,
    W.charge.comap_mono_arr (v.mono_up p s x.bundle),
    (v.exact_up_down p s A).eq, inf_comm] at t
  have e := W.charge.map (v.down k (k - h) A)
    (U := v.spec k A X) (by
      rw [v.src_down]; exact x.spec_le q)
  rw [x.down_spec p' (sub_le_self _ p), x.charge_spec p',
    x.charge_spec q] at e
  linarith only [t, e]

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
      ≤ W.charge X - W.charge K := by
  classical
  induction s using Finset.induction_on generalizing X with
  | empty =>
    rw [Finset.sum_empty]
    exact sub_nonneg.mpr (W.charge_le hK hX he)
  | @insert i s hi ih =>
    let X' := X ⊓ (f i).comap ((f i).map Y)
    have hi₁ := Finset.mem_insert_self i s
    have hIX : X ≤ (f i).src.full := (hf i hi₁).symm ▸ hX
    have hK' : K ≤ X' := le_inf hK
      ((Sheet.Arr.map_le_iff_le_comap (hK.trans hIX)).mp (hmap i hi₁))
    have h' : X' ≤ X := inf_le_left
    have he' : W.η.cut K = W.η.cut X' :=
      le_antisymm (W.η.cut_mono hK') ((W.η.cut_mono h').trans he.ge)
    have hsame (j) (hj : j ∈ s) : (f j).map X = (f j).map X' := by
      refine le_antisymm ?_ ((f j).map_mono h')
      have hj₁ : j ∈ insert i s := Finset.mem_insert_of_mem hj
      have hker : X ⊓ (f i).ker ≤ X' :=
        inf_le_inf_left _ ((f i).ker_le_comap _)
      rw [← crt i hi₁ j hj₁ (by rintro rfl; exact hi hj) X hX,
        Sheet.Arr.map_sup]
      exact sup_le ((f j).map_mono hker)
        (((f j).map_mono inf_le_right).trans (by
          rw [Sheet.Arr.map_ker]; exact bot_le))
    have hsum := ih
      (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj k hk => crt j (Finset.mem_insert_of_mem hj) k
        (Finset.mem_insert_of_mem hk))
      (h'.trans hX) hK' he'
      (fun j hj => hmap j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, W.charge.gap_map (f i) hIX]
    change W.charge X - W.charge X' + _ ≤ _
    rw [← sub_add_sub_cancel (W.charge X) (W.charge X')
      (W.charge K)]
    refine add_le_add le_rfl (le_trans ?_ hsum)
    exact le_of_eq (Finset.sum_congr rfl
      (fun j hj => by rw [hsame j hj]))

theorem cutLoss_eq_sub {X Y : W.G.Cut}
    (hf : Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B)
    (hx : W.Reg A X) (hy : W.Reg B Y) :
    W.cutLoss f X Y =
      W.deg B ((W.η.arr f).map X ⊔ Y) -
        W.charge (f.map (W.sat A X) ⊔ W.sat B Y) := by
  have hcut : W.cutLoss f X Y =
      W.deg A (X ⊓ (W.η.arr f).comap Y) +
        W.deg B ((W.η.arr f).map X ⊔ Y) -
        W.deg A X - W.deg B Y := by
    show W.cutLoss f X Y = _
    unfold Coh.cutLoss
    rw [hf.src, hf.tgt]
  rw [hcut, sub_sub, W.map_balance hf hx hy, sup_comm (f.map _)]
  abel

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

## Gaps (`sorry`s: 0 in Levels; see the reconstruction note below)

`RFlag.cadd`, `Bundle.dense_rFlag` and private `glue` are now proved
(source proofs, using port-support `SimpleOn.cadd` /
`IsBasisLattice.dense_simpleOn` / `Coh.Forms` lattice), and the
former `SeedGaps` duplicates were deleted in favour of port-support.
Also `Levels.Supports`/`Simple.levels(_cap)` now require `[W.Metric]`:
`X.Flag` needs `[W.G.Complete]`, supplied by the `Metric.complete`
instance; without it every `X.Flag` in those declarations failed to
synthesize `W.G.Complete` and cascaded into invalid-field errors for
the own structures `Supports`/`RFlag`/`Place.Builds`.

* `Simple.levels`, `Levels.Supports.len_eq`,
  `Levels.Supports.pair_atCut` are now proved here (reconstructed,
  since ShaFiniteness/Flags/{Levels,LevelsLaw,Simple}.lean are not in
  the local copy): `pair_atCut` from the AR layer-cake formula
  `integral_layer_pair`/`layer`/`pair_ind` plus `pair_shift_left`
  (shift to `g.lo = 0`, then the integrand is a step function);
  `len_eq` is `pair_atCut` at `⊤` via `ind_top`/`pair_anchor`;
  `Simple.levels` from `Sheet.simple_iff_atCut` (finite range of the
  cut), tail integrability `(isFil_cut x).tail` forcing the eventual
  constants of the cut to be full/bottom (the cap), and thresholds
  `sSup {t | x.atCut t = v}` as grid points, using left continuity
  `(isFil_cut x).left`.  These use seed AR names not previously
  listed below (`integral_layer_pair`, `layer`, `pair_ind`,
  `pair_shift_left`, `isFil_cut`, `tailLen`, `total`, `cut`,
  `le_anchor_iff`, `eq_of_len_eq`, `len_mono`); if the seed does not
  export some of them, the errors will be localized to those proofs.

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

/-- Pairing of a supported flag with an indicator (source
`Slope/StrongTilt.lean:56`, via `Supports.pair_ind_eq` in
ShaFiniteness/Flags/LevelsLaw, not local).  Reconstructed here from
the AR layer-cake formula `integral_layer_pair`
(`∫ t, layer (fun V => pair (indic V) y) x t = pair x y`, with
`layer φ x t = φ (cut x t) - if t ≤ 0 then φ ⊤ else φ ⊥` and
`pair_ind : pair (ind V) (ind U) = len (V ⊓ U)`, with `indic` unfolding to `ind`): shifting by
`-g.lo` (via `pair_shift_left`) reduces to `g.lo = 0`, where the
layer integrand is the step function taking the value
`len (U.val ⊓ x.atCut (g i.succ))` on `Set.Ioc (g i.castSucc)
(g i.succ)` and `0` elsewhere, by `Supports.gap`/`Supports.hi` and
the cap at `g.lo = 0`. -/
lemma pair_atCut (h : g.Supports x) (U : Set.Iic X.full) :
    pair x (indic U) =
      g.lo * len U.val + ∑ i, g.jump i * len (U.val ⊓ x.atCut (g i.succ)) := by
  -- The case `g.lo = 0`, by the layer-cake integral.
  have key : ∀ {g : Levels} {x : X.Flag}, g.Supports x → g.lo = 0 →
      pair x (indic U) =
        ∑ i, g.jump i * len (U.val ⊓ x.atCut (g i.succ)) := by
    intro g x h hlo
    rw [← integral_layer_pair]
    have hF : ∀ t : ℝ,
        layer (fun V => pair (ind V) (indic U)) x t =
          ∑ i : Fin g.n, (Set.Ioc (g i.castSucc) (g i.succ)).indicator
            (fun _ => len (U.val ⊓ x.atCut (g i.succ))) t := by
      intro t
      have hlayer : layer (fun V => pair (ind V) (indic U)) x t =
          len (U.val ⊓ x.atCut t) - if t ≤ 0 then len U.val else 0 := by
        -- `indic` unfolds to `ind`, so `pair_ind` applies.
        simp only [layer, indic, pair_ind, top_inf_eq, bot_inf_eq]
        rw [inf_comm (cut x t) U]
        split_ifs with ht
        · rfl
        · rfl
      rw [hlayer]
      rcases le_or_gt t 0 with ht | ht
      · -- Below the grid the cut is full, cancelling the layer term.
        have hfull : x.atCut t = X.full := by
          apply le_antisymm (x.atCut_le t)
          have hle := Sheet.atCut_antitone x (show t ≤ g.lo by rw [hlo]; exact ht)
          have e : x.atCut g.lo = X.full :=
            congrArg Subtype.val (anchor_le_iff.mp h.cap.1)
          rwa [e] at hle
        rw [if_pos ht, hfull, inf_eq_left.mpr U.property, sub_self]
        refine (Finset.sum_eq_zero fun i _ => ?_).symm
        refine Set.indicator_of_notMem (fun hmem => ?_) _
        exact not_lt.mpr (ht.trans (show (0:ℝ) ≤ g i.castSucc by rw [← hlo]; exact g.lo_le _)) hmem.1
      rcases le_or_gt t g.hi with ht' | ht'
      · obtain ⟨i, hi1, hi2⟩ := g.exists_Ioc (by rw [hlo]; exact ht) ht'
        rw [if_neg (not_le.mpr ht), sub_zero, h.gap i hi1 hi2]
        have hsum : (∑ j : Fin g.n, (Set.Ioc (g j.castSucc) (g j.succ)).indicator
              (fun _ => len (U.val ⊓ x.atCut (g j.succ))) t) =
            len (U.val ⊓ x.atCut (g i.succ)) := by
          rw [Finset.sum_eq_single i (fun j _ hji => ?_)
            (fun hi => absurd (Finset.mem_univ i) hi)]
          · exact Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hi1, hi2⟩) _
          · refine Set.indicator_of_notMem (fun hmem => ?_) _
            -- The grid intervals `Ioc (g j.castSucc) (g j.succ)` are disjoint.
            rcases lt_or_gt_of_ne (fun hval => hji (Fin.ext hval)) with hlt | hlt
            · have hle : g j.succ ≤ g i.castSucc :=
              g.strictMono.monotone (by simp only [Fin.le_iff_val_le_val,
                Fin.val_succ, Fin.val_castSucc]; omega)
              exact not_le.mpr (hle.trans_lt hi1) hmem.2
            · have hle : g i.succ ≤ g j.castSucc :=
              g.strictMono.monotone (by simp only [Fin.le_iff_val_le_val,
                Fin.val_succ, Fin.val_castSucc]; omega)
              exact not_le.mpr (hle.trans_lt hmem.1) hi2
        rw [hsum]
      · rw [if_neg (not_le.mpr (lt_of_le_of_lt (show (0:ℝ) ≤ g.hi by rw [← hlo]; exact g.lo_le_hi) ht')),
          sub_zero, h.hi ht', inf_bot_eq, Sheet.Cut.len_bot]
        refine (Finset.sum_eq_zero fun i _ => ?_).symm
        refine Set.indicator_of_notMem (fun hmem => ?_) _
        exact not_lt.mpr (hmem.2.trans (g.le_hi i.succ)) ht'
    have hint : ∀ i : Fin g.n, Integrable
        ((Set.Ioc (g i.castSucc) (g i.succ)).indicator
          (fun _ => len (U.val ⊓ x.atCut (g i.succ)))) := fun i =>
      ((MeasureTheory.integrableOn_const_iff).mpr (Or.inr (by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top))).integrable_indicator
        measurableSet_Ioc
    rw [funext hF, MeasureTheory.integral_finsetSum _ (fun i _ => hint i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_indicator_const _ measurableSet_Ioc,
      Real.volume_real_Ioc,
      max_eq_left (sub_nonneg.mpr (g.lt_succ i).le), smul_eq_mul]
    rfl
  -- Shift the grid and the flag by `-g.lo`.
  let g' : Levels := ⟨g.n, fun i => g i - g.lo,
    fun i j hij => sub_lt_sub_right (g.strictMono hij) _⟩
  have hg'val : ∀ i, g' i = g i - g.lo := fun _ => rfl
  have hg'lo : g'.lo = 0 := by
    show g 0 - g.lo = 0
    exact sub_self _
  have hg'jump : ∀ i : Fin g.n, g'.jump i = g.jump i := fun i => by
    show (g i.succ - g.lo) - (g i.castSucc - g.lo) = g i.succ - g i.castSucc
    ring
  have hg'hi : g'.hi = g.hi - g.lo := rfl
  have hsupp : g'.Supports (shift x (-g.lo)) := by
    refine ⟨?_, ?_⟩
    · have hc := h.cap.shift (-g.lo)
      rw [add_neg_cancel] at hc
      refine ⟨?_, ?_⟩
      · rw [hg'lo]; exact hc.1
      · rw [hg'hi]; exact hc.2
    · intro s t heq
      rw [Sheet.atCut_shift, Sheet.atCut_shift]
      apply h.eq
      intro i
      have hi := heq i
      rw [hg'val] at hi
      constructor <;> intro hh
      · have h2 := hi.mp (by linarith); linarith
      · have h2 := hi.mpr (by linarith); linarith
  have hshift := key hsupp hg'lo
  have hlenU : len (indic U) = len U.val := len_ind (X := X.Flag) U
  rw [pair_shift_left, hlenU] at hshift
  have hsum : (∑ i, g'.jump i *
        len (U.val ⊓ (shift x (-g.lo)).atCut (g' i.succ))) =
      ∑ i, g.jump i * len (U.val ⊓ x.atCut (g i.succ)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hg'jump, hg'val, Sheet.atCut_shift, sub_neg_eq_add, sub_add_cancel]
  rw [hsum] at hshift
  linarith [hshift]

/-- Length of a supported flag: `pair_atCut` at `U = ⊤`, using
`ind_top : indic ⊤ = anchor 1` and `pair_anchor`. -/
lemma len_eq (h : g.Supports x) :
    len x = g.lo * rate X.Flag +
      ∑ i : Fin g.n, g.jump i * len (x.atCut (g i.succ)) := by
  have htop := h.pair_atCut (⊤ : Set.Iic X.full)
  have htop_ind : indic (⊤ : Set.Iic X.full) = anchor 1 := ind_top
  rw [htop_ind, pair_anchor, one_mul] at htop
  have e1 : (⊤ : Set.Iic X.full).val = X.full := rfl
  calc len x = g.lo * len (⊤ : Set.Iic X.full).val +
        ∑ i, g.jump i * len ((⊤ : Set.Iic X.full).val ⊓ x.atCut (g i.succ)) :=
      htop
    _ = g.lo * rate X.Flag +
        ∑ i, g.jump i * len (x.atCut (g i.succ)) := by
        congr 1
        · rw [e1, Sheet.Ob.len_full, ← Sheet.Ob.rate_flag]
        · exact Finset.sum_congr rfl fun i _ => by
            rw [e1, inf_eq_right.mpr (x.atCut_le _)]

end Supports
end Levels

/-- If `(1 + |t|) * d` agrees with an integrable function on a left
half-line, then `d = 0` (the constant function `1` is not integrable
on `Set.Iic a`). -/
private lemma eq_zero_of_integrable_Iic {f : ℝ → ℝ} {a d : ℝ}
    (hf : Integrable f) (h : ∀ t ≤ a, f t = (1 + |t|) * d) : d = 0 := by
  by_contra hd
  have h1 : IntegrableOn (fun t : ℝ => (1 + |t|) * d) (Set.Iic a) :=
    hf.integrableOn.congr (by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Iic]
        with t ht
      exact h t ht)
  have h2 : IntegrableOn (fun t : ℝ => 1 + |t|) (Set.Iic a) :=
    (h1.div_const d).congr (by
      filter_upwards with t
      rw [mul_div_assoc, div_self hd, mul_one])
  have h3 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Iic a) :=
    h2.mono' aestronglyMeasurable_const (by
      filter_upwards with t
      simp only [Real.norm_eq_abs, abs_one,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + |t|)]
      linarith [abs_nonneg t])
  rw [MeasureTheory.integrableOn_const_iff] at h3
  rcases h3 with h3 | h3
  · exact one_ne_zero h3
  · rw [Real.volume_Iic] at h3
    exact (lt_self_iff_false _).mp h3

/-- Right half-line version of `eq_zero_of_integrable_Iic`. -/
private lemma eq_zero_of_integrable_Ioi {f : ℝ → ℝ} {a d : ℝ}
    (hf : Integrable f) (h : ∀ t, a ≤ t → f t = (1 + |t|) * d) : d = 0 := by
  by_contra hd
  have h1 : IntegrableOn (fun t : ℝ => (1 + |t|) * d) (Set.Ioi a) :=
    hf.integrableOn.congr (by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi]
        with t ht
      exact h t ht.le)
  have h2 : IntegrableOn (fun t : ℝ => 1 + |t|) (Set.Ioi a) :=
    (h1.div_const d).congr (by
      filter_upwards with t
      rw [mul_div_assoc, div_self hd, mul_one])
  have h3 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioi a) :=
    h2.mono' aestronglyMeasurable_const (by
      filter_upwards with t
      simp only [Real.norm_eq_abs, abs_one,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + |t|)]
      linarith [abs_nonneg t])
  rw [MeasureTheory.integrableOn_const_iff] at h3
  rcases h3 with h3 | h3
  · exact one_ne_zero h3
  · rw [Real.volume_Ioi] at h3
    exact (lt_self_iff_false _).mp h3

/-- A simple flag is supported on some grid (source
ShaFiniteness/Flags/{Simple,Levels,LevelsLaw}.lean, not local).
Reconstructed: `Simple x` is finiteness of `Set.range x.atCut`
(`Sheet.simple_iff_atCut`); the range is a finite chain, hence
`x.atCut` is eventually constant at both ends, and the tail
integrability `(isFil_cut x).tail` forces those constants to be
`X.full` and `⊥`, giving the cap.  The grid is `a₀`, `b₀` (points
where the cut is full, resp. bottom) together with, for each value
`v ≠ ⊥` of the cut, the threshold `sSup {t | x.atCut t = v}`; left
continuity of the cut (`(isFil_cut x).left`) plus finiteness of the
range gives `x.atCut (sSup {t | x.atCut t = v}) = v`, which is what
separates any two points with different cuts by a grid point. -/
lemma ShaFiniteness.Simple.levels {W : Coh} [W.Metric] {X : W.G.Ob} {x : X.Flag} (hx : Simple x) :
    ∃ g : Levels, g.Supports x := by
  classical
  have hfin : (Set.range x.atCut).Finite := Sheet.simple_iff_atCut.mp hx
  have chain : ∀ {u v : W.G.Cut}, u ∈ Set.range x.atCut →
      v ∈ Set.range x.atCut → u ≤ v ∨ v ≤ u := by
    rintro u v ⟨s, rfl⟩ ⟨t, rfl⟩
    rcases le_total s t with hst | hst
    · exact Or.inr (Sheet.atCut_antitone x hst)
    · exact Or.inl (Sheet.atCut_antitone x hst)
  -- Extreme values of the finite chain, by length.
  obtain ⟨w, hw, hwmax⟩ := hfin.toFinset.exists_max_image (fun v => len v)
    ⟨x.atCut 0, (hfin.mem_toFinset).mpr ⟨0, rfl⟩⟩
  obtain ⟨z, hz, hzmin⟩ := hfin.toFinset.exists_min_image (fun v => len v)
    ⟨x.atCut 0, (hfin.mem_toFinset).mpr ⟨0, rfl⟩⟩
  rw [Set.Finite.mem_toFinset] at hw hz
  have hwtop : ∀ v ∈ Set.range x.atCut, v ≤ w := by
    intro v hv
    rcases chain hv hw with h | h
    · exact h
    · have hlen : len w = len v :=
        le_antisymm (len_mono h)
          (hwmax v ((hfin.mem_toFinset).mpr hv))
      exact (eq_of_len_eq h hlen).ge
  have hzbot' : ∀ v ∈ Set.range x.atCut, z ≤ v := by
    intro v hv
    rcases chain hz hv with h | h
    · exact h
    · have hlen : len v = len z :=
        le_antisymm (len_mono h)
          (hzmin v ((hfin.mem_toFinset).mpr hv))
      exact (eq_of_len_eq h hlen).ge
  obtain ⟨a₀, ha₀⟩ := hw
  obtain ⟨b₀, hb₀⟩ := hz
  have hleft_const : ∀ t ≤ a₀, x.atCut t = w := fun t ht =>
    le_antisymm (hwtop _ ⟨t, rfl⟩)
      (ha₀ ▸ Sheet.atCut_antitone x ht)
  have hright_const : ∀ t, b₀ ≤ t → x.atCut t = z := fun t ht =>
    le_antisymm (hb₀ ▸ Sheet.atCut_antitone x ht)
      (hzbot' _ ⟨t, rfl⟩)
  -- Tail integrability forces `w = X.full` and `z = ⊥`.
  have hwfull : w = X.full := by
    have hd : len w - len X.full = 0 := by
      refine eq_zero_of_integrable_Iic (isFil_cut x).tail (a := min a₀ 0) ?_
      intro t ht
      have ht0 : t ≤ 0 := ht.trans (min_le_right _ _)
      have htw : x.atCut t = w := hleft_const t (ht.trans (min_le_left _ _))
      show (1 + |t|) * tailLen (cut x) t = (1 + |t|) * (len w - len X.full)
      unfold tailLen total
      show (1 + |t|) * (len (x.atCut t) -
          (if t ≤ 0 then len X.full else 0)) =
        (1 + |t|) * (len w - len X.full)
      rw [if_pos ht0, htw]
    exact eq_of_len_eq (ha₀ ▸ x.atCut_le a₀) (sub_eq_zero.mp hd)
  have hzbot : z = ⊥ := by
    have hd : len z = 0 := by
      refine eq_zero_of_integrable_Ioi (isFil_cut x).tail (a := max b₀ 1) ?_
      intro t ht
      have ht0 : (0 : ℝ) < t :=
        lt_of_lt_of_le one_pos ((le_max_right _ _).trans ht)
      have htz : x.atCut t = z := hright_const t ((le_max_left _ _).trans ht)
      show (1 + |t|) * tailLen (cut x) t = (1 + |t|) * len z
      unfold tailLen total
      show (1 + |t|) * (len (x.atCut t) -
          (if t ≤ 0 then len X.full else 0)) = (1 + |t|) * len z
      rw [if_neg (not_le.mpr ht0), htz, sub_zero]
    exact (eq_of_len_eq bot_le (by
      rw [Sheet.Cut.len_bot]; exact hd.symm)).symm
  have ha₀full : x.atCut a₀ = X.full := by rw [ha₀, hwfull]
  have hb₀bot : x.atCut b₀ = ⊥ := by rw [hb₀, hzbot]
  by_cases hdeg : X.full = ⊥
  · -- Degenerate case: every cut is bottom.
    have hbot : ∀ t, x.atCut t = ⊥ := fun t =>
      le_antisymm (hdeg ▸ x.atCut_le t) bot_le
    obtain ⟨g, hg⟩ := Levels.exists_range (Set.finite_singleton 0) ⟨0, rfl⟩
    have hlo : g.lo = 0 := by
      have hmem : g.lo ∈ ({0} : Set ℝ) := hg ▸ Set.mem_range_self 0
      exact hmem
    have hhi : g.hi = 0 := by
      have hmem : g.hi ∈ ({0} : Set ℝ) := hg ▸ Set.mem_range_self _
      exact hmem
    refine ⟨g, ⟨?_, ?_⟩⟩
    · rw [hlo, hhi]
      exact ⟨anchor_le_iff.mpr (Subtype.ext
          (show x.atCut 0 = X.full by rw [hbot, hdeg])),
        le_anchor_iff.mpr (fun t _ => Subtype.ext (hbot t))⟩
    · intro s t _
      rw [hbot, hbot]
  have hab : a₀ ≤ b₀ := by
    by_contra hlt
    push_neg at hlt
    have hle := Sheet.atCut_antitone x hlt.le
    rw [ha₀full, hb₀bot] at hle
    exact hdeg (le_antisymm hle bot_le)
  -- Thresholds of the values of the cut.
  have hτ : ∀ v ∈ Set.range x.atCut, v ≠ ⊥ →
      a₀ ≤ sSup {t | x.atCut t = v} ∧ sSup {t | x.atCut t = v} ≤ b₀ ∧
      x.atCut (sSup {t | x.atCut t = v}) = v ∧
      ∀ u, x.atCut u = v → u ≤ sSup {t | x.atCut t = v} := by
    intro v hv hvbot
    have hne : {t | x.atCut t = v}.Nonempty := hv
    have hub : ∀ u, x.atCut u = v → u ≤ b₀ := by
      intro u hu
      by_contra hlt
      push_neg at hlt
      have hle := Sheet.atCut_antitone x hlt.le
      rw [hb₀bot, hu] at hle
      exact hvbot (le_antisymm hle bot_le)
    have hbdd : BddAbove {t | x.atCut t = v} := ⟨b₀, hub⟩
    have hleτ : ∀ u, x.atCut u = v → u ≤ sSup {t | x.atCut t = v} :=
      fun u hu => le_csSup hbdd hu
    refine ⟨?_, csSup_le hne hub, ?_, hleτ⟩
    · rcases eq_or_ne v X.full with rfl | hvfull
      · exact hleτ a₀ ha₀full
      · obtain ⟨u, hu⟩ := hv
        refine le_trans ?_ (hleτ u hu)
        by_contra hlt
        push_neg at hlt
        exact hvfull (by rw [← hu, hleft_const u hlt.le, hwfull])
    · -- Left continuity plus finiteness of the range: the cut is
      -- constant just left of the threshold, hence attains `v` there.
      obtain ⟨ε, hεpos, hε⟩ : ∃ ε > 0, ∀ w ∈ Set.range x.atCut,
          dist w (x.atCut (sSup {t | x.atCut t = v})) < ε →
          w = x.atCut (sSup {t | x.atCut t = v}) := by
        by_cases hT : (Set.range x.atCut \
            {x.atCut (sSup {t | x.atCut t = v})}).Nonempty
        · have hfin' : (Set.range x.atCut \
              {x.atCut (sSup {t | x.atCut t = v})}).Finite := hfin.sdiff
          obtain ⟨w₀, hw₀, hw₀min⟩ :=
            hfin'.toFinset.exists_min_image
              (fun w => dist w (x.atCut (sSup {t | x.atCut t = v})))
              (by
                obtain ⟨w₀, hw₀⟩ := hT
                exact ⟨w₀, (hfin'.mem_toFinset).mpr hw₀⟩)
          rw [Set.Finite.mem_toFinset] at hw₀
          refine ⟨dist w₀ _,
            dist_pos.mpr (fun h => hw₀.2 (Set.mem_singleton_iff.mpr h)), ?_⟩
          intro w hw hdist
          by_contra hne'
          exact not_lt.mpr
            (hw₀min w ((hfin'.mem_toFinset).mpr
              ⟨hw, by simpa using hne'⟩)) hdist
        · refine ⟨1, one_pos, ?_⟩
          intro w hw _
          by_contra hne'
          exact hT ⟨w, hw, by simpa using hne'⟩
      have hleft : Tendsto (cut x)
          (nhdsWithin (sSup {t | x.atCut t = v})
            (Set.Iic (sSup {t | x.atCut t = v})))
          (nhds (cut x (sSup {t | x.atCut t = v}))) :=
        (isFil_cut x).left (sSup {t | x.atCut t = v})
      rw [Metric.tendsto_nhdsWithin_nhds] at hleft
      obtain ⟨δ, hδpos, hδ⟩ := hleft ε hεpos
      have hev : ∀ t, sSup {t | x.atCut t = v} - δ < t →
          t < sSup {t | x.atCut t = v} →
          x.atCut t = x.atCut (sSup {t | x.atCut t = v}) := by
        intro t ht1 ht2
        refine hε _ ⟨t, rfl⟩ ?_
        have hdist := hδ ht2.le (by
          rw [Real.dist_eq, abs_of_neg (by linarith : t -
            sSup {t | x.atCut t = v} < 0)]
          linarith)
        exact hdist
      by_contra hneτ
      have hub2 : ∀ u, x.atCut u = v →
          u ≤ sSup {t | x.atCut t = v} - δ := by
        intro u hu
        by_contra hlt
        push_neg at hlt
        rcases lt_trichotomy u (sSup {t | x.atCut t = v}) with h | h | h
        · exact hneτ (by rw [← hev u hlt h]; exact hu)
        · exact hneτ (by rw [← h]; exact hu)
        · exact not_lt.mpr (hleτ u hu) h
      have hle := csSup_le hne hub2
      linarith
  -- The grid: endpoints and thresholds.
  let S : Set ℝ := insert a₀ (insert b₀
    ((fun v => sSup {t | x.atCut t = v}) ''
      {v ∈ Set.range x.atCut | v ≠ ⊥}))
  have hSsub : S ⊆ Set.Icc a₀ b₀ := by
    intro y hy
    have hy' : y ∈ insert a₀ (insert b₀
        ((fun v => sSup {t | x.atCut t = v}) ''
          {v ∈ Set.range x.atCut | v ≠ ⊥})) := hy
    rcases hy' with rfl | rfl | ⟨v, ⟨hv, hvbot⟩, rfl⟩
    · exact ⟨le_rfl, hab⟩
    · exact ⟨hab, le_rfl⟩
    · exact ⟨(hτ v hv hvbot).1, (hτ v hv hvbot).2.1⟩
  have hSfin : S.Finite :=
    ((hfin.subset (Set.sep_subset _ _)).image _).insert _ |>.insert _
  obtain ⟨g, hg⟩ := Levels.exists_range hSfin (Set.insert_nonempty _ _)
  have hmem : ∀ i, g i ∈ S := fun i => hg ▸ Set.mem_range_self i
  obtain ⟨i, hi⟩ : a₀ ∈ Set.range (⇑g) := by
    rw [hg]; exact Or.inl rfl
  obtain ⟨j, hj⟩ : b₀ ∈ Set.range (⇑g) := by
    rw [hg]; exact Or.inr (Or.inl rfl)
  have hlo : g.lo = a₀ :=
    le_antisymm ((g.lo_le i).trans_eq hi) (hSsub (hmem 0)).1
  have hhi : g.hi = b₀ :=
    le_antisymm (hSsub (hmem _)).2 (hj ▸ g.le_hi j)
  refine ⟨g, ⟨?_, ?_⟩⟩
  · rw [hlo, hhi]
    refine ⟨anchor_le_iff.mpr (Subtype.ext ha₀full),
      le_anchor_iff.mpr (fun t ht => Subtype.ext ?_)⟩
    show x.atCut t = ⊥
    rw [hright_const t ht.le, hzbot]
  · -- A threshold separates any two points with different cuts.
    have key : ∀ {s t : ℝ}, s ≤ t →
        (∀ i, s ≤ g i ↔ t ≤ g i) → x.atCut s = x.atCut t := by
      intro s t hst heq
      by_cases hEq : x.atCut s = x.atCut t
      · exact hEq
      exfalso
      have hvbot : x.atCut s ≠ ⊥ := by
        intro hv
        apply hEq
        exact le_antisymm (hv ▸ bot_le) (Sheet.atCut_antitone x hst)
      obtain ⟨haτ, hbτ, hτeq, hleτ⟩ := hτ _ ⟨s, rfl⟩ hvbot
      obtain ⟨i, hi⟩ : sSup {t | x.atCut t = x.atCut s} ∈
          Set.range (⇑g) := by
        rw [hg]
        exact Or.inr (Or.inr ⟨x.atCut s, ⟨⟨s, rfl⟩, hvbot⟩, rfl⟩)
      have hsτ : s ≤ sSup {t | x.atCut t = x.atCut s} := hleτ s rfl
      have hτt : sSup {t | x.atCut t = x.atCut s} < t := by
        have hle : sSup {t | x.atCut t = x.atCut s} ≤ t := by
          refine csSup_le ⟨s, rfl⟩ ?_
          intro u hu
          by_contra hlt
          push_neg at hlt
          apply hEq
          exact le_antisymm (hu ▸ Sheet.atCut_antitone x hlt.le)
            (Sheet.atCut_antitone x hst)
        refine hle.lt_of_ne (fun he => hEq ?_)
        rw [← hτeq, he]
      have heqi := heq i
      rw [hi] at heqi
      exact absurd (heqi.mp hsτ) (not_le.mpr hτt)
    intro s t heq
    rcases le_total s t with hst | hst
    · exact key hst heq
    · exact (key hst (fun i => (heq i).symm)).symm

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

/-- Source `Slope/RFlag.lean` private `basis`: regular cuts form a
basis lattice.  `SimpleOn`/`IsBasisLattice` are provided by
port-support. -/
private lemma basis_rFlag_aux (a : W.Bundle A) (he : W.η.ob A = X) :
    IsBasisLattice (X := X.Flag) {U : Set.Iic X.full | W.Reg A (U : W.G.Cut)} where
  bot_mem := a.reg_bot
  top_mem := by subst X; exact a.reg_full
  supClosed := fun _ h _ k => Reg.sup h k
  infClosed := fun _ h _ k => Reg.inf h k

lemma RFlag.cadd (h : W.RFlag A x) {x' : X.Flag} (h' : W.RFlag A x') :
    W.RFlag A (cadd x x') := by
  have hh := SimpleOn.cadd (x := x) (y := x')
    ⟨h.simple, h.reg⟩ ⟨h'.simple, h'.reg⟩
    (basis_rFlag_aux h.bundle h.eta).toIsSublattice
  exact ⟨h.bundle, h.eta, hh.simple, hh.mem⟩

lemma Bundle.dense_rFlag [W.Dense] (a : W.Bundle A) (he : W.η.ob A = X) :
    _root_.Dense {x : X.Flag | W.RFlag A x} := by
  subst X
  have d : _root_.Dense {U : Set.Iic (W.η.ob A).full | W.Reg A U} := by
    rw [Subtype.dense_iff]
    intro U le
    have h := Dense.visible (show W.Host A U from ⟨a, le⟩)
    refine closure_mono ?_ h.mem_closure
    exact fun X (h : W.Reg A X) => ⟨⟨X, h.le⟩, h, rfl⟩
  refine ((basis_rFlag_aux a rfl).dense_simpleOn
    (X := (W.η.ob A).Flag) d).mono ?_
  exact fun x hx => ⟨a, rfl, hx.1, hx.2⟩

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
  -- Source `Slope/FlagMod.lean` proof via the `W.Forms m` lattice
  -- (provided by port-support: `Forms`, `Forms.base`, ValLat instance).
  let x : W.Forms m := ⟨p, k.symm⟩
  let y : W.Forms m := ⟨b, h.comm.symm⟩
  let z : W.Forms m := Forms.base k.right
  have yz : y ≤ z := h
  have inf : x ⊓ z ≤ y := l
  have hxy : x ⊓ y = x ⊓ z :=
    le_antisymm (inf_le_inf_left x yz) (le_inf inf_le_left inf)
  have f : (x ⊔ y) ⊔ z = x ⊔ z := by rw [sup_assoc, sup_of_le_right yz]
  have hlen : len ((x ⊔ y) ⊓ z) = len y := by
    have e1 := ValLat.len_val x y
    have e2 := ValLat.len_val (x ⊔ y) z
    have e3 := ValLat.len_val x z
    rw [f] at e2
    rw [← hxy] at e3
    linarith [e1, e2, e3]
  have yw : y ≤ (x ⊔ y) ⊓ z := le_inf le_sup_right yz
  have e : (x ⊔ y) ⊓ z = y :=
    Forms.ext (yw.eq_of_d (le_of_eq hlen)).symm
  exact ⟨congrArg Forms.val e, congrArg Forms.val f⟩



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
* instance `ContinuousMul SLaw` (used by `Tendsto.mul`, `mul_ext`;
  NOT in the seed/port-law — proved in this file below via the
  quantile distance `slawQdist`, no `sorry`; `T2Space SLaw` likewise
  via `slaw_call_ext`).
* `Deg.FullOn.call {L : Type*} [ValLat L] [OrderBot L]
    [PortAnnealAux.LenZero L] [MetricSpace L] [PortAnnealAux.DistRank L]
    {D : Deg L ℝ} {u : L} (h : D.FullOn u) (t : ℝ) :
    D.slope.call t = D.H t` (proved in this file below; the source
  `LenZero`/`DistRank`/`IicComplete` classes are not in the seed and
  are defined here in `PortAnnealAux` with `Sheet.Cut` instances)
* `Deg.FullOn.mass (h : D.FullOn u) : D.slope.mass = len u`
  (same context as `FullOn.call`, proved below)
* `Deg.FullOn.moment (h : D.FullOn u) : D.slope.moment = D.deg u`
  (same context, proved below)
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
  (NOT in the seed — proved in this file below from the source
  `Slope/Tilt.lean` proof, no `sorry`)
* `Deg.FullOn.continuous_slope_tilt (h : D.FullOn U) {ι : Type*} [Fintype ι] :
    Continuous (fun x : ι → U.Flag => (D.tilt x).slope)`
  (same `C`, `D`, `U` context as `FullOn.tilt`; proved in this file
  below, but consuming the `FullOn.call/mass/moment` gap lemmas)
* `Deg.deg_tilt {C : Sheet} [C.Length] [C.Complete] (D : Deg C.Cut ℝ)
    {ι : Type*} [Fintype ι] {U : C.Cut} (x : ι → U.Flag) (X : C.Cut) :
    (D.tilt x).deg X = D.deg X + ∑ i, pair (x i) (indic (U.bound X))`
* `Deg.tilt_empty {C : Sheet} [C.Length] [C.Complete] (D : Deg C.Cut ℝ)
    {ι : Type*} [Fintype ι] [IsEmpty ι] {U : C.Cut} (x : ι → U.Flag) :
    D.tilt x = D`
* `Deg.ext {L V : Type*} {d e : Deg L V} :
    (∀ x, d.Reg x ↔ e.Reg x) → (∀ x, d.deg x = e.deg x) → d = e`,
  registered for `ext` (used in `Anneal.final_step`)
* AR classes and facts: `ValLat`, `len`, `d1`, with
  `d1_eq_sub {L : Type*} [ValLat L] (x y : L) :
      d1 x y = len (x ⊔ y) - len (x ⊓ y)`,
  and instances making `Heat.step` applicable at `L := W.G.Cut`
  under `[W.Strict] [W.Metric]`: `ValLat W.G.Cut`,
  `OrderBot W.G.Cut`, `MetricSpace W.G.Cut`, `Nonempty W.G.Cut`
  (for `Deg.hi`), plus `W.G.Length`/`W.G.Complete` (for the
  `PortAnnealAux.LenZero/DistRank/IicComplete W.G.Cut` instances
  defined in this file from `Sheet.Cut.len_bot`/`Sheet.Cut.dist_eq`/
  `Sheet.Complete.complete`).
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

Status: merged law+support+flag+anneal compiled on LeanCompiler
(run 51633251579) with the gaps below as `sorry`.  Since then, in
this file: `T2Space SLaw`, `Deg.FullOn.tilt`,
`Deg.FullOn.continuous_slope_tilt`, `SLaw.exists_law`
(reconstructed via Stieltjes measure of the right-secant supremum,
layer cake and a Dini lemma), `Deg.FullOn.call/mass/moment`
(source `[LenZero] [DistRank]` context restored as `PortAnnealAux`
classes with `Sheet.Cut` instances; H-tails via `exists_cone`) and
`Deg.FullOn.hi_opt` (attainment via differentiability points of the
convex `H`, stability and `IicComplete`) are proved here and await
merged recompilation.  `ContinuousMul SLaw` is now also proved here
(quantile-distance port, see the note there); no `sorry` remains in
this file.
-/

noncomputable section

/-! ## `SLaw` topology: `T2Space` and `ContinuousMul` proved here

The seed topology on `SLaw` is induced by `a ↦ (a.call, a.put)`
(source `Slope/LawDefs.lean`), so `T2Space SLaw` is equivalent to
injectivity of that map, i.e. to source `SLaw.call_ext`
(`Slope/Law.lean`, there via the AR `Strike.ext`, not in the seed).
Proved here directly: the left secant of `call` at `t` tends to
`a.μ.real (Ici t)` (elementary secant bounds plus dominated
convergence for the upper tail), so `call` determines every
`a.μ (Ici t)`, hence `a.μ` by `Measure.ext_of_Ici`, hence
`a`.  This also supplies the `call_ext` half of
`PortLawAux.LawFactsAux`; the `exists_law` half is reconstructed
below (`slaw_exists_law`). -/

/- Dominated convergence for real masses of sets converging
pointwise (source `Slope/LawTail.lean`, `real_tendsto`). -/
open MeasureTheory in
private lemma slaw_real_tendsto (a : SLaw) {ι : Type*} {S : ι → Set ℝ}
    {T : Set ℝ} {l : Filter ι} [l.IsCountablyGenerated]
    (hS : ∀ i, MeasurableSet (S i)) (hT : MeasurableSet T)
    (h : ∀ x, ∀ᶠ i in l, x ∈ S i ↔ x ∈ T) :
    Tendsto (fun i ↦ a.μ.real (S i)) l (𝓝 (a.μ.real T)) := by
  classical
  suffices Tendsto (fun i ↦ ∫ x, (S i).indicator (fun _ ↦ (1 : ℝ)) x ∂a.μ)
      l (𝓝 (∫ x, T.indicator (fun _ ↦ (1 : ℝ)) x ∂a.μ)) by
    simpa only [integral_indicator_const _ (hS _), integral_indicator_const _ hT,
      smul_eq_mul, mul_one] using this
  apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
    (.of_forall fun i ↦ aestronglyMeasurable_const.indicator (hS i))
    _ (integrable_const _)
  · filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [h x] with i hi
    simp only [Set.indicator_apply, hi]
  · filter_upwards with i
    filter_upwards with x
    rw [Set.indicator_apply]
    split <;> simp

/- Left secant of the call transform (source
`Slope/LawTail.lean`, `call_secant_left`, there via AR
`Strike.slope_left`; here by squeezing between the two tail masses,
which needs only the elementary secant bounds). -/
open MeasureTheory in
private lemma slaw_call_secant_left (a : SLaw) (t : ℝ) :
    Tendsto (fun s ↦ (a.call s - a.call t) / (t - s)) (𝓝[<] t)
      (𝓝 (a.μ.real (Set.Ici t))) := by
  have hupper : Tendsto (fun s ↦ a.μ.real (Set.Ioi s)) (𝓝[<] t)
      (𝓝 (a.μ.real (Set.Ici t))) := by
    apply slaw_real_tendsto a (fun _ ↦ measurableSet_Ioi) measurableSet_Ici
    intro x
    rcases lt_or_ge x t with h | h
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (eventually_gt_nhds h)] with s hs
      exact iff_of_false hs.not_gt h.not_ge
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact iff_of_true (lt_of_lt_of_le hs h) h
  have hbound : ∀ s : ℝ, s < t →
      a.μ.real (Set.Ici t) ≤ (a.call s - a.call t) / (t - s) ∧
        (a.call s - a.call t) / (t - s) ≤ a.μ.real (Set.Ioi s) := by
    intro s hs
    have hpos : (0 : ℝ) < t - s := sub_pos.mpr hs
    have hsec : (a.call s - a.call t) / (t - s) =
        ∫ x, (max (x - s) 0 - max (x - t) 0) / (t - s) ∂a.μ := by
      rw [SLaw.call, SLaw.call,
        ← integral_sub (PortLawAux.call_intAux a s) (PortLawAux.call_intAux a t),
        ← integral_div]
    have hpt : ∀ x : ℝ,
        (Set.Ici t).indicator (fun _ ↦ (1 : ℝ)) x ≤
            (max (x - s) 0 - max (x - t) 0) / (t - s) ∧
          (max (x - s) 0 - max (x - t) 0) / (t - s) ≤
            (Set.Ioi s).indicator (fun _ ↦ (1 : ℝ)) x := by
      intro x
      by_cases hx : x ≤ s
      · have e1 : max (x - s) 0 = 0 := max_eq_right (sub_nonpos.mpr hx)
        have e2 : max (x - t) 0 = 0 :=
          max_eq_right (sub_nonpos.mpr (hx.trans hs.le))
        rw [e1, e2]
        simp [Set.indicator_apply, hx.not_gt, (hx.trans_lt hs).not_ge]
      · have hx : s < x := lt_of_not_ge hx
        rcases lt_or_ge x t with hxt | hxt
        · have e1 : max (x - s) 0 = x - s :=
            max_eq_left (sub_nonneg.mpr hx.le)
          have e2 : max (x - t) 0 = 0 := max_eq_right (sub_nonpos.mpr hxt.le)
          rw [e1, e2]
          simp only [Set.indicator_apply, Set.mem_Ici, Set.mem_Ioi, hxt.not_ge,
            hx, if_false, if_true, sub_zero]
          exact ⟨div_nonneg (sub_nonneg.mpr hx.le) hpos.le,
            (div_le_iff₀ hpos).mpr (by linarith)⟩
        · have e1 : max (x - s) 0 = x - s :=
            max_eq_left (sub_nonneg.mpr (hs.le.trans hxt))
          have e2 : max (x - t) 0 = x - t :=
            max_eq_left (sub_nonneg.mpr hxt)
          rw [e1, e2]
          have e3 : (x - s - (x - t)) / (t - s) = 1 := by
            rw [div_eq_one_iff_eq hpos.ne']
            ring
          rw [e3]
          simp [Set.indicator_apply, hxt, lt_of_lt_of_le hs hxt]
    have hint : Integrable
        (fun x ↦ (max (x - s) 0 - max (x - t) 0) / (t - s)) a.μ :=
      ((PortLawAux.call_intAux a s).sub (PortLawAux.call_intAux a t)).div_const _
    constructor
    · rw [hsec]
      have hle := integral_mono
        ((integrable_const (1 : ℝ)).indicator measurableSet_Ici) hint
        (fun x ↦ (hpt x).1)
      rwa [integral_indicator_const _ measurableSet_Ici, smul_eq_mul,
        mul_one] at hle
    · rw [hsec]
      have hle := integral_mono hint
        ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi)
        (fun x ↦ (hpt x).2)
      rwa [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul,
        mul_one] at hle
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    ?_ ?_ <;>
    filter_upwards [self_mem_nhdsWithin] with s hs
  · exact (hbound s hs).1
  · exact (hbound s hs).2

/-- Source `SLaw.call_ext` (`Slope/Law.lean`): the call transform
determines the law.  Proved via `slaw_call_secant_left` above
instead of the AR `Strike.ext`. -/
private lemma slaw_call_ext {a b : SLaw} (h : ∀ t, a.call t = b.call t) :
    a = b := by
  have hIci : ∀ t, a.μ.real (Set.Ici t) = b.μ.real (Set.Ici t) := fun t ↦
    tendsto_nhds_unique (slaw_call_secant_left a t)
      (by simpa only [← h] using slaw_call_secant_left b t)
  have hμ : a.μ = b.μ := by
    apply MeasureTheory.Measure.ext_of_Ici
    intro t
    have hreal := congrArg ENNReal.ofReal (hIci t)
    simp only [MeasureTheory.Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top a.μ (Set.Ici t)),
      ENNReal.ofReal_toReal (measure_ne_top b.μ (Set.Ici t))] at hreal
    exact hreal
  cases a
  cases b
  dsimp only at hμ
  subst hμ
  rfl

instance : T2Space SLaw := by
  have hinj : Function.Injective (fun a : SLaw ↦ (a.call, a.put)) := by
    intro a b hab
    exact slaw_call_ext fun t ↦ congrFun (congrArg Prod.fst hab) t
  have he : Topology.IsInducing (fun a : SLaw ↦ (a.call, a.put)) := ⟨rfl⟩
  exact (Topology.IsEmbedding.mk he hinj).t2Space

/-! ## `SLaw.exists_law` reconstructed (source `Slope/Law.lean`, there via
AR `PricePair`/`StrikeExist`, not in the seed)

Elementary route: for a convex antitone call candidate `C` with the
parity/monotonicity hypotheses, let `φ t` be the supremum of the right
secant magnitudes `(C t - C u)/(u - t)`, `u > t` (the magnitude of the
right derivative).  Then `φ` is antitone, right-continuous, valued in
`[0, m]`, tends to `0` at `+∞` and to `m` at `-∞` (the latter from the
put tail).  The Stieltjes measure of `t ↦ m - φ t` has tail
`μ (Ioi t) = φ t` and `μ (Iic t) = m - φ t`; layer-cake bounds give
integrability of the call/put payoffs and `call t ≤ C (t - 1)`,
`put t ≤ P (t + 1)`.  Both `C` and `call` have right derivative `-φ`
(secant squeeze), and both `P` and `put` have right derivative `m - φ`;
a Dini-derivative lemma (continuous + right derivative `0` everywhere
implies constant) plus the tail limits gives `call = C`, `put = P`. -/

/-- Secant magnitudes of a convex function decrease as the interval
moves right. -/
private lemma slaw_secant_mono {C : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ C)
    {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    (C b - C c) / (c - b) ≤ (C a - C c) / (c - a) ∧
    (C a - C c) / (c - a) ≤ (C a - C b) / (b - a) := by
  have hca : a < c := hab.trans hbc
  have hpos : (0 : ℝ) < c - a := sub_pos.mpr hca
  have key : (c - a) * C b ≤ (c - b) * C a + (b - a) * C c := by
    have h := hconv.2 (Set.mem_univ a) (Set.mem_univ c)
      (show (0 : ℝ) ≤ (c - b) / (c - a) by positivity)
      (show (0 : ℝ) ≤ (b - a) / (c - a) by positivity)
      (by rw [← add_div, show c - b + (b - a) = c - a by ring,
        div_self (sub_ne_zero.mpr hca.ne')])
    simp only [smul_eq_mul] at h
    have e : (c - b) / (c - a) * a + (b - a) / (c - a) * c = b := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
        div_eq_iff (sub_ne_zero.mpr hca.ne')]
      ring
    rw [e] at h
    have h' : C b ≤ ((c - b) * C a + (b - a) * C c) / (c - a) := by
      convert h using 1
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, add_div]
    have := (le_div_iff₀ hpos).mp h'
    linarith
  constructor
  · rw [div_le_div_iff₀ (sub_pos.mpr hbc) hpos]
    linear_combination key
  · rw [div_le_div_iff₀ hpos (sub_pos.mpr hab)]
    linear_combination key

/-- Right secant magnitude supremum: `|C'_+ t|` for convex `C`. -/
private def slawPhi (C : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup ((fun u => (C t - C u) / (u - t)) '' Set.Ioi t)

private lemma slawPhi_le {C : ℝ → ℝ} {m t : ℝ}
    (h : ∀ u, t < u → (C t - C u) / (u - t) ≤ m) : slawPhi C t ≤ m :=
  csSup_le ⟨_, t + 1, by simp only [Set.mem_Ioi]; linarith, rfl⟩
    (by rintro _ ⟨u, hu, rfl⟩; exact h u (Set.mem_Ioi.mp hu))

private lemma le_slawPhi {C : ℝ → ℝ} {m t u : ℝ}
    (hm : ∀ v, t < v → (C t - C v) / (v - t) ≤ m) (hu : t < u) :
    (C t - C u) / (u - t) ≤ slawPhi C t :=
  le_csSup ⟨m, by rintro _ ⟨v, hv, rfl⟩; exact hm v (Set.mem_Ioi.mp hv)⟩
    ⟨u, Set.mem_Ioi.mpr hu, rfl⟩

private lemma slawPhi_antitone {C : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ C)
    {m : ℝ} (hm : ∀ t u, t < u → (C t - C u) / (u - t) ≤ m) :
    Antitone (slawPhi C) := by
  intro s t hst
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  refine slawPhi_le fun u hu => ?_
  exact (slaw_secant_mono hconv hlt hu).1.trans
    ((slaw_secant_mono hconv hlt hu).2.trans (le_slawPhi (hm s) hlt))

private lemma slawPhi_nonneg {C : ℝ → ℝ} (hanti : Antitone C)
    {m : ℝ} (hm : ∀ t u, t < u → (C t - C u) / (u - t) ≤ m) (t : ℝ) :
    0 ≤ slawPhi C t := by
  have hnn : 0 ≤ (C t - C (t + 1)) / ((t + 1) - t) :=
    div_nonneg (sub_nonneg.mpr (hanti (by linarith : t ≤ t + 1)))
      (by linarith)
  refine hnn.trans ?_
  have := le_slawPhi (hm t) (show t < t + 1 by linarith)
  simpa using this

/-- `φ` is right-continuous (as a limit along `𝓝[Ici t] t`). -/
private lemma slawPhi_tendsto_Ici {C : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ C)
    (hC : Continuous C) {m : ℝ}
    (hm : ∀ t u, t < u → (C t - C u) / (u - t) ≤ m) (t : ℝ) :
    Tendsto (slawPhi C) (𝓝[Set.Ici t] t) (𝓝 (slawPhi C t)) := by
  apply tendsto_order.mpr
  constructor
  · intro a' ha'
    have hne : ((fun u => (C t - C u) / (u - t)) '' Set.Ioi t).Nonempty :=
      ⟨_, t + 1, by simp only [Set.mem_Ioi]; linarith, rfl⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, hsec⟩ := exists_lt_of_lt_csSup hne ha'
    have hu' : t < u := Set.mem_Ioi.mp hu
    have hcont : Tendsto (fun s => (C s - C u) / (u - s)) (𝓝 t)
        (𝓝 ((C t - C u) / (u - t))) :=
      (hC.sub continuous_const).continuousAt.div
        (continuous_const.sub continuous_id).continuousAt
        (sub_ne_zero.mpr hu'.ne')
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (hcont.eventually (eventually_gt_nhds hsec)),
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hu'),
      self_mem_nhdsWithin] with s hs hsu hst
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hst) with rfl | hs'
    · exact ha'
    · exact hs.trans_le (le_slawPhi (hm s) hsu)
  · intro a' ha'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (slawPhi_antitone hconv hm hs).trans_lt ha'

/-- Right derivative of `C` is `-φ`. -/
private lemma slaw_hasDerivWithinAt_C {C : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ C) {m : ℝ}
    (hm : ∀ t u, t < u → (C t - C u) / (u - t) ≤ m) (t : ℝ) :
    HasDerivWithinAt C (-slawPhi C t) (Set.Ioi t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp : t ∉ Set.Ioi t)]
  have hsec : Tendsto (fun s => (C t - C s) / (s - t)) (𝓝[Set.Ioi t] t)
      (𝓝 (slawPhi C t)) := by
    apply tendsto_order.mpr
    constructor
    · intro a' ha'
      have hne : ((fun u => (C t - C u) / (u - t)) '' Set.Ioi t).Nonempty :=
        ⟨_, t + 1, by simp only [Set.mem_Ioi]; linarith, rfl⟩
      obtain ⟨_, ⟨u, hu, rfl⟩, hsec⟩ := exists_lt_of_lt_csSup hne ha'
      have hu' : t < u := Set.mem_Ioi.mp hu
      filter_upwards [self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hu')]
        with s hs hsu
      exact hsec.trans_le (slaw_secant_mono hconv (Set.mem_Ioi.mp hs) hsu).2
    · intro a' ha'
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (le_slawPhi (hm t) (Set.mem_Ioi.mp hs)).trans_lt ha'
  refine (hsec.neg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Pi.neg_apply, slope_def_field]
  ring

/-- Dini: a continuous function with nonnegative right derivative
everywhere is monotone. -/
private lemma slaw_le_of_right_deriv_nonneg {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : ∀ t, 0 ≤ g t)
    (hd : ∀ t, HasDerivWithinAt f (g t) (Set.Ioi t) t)
    {a b : ℝ} (hab : a ≤ b) : f a ≤ f b := by
  by_contra hlt
  push_neg at hlt
  set ε := (f a - f b) / (2 * (b - a + 1)) with hεdef
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by linarith)
  have hεlt : f b + ε * b < f a + ε * a := by
    have h1 : ε * (b - a) < f a - f b := by
      rw [hεdef, div_mul_eq_mul_div,
        div_lt_iff₀ (show (0 : ℝ) < 2 * (b - a + 1) by linarith)]
      nlinarith [mul_pos (sub_pos.mpr hlt) (show (0 : ℝ) < b - a + 2 by linarith)]
    linarith
  set F : ℝ → ℝ := fun x => f x + ε * x with hFdef
  have hFcont : Continuous F := hf.add (continuous_const.mul continuous_id)
  have hFderiv : ∀ t, HasDerivWithinAt F (g t + ε) (Set.Ioi t) t := by
    intro t
    have h2 : HasDerivWithinAt (fun x => ε * x) ε (Set.Ioi t) t := by
      simpa using ((hasDerivAt_id t).const_mul ε).hasDerivWithinAt
    exact (hd t).add h2
  set S : Set ℝ := {x ∈ Set.Icc a b | F a ≤ F x} with hSdef
  have haS : a ∈ S := ⟨⟨le_rfl, hab⟩, le_rfl⟩
  have hSne : S.Nonempty := ⟨a, haS⟩
  have hSbdd : BddAbove S := ⟨b, fun _ hx => hx.1.2⟩
  set c := sSup S with hcdef
  have hc_le : c ≤ b := csSup_le hSne fun _ hx => hx.1.2
  have hFc_ge : F a ≤ F c :=
    closure_minimal (s := S) (t := {x | F a ≤ F x}) (fun _ hx => hx.2)
      (isClosed_le continuous_const hFcont) (csSup_mem_closure hSne hSbdd)
  have hc_lt_b : c < b := by
    rcases eq_or_lt_of_le hc_le with h | h
    · exfalso; rw [← h] at hεlt; exact not_lt.mpr hFc_ge hεlt
    · exact h
  have hFc_eq : F c = F a := by
    refine le_antisymm ?_ hFc_ge
    by_contra hne
    push_neg at hne
    obtain ⟨x, hxF, hxb, hxc⟩ :=
      ((eventually_nhdsWithin_of_eventually_nhds (s := Set.Ioi c)
        ((hFcont.tendsto c).eventually (eventually_gt_nhds hne))).and
        ((eventually_nhdsWithin_of_eventually_nhds (s := Set.Ioi c)
          (eventually_lt_nhds hc_lt_b)).and self_mem_nhdsWithin)).exists
    have hxS : x ∈ S := ⟨⟨(le_csSup hSbdd haS).trans hxc.le, hxb.le⟩, hxF.le⟩
    exact not_lt.mpr (le_csSup hSbdd hxS) hxc
  obtain ⟨x, hxslope, hxb, hxc⟩ :=
    ((((hasDerivWithinAt_iff_tendsto_slope' (by simp : c ∉ Set.Ioi c)).mp
        (hFderiv c)).eventually
      (eventually_gt_nhds (add_pos_of_nonneg_of_pos (hg c) hε))).and
      ((eventually_nhdsWithin_of_eventually_nhds (s := Set.Ioi c)
        (eventually_lt_nhds hc_lt_b)).and self_mem_nhdsWithin)).exists
  rw [slope_def_field] at hxslope
  have hxF : F a < F x := by
    rw [← hFc_eq]
    have hpos : (0 : ℝ) < x - c := sub_pos.mpr hxc
    have hmul := mul_pos hxslope hpos
    rw [div_mul_cancel₀ _ hpos.ne'] at hmul
    linarith
  have hxS : x ∈ S := ⟨⟨(le_csSup hSbdd haS).trans hxc.le, hxb.le⟩, hxF.le⟩
  exact not_lt.mpr (le_csSup hSbdd hxS) hxc

/-- Dini: continuous with right derivative `0` everywhere is constant. -/
private lemma slaw_eq_of_right_deriv_zero {D : ℝ → ℝ} (hD : Continuous D)
    (hd : ∀ t, HasDerivWithinAt D 0 (Set.Ioi t) t) (a b : ℝ) :
    D a = D b := by
  rcases le_total a b with hab | hab
  · refine le_antisymm (slaw_le_of_right_deriv_nonneg hD (fun _ => le_rfl) hd hab) ?_
    have hneg : ∀ t, HasDerivWithinAt (-D) 0 (Set.Ioi t) t := by
      intro t; simpa only [neg_zero] using (hd t).neg
    have := slaw_le_of_right_deriv_nonneg (hD.neg) (fun _ => le_rfl) hneg hab
    simpa using this
  · have hneg : ∀ t, HasDerivWithinAt (-D) 0 (Set.Ioi t) t := by
      intro t; simpa only [neg_zero] using (hd t).neg
    refine le_antisymm ?_ (slaw_le_of_right_deriv_nonneg hD (fun _ => le_rfl) hd hab)
    have := slaw_le_of_right_deriv_nonneg (hD.neg) (fun _ => le_rfl) hneg hab
    simpa using this

open MeasureTheory in
private lemma slaw_lintegral_call (μ : Measure ℝ) [SFinite μ] (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (max (x - t) 0) ∂μ =
      ∫⁻ s in Set.Ioi t, μ (Set.Ioi s) := by
  have h1 : ∀ x, ENNReal.ofReal (max (x - t) 0) =
      ∫⁻ s in Set.Ioi t, (Set.Iio x).indicator 1 s := by
    intro x
    rw [lintegral_indicator_one measurableSet_Iio,
      Measure.restrict_apply measurableSet_Iio]
    have e : Set.Iio x ∩ Set.Ioi t = Set.Ioo t x := by
      ext y; simp [Set.mem_Ioo, and_comm]
    rw [e, Real.volume_Ioo, ENNReal.ofReal_max, ENNReal.ofReal_zero,
      max_eq_left zero_le]
  calc ∫⁻ x, ENNReal.ofReal (max (x - t) 0) ∂μ
      = ∫⁻ x, (∫⁻ s in Set.Ioi t, (Set.Iio x).indicator 1 s) ∂μ :=
        lintegral_congr (μ := μ) fun x => h1 x
    _ = ∫⁻ s in Set.Ioi t, (∫⁻ x, (Set.Iio x).indicator 1 s ∂μ) := by
        refine lintegral_lintegral_swap (μ := μ)
          (ν := volume.restrict (Set.Ioi t))
          (f := fun x s => (Set.Iio x).indicator (1 : ℝ → ENNReal) s) ?_
        have e : Function.uncurry
              (fun x s => (Set.Iio x).indicator (1 : ℝ → ENNReal) s) =
            {p : ℝ × ℝ | p.2 < p.1}.indicator (1 : ℝ × ℝ → ENNReal) := by
          funext ⟨x, s⟩; simp [Set.indicator_apply]
        rw [e]
        exact (measurable_one.indicator
          (measurableSet_lt measurable_snd measurable_fst)).aemeasurable
    _ = ∫⁻ s in Set.Ioi t, μ (Set.Ioi s) :=
        lintegral_congr fun s => by
          have e : (fun x => (Set.Iio x).indicator (1 : ℝ → ENNReal) s) =
              (Set.Ioi s).indicator (1 : ℝ → ENNReal) := by
            funext x; simp [Set.indicator_apply]
          rw [e]; exact lintegral_indicator_one (μ := μ) measurableSet_Ioi

open MeasureTheory in
private lemma slaw_lintegral_put (μ : Measure ℝ) [SFinite μ] (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (max (t - x) 0) ∂μ =
      ∫⁻ s in Set.Iio t, μ (Set.Iio s) := by
  have h1 : ∀ x, ENNReal.ofReal (max (t - x) 0) =
      ∫⁻ s in Set.Iio t, (Set.Ioi x).indicator 1 s := by
    intro x
    rw [lintegral_indicator_one measurableSet_Ioi,
      Measure.restrict_apply measurableSet_Ioi]
    have e : Set.Ioi x ∩ Set.Iio t = Set.Ioo x t := by
      ext y; simp [Set.mem_Ioo, and_comm]
    rw [e, Real.volume_Ioo, ENNReal.ofReal_max, ENNReal.ofReal_zero,
      max_eq_left zero_le]
  calc ∫⁻ x, ENNReal.ofReal (max (t - x) 0) ∂μ
      = ∫⁻ x, (∫⁻ s in Set.Iio t, (Set.Ioi x).indicator 1 s) ∂μ :=
        lintegral_congr (μ := μ) fun x => h1 x
    _ = ∫⁻ s in Set.Iio t, (∫⁻ x, (Set.Ioi x).indicator 1 s ∂μ) := by
        refine lintegral_lintegral_swap (μ := μ)
          (ν := volume.restrict (Set.Iio t))
          (f := fun x s => (Set.Ioi x).indicator (1 : ℝ → ENNReal) s) ?_
        have e : Function.uncurry
              (fun x s => (Set.Ioi x).indicator (1 : ℝ → ENNReal) s) =
            {p : ℝ × ℝ | p.1 < p.2}.indicator (1 : ℝ × ℝ → ENNReal) := by
          funext ⟨x, s⟩; simp [Set.indicator_apply]
        rw [e]
        exact (measurable_one.indicator
          (measurableSet_lt measurable_fst measurable_snd)).aemeasurable
    _ = ∫⁻ s in Set.Iio t, μ (Set.Iio s) :=
        lintegral_congr fun s => by
          have e : (fun x => (Set.Ioi x).indicator (1 : ℝ → ENNReal) s) =
              (Set.Iio s).indicator (1 : ℝ → ENNReal) := by
            funext x; simp [Set.indicator_apply]
          rw [e]; exact lintegral_indicator_one (μ := μ) measurableSet_Iio

open MeasureTheory in
/-- Lebesgue integral over a monotone union of measurable sets
(`lintegral_iUnion` in current Mathlib is the disjoint version). -/
private lemma slaw_lintegral_iUnion_mono {S : ℕ → Set ℝ}
    (hS : ∀ n, MeasurableSet (S n)) (hmono : Monotone S)
    {g : ℝ → ENNReal} (hg : Measurable g) :
    ∫⁻ s in ⋃ n, S n, g s = ⨆ n, ∫⁻ s in S n, g s := by
  have hpoint : (⋃ n, S n).indicator g =
      fun x => ⨆ n, (S n).indicator g x := by
    funext x
    by_cases hx : x ∈ ⋃ n, S n
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      rw [Set.indicator_of_mem hx]
      refine le_antisymm (le_iSup_of_le n ?_) (iSup_le fun k => ?_)
      · exact le_of_eq (Set.indicator_of_mem hn g).symm
      · by_cases hk : x ∈ S k
        · exact le_of_eq (Set.indicator_of_mem hk g)
        · rw [Set.indicator_of_notMem hk]; exact zero_le
    · rw [Set.indicator_of_notMem hx]
      refine le_antisymm zero_le (iSup_le fun n => ?_)
      exact le_of_eq
        (Set.indicator_of_notMem (fun h => hx (Set.mem_iUnion.mpr ⟨n, h⟩)) g)
  rw [← lintegral_indicator (MeasurableSet.iUnion hS), hpoint,
    lintegral_iSup (fun n => hg.indicator (hS n))
      (fun i j hij x => by
        by_cases hx : x ∈ S i
        · exact le_of_eq ((Set.indicator_of_mem hx g).trans
            (Set.indicator_of_mem (hmono hij hx) g).symm)
        · rw [Set.indicator_of_notMem hx]; exact zero_le)]
  exact iSup_congr fun n => lintegral_indicator (hS n) g

open MeasureTheory in
/-- Source `SLaw.exists_law` (`Slope/Law.lean`), reconstructed as
described above; this is the `exists_law` half of
`PortLawAux.LawFactsAux`. -/
private lemma slaw_exists_law {C P : ℝ → ℝ} {m M : ℝ} (hm : 0 ≤ m)
    (hc0 : ∀ t, 0 ≤ C t) (hp0 : ∀ t, 0 ≤ P t) (hc : Antitone C)
    (hp : Monotone P) (hpar : ∀ t, C t - P t = M - m * t)
    (hconv : ConvexOn ℝ Set.univ C) (hcp : Tendsto C atTop (𝓝 0))
    (hpn : Tendsto P atBot (𝓝 0)) :
    ∃ a : SLaw, a.call = C ∧ a.put = P ∧ a.mass = m ∧ a.moment = M := by
  have hkey : ∀ s t : ℝ, s ≤ t → C s - C t ≤ m * (t - s) := by
    intro s t hst
    have h1 := hp hst
    have h2 := hpar s
    have h3 := hpar t
    linarith
  have hsec : ∀ t u : ℝ, t < u → (C t - C u) / (u - t) ≤ m := by
    intro t u hu
    exact (div_le_iff₀ (sub_pos.mpr hu)).mpr (hkey t u hu.le)
  have hCcont : Continuous C := by
    apply LipschitzWith.continuous (K := (⟨m, hm⟩ : NNReal))
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq, Real.dist_eq]
    show |C s - C t| ≤ m * |s - t|
    rcases le_total s t with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr (hc h)),
        abs_of_nonpos (sub_nonpos.mpr h)]
      have := hkey s t h
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr (hc h)),
        abs_of_nonneg (sub_nonneg.mpr h)]
      have := hkey t s h
      linarith
  have hPeq : P = fun t => C t - (M - m * t) :=
    funext fun t => by have := hpar t; linarith
  have hPcont : Continuous P := by
    rw [hPeq]
    exact hCcont.sub (continuous_const.sub (continuous_const.mul continuous_id))
  set φ := slawPhi C with hφdef
  have hφanti : Antitone φ := slawPhi_antitone hconv hsec
  have hφnn : ∀ t, 0 ≤ φ t := fun t => slawPhi_nonneg hc hsec t
  have hφle : ∀ t, φ t ≤ m := fun t => slawPhi_le (hsec t)
  have hφright : ∀ t, Tendsto φ (𝓝[Set.Ioi t] t) (𝓝 (φ t)) := fun t =>
    (slawPhi_tendsto_Ici hconv hCcont hsec t).mono_left
      (nhdsWithin_mono t Set.Ioi_subset_Ici_self)
  have hφdrop : ∀ s, φ (s + 1) ≤ C s - C (s + 1) := by
    intro s
    refine slawPhi_le fun u hu => ?_
    have h := slaw_secant_mono hconv (show s < s + 1 by linarith) hu
    simpa using h.1.trans h.2
  have hφsec : ∀ s, C s - C (s + 1) ≤ φ s := by
    intro s
    simpa using le_slawPhi (hsec s) (show s < s + 1 by linarith)
  have hφtop : ∀ t, Tendsto (fun n : ℕ => φ (t + n)) atTop (𝓝 0) := by
    intro t
    have hanti_seq : Antitone (fun n : ℕ => φ (t + n)) :=
      fun i j hij => hφanti (add_le_add le_rfl (show (i : ℝ) ≤ (j : ℝ) by exact_mod_cast hij))
    have hbdd : BddBelow (Set.range fun n : ℕ => φ (t + n)) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact hφnn _⟩
    have hlim := tendsto_atTop_ciInf hanti_seq hbdd
    have hLnn : 0 ≤ ⨅ n : ℕ, φ (t + n) := le_ciInf fun n => hφnn _
    have htele : ∀ n : ℕ, (n : ℝ) * (⨅ k : ℕ, φ (t + k)) ≤ C t - C (t + n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 : (⨅ k : ℕ, φ (t + k)) ≤ C (t + n) - C (t + (n + 1)) := by
          refine (ciInf_le hbdd (n + 1)).trans ?_
          have h2 := hφdrop (t + n)
          simpa [Nat.cast_add, add_assoc] using h2
        push_cast
        linarith [ih, h1]
    have hL0 : (⨅ n : ℕ, φ (t + n)) = 0 := by
      refine le_antisymm ?_ hLnn
      by_contra hlt
      push_neg at hlt
      obtain ⟨n, hn⟩ := exists_nat_gt (C t / (⨅ k : ℕ, φ (t + k)))
      have h2 : C t < (n : ℝ) * (⨅ k : ℕ, φ (t + k)) := (div_lt_iff₀ hlt).mp hn
      have h3 := htele n
      have h4 := hc0 (t + n)
      linarith
    rwa [hL0] at hlim
  have hdiff : ∀ s, m - φ s ≤ P (s + 1) - P s := by
    intro s
    have h1 := hφsec s
    have h2 := hpar s
    have h3 := hpar (s + 1)
    linarith
  have hφbot : Tendsto (fun n : ℕ => φ (-(n : ℝ))) atTop (𝓝 m) := by
    have hP1 : Tendsto (fun n : ℕ => P (-(n : ℝ) + 1)) atTop (𝓝 0) :=
      hpn.comp (tendsto_atBot_add_const_right _ _
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
    have hP0 : Tendsto (fun n : ℕ => P (-(n : ℝ))) atTop (𝓝 0) :=
      hpn.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    have hlim : Tendsto (fun n : ℕ => m - φ (-(n : ℝ))) atTop (𝓝 0) :=
      squeeze_zero (fun n => sub_nonneg.mpr (hφle _)) (fun n => hdiff _)
        (by simpa using hP1.sub hP0)
    have hsub : Tendsto (fun n : ℕ => m - (m - φ (-(n : ℝ)))) atTop
        (𝓝 (m - 0)) :=
      tendsto_const_nhds.sub hlim
    simpa using hsub
  -- The Stieltjes measure of `t ↦ m - φ t`.
  let F : StieltjesFunction ℝ :=
    { toFun := fun t => m - φ t
      mono' := fun s t hst => sub_le_sub_left (hφanti hst) m
      right_continuous' := fun t =>
        tendsto_const_nhds.sub (slawPhi_tendsto_Ici hconv hCcont hsec t) }
  let μ := F.measure
  have hμIoc : ∀ a b, μ (Set.Ioc a b) = ENNReal.ofReal (φ a - φ b) := by
    intro a b
    show F.measure (Set.Ioc a b) = _
    rw [StieltjesFunction.measure_Ioc]
    congr 1
    show (m - φ b) - (m - φ a) = φ a - φ b
    ring
  have hμIoi : ∀ t, μ (Set.Ioi t) = ENNReal.ofReal (φ t) := by
    intro t
    have hunion : Set.Ioi t = ⋃ n : ℕ, Set.Ioc t (t + n) := by
      ext s
      simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
      constructor
      · intro hs
        obtain ⟨n, hn⟩ := exists_nat_gt (s - t)
        exact ⟨n, hs, by linarith⟩
      · rintro ⟨n, hs, -⟩
        exact hs
    have hmono : Monotone fun n : ℕ => Set.Ioc t (t + n) := by
      intro i j hij s hs
      exact ⟨hs.1, hs.2.trans (add_le_add le_rfl (by exact_mod_cast hij : (i : ℝ) ≤ (j : ℝ)))⟩
    have hlim := tendsto_measure_iUnion_atTop hmono (μ := μ)
    rw [← hunion] at hlim
    refine tendsto_nhds_unique hlim ?_
    have hcont : Tendsto (fun n : ℕ => ENNReal.ofReal (φ t - φ (t + n)))
        atTop (𝓝 (ENNReal.ofReal (φ t))) := by
      have h : Tendsto (fun n : ℕ => ENNReal.ofReal (φ t - φ (t + n)))
          atTop (𝓝 (ENNReal.ofReal (φ t - 0))) :=
        (ENNReal.continuous_ofReal.tendsto (φ t - 0)).comp
          ((show Tendsto (fun _ : ℕ => φ t) atTop (𝓝 (φ t)) from
            tendsto_const_nhds).sub (hφtop t))
      simpa [Function.comp_def] using h
    exact hcont.congr fun n => (hμIoc t (t + n)).symm
  have hμIic : ∀ t, μ (Set.Iic t) = ENNReal.ofReal (m - φ t) := by
    intro t
    have hunion : Set.Iic t = ⋃ n : ℕ, Set.Ioc (-(n : ℝ)) t := by
      ext s
      simp only [Set.mem_Iic, Set.mem_iUnion, Set.mem_Ioc]
      constructor
      · intro hs
        obtain ⟨n, hn⟩ := exists_nat_gt (-s)
        exact ⟨n, by linarith, hs⟩
      · rintro ⟨n, -, hs⟩
        exact hs
    have hmono : Monotone fun n : ℕ => Set.Ioc (-(n : ℝ)) t := by
      intro i j hij s hs
      refine ⟨?_, hs.2⟩
      have hcast : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      linarith [hs.1]
    have hlim := tendsto_measure_iUnion_atTop hmono (μ := μ)
    rw [← hunion] at hlim
    refine tendsto_nhds_unique hlim ?_
    have hcont : Tendsto (fun n : ℕ => ENNReal.ofReal (φ (-(n : ℝ)) - φ t))
        atTop (𝓝 (ENNReal.ofReal (m - φ t))) := by
      have h := (ENNReal.continuous_ofReal.tendsto _).comp
        (hφbot.sub tendsto_const_nhds)
      simpa [Function.comp_def] using h
    exact hcont.congr fun n => (hμIoc (-(n : ℝ)) t).symm
  have hμuniv : μ Set.univ = ENNReal.ofReal m := by
    have hunion : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 := by
      ext s
      simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ioi,
        true_iff]
      exact le_or_gt s 0
    calc μ Set.univ = μ (Set.Iic 0 ∪ Set.Ioi 0) := congrArg μ hunion
      _ = μ (Set.Iic 0) + μ (Set.Ioi 0) :=
          measure_union
            (Set.disjoint_left.mpr fun s hs1 hs2 =>
              not_lt.mpr (Set.mem_Iic.mp hs1) (Set.mem_Ioi.mp hs2))
            measurableSet_Ioi
      _ = ENNReal.ofReal m := by
          rw [hμIic, hμIoi,
            ← ENNReal.ofReal_add (sub_nonneg.mpr (hφle 0)) (hφnn 0)]
          congr 1
          ring
  haveI : IsFiniteMeasure μ := ⟨by rw [hμuniv]; exact ENNReal.ofReal_lt_top⟩
  have hμrealIoi : ∀ t, μ.real (Set.Ioi t) = φ t := by
    intro t
    rw [Measure.real, hμIoi, ENNReal.toReal_ofReal (hφnn t)]
  have hμrealIic : ∀ t, μ.real (Set.Iic t) = m - φ t := by
    intro t
    rw [Measure.real, hμIic, ENNReal.toReal_ofReal (sub_nonneg.mpr (hφle t))]
  -- Interval-integral bounds for `φ` and `m - φ`.
  have hCint : ∀ a b, IntervalIntegrable C volume a b :=
    fun a b => hCcont.intervalIntegrable a b
  have hPint : ∀ a b, IntervalIntegrable P volume a b :=
    fun a b => hPcont.intervalIntegrable a b
  have hbound_call_int : ∀ t b : ℝ, t ≤ b → ∫ x in t..b, φ x ≤ C (t - 1) := by
    intro t b hb
    have hφle_diff : ∀ s, φ s ≤ C (s - 1) - C s := by
      intro s
      have h := hφdrop (s - 1)
      simpa using h
    calc ∫ x in t..b, φ x ≤ ∫ x in t..b, (C (x - 1) - C x) :=
          intervalIntegral.integral_mono_on hb hφanti.intervalIntegrable
            (((hCcont.comp (continuous_id.sub continuous_const)).sub
              hCcont).intervalIntegrable t b) (fun x _ => hφle_diff x)
      _ = (∫ x in t - 1..b - 1, C x) - (∫ x in t..b, C x) := by
          rw [← intervalIntegral.integral_comp_sub_right (a := t) (b := b)
            C (1 : ℝ)]
          exact intervalIntegral.integral_sub
            ((hCcont.comp
              (continuous_id.sub continuous_const)).intervalIntegrable t b)
            (hCint t b)
      _ ≤ C (t - 1) := by
          have hadj1 : (∫ x in t - 1..b - 1, C x) =
              (∫ x in t - 1..t, C x) + (∫ x in t..b - 1, C x) :=
            (intervalIntegral.integral_add_adjacent_intervals
              (hCint _ _) (hCint _ _)).symm
          have hadj2 : (∫ x in t..b, C x) =
              (∫ x in t..b - 1, C x) + (∫ x in b - 1..b, C x) :=
            (intervalIntegral.integral_add_adjacent_intervals
              (hCint _ _) (hCint _ _)).symm
          have hnn : 0 ≤ ∫ x in b - 1..b, C x := by
            have h := intervalIntegral.integral_mono_on
              (show b - 1 ≤ b by linarith) intervalIntegrable_const
              (hCint _ _) (fun x _ => hc0 x)
            simpa [intervalIntegral.integral_const] using h
          have hle : ∫ x in t - 1..t, C x ≤ C (t - 1) := by
            have h := intervalIntegral.integral_mono_on
              (show t - 1 ≤ t by linarith) (hCint _ _) intervalIntegrable_const
              (fun x hx => hc hx.1)
            simp only [intervalIntegral.integral_const, smul_eq_mul,
              show t - (t - 1) = (1 : ℝ) by ring, one_mul] at h
            exact h
          linarith [hadj1, hadj2, hnn, hle]
  have hbound_put_int : ∀ t b : ℝ, b ≤ t →
      ∫ x in b..t, (m - φ x) ≤ P (t + 1) := by
    intro t b hb
    have hmono : Monotone fun x => m - φ x :=
      fun s t hst => sub_le_sub_left (hφanti hst) m
    calc ∫ x in b..t, (m - φ x) ≤ ∫ x in b..t, (P (x + 1) - P x) :=
          intervalIntegral.integral_mono_on hb hmono.intervalIntegrable
            (((hPcont.comp (continuous_id.add continuous_const)).sub
              hPcont).intervalIntegrable b t) (fun x _ => hdiff x)
      _ = (∫ x in b + 1..t + 1, P x) - (∫ x in b..t, P x) := by
          rw [← intervalIntegral.integral_comp_add_right (a := b) (b := t)
            P (1 : ℝ)]
          exact intervalIntegral.integral_sub
            ((hPcont.comp
              (continuous_id.add continuous_const)).intervalIntegrable b t)
            (hPint b t)
      _ ≤ P (t + 1) := by
          have hadj1 : (∫ x in b + 1..t + 1, P x) =
              (∫ x in b + 1..t, P x) + (∫ x in t..t + 1, P x) :=
            (intervalIntegral.integral_add_adjacent_intervals
              (hPint _ _) (hPint _ _)).symm
          have hadj2 : (∫ x in b..t, P x) =
              (∫ x in b..b + 1, P x) + (∫ x in b + 1..t, P x) :=
            (intervalIntegral.integral_add_adjacent_intervals
              (hPint _ _) (hPint _ _)).symm
          have hnn : 0 ≤ ∫ x in b..b + 1, P x := by
            have h := intervalIntegral.integral_mono_on
              (show b ≤ b + 1 by linarith) intervalIntegrable_const
              (hPint _ _) (fun x _ => hp0 x)
            simpa [intervalIntegral.integral_const] using h
          have hle : ∫ x in t..t + 1, P x ≤ P (t + 1) := by
            have h := intervalIntegral.integral_mono_on
              (show t ≤ t + 1 by linarith) (hPint _ _) intervalIntegrable_const
              (fun x hx => hp hx.2)
            simp only [intervalIntegral.integral_const, smul_eq_mul,
              show t + 1 - t = (1 : ℝ) by ring, one_mul] at h
            exact h
          linarith [hadj1, hadj2, hnn, hle]
  have hlintegral_φ : ∀ t, ∫⁻ s in Set.Ioi t, ENNReal.ofReal (φ s) ≤
      ENNReal.ofReal (C (t - 1)) := by
    intro t
    have hunion : Set.Ioi t = ⋃ n : ℕ, Set.Ioc t (t + n) := by
      ext s
      simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
      constructor
      · intro hs
        obtain ⟨n, hn⟩ := exists_nat_gt (s - t)
        exact ⟨n, hs, by linarith⟩
      · rintro ⟨n, hs, -⟩
        exact hs
    have hmono : Monotone fun n : ℕ => Set.Ioc t (t + n) := by
      intro i j hij s hs
      exact ⟨hs.1, hs.2.trans (add_le_add le_rfl (by exact_mod_cast hij : (i : ℝ) ≤ (j : ℝ)))⟩
    rw [hunion, slaw_lintegral_iUnion_mono (fun n => measurableSet_Ioc)
      hmono hφanti.measurable.ennreal_ofReal]
    refine iSup_le fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hφanti.intervalIntegrable).1
      (Filter.Eventually.of_forall fun s => hφnn s)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← intervalIntegral.integral_of_le
      (show t ≤ t + (n : ℝ) from le_add_of_nonneg_right (Nat.cast_nonneg n))]
    exact hbound_call_int t (t + n)
      (le_add_of_nonneg_right (Nat.cast_nonneg n))
  have hlintegral_mφ : ∀ t, ∫⁻ s in Set.Iio t, ENNReal.ofReal (m - φ s) ≤
      ENNReal.ofReal (P (t + 1)) := by
    intro t
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic]
    have hunion : Set.Iic t = ⋃ n : ℕ, Set.Ioc (t - (n + 1)) t := by
      ext s
      simp only [Set.mem_Iic, Set.mem_iUnion, Set.mem_Ioc]
      constructor
      · intro hs
        obtain ⟨n, hn⟩ := exists_nat_gt (t - s)
        refine ⟨n, by push_cast; linarith, hs⟩
      · rintro ⟨n, -, hs⟩
        exact hs
    have hmono : Monotone fun n : ℕ => Set.Ioc (t - (n + 1)) t := by
      intro i j hij s hs
      refine ⟨?_, hs.2⟩
      have hcast : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      push_cast
      linarith [hs.1]
    have hmonoφ : Monotone fun x => m - φ x :=
      fun s t hst => sub_le_sub_left (hφanti hst) m
    rw [hunion, slaw_lintegral_iUnion_mono (fun n => measurableSet_Ioc)
      hmono hmonoφ.measurable.ennreal_ofReal]
    refine iSup_le fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hmonoφ.intervalIntegrable).1
      (Filter.Eventually.of_forall fun s => sub_nonneg.mpr (hφle s))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← intervalIntegral.integral_of_le
      (show t - ((n : ℝ) + 1) ≤ t by
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)]
    exact hbound_put_int t (t - ((n : ℝ) + 1)) (by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)
  -- Payoff integrability and tail bounds.
  have hcall_int : ∀ t, Integrable (fun x => max (x - t) 0) μ := by
    intro t
    refine ⟨((continuous_id.sub continuous_const).max
      continuous_const).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (f := fun x => max (x - t) 0)
      (Filter.Eventually.of_forall fun x => le_max_right _ _)]
    refine lt_of_le_of_lt ?_ ENNReal.ofReal_lt_top
    rw [slaw_lintegral_call]
    exact (lintegral_mono fun s => le_of_eq (hμIoi s)).trans
      (hlintegral_φ t)
  have hput_int : ∀ t, Integrable (fun x => max (t - x) 0) μ := by
    intro t
    refine ⟨((continuous_const.sub continuous_id).max
      continuous_const).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (f := fun x => max (t - x) 0)
      (Filter.Eventually.of_forall fun x => le_max_right _ _)]
    refine lt_of_le_of_lt ?_ ENNReal.ofReal_lt_top
    rw [slaw_lintegral_put]
    refine (lintegral_mono fun s => ?_).trans (hlintegral_mφ t)
    exact (measure_mono Set.Iio_subset_Iic_self).trans (le_of_eq (hμIic s))
  have hint_id : Integrable (fun x : ℝ => x) μ := by
    refine Integrable.mono' ((hcall_int 0).add (hput_int 0))
      continuous_id.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    have h1 : max (x - 0) 0 = max x 0 := by simp
    have h2 : max (0 - x) 0 = max (-x) 0 := by simp
    have hnn : 0 ≤ max (x - 0) 0 + max (0 - x) 0 :=
      add_nonneg (le_max_right _ _) (le_max_right _ _)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg hnn, h1, h2]
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left hx, max_eq_right (by linarith), abs_of_nonneg hx]
      linarith
    · rw [max_eq_right hx, max_eq_left (by linarith), abs_of_nonpos hx]
      linarith
  let a : SLaw := ⟨μ, hint_id⟩
  have hcall_le : ∀ t, a.call t ≤ C (t - 1) := by
    intro t
    have h1 : ENNReal.ofReal (a.call t) ≤ ENNReal.ofReal (C (t - 1)) := by
      show ENNReal.ofReal (∫ x, max (x - t) 0 ∂μ) ≤ _
      rw [ofReal_integral_eq_lintegral_ofReal (hcall_int t)
        (Filter.Eventually.of_forall fun x => le_max_right _ _),
        slaw_lintegral_call]
      exact (lintegral_mono fun s => le_of_eq (hμIoi s)).trans
        (hlintegral_φ t)
    exact (ENNReal.ofReal_le_ofReal_iff (hc0 (t - 1))).mp h1
  have hput_le : ∀ t, a.put t ≤ P (t + 1) := by
    intro t
    have h1 : ENNReal.ofReal (a.put t) ≤ ENNReal.ofReal (P (t + 1)) := by
      show ENNReal.ofReal (∫ x, max (t - x) 0 ∂μ) ≤ _
      rw [ofReal_integral_eq_lintegral_ofReal (hput_int t)
        (Filter.Eventually.of_forall fun x => le_max_right _ _),
        slaw_lintegral_put]
      refine (lintegral_mono fun s => ?_).trans (hlintegral_mφ t)
      exact (measure_mono Set.Iio_subset_Iic_self).trans (le_of_eq (hμIic s))
    exact (ENNReal.ofReal_le_ofReal_iff (hp0 (t + 1))).mp h1
  -- Right derivatives of `a.call` and `a.put` by secant squeeze.
  have hderiv_call : ∀ t, HasDerivWithinAt a.call (-φ t) (Set.Ioi t) t := by
    intro t
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp : t ∉ Set.Ioi t)]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((hφright t).neg) ?_ ?_ <;>
      filter_upwards [self_mem_nhdsWithin] with s hs
    all_goals
      have hs' : t < s := Set.mem_Ioi.mp hs
      have hpt : ∀ x, (Set.Ioi s).indicator (fun _ => (1 : ℝ)) x ≤
            (max (x - t) 0 - max (x - s) 0) / (s - t) ∧
          (max (x - t) 0 - max (x - s) 0) / (s - t) ≤
            (Set.Ioi t).indicator (fun _ => (1 : ℝ)) x := by
        intro x
        by_cases hx : x ≤ t
        · have e1 : max (x - t) 0 = 0 := max_eq_right (sub_nonpos.mpr hx)
          have e2 : max (x - s) 0 = 0 :=
            max_eq_right (sub_nonpos.mpr (hx.trans hs'.le))
          rw [e1, e2]
          simp [Set.indicator_apply, hx.not_gt, (hx.trans_lt hs').not_gt]
        · have hx : t < x := lt_of_not_ge hx
          rcases le_or_gt x s with hxs | hxs
          · have e1 : max (x - t) 0 = x - t :=
              max_eq_left (sub_nonneg.mpr hx.le)
            have e2 : max (x - s) 0 = 0 := max_eq_right (sub_nonpos.mpr hxs)
            rw [e1, e2]
            simp only [Set.indicator_apply, Set.mem_Ioi, hxs.not_gt, hx,
              if_false, if_true, sub_zero]
            exact ⟨div_nonneg (sub_nonneg.mpr hx.le) (sub_pos.mpr hs').le,
              (div_le_iff₀ (sub_pos.mpr hs')).mpr (by linarith)⟩
          · have e1 : max (x - t) 0 = x - t :=
              max_eq_left (sub_nonneg.mpr hx.le)
            have e2 : max (x - s) 0 = x - s :=
              max_eq_left (sub_nonneg.mpr hxs.le)
            rw [e1, e2,
              show (x - t - (x - s)) / (s - t) = 1 by
                rw [div_eq_one_iff_eq (sub_pos.mpr hs').ne']; ring]
            simp [Set.indicator_apply, hxs, hs'.trans hxs]
      have hbound : φ s ≤ ∫ x, (max (x - t) 0 - max (x - s) 0) / (s - t) ∂μ ∧
          ∫ x, (max (x - t) 0 - max (x - s) 0) / (s - t) ∂μ ≤ φ t := by
        constructor
        · have hle := integral_mono
            ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi)
            (((hcall_int t).sub (hcall_int s)).div_const _)
            (fun x => (hpt x).1)
          rwa [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul,
            mul_one, hμrealIoi] at hle
        · have hle := integral_mono
            (((hcall_int t).sub (hcall_int s)).div_const _)
            ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi)
            (fun x => (hpt x).2)
          rwa [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul,
            mul_one, hμrealIoi] at hle
      have hslope : slope a.call t s =
          -∫ x, (max (x - t) 0 - max (x - s) 0) / (s - t) ∂μ := by
        rw [slope_def_field]
        show (∫ x, max (x - s) 0 ∂μ - ∫ x, max (x - t) 0 ∂μ) / (s - t) = _
        rw [← integral_sub (hcall_int s) (hcall_int t), ← integral_div,
          ← integral_neg]
        apply integral_congr_ae
        filter_upwards with x
        ring
      rw [hslope]
      linarith [hbound.1, hbound.2]
  have hderiv_put : ∀ t, HasDerivWithinAt a.put (m - φ t) (Set.Ioi t) t := by
    intro t
    have hupper : Tendsto (fun s => μ.real (Set.Iio s)) (𝓝[Set.Ioi t] t)
        (𝓝 (m - φ t)) := by
      have hpoint : ∀ x, ∀ᶠ s in 𝓝[Set.Ioi t] t,
          x ∈ Set.Iio s ↔ x ∈ Set.Iic t := by
        intro x
        rcases le_or_gt x t with hx | hx
        · filter_upwards [self_mem_nhdsWithin] with s hs
          exact iff_of_true (hx.trans_lt (Set.mem_Ioi.mp hs)) hx
        · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
            (eventually_lt_nhds hx)] with s hs
          exact iff_of_false (not_lt.mpr hs.le) (not_le.mpr hx)
      have h := slaw_real_tendsto a (S := fun s => Set.Iio s)
        (T := Set.Iic t) (l := 𝓝[Set.Ioi t] t)
        (fun _ => measurableSet_Iio) measurableSet_Iic hpoint
      have haμ : a.μ = μ := rfl
      rw [haμ, hμrealIic] at h
      exact h
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp : t ∉ Set.Ioi t)]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      hupper ?_ ?_ <;>
      filter_upwards [self_mem_nhdsWithin] with s hs
    all_goals
      have hs' : t < s := Set.mem_Ioi.mp hs
      have hpt : ∀ x, (Set.Iic t).indicator (fun _ => (1 : ℝ)) x ≤
            (max (s - x) 0 - max (t - x) 0) / (s - t) ∧
          (max (s - x) 0 - max (t - x) 0) / (s - t) ≤
            (Set.Iio s).indicator (fun _ => (1 : ℝ)) x := by
        intro x
        rcases le_or_gt x t with hx | hx
        · have e1 : max (s - x) 0 = s - x :=
            max_eq_left (sub_nonneg.mpr (hx.trans hs'.le))
          have e2 : max (t - x) 0 = t - x :=
            max_eq_left (sub_nonneg.mpr hx)
          rw [e1, e2,
            show (s - x - (t - x)) / (s - t) = 1 by
              rw [div_eq_one_iff_eq (sub_pos.mpr hs').ne']; ring]
          simp [Set.indicator_apply, hx, hx.trans_lt hs']
        · rcases lt_or_ge x s with hxs | hxs
          · have e1 : max (s - x) 0 = s - x :=
              max_eq_left (sub_nonneg.mpr hxs.le)
            have e2 : max (t - x) 0 = 0 :=
              max_eq_right (sub_nonpos.mpr hx.le)
            rw [e1, e2]
            simp only [Set.indicator_apply, Set.mem_Iic, Set.mem_Iio,
              hx.not_ge, hxs, if_false, if_true, sub_zero]
            exact ⟨div_nonneg (sub_nonneg.mpr hxs.le) (sub_pos.mpr hs').le,
              (div_le_iff₀ (sub_pos.mpr hs')).mpr (by linarith)⟩
          · have e1 : max (s - x) 0 = 0 :=
              max_eq_right (sub_nonpos.mpr hxs)
            have e2 : max (t - x) 0 = 0 :=
              max_eq_right (sub_nonpos.mpr (hs'.le.trans hxs))
            rw [e1, e2]
            have htx : t < x := hs'.trans_le hxs
            simp [Set.indicator_apply, not_lt_of_ge hxs, htx.not_ge]
      have hbound : m - φ t ≤
            ∫ x, (max (s - x) 0 - max (t - x) 0) / (s - t) ∂μ ∧
          ∫ x, (max (s - x) 0 - max (t - x) 0) / (s - t) ∂μ ≤
            μ.real (Set.Iio s) := by
        constructor
        · have hle := integral_mono
            ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
            (((hput_int s).sub (hput_int t)).div_const _)
            (fun x => (hpt x).1)
          rwa [integral_indicator_const _ measurableSet_Iic, smul_eq_mul,
            mul_one, hμrealIic] at hle
        · have hle := integral_mono
            (((hput_int s).sub (hput_int t)).div_const _)
            ((integrable_const (1 : ℝ)).indicator measurableSet_Iio)
            (fun x => (hpt x).2)
          rwa [integral_indicator_const _ measurableSet_Iio, smul_eq_mul,
            mul_one] at hle
      have hslope : slope a.put t s =
          ∫ x, (max (s - x) 0 - max (t - x) 0) / (s - t) ∂μ := by
        rw [slope_def_field]
        show (∫ x, max (s - x) 0 ∂μ - ∫ x, max (t - x) 0 ∂μ) / (s - t) = _
        rw [← integral_sub (hput_int s) (hput_int t), ← integral_div]
      rw [hslope]
      linarith [hbound.1, hbound.2]
  -- Dini constancy plus tail limits.
  have hcall_tendsto : Tendsto a.call atTop (𝓝 0) := by
    refine squeeze_zero (fun t => integral_nonneg fun x => le_max_right _ _)
      hcall_le ?_
    have hshift : Tendsto (fun t : ℝ => t + (-1)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_id
    exact (hcp.comp hshift).congr fun t => congrArg C (by ring)
  have hput_tendsto : Tendsto a.put atBot (𝓝 0) := by
    refine squeeze_zero (fun t => integral_nonneg fun x => le_max_right _ _)
      hput_le ?_
    have hshift : Tendsto (fun t : ℝ => t + 1) atBot atBot :=
      tendsto_atBot_add_const_right _ _ tendsto_id
    exact hpn.comp hshift
  have hcall_eq : a.call = C := by
    funext t
    have hconst : ∀ s, C s - a.call s = C t - a.call t := fun s =>
      slaw_eq_of_right_deriv_zero
        (hCcont.sub (PortLawAux.call_continuousAux a))
        (fun u => by
          have h1 := slaw_hasDerivWithinAt_C hconv hsec u
          have h2 := hderiv_call u
          simpa [hφdef] using h1.sub h2) s t
    have hlim : Tendsto (fun s => C s - a.call s) atTop (𝓝 0) := by
      simpa using hcp.sub hcall_tendsto
    have h0 : (0 : ℝ) = C t - a.call t :=
      tendsto_nhds_unique (hlim.congr hconst) tendsto_const_nhds
    linarith
  have hput_eq : a.put = P := by
    funext t
    have hput_cont : Continuous a.put := by
      have he : a.put = fun t => a.call t - (a.moment - a.mass * t) :=
        funext fun t => PortLawAux.put_eqAux a t
      rw [he]
      exact (PortLawAux.call_continuousAux a).sub
        (continuous_const.sub (continuous_const.mul continuous_id))
    have hderiv_P : ∀ u, HasDerivWithinAt P (m - φ u) (Set.Ioi u) u := by
      intro u
      rw [hPeq]
      have h1 := slaw_hasDerivWithinAt_C hconv hsec u
      have h2 : HasDerivWithinAt (fun t => M - m * t) (-m) (Set.Ioi u) u := by
        simpa using (((hasDerivAt_id u).const_mul m).const_sub M).hasDerivWithinAt
      convert h1.sub h2 using 1
      rw [hφdef]
      ring
    have hconst : ∀ s, P s - a.put s = P t - a.put t := fun s =>
      slaw_eq_of_right_deriv_zero (hPcont.sub hput_cont)
        (fun u => by
          have h1 := hderiv_P u
          have h2 := hderiv_put u
          simpa [hφdef] using h1.sub h2) s t
    have hlim : Tendsto (fun s => P s - a.put s) atBot (𝓝 0) := by
      simpa using hpn.sub hput_tendsto
    have h0 : (0 : ℝ) = P t - a.put t :=
      tendsto_nhds_unique (hlim.congr hconst) tendsto_const_nhds
    linarith
  have hmass : a.mass = m := by
    show μ.real Set.univ = m
    rw [Measure.real, hμuniv, ENNReal.toReal_ofReal hm]
  refine ⟨a, hcall_eq, hput_eq, hmass, ?_⟩
  have hparity := PortLawAux.parityAux a 0
  rw [hcall_eq, hput_eq, hmass] at hparity
  have hpar0 := hpar 0
  linarith

/- `ContinuousMul SLaw`: port of source `Slope/LawTail.lean` (quantile
part), `Slope/LawConv.lean` (`mass_mul`/`moment_mul`/`call_mul`),
`Slope/LawTopology.lean` (`eventually_Ici_lt`/`eventually_lt_Ioi`) and
`Slope/LawWasserstein.lean` (`qdist`, `qdist_lim`, `tendsto_mul`),
adapted to the seed: `quant`/`dev`/`qdist` are local private
definitions (not assumed exported by the seed), `call_int`/`call_lip`/
`call_nonneg` come from `PortLawAux.*Aux`, the secant bounds are the
elementary ones already used for `slaw_call_secant_left` above, and
the second-factor bound uses `call_mul'` (via a local `mul_comm` from
`Measure.conv_comm`) instead of a `CommSemiring SLaw` instance. -/

section SlawMulAux

open MeasureTheory Set

/-- Source `SLaw.quant` (`Slope/LawDefs.lean`), defined locally. -/
private def slawQuant (a : SLaw) (r : ℝ) : ℝ :=
  if 0 < r ∧ r < a.mass then sSup {t | r ≤ a.μ.real (Ici t)} else 0

/-- Source `SLaw.dev` (`Slope/LawDefs.lean`), defined locally. -/
private def slawDev (a : SLaw) (t : ℝ) : ℝ := ∫ x, |x - t| ∂a.μ

/-- Source `SLaw.qdist` (`Slope/LawWasserstein.lean`). -/
private def slawQdist (a b : SLaw) : ℝ :=
  ∫ r, |slawQuant a r - slawQuant b r|

private lemma slaw_measureReal_le_mass (a : SLaw) (S : Set ℝ) :
    a.μ.real S ≤ a.mass :=
  measureReal_mono (subset_univ S)

private lemma slaw_call_add_put (a : SLaw) (t : ℝ) :
    a.call t + a.put t = slawDev a t := by
  rw [SLaw.call, SLaw.put, slawDev,
    ← integral_add (PortLawAux.call_intAux a t) (PortLawAux.put_intAux a t)]
  congr 1
  funext x
  rcases le_total t x with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
      add_zero, abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
      zero_add, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]

private lemma slaw_tendsto_dev {ι : Type*} {l : Filter ι} {f : ι → SLaw}
    {a : SLaw} (h : Tendsto f l (𝓝 a)) (t : ℝ) :
    Tendsto (fun i ↦ slawDev (f i) t) l (𝓝 (slawDev a t)) := by
  simpa only [← slaw_call_add_put] using
    ((PortLawAux.tendsto_iffAux.mp h).1 t).add
      ((PortLawAux.tendsto_iffAux.mp h).2 t)

private lemma slaw_tendsto_call₂ {ι : Type*} {l : Filter ι} {f : ι → SLaw}
    {a : SLaw} {t : ℝ} (h : Tendsto f l (𝓝 a)) {g : ι → ℝ}
    (hg : Tendsto g l (𝓝 t)) :
    Tendsto (fun i ↦ (f i).call (g i)) l (𝓝 (a.call t)) := by
  apply ((PortLawAux.tendsto_iffAux.mp h).1 t).congr_dist
  simp only [Real.dist_eq]
  refine squeeze_zero (fun _ ↦ abs_nonneg _)
    (fun i ↦ PortLawAux.call_lipAux (f i) t (g i)) ?_
  simpa using (PortLawAux.tendsto_massAux h).mul
    ((tendsto_const_nhds (x := t)).sub hg).abs

/-! ### Convolution identities (source `Slope/LawConv.lean`) -/

private lemma slaw_ext {a b : SLaw} (h : a.μ = b.μ) : a = b := by
  cases a; cases b; cases h; rfl

private lemma slaw_mul_comm (a b : SLaw) : a * b = b * a :=
  slaw_ext (Measure.conv_comm a.μ b.μ)

private lemma slaw_μ_mul (a b : SLaw) : (a * b).μ = a.μ.conv b.μ := rfl

private lemma slaw_mass_mul (a b : SLaw) : (a * b).mass = a.mass * b.mass := by
  rw [SLaw.mass, slaw_μ_mul, Measure.conv, Measure.real,
    Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
    ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]
  rfl

private lemma slaw_prod_int (a b : SLaw) {f : ℝ → ℝ}
    (hf : Integrable f (a * b).μ) :
    Integrable (fun p : ℝ × ℝ ↦ f (p.1 + p.2)) (a.μ.prod b.μ) :=
  (integrable_map_measure (f := fun p : ℝ × ℝ ↦ p.1 + p.2) hf.1
    (by fun_prop)).mp hf

private lemma slaw_integral_mul (a b : SLaw) {f : ℝ → ℝ}
    (hf : Integrable f (a * b).μ) :
    ∫ z, f z ∂(a * b).μ = ∫ p : ℝ × ℝ, f (p.1 + p.2) ∂a.μ.prod b.μ :=
  integral_map (by fun_prop) hf.1

private lemma slaw_moment_mul (a b : SLaw) :
    (a * b).moment = a.moment * b.mass + a.mass * b.moment := by
  rw [SLaw.moment, slaw_integral_mul a b (a * b).integrable, integral_add
    (a.integrable.comp_fst _) (b.integrable.comp_snd _),
    integral_fun_fst (fun x ↦ x), integral_fun_snd (fun x ↦ x),
    mul_comm a.moment]
  rfl

private lemma slaw_integral_mul_iter (a b : SLaw) {f : ℝ → ℝ}
    (hf : Integrable f (a * b).μ) :
    ∫ z, f z ∂(a * b).μ = ∫ x, ∫ y, f (x + y) ∂b.μ ∂a.μ := by
  rw [slaw_integral_mul a b hf]
  exact integral_prod _ (slaw_prod_int a b hf)

private lemma slaw_call_mul (a b : SLaw) (t : ℝ) :
    (a * b).call t = ∫ x, b.call (t - x) ∂a.μ := by
  rw [SLaw.call, slaw_integral_mul_iter a b (PortLawAux.call_intAux (a * b) t)]
  simp only [SLaw.call, show ∀ x y, x + y - t = y - (t - x) by intros; ring]

private lemma slaw_call_mul' (a b : SLaw) (t : ℝ) :
    (a * b).call t = ∫ y, a.call (t - y) ∂b.μ := by
  rw [slaw_mul_comm a b, slaw_call_mul b a t]

private lemma slaw_call_mul_int (a b : SLaw) (t : ℝ) :
    Integrable (fun x ↦ b.call (t - x)) a.μ := by
  simpa only [SLaw.call, show ∀ x y, x + y - t = y - (t - x) by intros; ring]
    using (slaw_prod_int a b (PortLawAux.call_intAux (a * b) t)).integral_prod_left

/-! ### Upper tails and quantiles (source `Slope/LawTail.lean`) -/

private lemma slaw_Ici_antitone (a : SLaw) :
    Antitone (fun t ↦ a.μ.real (Ici t)) :=
  fun _ _ h ↦ measureReal_mono (Ici_subset_Ici.mpr h)

private lemma slaw_Ioi_le_Ici (a : SLaw) (t : ℝ) :
    a.μ.real (Ioi t) ≤ a.μ.real (Ici t) :=
  measureReal_mono Ioi_subset_Ici_self

private lemma slaw_Ici_le_Ioi (a : SLaw) {s t : ℝ} (h : s < t) :
    a.μ.real (Ici t) ≤ a.μ.real (Ioi s) :=
  measureReal_mono (Ici_subset_Ioi.mpr h)

private lemma slaw_Ici_left (a : SLaw) (t : ℝ) :
    Tendsto (fun s ↦ a.μ.real (Ici s)) (𝓝[<] t) (𝓝 (a.μ.real (Ici t))) := by
  apply slaw_real_tendsto a (fun _ ↦ measurableSet_Ici) measurableSet_Ici
  intro x
  rcases lt_or_ge x t with h | h
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (eventually_gt_nhds h)] with s hs
    exact iff_of_false hs.not_ge h.not_ge
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact iff_of_true (le_trans (le_of_lt hs) h) h

private lemma slaw_Ici_atTop (a : SLaw) :
    Tendsto (fun s ↦ a.μ.real (Ici s)) atTop (𝓝 0) := by
  rw [← measureReal_empty (μ := a.μ)]
  apply slaw_real_tendsto a (fun _ ↦ measurableSet_Ici) MeasurableSet.empty
  intro x
  filter_upwards [eventually_gt_atTop x] with t ht
  exact iff_of_false ht.not_ge (notMem_empty _)

private lemma slaw_Ioi_atBot (a : SLaw) :
    Tendsto (fun s ↦ a.μ.real (Ioi s)) atBot (𝓝 a.mass) := by
  apply slaw_real_tendsto a (fun _ ↦ measurableSet_Ioi) MeasurableSet.univ
  intro x
  filter_upwards [eventually_lt_atBot x] with t ht
  exact iff_of_true ht (mem_univ _)

private lemma slaw_Ici_atBot (a : SLaw) :
    Tendsto (fun s ↦ a.μ.real (Ici s)) atBot (𝓝 a.mass) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (slaw_Ioi_atBot a)
    tendsto_const_nhds (slaw_Ioi_le_Ici a)
    (fun _ ↦ slaw_measureReal_le_mass a _)

private lemma slaw_le_quant_iff (a : SLaw) {r t : ℝ}
    (hr : r ∈ Ioo 0 a.mass) :
    t ≤ slawQuant a r ↔ r ≤ a.μ.real (Ici t) := by
  unfold slawQuant
  rw [ite_eq_left (mem_Ioo.mp hr)]
  let S := {t | r ≤ a.μ.real (Ici t)}
  have hne : S.Nonempty := by
    obtain ⟨t, h⟩ := ((slaw_Ici_atBot a).eventually
      (eventually_gt_nhds hr.2)).exists
    exact ⟨t, h.le⟩
  have hb : BddAbove S := by
    obtain ⟨t, h⟩ := ((slaw_Ici_atTop a).eventually
      (eventually_lt_nhds hr.1)).exists
    exact ⟨t, fun _ hs ↦ le_of_not_ge fun h' ↦
      h.not_ge (le_trans hs (slaw_Ici_antitone a h'))⟩
  refine ⟨fun ht ↦ ?_, fun ht ↦ le_csSup hb ht⟩
  apply ge_of_tendsto (slaw_Ici_left a t)
  filter_upwards [self_mem_nhdsWithin] with s hs
  obtain ⟨u, hu, hsu⟩ := exists_lt_of_lt_csSup hne (lt_of_lt_of_le hs ht)
  exact le_trans hu (slaw_Ici_antitone a hsu.le)

private lemma slaw_quant_lt_iff (a : SLaw) {r t : ℝ}
    (hr : r ∈ Ioo 0 a.mass) :
    slawQuant a r < t ↔ a.μ.real (Ici t) < r := by
  rw [← not_le, slaw_le_quant_iff a hr, not_le]

private lemma slaw_quant_antitone (a : SLaw) :
    AntitoneOn (slawQuant a) (Ioo 0 a.mass) :=
  fun _ hr _ hs hrs ↦ (slaw_le_quant_iff a hr).mpr
    (hrs.trans ((slaw_le_quant_iff a hs).mp le_rfl))

private lemma slaw_quant_of_notMem (a : SLaw) {r : ℝ}
    (hr : r ∉ Ioo 0 a.mass) : slawQuant a r = 0 := by
  unfold slawQuant
  exact ite_eq_right (mt mem_Ioo.mpr hr)

private lemma slaw_quant_measurable (a : SLaw) : Measurable (slawQuant a) := by
  apply measurable_of_restrict_of_restrict_compl (s := Ioo 0 a.mass)
    measurableSet_Ioo
  · exact Antitone.measurable
      (fun x y ↦ slaw_quant_antitone a x.property y.property)
  · rw [show (Ioo 0 a.mass)ᶜ.domRestrict (slawQuant a) = (fun _ ↦ 0)
        from funext fun x ↦ slaw_quant_of_notMem a x.property]
    exact measurable_const

private lemma slaw_map_quant (a : SLaw) :
    (volume.restrict (Ioo 0 a.mass)).map (slawQuant a) = a.μ := by
  apply Measure.ext_of_Ici
  intro t
  rw [Measure.map_apply (slaw_quant_measurable a) measurableSet_Ici,
    Measure.restrict_apply ((slaw_quant_measurable a) measurableSet_Ici)]
  calc
    _ = volume (Ioc 0 (a.μ.real (Ici t))) := by
      apply measure_congr
      filter_upwards [Ioo_ae_eq_Ioc (μ := volume) (a := 0) (b := a.mass)]
        with r hr
      simp only [mem_inter_iff, mem_preimage, mem_Ici]
      refine ⟨fun h ↦ ⟨h.2.1, (slaw_le_quant_iff a h.2).mp h.1⟩,
        fun h ↦ ?_⟩
      have hr' : r ∈ Ioo 0 a.mass :=
        hr.mpr ⟨h.1, h.2.trans (slaw_measureReal_le_mass a _)⟩
      exact ⟨(slaw_le_quant_iff a hr').mpr h.2, hr'⟩
    _ = _ := by rw [Real.volume_Ioc, sub_zero, ofReal_measureReal]

private lemma slaw_integral_quant (a : SLaw) {f : ℝ → ℝ}
    (hf : Integrable f a.μ) :
    (∫ r in Ioo 0 a.mass, f (slawQuant a r)) = ∫ x, f x ∂a.μ := by
  rw [← integral_map (slaw_quant_measurable a).aemeasurable _,
    slaw_map_quant a]
  rw [slaw_map_quant a]; exact hf.1

private lemma slaw_integrable_quant (a : SLaw) {f : ℝ → ℝ}
    (hf : Integrable f a.μ) :
    Integrable (fun r ↦ f (slawQuant a r))
      (volume.restrict (Ioo 0 a.mass)) := by
  rw [← slaw_map_quant a] at hf
  exact (integrable_map_measure hf.1
    (slaw_quant_measurable a).aemeasurable).mp hf

private lemma slaw_quant_int (a : SLaw) : Integrable (slawQuant a) volume := by
  have h : (Ioo 0 a.mass).indicator (slawQuant a) = slawQuant a := by
    funext r
    by_cases hr : r ∈ Ioo 0 a.mass
    · exact indicator_of_mem hr _
    · rw [indicator_of_notMem hr, slaw_quant_of_notMem a hr]
  rw [← h]
  exact (integrable_indicator_iff measurableSet_Ioo).mpr
    (slaw_integrable_quant a a.integrable)

private lemma slaw_integral_quant_full (a : SLaw) {f : ℝ → ℝ}
    (hf : Integrable f a.μ) (h0 : f 0 = 0) :
    (∫ r, f (slawQuant a r)) = ∫ x, f x ∂a.μ := by
  rw [← slaw_integral_quant a hf]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro r hr; rw [slaw_quant_of_notMem a hr, h0]

private lemma slaw_integral_abs_quant_eq (a : SLaw) :
    (∫ r, |slawQuant a r|) = slawDev a 0 := by
  rw [slaw_integral_quant_full a a.integrable.abs (by simp)]
  simp [slawDev]

private lemma slaw_qdist_int (a b : SLaw) :
    Integrable (fun r ↦ |slawQuant a r - slawQuant b r|) volume :=
  ((slaw_quant_int a).sub (slaw_quant_int b)).abs

/-! ### Lipschitz bounds via `qdist` (source `Slope/LawWasserstein.lean`) -/

private lemma slaw_integral_quant_center (a : SLaw) {φ : ℝ → ℝ}
    (hφ : Integrable φ a.μ) :
    (∫ r, φ (slawQuant a r) - φ 0) =
      (∫ x, φ x ∂a.μ) - a.mass * φ 0 := by
  rw [SLaw.mass, ← smul_eq_mul, ← integral_const,
    ← integral_sub hφ (integrable_const _)]
  simpa only [Pi.sub_apply] using
    slaw_integral_quant_full a (f := φ - fun _ => φ 0)
      (hφ.sub (integrable_const (φ 0))) (by simp)

private lemma slaw_integrable_quant_full (a : SLaw) {φ : ℝ → ℝ}
    (hφ : Integrable φ a.μ) (h0 : φ 0 = 0) :
    Integrable (fun r ↦ φ (slawQuant a r)) volume := by
  have h := (integrable_indicator_iff measurableSet_Ioo).mpr
    (slaw_integrable_quant a hφ)
  refine h.congr (.of_forall fun r ↦ ?_)
  by_cases hr : r ∈ Ioo 0 a.mass
  · exact indicator_of_mem hr _
  · dsimp only
    rw [indicator_of_notMem hr, slaw_quant_of_notMem a hr, h0]

private lemma slaw_integrable_quant_center (a : SLaw) {φ : ℝ → ℝ}
    (hφ : Integrable φ a.μ) :
    Integrable (fun r ↦ φ (slawQuant a r) - φ 0) volume := by
  simpa only [Pi.sub_apply] using
    slaw_integrable_quant_full a (φ := φ - fun _ => φ 0)
      (hφ.sub (integrable_const (φ 0))) (by simp)

private lemma slaw_lipschitz_qdist_center (a b : SLaw) {φ : ℝ → ℝ} {K : ℝ}
    (h : ∀ x y, |φ x - φ y| ≤ K * |x - y|)
    (ha : Integrable φ a.μ) (hb : Integrable φ b.μ) :
    |((∫ x, φ x ∂a.μ) - a.mass * φ 0) -
        ((∫ x, φ x ∂b.μ) - b.mass * φ 0)| ≤ K * slawQdist a b := by
  unfold slawQdist
  rw [← slaw_integral_quant_center a ha, ← slaw_integral_quant_center b hb,
    ← integral_sub (slaw_integrable_quant_center a ha)
      (slaw_integrable_quant_center b hb),
    ← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  refine integral_mono
    ((slaw_integrable_quant_center a ha).sub
      (slaw_integrable_quant_center b hb)).abs
    ((slaw_qdist_int a b).const_mul K) ?_
  intro r; simpa using h (slawQuant a r) (slawQuant b r)

private lemma slaw_lipschitz_qdist (a b : SLaw) {φ : ℝ → ℝ} {K : ℝ}
    (h : ∀ x y, |φ x - φ y| ≤ K * |x - y|)
    (ha : Integrable φ a.μ) (hb : Integrable φ b.μ) :
    |(∫ x, φ x ∂a.μ) - (∫ x, φ x ∂b.μ)| ≤
      K * slawQdist a b + |a.mass - b.mass| * |φ 0| := by
  rw [← abs_mul]
  apply (abs_sub_le _ ((∫ x, φ x ∂b.μ) + (a.mass - b.mass) * φ 0) _).trans
  rw [add_sub_cancel_left]
  refine add_le_add ?_ le_rfl
  exact le_trans (le_of_eq (congrArg abs (by ring)))
    (slaw_lipschitz_qdist_center a b h ha hb)

/-- Source `SLaw.call_mul_qdist`, as an integral bound so that it
applies to both `slaw_call_mul` and `slaw_call_mul'`. -/
private lemma slaw_integral_call_sub_le (a b c : SLaw) (t : ℝ) :
    |(∫ x, c.call (t - x) ∂a.μ) - (∫ x, c.call (t - x) ∂b.μ)| ≤
      c.mass * slawQdist a b + |a.mass - b.mass| * c.call t := by
  have h : ∀ x y, |c.call (t - x) - c.call (t - y)| ≤ c.mass * |x - y| := by
    intro x y
    exact (PortLawAux.call_lipAux c _ _).trans_eq
      (by rw [sub_sub_sub_cancel_left, abs_sub_comm])
  simpa only [sub_zero, abs_of_nonneg (PortLawAux.call_nonnegAux c t)]
    using slaw_lipschitz_qdist a b h (slaw_call_mul_int a c t)
      (slaw_call_mul_int b c t)

/-! ### Secant bounds and tail convergence along the topology
(source `Slope/LawTopology.lean`) -/

private lemma slaw_call_secant (a : SLaw) {s t : ℝ} (hst : s < t) :
    a.μ.real (Set.Ici t) ≤ (a.call s - a.call t) / (t - s) ∧
      (a.call s - a.call t) / (t - s) ≤ a.μ.real (Set.Ioi s) := by
  have hpos : (0 : ℝ) < t - s := sub_pos.mpr hst
  have hsec : (a.call s - a.call t) / (t - s) =
      ∫ x, (max (x - s) 0 - max (x - t) 0) / (t - s) ∂a.μ := by
    rw [SLaw.call, SLaw.call,
      ← integral_sub (PortLawAux.call_intAux a s)
        (PortLawAux.call_intAux a t),
      ← integral_div]
  have hpt : ∀ x : ℝ,
      (Set.Ici t).indicator (fun _ ↦ (1 : ℝ)) x ≤
          (max (x - s) 0 - max (x - t) 0) / (t - s) ∧
        (max (x - s) 0 - max (x - t) 0) / (t - s) ≤
          (Set.Ioi s).indicator (fun _ ↦ (1 : ℝ)) x := by
    intro x
    by_cases hx : x ≤ s
    · have e1 : max (x - s) 0 = 0 := max_eq_right (sub_nonpos.mpr hx)
      have e2 : max (x - t) 0 = 0 :=
        max_eq_right (sub_nonpos.mpr (hx.trans hst.le))
      rw [e1, e2]
      simp [Set.indicator_apply, hx.not_gt, (hx.trans_lt hst).not_ge]
    · have hx : s < x := lt_of_not_ge hx
      rcases lt_or_ge x t with hxt | hxt
      · have e1 : max (x - s) 0 = x - s :=
          max_eq_left (sub_nonneg.mpr hx.le)
        have e2 : max (x - t) 0 = 0 := max_eq_right (sub_nonpos.mpr hxt.le)
        rw [e1, e2]
        simp only [Set.indicator_apply, Set.mem_Ici, Set.mem_Ioi, hxt.not_ge,
          hx, if_false, if_true, sub_zero]
        exact ⟨div_nonneg (sub_nonneg.mpr hx.le) hpos.le,
          (div_le_iff₀ hpos).mpr (by linarith)⟩
      · have e1 : max (x - s) 0 = x - s :=
          max_eq_left (sub_nonneg.mpr (hst.le.trans hxt))
        have e2 : max (x - t) 0 = x - t :=
          max_eq_left (sub_nonneg.mpr hxt)
        rw [e1, e2]
        have e3 : (x - s - (x - t)) / (t - s) = 1 := by
          rw [div_eq_one_iff_eq hpos.ne']
          ring
        rw [e3]
        simp [Set.indicator_apply, hxt, lt_of_lt_of_le hst hxt]
  have hint : Integrable
      (fun x ↦ (max (x - s) 0 - max (x - t) 0) / (t - s)) a.μ :=
    ((PortLawAux.call_intAux a s).sub (PortLawAux.call_intAux a t)).div_const _
  constructor
  · rw [hsec]
    have hle := integral_mono
      ((integrable_const (1 : ℝ)).indicator measurableSet_Ici) hint
      (fun x ↦ (hpt x).1)
    rwa [integral_indicator_const _ measurableSet_Ici, smul_eq_mul,
      mul_one] at hle
  · rw [hsec]
    have hle := integral_mono hint
      ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi)
      (fun x ↦ (hpt x).2)
    rwa [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul,
      mul_one] at hle

private lemma slaw_Ioi_right (a : SLaw) (t : ℝ) :
    Tendsto (fun s ↦ a.μ.real (Ioi s)) (𝓝[>] t) (𝓝 (a.μ.real (Ioi t))) := by
  apply slaw_real_tendsto a (fun _ ↦ measurableSet_Ioi) measurableSet_Ioi
  intro x
  rcases lt_or_ge t x with h | h
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds h)] with s hs
    exact iff_of_true hs h
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact iff_of_false (lt_of_le_of_lt h hs).not_gt h.not_gt

private lemma slaw_Ici_right (a : SLaw) (t : ℝ) :
    Tendsto (fun s ↦ a.μ.real (Ici s)) (𝓝[>] t) (𝓝 (a.μ.real (Ioi t))) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (slaw_Ioi_right a t)
    tendsto_const_nhds (.of_forall (slaw_Ioi_le_Ici a))
    (by filter_upwards [self_mem_nhdsWithin] with s hs
        exact slaw_Ici_le_Ioi a hs)

private lemma slaw_call_secant_right (a : SLaw) (t : ℝ) :
    Tendsto (fun s ↦ (a.call t - a.call s) / (s - t)) (𝓝[>] t)
      (𝓝 (a.μ.real (Ioi t))) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (slaw_Ici_right a t)
    tendsto_const_nhds
    (by filter_upwards [self_mem_nhdsWithin] with s hs
        exact (slaw_call_secant a hs).1)
    (by filter_upwards [self_mem_nhdsWithin] with s hs
        exact (slaw_call_secant a hs).2)

private lemma slaw_eventually_Ici_lt {ι : Type*} {l : Filter ι}
    {f : ι → SLaw} {a : SLaw} {t : ℝ} (h : Tendsto f l (𝓝 a))
    {g : ι → ℝ} (hg : Tendsto g l (𝓝 t)) {r : ℝ}
    (hr : a.μ.real (Ici t) < r) :
    ∀ᶠ i in l, (f i).μ.real (Ici (g i)) < r := by
  obtain ⟨s, hsr, hst⟩ := (((slaw_call_secant_left a t).eventually
    (eventually_lt_nhds hr)).and eventually_mem_nhdsWithin).exists
  have hst' : s < t := hst
  have hsec := (((PortLawAux.tendsto_iffAux.mp h).1 s).sub
    (slaw_tendsto_call₂ h hg)).div (hg.sub_const s) (sub_pos.mpr hst').ne'
  filter_upwards [hsec.eventually (eventually_lt_nhds hsr),
    hg.eventually (eventually_gt_nhds hst')] with i hi hi'
  exact (slaw_call_secant (f i) hi').1.trans_lt hi

private lemma slaw_eventually_lt_Ioi {ι : Type*} {l : Filter ι}
    {f : ι → SLaw} {a : SLaw} {t : ℝ} (h : Tendsto f l (𝓝 a))
    {g : ι → ℝ} (hg : Tendsto g l (𝓝 t)) {r : ℝ}
    (hr : r < a.μ.real (Ioi t)) :
    ∀ᶠ i in l, r < (f i).μ.real (Ioi (g i)) := by
  obtain ⟨s, hsr, hts⟩ := (((slaw_call_secant_right a t).eventually
    (eventually_gt_nhds hr)).and eventually_mem_nhdsWithin).exists
  have hts' : t < s := hts
  have hsec := ((slaw_tendsto_call₂ h hg).sub
    ((PortLawAux.tendsto_iffAux.mp h).1 s)).div (hg.const_sub s)
    (sub_pos.mpr hts').ne'
  filter_upwards [hsec.eventually (eventually_gt_nhds hsr),
    hg.eventually (eventually_lt_nhds hts')] with i hi hi'
  exact hi.trans_le (slaw_call_secant (f i) hi').2

/-! ### Quantile convergence and `qdist_lim`
(source `Slope/LawWasserstein.lean`) -/

private lemma slaw_quant_tendsto {ι : Type*} {l : Filter ι} {f : ι → SLaw}
    {a : SLaw} (h : Tendsto f l (𝓝 a)) {r : ℝ}
    (hr : r ≠ a.mass) (hrq : ∀ q : ℚ, r ≠ a.μ.real (Ici (q : ℝ))) :
    Tendsto (fun i ↦ slawQuant (f i) r) l (𝓝 (slawQuant a r)) := by
  rcases le_or_gt r 0 with hr0 | hr0
  · apply tendsto_const_nhds.congr
    intro i
    exact (slaw_quant_of_notMem a (fun he ↦ hr0.not_gt he.1)).trans
      (slaw_quant_of_notMem (f i) (fun he ↦ hr0.not_gt he.1)).symm
  rcases hr.lt_or_gt with hr' | hr'
  · have hra : r ∈ Ioo 0 a.mass := ⟨hr0, hr'⟩
    have hrf : ∀ᶠ i in l, r ∈ Ioo 0 (f i).mass := by
      filter_upwards [(PortLawAux.tendsto_massAux h).eventually
        (eventually_gt_nhds hr')] with i hi
      exact ⟨hr0, hi⟩
    apply tendsto_order.mpr
    constructor
    · intro x hx
      obtain ⟨q, hxq, hq⟩ := exists_rat_btwn hx
      have hlt := ((slaw_le_quant_iff a hra).mp hq.le).lt_of_ne (hrq q)
      obtain ⟨y, hxy, hyq⟩ := exists_between hxq
      have hy := hlt.trans_le (slaw_Ici_le_Ioi a hyq)
      filter_upwards [hrf,
        slaw_eventually_lt_Ioi h tendsto_const_nhds hy] with i hi hi'
      exact hxy.trans_le ((slaw_le_quant_iff (f i) hi).mpr
        (hi'.le.trans (slaw_Ioi_le_Ici (f i) y)))
    · intro x hx
      have hx' := (slaw_quant_lt_iff a hra).mp hx
      filter_upwards [hrf,
        slaw_eventually_Ici_lt h tendsto_const_nhds hx'] with i hi hi'
      exact (slaw_quant_lt_iff (f i) hi).mpr hi'
  · apply tendsto_const_nhds.congr'
    filter_upwards [(PortLawAux.tendsto_massAux h).eventually
      (eventually_lt_nhds hr')] with i hi
    exact (slaw_quant_of_notMem a (fun he ↦ hr'.not_gt he.2)).trans
      (slaw_quant_of_notMem (f i) (fun he ↦ hi.not_gt he.2)).symm

private lemma slaw_ae_quant_tendsto {ι : Type*} {l : Filter ι}
    {f : ι → SLaw} {a : SLaw} (h : Tendsto f l (𝓝 a)) :
    ∀ᵐ r ∂volume, Tendsto (fun i ↦ slawQuant (f i) r) l
      (𝓝 (slawQuant a r)) := by
  have hne (x : ℝ) : ∀ᵐ r ∂volume, r ≠ x := by simp [ae_iff]
  filter_upwards [hne a.mass,
    ae_all_iff.mpr (fun q : ℚ ↦ hne (a.μ.real (Ici (q : ℝ))))]
    with r hr hrq
  exact slaw_quant_tendsto h hr hrq

/-- Source `SLaw.tendsto_of_dense_antitone` (`Slope/LawTopology.lean`):
pointwise convergence of antitone functions on a dense set, with
continuous limit, gives convergence everywhere. -/
private lemma slaw_tendsto_of_dense_antitone {ι : Type*} {l : Filter ι}
    {g : ι → ℝ → ℝ} {G : ℝ → ℝ} {s : Set ℝ} {t : ℝ}
    (hg : ∀ i, Antitone (g i)) (hs : Dense s)
    (ht : ContinuousAt G t)
    (h : ∀ r ∈ s, Tendsto (fun i ↦ g i r) l (𝓝 (G r))) :
    Tendsto (fun i ↦ g i t) l (𝓝 (G t)) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨U, hU, ho, htU⟩ := mem_nhds_iff.mp
      (ht.eventually (eventually_gt_nhds hb))
    obtain ⟨x, hxS, hxU, hx⟩ := hs.exists_mem_open
      (ho.inter (isOpen_Ioi (a := t)))
      (((frequently_gt_nhds t).and_eventually
        (ho.eventually_mem htU)).mono
        (fun _ hx ↦ ⟨hx.2, hx.1⟩) |>.exists)
    filter_upwards [(h x hxS).eventually (eventually_gt_nhds (hU hxU))]
      with i hi
    exact hi.trans_le (hg i (le_of_lt hx))
  · intro b hb
    obtain ⟨U, hU, ho, htU⟩ := mem_nhds_iff.mp
      (ht.eventually (eventually_lt_nhds hb))
    obtain ⟨x, hxS, hxU, hx⟩ := hs.exists_mem_open
      (ho.inter (isOpen_Iio (a := t)))
      (((frequently_lt_nhds t).and_eventually
        (ho.eventually_mem htU)).mono
        (fun _ hx ↦ ⟨hx.2, hx.1⟩) |>.exists)
    filter_upwards [(h x hxS).eventually (eventually_lt_nhds (hU hxU))]
      with i hi
    exact (hg i (le_of_lt hx)).trans_lt hi

/-- Source `SLaw.tendsto_of_dense` (`Slope/LawTopology.lean`). -/
private lemma slaw_tendsto_of_dense {ι : Type*} {l : Filter ι}
    {f : ι → SLaw} {a : SLaw} {s : Set ℝ} (hs : Dense s)
    (hc : ∀ r ∈ s, Tendsto (fun i ↦ (f i).call r) l (𝓝 (a.call r)))
    (hp : ∀ r ∈ s, Tendsto (fun i ↦ (f i).put r) l (𝓝 (a.put r))) :
    Tendsto f l (𝓝 a) := by
  have hput_cont : Continuous a.put := by
    have he : a.put = fun t => a.call t - (a.moment - a.mass * t) :=
      funext fun t => PortLawAux.put_eqAux a t
    rw [he]
    exact (PortLawAux.call_continuousAux a).sub
      (continuous_const.sub (continuous_const.mul continuous_id))
  refine PortLawAux.tendsto_iffAux.mpr ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · exact slaw_tendsto_of_dense_antitone
      (fun i ↦ PortLawAux.call_antitoneAux (f i)) hs
      (PortLawAux.call_continuousAux a).continuousAt hc
  · have H := slaw_tendsto_of_dense_antitone
      (g := fun i x ↦ -(f i).put x) (G := fun x ↦ -a.put x)
      (fun i _ _ h ↦ neg_le_neg ((PortLawAux.put_monotoneAux (f i)) h)) hs
      (hput_cont.neg.continuousAt (x := t)) (fun r hr ↦ (hp r hr).neg)
    simpa using H.neg

/-- Source `SLaw.isEmbedding_rat` (`Slope/LawTopology.lean`): the seed
topology is second countable, via rational strikes.  This supplies the
`IsCountablyGenerated (𝓝 a)` instance dominated convergence needs,
which the seed topology (induced from all real strikes) does not
synthesize directly. -/
private lemma slaw_isEmbedding_rat :
    IsEmbedding (fun a : SLaw ↦ fun q : ℚ ↦ (a.call q, a.put q)) := by
  let F := fun a : SLaw ↦ fun q : ℚ ↦ (a.call q, a.put q)
  change IsEmbedding F
  constructor
  · rw [isInducing_iff_nhds]
    intro a
    apply le_antisymm
    · exact map_le_iff_le_comap.mp (show Tendsto F (𝓝 a) _ from
        tendsto_pi_nhds.mpr fun q ↦
          ((PortLawAux.tendsto_iffAux.mp tendsto_id).1 q).prodMk_nhds
            ((PortLawAux.tendsto_iffAux.mp tendsto_id).2 q))
    · rw [← tendsto_id']
      have h : Tendsto F (comap F (𝓝 (F a))) (𝓝 (F a)) := tendsto_comap
      apply slaw_tendsto_of_dense Rat.denseRange_cast
      · rintro _ ⟨q, rfl⟩; exact ((tendsto_pi_nhds.mp h q).fst_nhds : _)
      · rintro _ ⟨q, rfl⟩; exact ((tendsto_pi_nhds.mp h q).snd_nhds : _)
  · intro a b h
    apply slaw_call_ext
    exact congrFun (Rat.denseRange_cast.equalizer
      (PortLawAux.call_continuousAux a) (PortLawAux.call_continuousAux b)
      (funext (fun q ↦ congrArg Prod.fst (congrFun h q))))

private lemma slaw_qdist_lim (a : SLaw) :
    Tendsto (fun b ↦ slawQdist b a) (𝓝 a) (𝓝 0) := by
  haveI : SecondCountableTopology SLaw :=
    slaw_isEmbedding_rat.secondCountableTopology
  have h₁ := slaw_tendsto_dev (a := a) tendsto_id 0
  have h₂ : Tendsto
      (fun b : SLaw ↦ ∫ r, |slawQuant b r| - |slawQuant b r - slawQuant a r|)
      (𝓝 a) (𝓝 (∫ r, |slawQuant a r|)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun r ↦ |slawQuant a r|)
      (.of_forall fun b ↦ ((slaw_quant_int b).abs.sub
        (slaw_qdist_int b a)).1) _ (slaw_quant_int a).abs
    · filter_upwards [slaw_ae_quant_tendsto (a := a) tendsto_id] with r hr
      simpa using hr.abs.sub (hr.sub_const (slawQuant a r)).abs
    · filter_upwards with b
      filter_upwards with r
      rw [Real.norm_eq_abs]
      exact (abs_abs_sub_abs_le_abs_sub (slawQuant b r)
        (slawQuant b r - slawQuant a r)).trans_eq
        (congrArg abs (sub_sub_cancel (slawQuant b r) (slawQuant a r)))
  rw [slaw_integral_abs_quant_eq] at h₂
  rw [← sub_self (slawDev a 0)]
  refine (h₁.sub h₂).congr fun b ↦ ?_
  rw [integral_sub (slaw_quant_int b).abs (slaw_qdist_int b a),
    slaw_integral_abs_quant_eq, id_eq, sub_sub_cancel]
  rfl

private lemma slaw_tendsto_qdist {ι : Type*} {l : Filter ι} {f : ι → SLaw}
    {a : SLaw} (h : Tendsto f l (𝓝 a)) :
    Tendsto (fun i ↦ slawQdist (f i) a) l (𝓝 0) :=
  (slaw_qdist_lim a).comp h

/-! ### Continuity of convolution (source `SLaw.tendsto_mul`) -/

private lemma slaw_tendsto_mul {ι : Type*} {l : Filter ι} {f g : ι → SLaw}
    {a b : SLaw} (h : Tendsto f l (𝓝 a)) (k : Tendsto g l (𝓝 b)) :
    Tendsto (fun i ↦ f i * g i) l (𝓝 (a * b)) := by
  apply PortLawAux.tendsto_of_callAux
  · simpa only [slaw_mass_mul] using
      (PortLawAux.tendsto_massAux h).mul (PortLawAux.tendsto_massAux k)
  · simpa only [slaw_moment_mul] using
      ((PortLawAux.tendsto_momentAux h).mul
        (PortLawAux.tendsto_massAux k)).add
        ((PortLawAux.tendsto_massAux h).mul
          (PortLawAux.tendsto_momentAux k))
  intro t
  have h₂ : Tendsto (fun i ↦ (a * g i).call t) l (𝓝 ((a * b).call t)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq]
    refine squeeze_zero (g := fun i ↦ a.mass * slawQdist (g i) b +
        |(g i).mass - b.mass| * a.call t) (fun _ ↦ abs_nonneg _) (fun i ↦ ?_) ?_
    · rw [slaw_call_mul' a (g i) t, slaw_call_mul' a b t]
      exact slaw_integral_call_sub_le (g i) b a t
    · simpa using ((slaw_tendsto_qdist k).const_mul a.mass).add
        (((PortLawAux.tendsto_massAux k).sub_const b.mass).abs.mul_const
          (a.call t))
  apply h₂.congr_dist
  refine squeeze_zero (g := fun i ↦ (g i).mass * slawQdist (f i) a +
      |(f i).mass - a.mass| * (g i).call t) (fun _ ↦ dist_nonneg) (fun i ↦ ?_) ?_
  · refine (show dist _ _ = |(f i * g i).call t - (a * g i).call t| by
        rw [dist_comm, Real.dist_eq]).trans_le ?_
    rw [slaw_call_mul (f i) (g i) t, slaw_call_mul a (g i) t]
    exact slaw_integral_call_sub_le (f i) a (g i) t
  · simpa using ((PortLawAux.tendsto_massAux k).mul
        (slaw_tendsto_qdist h)).add
        (((PortLawAux.tendsto_massAux h).sub_const a.mass).abs.mul
          ((PortLawAux.tendsto_iffAux.mp k).1 t))

end SlawMulAux

instance : ContinuousMul SLaw where
  continuous_mul := continuous_iff_continuousAt.mpr fun _ ↦
    slaw_tendsto_mul (continuous_fst.tendsto _) (continuous_snd.tendsto _)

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

/-! ## Tilt stability (source: `Slope/Tilt.lean`)

`Deg.FullOn.tilt` and `Deg.FullOn.continuous_slope_tilt` are proved
here from the source proofs, using the AR/Sha flag facts
`pair_supermod`, `pair_comm`, `ind_bot/inf/sup`,
`abs_pair_sub_left`, `size_sq_ind`, `size_nonneg`, `continuous_pair`,
`continuous_ind` (all opened from `HeckeWeil.AR`/`ShaFiniteness`
above; `ind_top`/`pair_anchor`/`pair_dil_left` from the same layer
are already used below) plus `Deg.deg_tilt` from the seed.
`continuous_slope_tilt` additionally consumes
`FullOn.call/mass/moment` below at `L := C.Cut` (instances from
`[C.Length]`), exactly as the source consumes `Slope.lean`. -/

private lemma continuous_pair_apply_aux {C : Sheet} [C.Length] [C.Complete]
    {U : C.Cut}
    {L : Type*} [TopologicalSpace L] {f g : L → U.Flag} (hf : Continuous f)
    (hg : Continuous g) : Continuous (fun u ↦ pair (f u) (g u)) := by
  -- Run 51655245429: the one-line term
  -- `AR.continuous_pair.comp (hf.prodMk hg)` timed out at `whnf`
  -- (merged line 13026), cascading into kernel "unknown constant"
  -- errors at the two declarations using this lemma (merged lines
  -- 13068, 13239).  The unifier had to determine the flag type of
  -- `continuous_pair` through the `Continuous.comp` application
  -- against the goal, unfolding the `Flag` definition.  Pin every
  -- step with a type annotation instead, so the flag type is read
  -- off the annotation directly and no `Flag` unfolding is needed;
  -- the final `show` only unfolds `Function.comp` and beta-reduces.
  have hpair : Continuous (fun p : U.Flag × U.Flag ↦ pair p.1 p.2) :=
    Conjectures.Bsd.SeedC03.HeckeWeil.AR.continuous_pair
  have hfg : Continuous (fun u ↦ (f u, g u)) := hf.prodMk hg
  show Continuous ((fun p : U.Flag × U.Flag ↦ pair p.1 p.2) ∘
    (fun u ↦ (f u, g u)))
  exact hpair.comp hfg

private lemma size_indic_bound_aux {C : Sheet} [C.Length] [C.Complete]
    {U X : C.Cut} : size (indic (U.bound X)) ≤ Real.sqrt (len U) := by
  -- `size_sq_ind` is about `len` on `Set.Iic U`, not on `C.Cut`:
  -- its RHS `len (U.bound X)` carries a different `ValLat` instance
  -- from `len (U.bound X).val`, so `rw [← size_sq_ind]` cannot find
  -- its pattern `len ?U` in the goal even after rewriting the goal
  -- to `√(len (U.bound X))` (run 51655245429, merged line 13040),
  -- although the two `len`s are definitionally equal.  State the
  -- squared identity with the `C.Cut` `len` in a type annotation
  -- instead: elaborating `size_sq_ind _` against the annotation
  -- only needs that definitional equality (the same one the old
  -- `rfl` proof checked), and the subsequent rewrite then matches
  -- `len (U.bound X).val` syntactically.
  have hsq : size (indic (U.bound X)) ^ 2 = len (U.bound X).val :=
    size_sq_ind _
  have e : size (indic (U.bound X)) = Real.sqrt (len (U.bound X).val) := by
    rw [← hsq, Real.sqrt_sq (size_nonneg _)]
  rw [e]
  exact Real.sqrt_le_sqrt (len_mono (U.bound X).2)

/-- Source `Deg.dist_deg_tilt` (`Slope/Tilt.lean`), with
`size_indic_le` replaced by `size_indic_bound_aux`. -/
private lemma dist_deg_tilt_aux {C : Sheet} [C.Length] [C.Complete]
    {U : C.Cut} {ι : Type*} [Fintype ι] (D : Deg C.Cut ℝ)
    (x y : ι → U.Flag) (X : C.Cut) :
    dist ((D.tilt x).deg X) ((D.tilt y).deg X) ≤
      (∑ i, dist (x i) (y i)) * Real.sqrt (len U) := by
  rw [Real.dist_eq, Deg.deg_tilt, Deg.deg_tilt, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs ..).trans <| Finset.sum_le_sum fun i _ ↦
    (abs_pair_sub_left ..).trans <|
      mul_le_mul_of_nonneg_left size_indic_bound_aux dist_nonneg

/-- Source `Deg.deg_tilt_of_le` (`Slope/Tilt.lean`). -/
private lemma deg_tilt_of_le_aux {C : Sheet} [C.Length] [C.Complete]
    {U : C.Cut} {ι : Type*} [Fintype ι] (D : Deg C.Cut ℝ)
    (x : ι → U.Flag) {X : C.Cut} (hX : X ≤ U) :
    (D.tilt x).deg X = D.deg X + ∑ i, pair (x i) (indic ⟨X, hX⟩) := by
  have e : U.bound X = ⟨X, hX⟩ := Subtype.ext (inf_eq_left.mpr hX)
  simp only [Deg.deg_tilt, e]

/-- Source `Deg.FullOn.tilt` (`Slope/Tilt.lean`, via `Law.tilt` /
`Good.tilt` there; closedness by the preimage trick of
`Deg.Usc.plus` in `Slope/Ops.lean` instead of `Good.usc.plus`). -/
theorem Conjectures.Bsd.SeedC03.Deg.FullOn.tilt {C : Sheet} [C.Length]
    [C.Complete] {D : Deg C.Cut ℝ} {U : C.Cut} (h : D.FullOn U)
    {ι : Type*} [Fintype ι] (x : ι → U.Flag) :
    (D.tilt x).FullOn U where
  toGood :=
    { toLaw :=
        { sup := h.sup
          inf := h.inf
          bot := h.bot
          deg_bot := by
            rw [deg_tilt_of_le_aux D x bot_le, h.deg_bot]
            change 0 + ∑ i, pair (x i) (indic (⊥ : Set.Iic U)) = 0
            rw [show indic (⊥ : Set.Iic U) = 0 from ind_bot]
            simp [pair_zero_right]
          supermod {X Y} hx hy := by
            let p : Set.Iic U := ⟨X, h.le hx⟩
            let q : Set.Iic U := ⟨Y, h.le hy⟩
            rw [deg_tilt_of_le_aux D x p.property,
              deg_tilt_of_le_aux D x q.property,
              deg_tilt_of_le_aux D x (h.le (h.inf hx hy)),
              deg_tilt_of_le_aux D x (h.le (h.sup hx hy)),
              add_add_add_comm]
            conv_rhs => rw [add_add_add_comm]
            simp only [← Finset.sum_add_distrib]
            refine add_le_add (h.supermod hx hy)
              (Finset.sum_le_sum fun i _ ↦ ?_)
            change pair (x i) (indic p) + pair (x i) (indic q) ≤
              pair (x i) (indic (p ⊓ q)) + pair (x i) (indic (p ⊔ q))
            simp only [show indic (p ⊓ q) = indic p ⊓ indic q from ind_inf ..,
              show indic (p ⊔ q) = indic p ⊔ indic q from ind_sup ..,
              Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair_comm (x i)]
            exact pair_supermod .. }
      closed := by
        have hbound : Continuous U.bound := by
          unfold Sheet.Cut.bound
          fun_prop
        have hg : Continuous
            (fun X : C.Cut ↦ ∑ i, pair (x i) (indic (U.bound X))) :=
          continuous_finsetSum _ fun i _ ↦
            continuous_pair_apply_aux continuous_const
              (continuous_ind.comp hbound)
        have hc := h.closed.preimage
          (continuous_fst.prodMk
            (continuous_snd.sub (hg.comp continuous_fst)))
        convert hc using 1
        ext p
        show (D.Reg p.1 ∧
            p.2 ≤ D.deg p.1 + ∑ i, pair (x i) (indic (U.bound p.1))) ↔
          D.Reg p.1 ∧
            p.2 - (∑ i, pair (x i) (indic (U.bound p.1))) ≤ D.deg p.1
        exact and_congr_right fun _ ↦ by
          rw [sub_le_iff_le_add]
      bdd := by
        obtain ⟨c, hc⟩ := h.bdd
        refine ⟨c + (∑ i, dist (x i) 0) * Real.sqrt (len U), fun X hx ↦ ?_⟩
        have hdist := dist_deg_tilt_aux D x (fun _ ↦ 0) X
        rw [show D.tilt (fun _ : ι ↦ (0 : U.Flag)) = D from by
          apply Deg.ext_aux
          · intro Y; rfl
          · intro Y; simp [Deg.deg_tilt, pair_zero_left], Real.dist_eq] at hdist
        exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans hdist)).trans
          (add_le_add_left (hc hx) _)
      host := h.host }
  top := h.top
  le := h.le

/-! ## Source instance classes for `FullOn.call/mass/moment/hi_opt`

The source signatures (`Slope/Slope.lean`, `Slope/Attainment.lean`,
`Slope/Heat.lean`) carry `[LenZero L] [DistRank L]` (and
`[IicComplete L]` for attainment), classes defined in
`Slope/Transform.lean` / `Slope/Sorted.lean`, which are not in the
seed (no occurrence in port-support/port-flag; the weak signature
previously used here is false in general, e.g. `mass` under shifting
`len`).  They are therefore defined here in `PortAnnealAux`, with the
source instances for `Sheet.Cut`: `LenZero` from `Sheet.Cut.len_bot`
and `DistRank` from `Sheet.Cut.dist_eq` (both already used in
port-flag/port-support, from `Cat/Length.lean`), `IicComplete` from
the `Sheet.Complete.complete` field.  Application points:
`continuous_slope_tilt` at `L := C.Cut` under `[C.Length] [C.Complete]`
and `Heat.step` at `L := W.G.Cut` under `[W.Strict] [W.Metric]`
(which already synthesize `W.G.Length`/`W.G.Complete`, as
`Bundle.continuous_slope_tilt` compiled) both synthesize these
instances; no law/flag application point uses these four lemmas. -/

namespace PortAnnealAux

/-- Length normalized at bottom (source `Slope/Transform.lean`). -/
class LenZero (L : Type*) [Len L] [Bot L] : Prop where
  len_bot : len (⊥ : L) = 0

/-- The rank pseudometric (source `Slope/Sorted.lean`). -/
class DistRank (L : Type*) [ValLat L] [PseudoMetricSpace L] : Prop where
  eq (x y : L) : dist x y = d1 x y

/-- Completeness on bounded-above intervals (source
`Slope/Sorted.lean`). -/
class IicComplete (L : Type*) [Preorder L] [UniformSpace L] : Prop where
  complete (u : L) : IsComplete (Set.Iic u)

instance {C : Sheet} [C.Length] : LenZero C.Cut := ⟨Sheet.Cut.len_bot⟩

instance {C : Sheet} [C.Length] : DistRank C.Cut :=
  ⟨fun x y => Sheet.Cut.dist_eq x y⟩

instance {C : Sheet} [C.Length] [C.Complete] : IicComplete C.Cut :=
  ⟨fun U => completeSpace_coe_iff_isComplete.mp
    (Sheet.Complete.complete (C := C) U)⟩

lemma LenZero.nonneg {L : Type*} [ValLat L] [OrderBot L] [LenZero L]
    (x : L) : 0 ≤ len x := by
  rw [← LenZero.len_bot (L := L)]
  exact ValLat.len_mono bot_le

end PortAnnealAux

open PortAnnealAux in
private lemma deg_len_nonneg {L : Type*} [ValLat L] [OrderBot L]
    [PortAnnealAux.LenZero L] (x : L) : 0 ≤ len x :=
  PortAnnealAux.LenZero.nonneg x

private lemma deg_score_le_H {L : Type*} [ValLat L] [OrderBot L]
    [MetricSpace L] [PortAnnealAux.LenZero L] {D : Deg L ℝ} {u : L}
    (h : D.FullOn u) (t : ℝ) {x : L} (hx : D.Reg x) :
    D.score t x ≤ D.H t :=
  PortLawAux.fullOn_score_le_HAux (fun z => deg_len_nonneg z)
    (fun hle => ValLat.len_mono hle) h t hx

private lemma deg_H_le_iff {L : Type*} [ValLat L] [OrderBot L]
    [MetricSpace L] [PortAnnealAux.LenZero L] {D : Deg L ℝ} {u : L}
    (h : D.FullOn u) {t c : ℝ} :
    D.H t ≤ c ↔ ∀ x, D.Reg x → D.score t x ≤ c :=
  PortLawAux.fullOn_H_le_iffAux (fun z => deg_len_nonneg z)
    (fun hle => ValLat.len_mono hle) h

private lemma deg_score_supermod {L : Type*} [ValLat L] [OrderBot L]
    [MetricSpace L] {D : Deg L ℝ} {u : L} (h : D.FullOn u) {x y : L}
    (hx : D.Reg x) (hy : D.Reg y) (t : ℝ) :
    D.score t x + D.score t y ≤ D.score t (x ⊔ y) + D.score t (x ⊓ y) :=
  PortLawAux.fullOn_score_supermodAux
    (fun z w => by have hv := ValLat.len_val z w; linarith) h hx hy t

private lemma deg_abs_sub_len_le_dist {L : Type*} [ValLat L] [OrderBot L]
    [MetricSpace L] [PortAnnealAux.DistRank L] (x y : L) :
    |len x - len y| ≤ dist x y := by
  rw [PortAnnealAux.DistRank.eq, d1_eq_sub, abs_sub_le_iff]
  constructor <;>
    linarith [ValLat.len_mono (inf_le_left : x ⊓ y ≤ x),
      ValLat.len_mono (inf_le_right : x ⊓ y ≤ y),
      ValLat.len_mono (le_sup_left : x ≤ x ⊔ y),
      ValLat.len_mono (le_sup_right : y ≤ x ⊔ y)]

private lemma deg_continuous_len {L : Type*} [ValLat L] [OrderBot L]
    [MetricSpace L] [PortAnnealAux.DistRank L] :
    Continuous (len : L → ℝ) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  simpa using deg_abs_sub_len_le_dist x y

private lemma deg_antitone_H {L : Type*} [ValLat L] [OrderBot L]
    [MetricSpace L] [PortAnnealAux.LenZero L] {D : Deg L ℝ} {u : L}
    (h : D.FullOn u) : Antitone D.H := by
  intro s t hst
  rw [deg_H_le_iff h]
  intro x hx
  refine (sub_le_sub_left
    (mul_le_mul_of_nonneg_right hst (deg_len_nonneg x)) _).trans ?_
  exact deg_score_le_H h s hx

private lemma deg_convexOn_H {L : Type*} [ValLat L] [OrderBot L]
    [MetricSpace L] [PortAnnealAux.LenZero L] {D : Deg L ℝ} {u : L}
    (h : D.FullOn u) : ConvexOn ℝ Set.univ D.H := by
  refine ⟨convex_univ, fun s _ t _ p q hp hq hpq => ?_⟩
  simp only [smul_eq_mul]
  rw [deg_H_le_iff h]
  intro x hx
  calc D.score (p * s + q * t) x
      = p * D.score s x + q * D.score t x := by
        unfold Deg.score
        linear_combination -D.deg x * hpq
    _ ≤ p * D.H s + q * D.H t :=
        add_le_add (mul_le_mul_of_nonneg_left (deg_score_le_H h s hx) hp)
          (mul_le_mul_of_nonneg_left (deg_score_le_H h t hx) hq)

private lemma deg_continuous_H {L : Type*} [ValLat L] [OrderBot L]
    [MetricSpace L] [PortAnnealAux.LenZero L] {D : Deg L ℝ} {u : L}
    (h : D.FullOn u) : Continuous D.H := by
  have aux : ∀ s t : ℝ, D.H s ≤ D.H t + len u * |t - s| := by
    intro s t
    rw [deg_H_le_iff h]
    intro x hx
    have hlenx : len x ≤ len u := ValLat.len_mono (h.le hx)
    have hscore : D.score s x ≤ D.H t + len x * |t - s| := by
      have h1 := deg_score_le_H h t hx
      unfold Deg.score at h1 ⊢
      have h2 : len x * (t - s) ≤ len x * |t - s| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (deg_len_nonneg x)
      linarith
    have hmul := mul_le_mul_of_nonneg_right hlenx (abs_nonneg (t - s))
    linarith
  apply LipschitzWith.continuous (K := (len u).toNNReal)
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (deg_len_nonneg u),
    abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have h1 := aux s t
    rw [abs_sub_comm t s] at h1
    linarith
  · have h1 := aux t s
    linarith

/-- Cone estimate (source `Deg.RelativeLaw.exists_cone`,
`Slope/Optimizer.lean`): upper semicontinuity from `h.closed` plus
boundedness. -/
private lemma deg_exists_cone {L : Type*} [ValLat L] [OrderBot L]
    [MetricSpace L] [PortAnnealAux.DistRank L] {D : Deg L ℝ} {u x : L}
    (h : D.FullOn u) (hx : D.Reg x) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ y, D.Reg y → D.deg y ≤ D.deg x + ε + K * d1 y x := by
  have loc : ∀ᶠ y in 𝓝 x, D.Reg y → D.deg y ≤ D.deg x + ε := by
    have hmem : ∀ᶠ p in 𝓝 (x, D.deg x + ε),
        p ∈ {p : L × ℝ | D.Reg p.1 ∧ p.2 ≤ D.deg p.1}ᶜ :=
      h.closed.isOpen_compl.mem_nhds (fun hcon => by
        have h2 := hcon.2
        dsimp only at h2
        linarith)
    have htend : Tendsto (fun y => (y, D.deg x + ε)) (𝓝 x)
        (𝓝 (x, D.deg x + ε)) :=
      (continuous_id.prodMk continuous_const).tendsto x
    exact (htend.eventually hmem).mono fun y hy hreg =>
      le_of_not_gt fun hgt => hy ⟨hreg, hgt.le⟩
  obtain ⟨b, hb⟩ := h.bdd
  obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff.mp loc
  let K := max 0 ((b - (D.deg x + ε)) / r)
  have hk : 0 ≤ K := le_max_left ..
  refine ⟨K, fun y hy => ?_⟩
  rw [← PortAnnealAux.DistRank.eq]
  rcases lt_or_ge (dist y x) r with hl | hl
  · exact (hnear hl hy).trans
      (le_add_of_nonneg_right (mul_nonneg hk dist_nonneg))
  · have hc : b - (D.deg x + ε) ≤ K * r :=
      (div_le_iff₀ hr).mp (le_max_right ..)
    exact (hb hy).trans (sub_le_iff_le_add'.mp
      (hc.trans (mul_le_mul_of_nonneg_left hl hk)))

private lemma deg_d1_of_ge {L : Type*} [ValLat L] {x y : L} (hle : x ≤ y) :
    d1 y x = len y - len x := by
  rw [d1_eq_sub, sup_eq_left.mpr hle, inf_eq_right.mpr hle]

private lemma deg_d1_of_le {L : Type*} [ValLat L] {x y : L} (hle : y ≤ x) :
    d1 y x = len x - len y := by
  rw [d1_eq_sub, sup_eq_right.mpr hle, inf_eq_left.mpr hle]

/-- H-tail at `+∞` (source `Deg.RelativeLaw.H_tail_atTop`). -/
private lemma deg_H_tail_atTop {L : Type*} [ValLat L] [OrderBot L]
    [MetricSpace L] [PortAnnealAux.LenZero L] [PortAnnealAux.DistRank L]
    {D : Deg L ℝ} {u x : L} (h : D.FullOn u) (hx : D.Reg x)
    (lo : ∀ ⦃y⦄, D.Reg y → x ≤ y) :
    Tendsto (fun t => D.H t - D.score t x) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ hl => Eventually.of_forall fun t =>
    hl.trans_le (sub_nonneg.mpr (deg_score_le_H h t hx)), fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ := deg_exists_cone h hx (half_pos hε)
  filter_upwards [eventually_ge_atTop K] with t ht
  refine lt_of_le_of_lt (sub_le_iff_le_add'.mpr ((deg_H_le_iff h).mpr
    fun y hy => ?_)) (half_lt_self hε)
  rw [Deg.score, Deg.score]
  specialize hK y hy
  rw [deg_d1_of_ge (lo hy)] at hK
  linear_combination hK + mul_nonneg (sub_nonneg.mpr ht)
    (sub_nonneg.mpr (ValLat.len_mono (lo hy)))

/-- H-tail at `-∞` (source `Deg.RelativeLaw.H_tail_atBot`). -/
private lemma deg_H_tail_atBot {L : Type*} [ValLat L] [OrderBot L]
    [MetricSpace L] [PortAnnealAux.LenZero L] [PortAnnealAux.DistRank L]
    {D : Deg L ℝ} {u x : L} (h : D.FullOn u) (hx : D.Reg x)
    (hi : ∀ ⦃y⦄, D.Reg y → y ≤ x) :
    Tendsto (fun t => D.H t - D.score t x) atBot (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ hl => Eventually.of_forall fun t =>
    hl.trans_le (sub_nonneg.mpr (deg_score_le_H h t hx)), fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ := deg_exists_cone h hx (half_pos hε)
  filter_upwards [eventually_le_atBot (-K)] with t ht
  refine lt_of_le_of_lt (sub_le_iff_le_add'.mpr ((deg_H_le_iff h).mpr
    fun y hy => ?_)) (half_lt_self hε)
  rw [Deg.score, Deg.score]
  specialize hK y hy
  rw [deg_d1_of_le (hi hy)] at hK
  linear_combination hK + mul_nonneg (sub_nonneg.mpr ht)
    (sub_nonneg.mpr (ValLat.len_mono (hi hy)))

/-! ## Attainment (source `Slope/Attainment.lean`, `Slope/Sorted.lean`)

Only the parts needed for `FullOn.hi_opt`: differentiability points
of the convex `H` are dense, near-optimizers there are `d1`-stable,
hence attainment at differentiability points by `IicComplete`;
optimizers from the left then converge (antitone, `IicComplete`) to
the greatest optimizer. -/

private lemma deg_hasDerivAt_of_sides {f : ℝ → ℝ} {t v : ℝ}
    (hl : HasDerivWithinAt f v (Set.Iio t) t)
    (hr : HasDerivWithinAt f v (Set.Ioi t) t) :
    HasDerivAt f v t := by
  have := hasDerivWithinAt_iff_tendsto_slope.mp (hl.union hr)
  rw [hasDerivAt_iff_tendsto_slope]
  rwa [Set.Iio_union_Ioi, Set.sdiff_eq, Set.inter_self] at this

private lemma deg_countable_not_diff {f : ℝ → ℝ}
    (h : ConvexOn ℝ Set.univ f) :
    {x | ¬ DifferentiableAt ℝ f x}.Countable := by
  let a x := derivWithin f (Set.Iio x) x
  let b x := derivWithin f (Set.Ioi x) x
  have hi (x : ℝ) : x ∈ interior (Set.univ : Set ℝ) := by simp
  have disj {x y} (hxy : x < y) :
      Disjoint (Set.Ioo (a x) (b x)) (Set.Ioo (a y) (b y)) := by
    refine Set.disjoint_left.mpr fun z hz hz' => hz.2.not_ge ?_
    exact (h.rightDeriv_le_slope_of_mem_interior (hi x) trivial hxy).trans
      ((h.slope_le_leftDeriv_of_mem_interior trivial (hi y) hxy).trans hz'.1.le)
  apply PairwiseDisjoint.countable_of_isOpen (s := fun x => Set.Ioo (a x) (b x))
  · intro x _ y _ ne
    rcases ne.lt_or_gt with l | g
    · exact disj l
    · exact (disj g).symm
  · exact fun _ _ => isOpen_Ioo
  · intro x hx
    refine Set.nonempty_Ioo.mpr
      ((h.leftDeriv_le_rightDeriv_of_mem_interior (hi x)).lt_of_ne fun he => ?_)
    have hl := h.hasDerivWithinAt_leftDeriv_of_mem_interior (hi x)
    rw [he] at hl
    exact hx (deg_hasDerivAt_of_sides hl
      (h.hasDerivWithinAt_rightDeriv_of_mem_interior (hi x))).differentiableAt

open MeasureTheory in
private lemma deg_dense_diff {f : ℝ → ℝ} (h : ConvexOn ℝ Set.univ f) :
    Dense {x | DifferentiableAt ℝ f x} :=
  Measure.dense_of_ae (μ := volume)
    (ae_iff.mpr ((deg_countable_not_diff h).measure_zero volume))

private lemma deg_tendsto_second_diff {f : ℝ → ℝ} {t : ℝ}
    (hd : DifferentiableAt ℝ f t) :
    Tendsto (fun a => (f (t + a) + f (t - a) - 2 * f t) / a)
      (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
  have hs := hd.hasDerivAt.tendsto_slope_zero
  have hn : Tendsto Neg.neg (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝[Set.Iio 0] 0) := by
    simpa using tendsto_neg_nhdsGT (a := (0 : ℝ))
  have h := (hs.mono_left (nhdsGT_le_nhdsNE 0)).sub
    ((hs.mono_left (nhdsLT_le_nhdsNE 0)).comp hn)
  rw [sub_self] at h
  refine h.congr fun a => ?_
  simp only [Function.comp_apply, inv_neg, smul_eq_mul, sub_eq_add_neg]
  ring

private lemma deg_exists_small_second_diff {f : ℝ → ℝ} {t : ℝ}
    (hd : DifferentiableAt ℝ f t) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ f (t + a) + f (t - a) - 2 * f t < a * ε :=
  let ⟨a, he, hp⟩ := (((deg_tendsto_second_diff hd).eventually
    (gt_mem_nhds hε)).and eventually_mem_nhdsWithin).exists
  ⟨a, hp, (div_lt_iff₀' hp).mp he⟩

private lemma deg_tangent_at {L : Type*} [ValLat L] [OrderBot L]
    [MetricSpace L] [PortAnnealAux.LenZero L] {D : Deg L ℝ} {u x : L}
    (h : D.FullOn u) (hx : D.Reg x) (t s : ℝ) :
    D.score t x + (t - s) * len x ≤ D.H s := by
  have k := deg_score_le_H h s hx
  unfold Deg.score at k ⊢
  linarith

private lemma deg_d1_le {L : Type*} [ValLat L] [OrderBot L]
    [MetricSpace L] [PortAnnealAux.LenZero L] {D : Deg L ℝ} {u x y : L}
    (h : D.FullOn u) (hx : D.Reg x) (hy : D.Reg y) (t a : ℝ) :
    a * d1 x y ≤ D.H (t + a) + D.H (t - a) - (D.score t x + D.score t y) := by
  rw [d1_eq_sub]
  linear_combination deg_score_supermod h hx hy t +
    deg_tangent_at h (h.sup hx hy) t (t - a) +
    deg_tangent_at h (h.inf hx hy) t (t + a)

/-- Stability of near-optimizers at differentiability points (source
`Deg.Sortable.stable`). -/
private lemma deg_stable {L : Type*} [ValLat L] [OrderBot L]
    [MetricSpace L] [PortAnnealAux.LenZero L] {D : Deg L ℝ} {u : L}
    (h : D.FullOn u) {t : ℝ} (hd : DifferentiableAt ℝ D.H t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃x y : L⦄, D.Reg x → D.Reg y →
      D.H t - D.score t x ≤ δ → D.H t - D.score t y ≤ δ → d1 x y < ε := by
  obtain ⟨a, ha, hlt⟩ := deg_exists_small_second_diff hd (half_pos hε)
  refine ⟨a * ε / 4, by positivity, fun x y hx hy h1 h2 =>
    (mul_lt_mul_iff_right₀ ha).mp ?_⟩
  linear_combination deg_d1_le h hx hy t a + hlt + h1 + h2

private lemma deg_exists_seq_score_tendsto {L : Type*} [ValLat L]
    [OrderBot L] [MetricSpace L] [PortAnnealAux.LenZero L]
    {D : Deg L ℝ} {u : L} (h : D.FullOn u) (t : ℝ) :
    ∃ v : ℕ → L, (∀ n, D.Reg (v n)) ∧
      Tendsto (fun n => D.score t (v n)) atTop (𝓝 (D.H t)) := by
  have ne : (D.score t '' {x | D.Reg x}).Nonempty :=
    Set.Nonempty.image _ ⟨⊥, h.bot⟩
  have bd : BddAbove (D.score t '' {x | D.Reg x}) := by
    refine ⟨D.H t, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact deg_score_le_H h t hz
  obtain ⟨v, -, hv, hv'⟩ := exists_seq_tendsto_sSup ne bd
  choose w hw eq using hv'
  exact ⟨w, hw, hv.congr fun n => (eq n).symm⟩

/-- Limits of near-optimizers are optimizers (source
`Deg.ClosedLaw.opt_limit`, sequence form). -/
private lemma deg_opt_of_tendsto {L : Type*} [ValLat L] [OrderBot L]
    [MetricSpace L] [PortAnnealAux.LenZero L]
    [PortAnnealAux.DistRank L] {D : Deg L ℝ} {u x : L} (h : D.FullOn u)
    {t : ℝ} {v : ℕ → L} (hv : ∀ n, D.Reg (v n))
    (ht : Tendsto (fun n => D.score t (v n)) atTop (𝓝 (D.H t)))
    (hx : Tendsto v atTop (𝓝 x)) : D.Opt t x := by
  have hdeg : Tendsto (fun n => D.deg (v n)) atTop
      (𝓝 (D.H t + t * len x)) := by
    have hlen : Tendsto (fun n => t * len (v n)) atTop (𝓝 (t * len x)) :=
      tendsto_const_nhds.mul ((deg_continuous_len.tendsto x).comp hx)
    have hsum := ht.add hlen
    refine hsum.congr fun n => ?_
    unfold Deg.score
    ring
  have hmem : (x, D.H t + t * len x) ∈
      {p : L × ℝ | D.Reg p.1 ∧ p.2 ≤ D.deg p.1} :=
    h.closed.mem_of_tendsto (hx.prodMk_nhds hdeg)
      (Filter.Eventually.of_forall fun n => ⟨hv n, le_rfl⟩)
  refine ⟨hmem.1, (deg_score_le_H h t hmem.1).antisymm ?_⟩
  unfold Deg.score
  linarith [hmem.2]

private lemma deg_isClosed_opt {L : Type*} [ValLat L] [OrderBot L]
    [MetricSpace L] [PortAnnealAux.LenZero L]
    [PortAnnealAux.DistRank L] {D : Deg L ℝ} {u : L} (h : D.FullOn u) :
    IsClosed {p : ℝ × L | D.Opt p.1 p.2} := by
  have hc : Continuous (fun p : ℝ × L => (p.2, D.H p.1 + p.1 * len p.2)) :=
    continuous_snd.prodMk ((deg_continuous_H h).comp continuous_fst |>.add
      (continuous_fst.mul (deg_continuous_len.comp continuous_snd)))
  convert h.closed.preimage hc using 1
  ext p
  show D.Opt p.1 p.2 ↔ D.Reg p.2 ∧ D.H p.1 + p.1 * len p.2 ≤ D.deg p.2
  refine and_congr_right fun hx => ?_
  unfold Deg.score
  constructor
  · intro he; linarith [he]
  · intro he
    have hle := deg_score_le_H h p.1 hx
    unfold Deg.score at hle
    linarith

/-- Comparative sorting (source `Deg.Sortable.opt_le`, without the
`Strict` instance: `d1` vanishing gives equality in the metric). -/
private lemma deg_opt_le {L : Type*} [ValLat L] [OrderBot L]
    [MetricSpace L] [PortAnnealAux.LenZero L]
    [PortAnnealAux.DistRank L] {D : Deg L ℝ} {u x y : L}
    (h : D.FullOn u) {s t : ℝ} (hx : D.Opt s x) (hy : D.Opt t y)
    (hst : s < t) : y ≤ x := by
  have hΔnn : 0 ≤ len y - len (y ⊓ x) :=
    sub_nonneg.mpr (ValLat.len_mono inf_le_left)
  have hΔ : len y - len (y ⊓ x) = 0 := by
    have h1 : D.score s y ≤ D.score s (x ⊓ y) := by
      have hsup := deg_score_supermod h hx.1 hy.1 s
      have hle := deg_score_le_H h s (h.sup hx.1 hy.1)
      rw [hx.2] at hsup
      linarith
    have h2 : D.score t (x ⊓ y) ≤ D.score t y := by
      have hle := deg_score_le_H h t (h.inf hx.1 hy.1)
      rw [← hy.2] at hle
      exact hle
    unfold Deg.score at h1 h2
    rw [inf_comm x y] at h1 h2
    by_contra hne
    have hpos : 0 < len y - len (y ⊓ x) := lt_of_le_of_ne hΔnn (Ne.symm hne)
    nlinarith [mul_pos (sub_pos.mpr hst) hpos]
  have hdist : dist (y ⊓ x) y = 0 := by
    rw [PortAnnealAux.DistRank.eq, deg_d1_of_le inf_le_left]
    linarith [hΔ]
  have heq : y ⊓ x = y := dist_eq_zero.mp hdist
  exact inf_eq_left.mp heq

/-- Antitone sequences converge under `IicComplete` (source
`IicComplete.antitone`, via `d1` Cauchy estimate instead of
`SortMetric`). -/
private lemma deg_antitone_tendsto {L : Type*} [ValLat L] [OrderBot L]
    [MetricSpace L] [PortAnnealAux.LenZero L]
    [PortAnnealAux.DistRank L] [PortAnnealAux.IicComplete L]
    {v : ℕ → L} (hv : Antitone v) : ∃ x, Tendsto v atTop (𝓝 x) := by
  have hlen_anti : Antitone fun n => len (v n) :=
    fun i j hij => ValLat.len_mono (hv hij)
  have hbdd : BddBelow (Set.range fun n => len (v n)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact deg_len_nonneg _⟩
  have hcauchy_len : CauchySeq fun n => len (v n) :=
    (tendsto_atTop_ciInf hlen_anti hbdd).cauchySeq
  have hcauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff] at hcauchy_len ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy_len ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rcases le_total m n with hmn | hmn
    · have hdist : dist (v m) (v n) = len (v m) - len (v n) := by
        rw [PortAnnealAux.DistRank.eq, deg_d1_of_ge (hv hmn)]
      rw [hdist, ← abs_of_nonneg (sub_nonneg.mpr (hlen_anti hmn)),
        ← Real.dist_eq]
      exact hN m hm n hn
    · have hdist : dist (v m) (v n) = len (v n) - len (v m) := by
        rw [dist_comm, PortAnnealAux.DistRank.eq, deg_d1_of_ge (hv hmn)]
      rw [hdist, ← abs_of_nonneg (sub_nonneg.mpr (hlen_anti hmn)),
        ← Real.dist_eq]
      exact hN n hn m hm
  obtain ⟨x, -, hx⟩ := PortAnnealAux.IicComplete.complete (v 0) (map v atTop) hcauchy
    (le_principal_iff.mpr (mem_map.mpr
      (Filter.Eventually.of_forall fun n => hv (Nat.zero_le n))))
  exact ⟨x, hx⟩

/-- Attainment at differentiability points (source
`Deg.ClosedLaw.exists_opt_diff`). -/
private lemma deg_exists_opt_diff {L : Type*} [ValLat L] [OrderBot L]
    [MetricSpace L] [PortAnnealAux.LenZero L]
    [PortAnnealAux.DistRank L] [PortAnnealAux.IicComplete L]
    {D : Deg L ℝ} {u : L} (h : D.FullOn u) {t : ℝ}
    (hd : DifferentiableAt ℝ D.H t) : ∃ x, D.Opt t x := by
  obtain ⟨v, hv, tv⟩ := deg_exists_seq_score_tendsto h t
  have hcauchy : CauchySeq v := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hs⟩ := deg_stable h hd hε
    have he : ∀ᶠ n in atTop, D.H t - D.score t (v n) ≤ δ := by
      have td := (tendsto_const_nhds (x := D.H t)).sub tv
      rw [sub_self] at td
      exact td.eventually (ge_mem_nhds hδ)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp he
    exact ⟨N, fun m hm n hn => by
      rw [PortAnnealAux.DistRank.eq]
      exact hs (hv m) (hv n) (hN m hm) (hN n hn)⟩
  obtain ⟨b, hb⟩ := h.host
  obtain ⟨x, -, tx⟩ := PortAnnealAux.IicComplete.complete b (map v atTop) hcauchy
    (le_principal_iff.mpr (mem_map.mpr
      (Filter.Eventually.of_forall fun n => hb (hv n))))
  exact ⟨x, deg_opt_of_tendsto h hv tv tx⟩

/-- Greatest optimizer exists (the existence half of source
`Deg.ClosedLaw.hi_spec`). -/
private lemma deg_exists_opt_len_max {L : Type*} [ValLat L] [OrderBot L]
    [MetricSpace L] [PortAnnealAux.LenZero L]
    [PortAnnealAux.DistRank L] [PortAnnealAux.IicComplete L]
    {D : Deg L ℝ} {u : L} (h : D.FullOn u) (t : ℝ) :
    ∃ x, D.Opt t x ∧ ∀ y, D.Opt t y → len y ≤ len x := by
  obtain ⟨s, hs, hsd, ts⟩ :=
    (deg_dense_diff (deg_convexOn_H h)).exists_seq_strictMono_tendsto t
  choose v hv using fun n => deg_exists_opt_diff h (hsd n).2
  have hmono : Antitone v := antitone_iff_forall_lt.mpr fun _ _ l =>
    deg_opt_le h (hv _) (hv _) (hs l)
  obtain ⟨x, tx⟩ := deg_antitone_tendsto hmono
  have hx : D.Opt t x := (deg_isClosed_opt h).mem_of_tendsto
    (ts.prodMk_nhds tx) (Filter.Eventually.of_forall hv)
  refine ⟨x, hx, fun y hy => ValLat.len_mono ?_⟩
  -- `y ≤ x` since `y ≤ v n` for all `n` and `v n → x`, via the gap
  -- estimate `len y - len (y ⊓ x) ≤ dist (v n) x`.
  have hΔnn : 0 ≤ len y - len (y ⊓ x) :=
    sub_nonneg.mpr (ValLat.len_mono inf_le_left)
  have hΔle : ∀ n, len y - len (y ⊓ x) ≤ dist (v n) x := by
    intro n
    have hyv : y ≤ v n := deg_opt_le h (hv n) hy (hsd n).1
    have h1 : len y - len (y ⊓ x) ≤ len (v n) - len (v n ⊓ x) := by
      have e1 := ValLat.len_val y x
      have e2 := ValLat.len_val (v n) x
      have hle : len (y ⊔ x) ≤ len (v n ⊔ x) :=
        ValLat.len_mono (sup_le_sup hyv le_rfl)
      linarith
    have h2 : len (v n) - len (v n ⊓ x) ≤ dist (v n) x := by
      rw [PortAnnealAux.DistRank.eq, d1_eq_sub]
      have hle1 : len (v n) ≤ len (v n ⊔ x) := ValLat.len_mono le_sup_left
      have hle2 : len (v n ⊓ x) ≤ len x := ValLat.len_mono inf_le_right
      have e := ValLat.len_val (v n) x
      linarith
    exact h1.trans h2
  have hdist : Tendsto (fun n => dist (v n) x) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp tx
  have hΔ : len y - len (y ⊓ x) = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hdist
      (Filter.Eventually.of_forall hΔle)) hΔnn
  have hdist0 : dist (y ⊓ x) y = 0 := by
    rw [PortAnnealAux.DistRank.eq, deg_d1_of_le inf_le_left]
    linarith [hΔ]
  exact inf_eq_left.mp (dist_eq_zero.mp hdist0)

/-- Source `Deg.FullOn.data` (`Slope/Slope.lean`), via port-law's
conditional `fullOn_dataAux` with `LawFactsAux` now supplied by
`slaw_call_ext` + `slaw_exists_law` and the H-tails above. -/
private lemma deg_fullOn_data {L : Type*} [ValLat L] [OrderBot L]
    [MetricSpace L] [PortAnnealAux.LenZero L]
    [PortAnnealAux.DistRank L] {D : Deg L ℝ} {u : L} (h : D.FullOn u) :
    (∀ t, D.slope.call t = D.H t) ∧
    (∀ t, D.slope.put t = D.H t - D.score t u) ∧
    D.slope.mass = len u ∧ D.slope.moment = D.deg u := by
  have hlaw : PortLawAux.LawFactsAux :=
    { call_ext := by
        intro a b hcall
        exact slaw_call_ext hcall
      exists_law := by
        intro C P m M hm hc0 hp0 hc hp hpar hconv hcp hpn
        exact slaw_exists_law hm hc0 hp0 hc hp hpar hconv hcp hpn }
  have hct : Tendsto D.H atTop (𝓝 0) := by
    have htail := deg_H_tail_atTop h h.bot (fun _ _ => bot_le)
    simpa [Deg.score, h.deg_bot, PortAnnealAux.LenZero.len_bot] using htail
  have hpt : Tendsto (fun t => D.H t - D.score t u) atBot (𝓝 0) :=
    deg_H_tail_atBot h h.top (fun _ hy => h.le hy)
  exact PortLawAux.fullOn_dataAux (fun z => deg_len_nonneg z)
    (fun hle => ValLat.len_mono hle) PortAnnealAux.LenZero.len_bot
    hlaw h hct hpt

theorem Conjectures.Bsd.SeedC03.Deg.FullOn.call {L : Type*} [ValLat L]
    [OrderBot L] [MetricSpace L] [PortAnnealAux.LenZero L]
    [PortAnnealAux.DistRank L] {D : Deg L ℝ} {u : L}
    (h : D.FullOn u) (t : ℝ) : D.slope.call t = D.H t :=
  (deg_fullOn_data h).1 t

theorem Conjectures.Bsd.SeedC03.Deg.FullOn.mass {L : Type*} [ValLat L]
    [OrderBot L] [MetricSpace L] [PortAnnealAux.LenZero L]
    [PortAnnealAux.DistRank L] {D : Deg L ℝ} {u : L}
    (h : D.FullOn u) : D.slope.mass = len u :=
  (deg_fullOn_data h).2.2.1

theorem Conjectures.Bsd.SeedC03.Deg.FullOn.moment {L : Type*} [ValLat L]
    [OrderBot L] [MetricSpace L] [PortAnnealAux.LenZero L]
    [PortAnnealAux.DistRank L] {D : Deg L ℝ} {u : L}
    (h : D.FullOn u) : D.slope.moment = D.deg u :=
  (deg_fullOn_data h).2.2.2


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

/-- Source `Deg.continuous_deg_tilt` (`Slope/Tilt.lean`). -/
private lemma continuous_deg_tilt_aux {C : Sheet} [C.Length] [C.Complete]
    {U : C.Cut} {ι : Type*} [Fintype ι] (D : Deg C.Cut ℝ) (X : C.Cut) :
    Continuous (fun x : ι → U.Flag ↦ (D.tilt x).deg X) := by
  simp only [Deg.deg_tilt]
  exact continuous_const.add <| continuous_finsetSum _ fun i _ ↦
    continuous_pair_apply_aux (continuous_apply i) continuous_const

/-- Source `Deg.FullOn.H_tilt_le` / `dist_H_tilt` /
`continuous_H_tilt` (`Slope/Tilt.lean`), using the anneal
`H_le_iff`/`score_le_H` above. -/
private lemma continuous_H_tilt_aux {C : Sheet} [C.Length] [C.Complete]
    {D : Deg C.Cut ℝ} {U : C.Cut} (h : D.FullOn U)
    {ι : Type*} [Fintype ι] (t : ℝ) :
    Continuous (fun x : ι → U.Flag ↦ (D.tilt x).H t) := by
  have hle : ∀ x y : ι → U.Flag,
      (D.tilt x).H t - (D.tilt y).H t ≤
        (∑ i, dist (x i) (y i)) * Real.sqrt (len U) := by
    intro x y
    rw [sub_le_iff_le_add, (h.tilt x).H_le_iff]
    intro X hx
    refine le_trans ?_ (add_le_add_right ((h.tilt y).score_le_H t hx) _)
    rw [← sub_le_iff_le_add, Deg.score, Deg.score, sub_sub_sub_cancel_right]
    exact (le_abs_self _).trans
      (by rw [← Real.dist_eq]; exact dist_deg_tilt_aux D x y X)
  have hdist : ∀ x y : ι → U.Flag,
      dist ((D.tilt x).H t) ((D.tilt y).H t) ≤
        (∑ i, dist (x i) (y i)) * Real.sqrt (len U) := by
    intro x y
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨hle x y, by
      have h' := hle y x
      simp only [dist_comm] at h'
      linarith⟩
  refine continuous_iff_continuousAt.mpr fun x ↦
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun y ↦ hdist y x) ?_)
  have hc : Continuous (fun y : ι → U.Flag ↦
      (∑ i, dist (y i) (x i)) * Real.sqrt (len U)) := by fun_prop
  simpa using hc.tendsto x

/-- Source `Deg.FullOn.continuous_slope_tilt` (`Slope/Tilt.lean`).
The proof is the source one, with `SLaw.tendsto_of_call` replaced by
port-law's `tendsto_of_callAux`; it consumes
`FullOn.call/mass/moment` above at `L := C.Cut`. -/
theorem Conjectures.Bsd.SeedC03.Deg.FullOn.continuous_slope_tilt
    {C : Sheet} [C.Length] [C.Complete] {D : Deg C.Cut ℝ} {U : C.Cut}
    (h : D.FullOn U) {ι : Type*} [Fintype ι] :
    Continuous (fun x : ι → U.Flag => (D.tilt x).slope) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply PortLawAux.tendsto_of_callAux
  · simp only [(h.tilt _).mass]
    exact tendsto_const_nhds
  · simp only [(h.tilt _).moment]
    exact (continuous_deg_tilt_aux D U).tendsto x
  · intro t
    simp only [(h.tilt _).call]
    exact (continuous_H_tilt_aux h t).tendsto x

/-- Source `Deg.FullOn.hi_opt` (`Slope/Attainment.lean`, via
`ClosedLaw.hi_spec`), with the source `[LenZero] [DistRank]
[IicComplete]` context restored (see `PortAnnealAux` above);
attainment is `deg_exists_opt_len_max`. -/
theorem Conjectures.Bsd.SeedC03.Deg.FullOn.hi_opt {L : Type*} [ValLat L]
    [OrderBot L] [MetricSpace L] [PortAnnealAux.LenZero L]
    [PortAnnealAux.DistRank L] [PortAnnealAux.IicComplete L]
    [Nonempty L] {D : Deg L ℝ} {u : L}
    (h : D.FullOn u) (t : ℝ) : D.Opt t (D.hi t) :=
  (Classical.epsilon_spec (p := fun x => D.Opt t x ∧
    ∀ y, D.Opt t y → len y ≤ len x) (deg_exists_opt_len_max h t)).1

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
    [PortAnnealAux.LenZero L] [PortAnnealAux.DistRank L]
    [PortAnnealAux.IicComplete L]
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

-- Source `Coh.Bundle.fullOn` (`Slope/CohLaw.lean`), with the
-- supermodularity step from `Coh/Saturation.lean` `supermod`
-- (via port-support `Reg.sat_inf`/`eta_sup_sat`, `charge_sat`,
-- `charge_le_deg`); closedness/boundedness are the `W.Metric` fields,
-- as in `PortLawAux.bundle_goodAux`.
theorem fullOn (ha : W.Bundle A) : (W.D A).FullOn (W.η.ob A).full where
  toGood :=
    { toLaw :=
        { sup := Reg.sup
          inf := Reg.inf
          bot := ha.reg_bot
          deg_bot := ha.deg_bot
          supermod {X Y} hx hy := by
            have hx' : W.Reg A X := hx
            have hy' : W.Reg A Y := hy
            show W.deg A X + W.deg A Y ≤ W.deg A (X ⊓ Y) + W.deg A (X ⊔ Y)
            rw [← charge_sat, ← charge_sat, ← charge_sat, ← charge_sat,
              ← W.charge.val, hx'.sat_inf hy']
            exact add_le_add le_rfl
              (W.charge_le_deg (sup_le hx'.sat_le hy'.sat_le)
                (hx'.eta_sup_sat hy')) }
      closed := Coh.Metric.closed ha
      bdd := Coh.Metric.bdd ha
      host := ⟨(W.η.ob A).full, fun _ hx => (show W.Reg A _ from hx).le⟩ }
  top := ha.reg_full
  le hx := (show W.Reg A _ from hx).le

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
