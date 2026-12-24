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
      subst h
      rw [Fin.mk_zero] at htm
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
      exact not_le.mpr (g.strictMono this) (le_of_lt hlt)
    exact not_le.mpr lo (hj.trans (g.strictMono.monotone hji))
  · intro hj
    exact hi.trans hj

/-- Above the grid the cut is bottom (source `Supports.hi`). -/
lemma hi (h : g.Supports x) {t : ℝ} (ht : g.hi < t) :
    x.atCut t = ⊥ := by
  have hle := (Sheet.le_iff_atCut.mp h.cap.2) t
  rw [atCut_anchor, if_neg (not_le.mpr ht)] at hle
  exact le_antisymm hle bot_le

/-- Scaling a supported flag (source `Slope/Grid.lean`, `Supports.scale`;
cap transport uses `InCap.dil`). -/
lemma scale (h : g.Supports x) {c : ℝ} (hc : 0 < c) :
    (g.scale hc).Supports (dil c x) where
  cap := h.cap.dil hc.le
  eq := by
    intro s t heq
    rw [atCut_dil hc, atCut_dil hc]
    apply h.eq
    intro i
    have := heq i
    rwa [Levels.scale_val, Levels.scale_val, div_le_iff₀' hc,
      div_le_iff₀' hc] at this ⊢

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
lemma Simple.levels {W : Coh} [W.Metric] {X : W.G.Ob} {x : X.Flag} (hx : Simple x) :
    ∃ g : Levels, g.Supports x := by
  sorry

/-- Refining the grid to prescribed endpoints (source `Slope/Grid.lean`,
`Simple.levels_cap`, adapted to `atCut` and the `Supports` structure). -/
lemma Simple.levels_cap {W : Coh} [W.Metric] {X : W.G.Ob} {x : X.Flag}
    (hx : Simple x) {a b : ℝ} (hab : a ≤ b) (h : InCap a b x) :
    ∃ g : Levels, g.lo = a ∧ g.hi = b ∧ g.Supports x := by
  obtain ⟨g, hg⟩ := hx.levels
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
        have hle := atCut_antitone x hu
        rwa [congrArg Subtype.val (anchor_le_iff.mp h.1)] at hle
      rw [le_antisymm (x.atCut_le s) (full_le la),
        le_antisymm (x.atCut_le t) (full_le (low.mp la))]
    by_cases lb : s ≤ b
    swap
    · have e1 : x.atCut s = ⊥ := by
        have hle := (Sheet.le_iff_atCut.mp h.2) s
        rw [atCut_anchor, if_neg (not_le.mpr (not_le.mp lb))] at hle
        exact le_antisymm hle bot_le
      have e2 : x.atCut t = ⊥ := by
        have hle := (Sheet.le_iff_atCut.mp h.2) t
        rw [atCut_anchor,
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
`Sheet.Ob.mul_le_tensorFlag`).  GAP: `inf_le_cut_cadd` (source
ShaFiniteness/Flags/CutAdd) is not exported by the seed (log: unknown
identifier), so it is stated here with `sorry`. -/
lemma inf_le_cut_cadd {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length]
    [C.ProductLength] [C.Complete] {X : C.Ob} (x y : X.Flag) (s t : ℝ) :
    x.atCut s ⊓ y.atCut t ≤ (cadd x y).atCut (s + t) := by
  sorry

theorem Sheet.Ob.mul_le_tensorFlag {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length]
    [C.ProductLength] [C.Complete] (X Y : C.Ob) (x : X.Flag) (y : Y.Flag) (s t : ℝ) :
    x.atCut s * y.atCut t ≤ (X.tensorFlag Y x y).atCut (s+t) := by
  have h : (X.lFlag Y x).atCut s ⊓ (X.rFlag Y y).atCut t ≤
      (X.tensorFlag Y x y).atCut (s+t) :=
    inf_le_cut_cadd (X.lFlag Y x) (X.rFlag Y y) s t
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

/-! ## Seed gaps (source lemmas not exported; `sorry` bodies)

The seed exports definitions only, so the following source lemmas
(`Coh/Domain.lean`, `Coh/Forms.lean`, `Coh/Saturation.lean`,
`Coh/Basic.lean`) do not exist in the environment (LeanCompiler log:
invalid field `rational`/`comp`/`meet_left`, unknown `sat_full`).
They are stated here with the source signatures so downstream names
resolve; each `sorry` is a genuine gap to port, not a proof. -/

section SeedGaps
variable {A B C : W.C.Ob} {f g : W.G.Arr}

theorem Integral.rational (h : W.Integral A B f) : W.Rational A B f := by
  sorry

theorem Rational.comp (h : W.Rational B C f) (k : W.Rational A B g) :
    W.Rational A C (f ⊚ g) := by
  sorry

theorem Comm.meet_left [W.Strict] (h : W.Comm A B) :
    W.Below (W.meet A B) A := by
  sorry

theorem Comm.meet_right [W.Strict] (h : W.Comm A B) :
    W.Below (W.meet A B) B := by
  sorry

theorem sat_full (A : W.C.Ob) : W.sat A (W.η.ob A).full = A.full := by
  sorry

theorem charge_full (A : W.C.Ob) : W.charge A.full = W.d A := by
  sorry

end SeedGaps

/-! ## Comm basics (source `Coh/Forms.lean`, excerpts) -/

section CommBasics

variable {A B C : W.C.Ob} {X' : W.G.Cut}

theorem Comm.eta (h : W.Comm A B) : W.η.ob A = W.η.ob B := h.on.tgt

theorem Comm.r (h : W.Comm A B) : W.r A = W.r B := by rw [Coh.r, Coh.r, h.eta]

/-- Source `Coh/Saturation.lean:300`. -/
@[simp] theorem deg_full (A : W.C.Ob) : W.deg A (W.η.ob A).full = W.d A := by
  rw [deg, sat_full, charge_full]

variable [W.Strict]

theorem Below.comm (h : W.Below A B) : W.Comm A B := ⟨h.toIntegral.rational⟩

theorem Bundle.comm (a : W.Bundle A) : W.Comm A A := by
  -- GAP: source `a.below.comm`; `Bundle.below` is not exported by the
  -- seed (log: invalid field notation on `a : W.Bundle A`).
  sorry

theorem Comm.trans (h : W.Comm A B) (k : W.Comm B C) : W.Comm A C := by
  have r := k.toRational.comp h.toRational
  rw [Arr.id_comp h.on.tgt] at r
  exact ⟨r⟩

theorem Comm.reg_iff (h : W.Comm A B) : W.Reg A X' ↔ W.Reg B X' :=
  h.meet_left.reg_iff.symm.trans h.meet_right.reg_iff

end CommBasics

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

/-- Specialization as a lattice in the chosen window
(source `Loc/PanelDefs.lean`; delete if the seed/port-law provides it). -/
noncomputable def Place.panel (v : W.Place) (l u : ℝ)
    (A : W.C.Ob) (X : W.G.Cut) : W.C.Ob :=
  v.latticeOf l u A (v.winSpec l u A X)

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
  exact ((h.dom _).panel_mono (g.lo_le _) (h.dom _) (atCut_antitone x st)).trans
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
      congrArg Subtype.val (h.supports.gap i lo hi)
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
  obtain ⟨g,rfl,rfl,hg⟩ := h.simple.levels_cap le cap
  obtain ⟨B,b⟩ := v.builds_exists h hg
  rw [← b.last]
  exact b.bound _

lemma lattice : v.Lat A (v.flagMod A x) := by
  obtain ⟨g,hg⟩ := h.simple.levels
  exact (h.bound v g.lo_le_hi hg.cap).lat

lemma d : W.d (v.flagMod A x) = W.d A + v.weight * len x := by
  obtain ⟨g,hg⟩ := h.simple.levels
  obtain ⟨B,b⟩ := v.builds_exists h hg
  rw [← b.last]
  exact b.d_last

lemma contains (lo : anchor l ≤ x) {t : ℝ} (le : l ≤ t) :
    W.Below (v.panel l t A (x.atCut t)) (v.flagMod A x) := by
  obtain ⟨g,hg⟩ := h.simple.levels
  obtain ⟨B,b⟩ := v.builds_exists h hg
  rw [← b.last]
  exact b.contains lo le

lemma join_closure (le : l ≤ u) (cap : InCap l u x)
    {P : W.C.Ob → Prop}
    (gen : ∀ t, l ≤ t → t ≤ u → P (v.panel l t A (x.atCut t)))
    (join : ∀ ⦃C D⦄, W.Comm C D → P C → P D → P (W.join C D)) :
    P (v.flagMod A x) := by
  obtain ⟨g,rfl,rfl,hg⟩ := h.simple.levels_cap le cap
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
    v.flagMod A (shift x t) = v.shift t (v.flagMod A x) := by
  obtain ⟨g,hg⟩ := h.simple.levels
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
  obtain ⟨g,hg⟩ := h.simple.levels
  obtain ⟨g',hg'⟩ := k.simple.levels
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
  obtain ⟨_,hg⟩ := h.simple.levels
  exact (v.excess_bound h u hg).1

lemma excess_scale (h : W.RFlag A x) (u : W.Reg A U)
    {g : Levels} (hg : g.Supports x) {c : ℝ} (hc : 0 < c) :
    v.excess A (dil c x) U ≤
      ∑ i : Fin g.n, v.totalCutDefect A.id U (x.atCut (g i.succ)) := by
  refine (v.excess_bound (h.dil hc.le) u (hg.scale hc)).2.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [atCut_dil hc, Levels.scale_val, mul_div_cancel_left₀ _ hc.ne']

lemma excess_fresh (h : W.RFlag A x) (u : W.Reg A U)
    {v : ℕ → W.Place} (fresh : Pairwise fun i j => (v i).Coprime (v j))
    {c : ℕ → ℝ} (hc : ∀ i, 0 < c i) :
    Tendsto (fun i => (v i).excess A (dil (c i) x) U) atTop (𝓝 0) := by
  obtain ⟨g,hg⟩ := h.simple.levels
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
    D.score t x ≤ D.H t`  (same dot-notation remark)
* `Deg.FullOn.score_supermod (h : D.FullOn u) {x y : L}
    (hx : D.Reg x) (hy : D.Reg y) (t : ℝ) :
    D.score t x + D.score t y ≤ D.score t (x ⊔ y) + D.score t (x ⊓ y)`
  (same dot-notation remark)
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
  have m (s : ℝ) := a.call_convex.2 (Set.mem_univ t) (Set.mem_univ s)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at m
  have x := m (t - 2 * δ)
  have y := m (t + 2 * δ)
  rw [show 1 / 2 * t + 1 / 2 * (t - 2 * δ) = t - δ by ring] at x
  rw [show 1 / 2 * t + 1 / 2 * (t + 2 * δ) = t + δ by ring] at y
  linear_combination x + y

theorem step {L : Type*} [ValLat L] [OrderBot L] [LenZero L] [MetricSpace L]
    [DistRank L] [IicComplete L]
    {u : L} {D : Deg L ℝ} {E : ℕ → Deg L ℝ}
    (hd : D.FullOn u) (he : ∀ i, (E i).FullOn u)
    (reg : ∀ i x, (E i).Reg x ↔ D.Reg x)
    (top : ∀ i, (E i).deg u = D.deg u)
    (g : ℕ → L → ℝ) (diff : ∀ i x, D.Reg x → (E i).deg x - D.deg x = g i x)
    (nn : ∀ i x, D.Reg x → 0 ≤ g i x)
    {δ : ℝ} (lip : ∀ i x y, D.Reg x → D.Reg y → |g i x - g i y| ≤ δ * dist x y)
    (fresh : ∀ x, D.Reg x → Tendsto (fun i => g i x) atTop (𝓝 0)) :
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
    rw [DistRank.eq, d1_eq_sub] at l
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
    linear_combination g + (abs_le.mp (a.call_lip s t)).2
  refine ⟨4 * M * C ^ 2 + 1, ?_⟩
  intro N hn
  filter_upwards [p.quadratic hn h le_rfl t] with l hl
  refine hl.trans_eq ?_
  rw [sub_self]
  field_simp
  ring

theorem limit : Tendsto (fun l : List ℕ => f l.length l) schedule (𝓝 a) := by
  refine SLaw.tendsto_of_call (tendsto_const_nhds.congr' ?_)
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
  ext U
  · rfl
  · rw [atStep, Deg.deg_tilt, Deg.deg_tilt, Fin.sum_univ_succ]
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
    (hb.eta ▸ hb.bundle.fullOn).tilt _
  have c (i) := move_comm h (v i) N
  have hd (i) := h.dil (scale_nonneg (v i) N)
  refine Heat.step (valid _ _ h) (fun i => valid _ _ ((c i).rFlag h))
    (fun i _ => (c i).reg_iff.symm) ?_
    (fun i => (v i).excess A (dil (scale (v i) N) (z 0)))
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
      unfold scale
      positivity

theorem limit (h : W.RFlag A (z 0)) :
    Tendsto (fun l : List ℕ =>
      ((W.D (walk A (z 0) v l.length l)).tilt
        (fun i : Fin n => z i.succ)).slope)
      Heat.schedule (𝓝 ((W.D A).tilt z).slope) := by
  obtain ⟨g, hg⟩ := h.simple.levels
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

namespace Bundle

theorem fullOn' (ha : W.Bundle A) (he : W.η.ob A = X) :
    (W.D A).FullOn X.full :=
  he ▸ ha.fullOn

theorem continuous_slope_tilt {ι : Type*} [Fintype ι]
    (ha : W.Bundle A) (he : W.η.ob A = X) :
    Continuous (fun x : ι → X.Flag => ((W.D A).tilt x).slope) :=
  (ha.fullOn' he).continuous_slope_tilt

end Bundle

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
