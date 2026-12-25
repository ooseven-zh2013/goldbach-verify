import Mathlib
import Conjectures.Bsd.ClosureHwGaussianStripRewardClipcov

/- Exact meet-interval kernel formulas for the Gaussian reward: the meet of
two strips at a prime-power shift is the explicit interval
`Ioc (max x (x' - shift)) (min (x + ell) (x' + ell' - shift))`, the
`f * f'` integral is `m * m' * exp (x + x' - shift)` times the
`exp (-2t)` meet integral and the bank integral is
`m * b * m' * b' * exp ((x + x' - shift) / 2)` times the `exp (-t)` meet
integral, both meet exponential integrals are evaluated in closed form via
the overlap length, and consequently both kernel integrals decay
exponentially in the strip separation `|x - (x' - shift)|`.  Summed over
layout steps this bounds the total step kernel mass. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly

namespace ClosureHwMeetKernelExactAux

lemma strip_b_pos (q : Strip) : 0 < q.b := by linarith [q.bank, q.clip]

lemma f_nonneg (q : Strip) (x : ℝ) : 0 ≤ q.f x :=
  mul_nonneg q.weight.le (exp_pos _).le

lemma bankAt_nonneg (q : Strip) (x : ℝ) : 0 ≤ q.bankAt x :=
  mul_nonneg (strip_b_pos q).le (exp_pos _).le

lemma meet_eq_Ioc (q q' : Strip) (p : PPIdx) :
    q.meet q' p = Set.Ioc (max q.x (q'.x - shift p))
      (min (q.x + q.ℓ) (q'.x + q'.ℓ - shift p)) := by
  ext x
  unfold Strip.meet Strip.band
  simp only [Set.mem_setOf_eq, Set.mem_Ioc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨max_lt_iff.mpr ⟨h1, by linarith only [h3]⟩,
      le_min h2 (by linarith only [h4])⟩
  · rintro ⟨h1, h2⟩
    have hmax := max_lt_iff.mp h1
    exact ⟨⟨hmax.1, le_trans h2 (min_le_left _ _)⟩,
      by linarith only [hmax.2],
      by have := le_trans h2 (min_le_right _ _); linarith only [this]⟩

lemma meet_volume_toReal (q q' : Strip) (p : PPIdx) :
    (volume (q.meet q' p)).toReal =
      max (min (q.x + q.ℓ) (q'.x + q'.ℓ - shift p) -
        max q.x (q'.x - shift p)) 0 := by
  rw [meet_eq_Ioc, Real.volume_Ioc, ENNReal.toReal_ofReal']

lemma ioc_integral_exp_neg (a b : ℝ) :
    (∫ t in Set.Ioc a b, exp (-t)) =
      exp (-a) * (1 - exp (-max (b - a) 0)) := by
  by_cases h : a < b
  · have hderiv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun t => -exp (-t)) (exp (-t)) t := by
      intro t _
      simpa only [Pi.neg_def, Function.comp_def, mul_neg, mul_one, neg_neg]
        using ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).neg
    have hint : IntervalIntegrable (fun t => exp (-t)) volume a b :=
      (by fun_prop : Continuous fun t : ℝ => exp (-t)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_of_le h.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hmax : max (b - a) 0 = b - a := max_eq_left (by linarith only [h])
    rw [hmax]
    have hexp : exp (-b) = exp (-a) * exp (-(b - a)) := by
      rw [← exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  · have hempty : Set.Ioc a b = ∅ := Set.Ioc_eq_empty (by linarith only [h])
    rw [hempty]
    simp [max_eq_right (by linarith only [h] : b - a ≤ 0)]

lemma ioc_integral_exp_neg_two (a b : ℝ) :
    (∫ t in Set.Ioc a b, exp (-2 * t)) =
      (exp (-2 * a) / 2) * (1 - exp (-2 * max (b - a) 0)) := by
  by_cases h : a < b
  · have hderiv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun t => -(exp (-2 * t) / 2)) (exp (-2 * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun t : ℝ => exp (-2 * t))
          (exp (-2 * t) * (-2)) t := by
        simpa only [Function.comp_def, mul_one] using
          (Real.hasDerivAt_exp (-2 * t)).comp t
            ((hasDerivAt_id t).const_mul (-2))
      have h2 := (h1.div_const 2).neg
      exact h2.congr_deriv (by ring)
    have hint : IntervalIntegrable (fun t => exp (-2 * t)) volume a b :=
      (by fun_prop : Continuous fun t : ℝ => exp (-2 * t)).intervalIntegrable
        _ _
    rw [← intervalIntegral.integral_of_le h.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hmax : max (b - a) 0 = b - a := max_eq_left (by linarith only [h])
    rw [hmax]
    have hexp : exp (-2 * b) = exp (-2 * a) * exp (-2 * (b - a)) := by
      rw [← exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  · have hempty : Set.Ioc a b = ∅ := Set.Ioc_eq_empty (by linarith only [h])
    rw [hempty]
    simp [max_eq_right (by linarith only [h] : b - a ≤ 0)]

lemma meet_integral_exp_neg (q q' : Strip) (p : PPIdx) :
    (∫ x in q.meet q' p, exp (-x)) =
      exp (-max q.x (q'.x - shift p)) *
        (1 - exp (-max (min (q.x + q.ℓ) (q'.x + q'.ℓ - shift p) -
          max q.x (q'.x - shift p)) 0)) := by
  rw [meet_eq_Ioc]
  exact ioc_integral_exp_neg _ _

lemma meet_integral_exp_neg_two (q q' : Strip) (p : PPIdx) :
    (∫ x in q.meet q' p, exp (-2 * x)) =
      (exp (-2 * max q.x (q'.x - shift p)) / 2) *
        (1 - exp (-2 * max (min (q.x + q.ℓ) (q'.x + q'.ℓ - shift p) -
          max q.x (q'.x - shift p)) 0)) := by
  rw [meet_eq_Ioc]
  exact ioc_integral_exp_neg_two _ _

lemma ff_formula (q q' : Strip) (p : PPIdx) :
    (∫ x in q.meet q' p, q.f x * q'.f (x + shift p)) =
      q.m * q'.m * exp (q.x + q'.x - shift p) *
        ∫ x in q.meet q' p, exp (-2 * x) := by
  have hfun : (∫ x in q.meet q' p, q.f x * q'.f (x + shift p)) =
      ∫ x in q.meet q' p,
        (q.m * q'.m * exp (q.x + q'.x - shift p)) * exp (-2 * x) := by
    apply setIntegral_congr_fun (by
      unfold Strip.meet Strip.band
      exact measurableSet_Ioc.inter
        (measurableSet_Ioc.preimage (measurable_id.add_const _)))
    intro x _
    have hexp : exp (q.x - x) * exp (q'.x - (x + shift p)) =
        exp (q.x + q'.x - shift p) * exp (-2 * x) := by
      rw [← exp_add, ← exp_add]
      congr 1
      ring
    unfold Strip.f
    calc q.m * exp (q.x - x) * (q'.m * exp (q'.x - (x + shift p)))
        = (q.m * q'.m) * (exp (q.x - x) * exp (q'.x - (x + shift p))) := by
          ring
      _ = q.m * q'.m * exp (q.x + q'.x - shift p) * exp (-2 * x) := by
          rw [hexp]; ring
  rw [hfun, integral_const_mul]

lemma bank_formula (q q' : Strip) (p : PPIdx) :
    (∫ x in q.meet q' p, q.f x * q'.f (x + shift p) *
        (q.bankAt x * q'.bankAt (x + shift p))) =
      q.m * q.b * q'.m * q'.b * exp ((q.x + q'.x - shift p) / 2) *
        ∫ x in q.meet q' p, exp (-x) := by
  have hfun : (∫ x in q.meet q' p, q.f x * q'.f (x + shift p) *
        (q.bankAt x * q'.bankAt (x + shift p))) =
      ∫ x in q.meet q' p,
        (q.m * q.b * q'.m * q'.b * exp ((q.x + q'.x - shift p) / 2)) *
          exp (-x) := by
    apply setIntegral_congr_fun (by
      unfold Strip.meet Strip.band
      exact measurableSet_Ioc.inter
        (measurableSet_Ioc.preimage (measurable_id.add_const _)))
    intro x _
    have hexp : exp (q.x - x) * exp (q'.x - (x + shift p)) *
          exp ((x - q.x) / 2) * exp ((x + shift p - q'.x) / 2) =
        exp ((q.x + q'.x - shift p) / 2) * exp (-x) := by
      rw [← exp_add, ← exp_add, ← exp_add, ← exp_add]
      congr 1
      ring
    unfold Strip.f Strip.bankAt
    calc q.m * exp (q.x - x) * (q'.m * exp (q'.x - (x + shift p))) *
          (q.b * exp ((x - q.x) / 2) * (q'.b * exp ((x + shift p - q'.x) / 2)))
        = (q.m * q.b * q'.m * q'.b) * (exp (q.x - x) *
            exp (q'.x - (x + shift p)) * exp ((x - q.x) / 2) *
            exp ((x + shift p - q'.x) / 2)) := by ring
      _ = q.m * q.b * q'.m * q'.b * exp ((q.x + q'.x - shift p) / 2) *
            exp (-x) := by rw [hexp]; ring
  rw [hfun, integral_const_mul]

lemma overlap_factor_le_one (δ : ℝ) :
    0 ≤ 1 - exp (-max δ 0) ∧ 1 - exp (-max δ 0) ≤ 1 := by
  have h1 : exp (-max δ 0) ≤ 1 := by
    rw [← exp_zero]
    exact exp_le_exp.mpr (by
      have := le_max_right δ 0
      linarith only [this])
  exact ⟨by linarith only [h1], by
    have := exp_pos (-max δ 0)
    linarith only [this]⟩

lemma overlap_factor_two_le_one (δ : ℝ) :
    0 ≤ 1 - exp (-2 * max δ 0) ∧ 1 - exp (-2 * max δ 0) ≤ 1 := by
  have h1 : exp (-2 * max δ 0) ≤ 1 := by
    rw [← exp_zero]
    exact exp_le_exp.mpr (by
      have := le_max_right δ 0
      linarith only [this])
  exact ⟨by linarith only [h1], by
    have := exp_pos (-2 * max δ 0)
    linarith only [this]⟩

lemma ff_decay (q q' : Strip) (p : PPIdx) :
    (∫ x in q.meet q' p, q.f x * q'.f (x + shift p)) ≤
      (q.m * q'.m / 2) * exp (-|q.x - (q'.x - shift p)|) := by
  rw [ff_formula, meet_integral_exp_neg_two]
  set δ := min (q.x + q.ℓ) (q'.x + q'.ℓ - shift p) -
    max q.x (q'.x - shift p) with hδ
  have hfac := (overlap_factor_two_le_one δ).2
  have hcoeff : (0 : ℝ) ≤ q.m * q'.m * exp (q.x + q'.x - shift p) *
      (exp (-2 * max q.x (q'.x - shift p)) / 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg q.weight.le q'.weight.le)
      (exp_pos _).le) (div_nonneg (exp_pos _).le (by norm_num))
  have hexp : q.m * q'.m * exp (q.x + q'.x - shift p) *
        (exp (-2 * max q.x (q'.x - shift p)) / 2) =
      (q.m * q'.m / 2) * exp (-|q.x - (q'.x - shift p)|) := by
    have harg : (q.x + q'.x - shift p) +
        (-2 * max q.x (q'.x - shift p)) = -|q.x - (q'.x - shift p)| := by
      rcases le_total q.x (q'.x - shift p) with h | h
      · rw [max_eq_right h, abs_of_nonpos (by linarith only [h])]
        ring
      · rw [max_eq_left h, abs_of_nonneg (by linarith only [h])]
        ring
    calc q.m * q'.m * exp (q.x + q'.x - shift p) *
          (exp (-2 * max q.x (q'.x - shift p)) / 2)
        = (q.m * q'.m / 2) * (exp (q.x + q'.x - shift p) *
            exp (-2 * max q.x (q'.x - shift p))) := by ring
      _ = (q.m * q'.m / 2) * exp (-|q.x - (q'.x - shift p)|) := by
          rw [← exp_add, harg]
  calc q.m * q'.m * exp (q.x + q'.x - shift p) *
        ((exp (-2 * max q.x (q'.x - shift p)) / 2) *
          (1 - exp (-2 * max δ 0)))
      = (q.m * q'.m * exp (q.x + q'.x - shift p) *
          (exp (-2 * max q.x (q'.x - shift p)) / 2)) *
          (1 - exp (-2 * max δ 0)) := by ring
    _ ≤ q.m * q'.m * exp (q.x + q'.x - shift p) *
          (exp (-2 * max q.x (q'.x - shift p)) / 2) :=
        mul_le_of_le_one_right hcoeff hfac
    _ = (q.m * q'.m / 2) * exp (-|q.x - (q'.x - shift p)|) := hexp

lemma bank_decay (q q' : Strip) (p : PPIdx) :
    (∫ x in q.meet q' p, q.f x * q'.f (x + shift p) *
        (q.bankAt x * q'.bankAt (x + shift p))) ≤
      q.m * q.b * q'.m * q'.b *
        exp (-|q.x - (q'.x - shift p)| / 2) := by
  rw [bank_formula, meet_integral_exp_neg]
  set δ := min (q.x + q.ℓ) (q'.x + q'.ℓ - shift p) -
    max q.x (q'.x - shift p) with hδ
  have hfac := (overlap_factor_le_one δ).2
  have hcoeff : (0 : ℝ) ≤ q.m * q.b * q'.m * q'.b *
      exp ((q.x + q'.x - shift p) / 2) *
      exp (-max q.x (q'.x - shift p)) := by
    refine mul_nonneg (mul_nonneg ?_ (exp_pos _).le) (exp_pos _).le
    exact mul_nonneg (mul_nonneg (mul_nonneg q.weight.le
      (strip_b_pos q).le) q'.weight.le) (strip_b_pos q').le
  have hexp : q.m * q.b * q'.m * q'.b *
        exp ((q.x + q'.x - shift p) / 2) *
        exp (-max q.x (q'.x - shift p)) =
      q.m * q.b * q'.m * q'.b *
        exp (-|q.x - (q'.x - shift p)| / 2) := by
    have harg : (q.x + q'.x - shift p) / 2 +
        (-max q.x (q'.x - shift p)) =
        -|q.x - (q'.x - shift p)| / 2 := by
      rcases le_total q.x (q'.x - shift p) with h | h
      · rw [max_eq_right h, abs_of_nonpos (by linarith only [h])]
        ring
      · rw [max_eq_left h, abs_of_nonneg (by linarith only [h])]
        ring
    calc q.m * q.b * q'.m * q'.b *
          exp ((q.x + q'.x - shift p) / 2) *
          exp (-max q.x (q'.x - shift p))
        = q.m * q.b * q'.m * q'.b * (exp ((q.x + q'.x - shift p) / 2) *
            exp (-max q.x (q'.x - shift p))) := by ring
      _ = q.m * q.b * q'.m * q'.b *
            exp (-|q.x - (q'.x - shift p)| / 2) := by
          rw [← exp_add, harg]
  calc q.m * q.b * q'.m * q'.b * exp ((q.x + q'.x - shift p) / 2) *
        (exp (-max q.x (q'.x - shift p)) * (1 - exp (-max δ 0)))
      = (q.m * q.b * q'.m * q'.b * exp ((q.x + q'.x - shift p) / 2) *
          exp (-max q.x (q'.x - shift p))) * (1 - exp (-max δ 0)) := by ring
    _ ≤ q.m * q.b * q'.m * q'.b * exp ((q.x + q'.x - shift p) / 2) *
          exp (-max q.x (q'.x - shift p)) :=
        mul_le_of_le_one_right hcoeff hfac
    _ = q.m * q.b * q'.m * q'.b *
          exp (-|q.x - (q'.x - shift p)| / 2) := hexp

lemma ff_integral_nonneg (q q' : Strip) (p : PPIdx) :
    0 ≤ ∫ x in q.meet q' p, q.f x * q'.f (x + shift p) :=
  integral_nonneg fun x => mul_nonneg (f_nonneg q x) (f_nonneg q' _)

lemma bank_integral_nonneg (q q' : Strip) (p : PPIdx) :
    0 ≤ ∫ x in q.meet q' p, q.f x * q'.f (x + shift p) *
      (q.bankAt x * q'.bankAt (x + shift p)) :=
  integral_nonneg fun x => mul_nonneg
    (mul_nonneg (f_nonneg q x) (f_nonneg q' _))
    (mul_nonneg (bankAt_nonneg q x) (bankAt_nonneg q' _))

end ClosureHwMeetKernelExactAux

open ClosureHwMeetKernelExactAux in
theorem Conjectures.Bsd.ClosureHwMeetKernelExact : (∀ (q q' : OAI.NumberTheory.RankCircuits.Assembly.Strip) (p : Conjectures.Bsd.SeedTests.Window.PPIdx), q.meet q' p = Set.Ioc (max q.x (q'.x - Conjectures.Bsd.SeedTests.Window.shift p)) (min (q.x + q.ℓ) (q'.x + q'.ℓ - Conjectures.Bsd.SeedTests.Window.shift p)) ∧ (MeasureTheory.volume (q.meet q' p)).toReal = max (min (q.x + q.ℓ) (q'.x + q'.ℓ - Conjectures.Bsd.SeedTests.Window.shift p) - max q.x (q'.x - Conjectures.Bsd.SeedTests.Window.shift p)) 0 ∧ MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => Real.exp (-x)) = Real.exp (-(max q.x (q'.x - Conjectures.Bsd.SeedTests.Window.shift p))) * (1 - Real.exp (-max (min (q.x + q.ℓ) (q'.x + q'.ℓ - Conjectures.Bsd.SeedTests.Window.shift p) - max q.x (q'.x - Conjectures.Bsd.SeedTests.Window.shift p)) 0)) ∧ MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => Real.exp (-2 * x)) = (Real.exp (-2 * (max q.x (q'.x - Conjectures.Bsd.SeedTests.Window.shift p))) / 2) * (1 - Real.exp (-2 * max (min (q.x + q.ℓ) (q'.x + q'.ℓ - Conjectures.Bsd.SeedTests.Window.shift p) - max q.x (q'.x - Conjectures.Bsd.SeedTests.Window.shift p)) 0)) ∧ MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p)) = q.m * q'.m * Real.exp (q.x + q'.x - Conjectures.Bsd.SeedTests.Window.shift p) * MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => Real.exp (-2 * x)) ∧ MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (q.bankAt x * q'.bankAt (x + Conjectures.Bsd.SeedTests.Window.shift p))) = q.m * q.b * q'.m * q'.b * Real.exp ((q.x + q'.x - Conjectures.Bsd.SeedTests.Window.shift p) / 2) * MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => Real.exp (-x)) ∧ 0 ≤ MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p)) ∧ MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p)) ≤ (q.m * q'.m / 2) * Real.exp (-|q.x - (q'.x - Conjectures.Bsd.SeedTests.Window.shift p)|) ∧ 0 ≤ MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (q.bankAt x * q'.bankAt (x + Conjectures.Bsd.SeedTests.Window.shift p))) ∧ MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (q.bankAt x * q'.bankAt (x + Conjectures.Bsd.SeedTests.Window.shift p))) ≤ q.m * q.b * q'.m * q'.b * Real.exp (-|q.x - (q'.x - Conjectures.Bsd.SeedTests.Window.shift p)| / 2)) ∧ (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), (∑ a, MeasureTheory.integral (MeasureTheory.volume.restrict ((L.slot (L.step a).low).meet (L.slot (L.step a).high) (L.step a).q)) (fun x => (L.slot (L.step a).low).f x * (L.slot (L.step a).high).f (x + Conjectures.Bsd.SeedTests.Window.shift (L.step a).q))) ≤ ∑ a, (((L.slot (L.step a).low).m * (L.slot (L.step a).high).m / 2) * Real.exp (-|(L.slot (L.step a).low).x - ((L.slot (L.step a).high).x - Conjectures.Bsd.SeedTests.Window.shift (L.step a).q)|)) ∧ (∑ a, MeasureTheory.integral (MeasureTheory.volume.restrict ((L.slot (L.step a).low).meet (L.slot (L.step a).high) (L.step a).q)) (fun x => (L.slot (L.step a).low).f x * (L.slot (L.step a).high).f (x + Conjectures.Bsd.SeedTests.Window.shift (L.step a).q) * ((L.slot (L.step a).low).bankAt x * (L.slot (L.step a).high).bankAt (x + Conjectures.Bsd.SeedTests.Window.shift (L.step a).q)))) ≤ ∑ a, ((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b * Real.exp (-|(L.slot (L.step a).low).x - ((L.slot (L.step a).high).x - Conjectures.Bsd.SeedTests.Window.shift (L.step a).q)| / 2))) := by
  refine ⟨?_, ?_⟩
  · intro q q' p
    exact ⟨meet_eq_Ioc q q' p, meet_volume_toReal q q' p,
      meet_integral_exp_neg q q' p, meet_integral_exp_neg_two q q' p,
      ff_formula q q' p, bank_formula q q' p,
      ff_integral_nonneg q q' p, ff_decay q q' p,
      bank_integral_nonneg q q' p, bank_decay q q' p⟩
  · intro I E _ _ L
    exact ⟨Finset.sum_le_sum fun a _ => ff_decay (L.slot (L.step a).low)
        (L.slot (L.step a).high) (L.step a).q,
      Finset.sum_le_sum fun a _ => bank_decay (L.slot (L.step a).low)
        (L.slot (L.step a).high) (L.step a).q⟩
