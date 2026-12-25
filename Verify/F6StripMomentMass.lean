import Mathlib
import Conjectures.Bsd.ClosureUpperAirClutchV1.AcStadiumClutchIfaces

/- Explicit strip mass and moment formulas for the bank/cover side of
the scalar bound: `mass = m * (1 - exp (-ell))`,
`moment (1/2) = m * b * exp (x/2) * ell`,
`moment (-1/2) = m * b * exp (-x/2) * (1 - exp (-ell))`, hence the
per-slot cover product `moment (-1/2) * moment (1/2)` equals
`(m * b) ^ 2 * ell * (1 - exp (-ell))`, and for every layout slot this
quantity is bounded by `Layout.cover`. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwStripMomentMassAux

lemma f_nonneg (q : Strip) (x : ℝ) : 0 ≤ q.f x :=
  mul_nonneg q.weight.le (exp_pos _).le

lemma bankAt_nonneg (q : Strip) (x : ℝ) : 0 ≤ q.bankAt x :=
  mul_nonneg (lt_of_lt_of_le zero_lt_one q.bank_one).le (exp_pos _).le

lemma slot_moment_nonneg (q : Strip) (a : ℝ) : 0 ≤ q.moment a := by
  unfold Strip.moment
  apply MeasureTheory.integral_nonneg
  intro x
  exact mul_nonneg (mul_nonneg (f_nonneg q x) (bankAt_nonneg q x))
    (exp_pos _).le

lemma moment_nonneg {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    (a : ℝ) : 0 ≤ L.moment a := by
  unfold Layout.moment
  exact Finset.sum_nonneg fun i _ => slot_moment_nonneg _ _

lemma band_integral_exp_neg (q : Strip) (c : ℝ) :
    (∫ t in q.band, c * exp (-t)) =
      c * (exp (-q.x) - exp (-(q.x + q.ℓ))) := by
  have hderiv : ∀ t ∈ Set.uIcc q.x (q.x + q.ℓ),
      HasDerivAt (fun t => -exp (-t)) (exp (-t)) t := by
    intro t _
    simpa only [Pi.neg_def, Function.comp_def, mul_neg, mul_one, neg_neg]
      using ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).neg
  have hint : IntervalIntegrable (fun t => exp (-t)) volume q.x (q.x + q.ℓ) :=
    (by fun_prop : Continuous fun t : ℝ => exp (-t)).intervalIntegrable _ _
  unfold Strip.band
  rw [← intervalIntegral.integral_of_le (by linarith [q.pos]),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

lemma mass_formula (q : Strip) : q.mass = q.m * (1 - exp (-q.ℓ)) := by
  have hfun : (∫ t in q.band, q.f t) =
      ∫ t in q.band, (q.m * exp q.x) * exp (-t) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t _
    unfold Strip.f
    rw [show q.x - t = q.x + (-t) by ring, exp_add]
    ring
  unfold Strip.mass
  rw [hfun, band_integral_exp_neg]
  have h1 : exp q.x * exp (-q.x) = 1 := by
    rw [← exp_add]; simp
  have h2 : exp q.x * exp (-(q.x + q.ℓ)) = exp (-q.ℓ) := by
    rw [← exp_add]
    congr 1
    ring
  calc q.m * exp q.x * (exp (-q.x) - exp (-(q.x + q.ℓ)))
      = q.m * (exp q.x * exp (-q.x) - exp q.x * exp (-(q.x + q.ℓ))) := by
        ring
    _ = q.m * (1 - exp (-q.ℓ)) := by rw [h1, h2]

lemma moment_half (q : Strip) :
    q.moment (1 / 2) = q.m * q.b * exp (q.x / 2) * q.ℓ := by
  have hfun : (∫ t in q.band, q.f t * q.bankAt t * exp ((1 / 2) * t)) =
      ∫ _t in q.band, q.m * q.b * exp (q.x / 2) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t _
    have hexp : q.f t * q.bankAt t * exp ((1 / 2) * t) =
        (q.m * q.b) * exp ((q.x - t) + (t - q.x) / 2 + (1 / 2) * t) := by
      unfold Strip.f Strip.bankAt
      rw [exp_add, exp_add]
      ring
    show q.f t * q.bankAt t * exp ((1 / 2) * t) = q.m * q.b * exp (q.x / 2)
    rw [hexp, show (q.x - t) + (t - q.x) / 2 + (1 / 2) * t = q.x / 2 by ring]
  unfold Strip.moment
  rw [hfun, integral_const]
  have hvol : (volume.restrict q.band).real Set.univ = q.ℓ := by
    unfold MeasureTheory.Measure.real Strip.band
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    simp only [add_sub_cancel_left, ENNReal.toReal_ofReal q.pos.le]
  rw [hvol, smul_eq_mul]
  ring

lemma moment_neg_half (q : Strip) :
    q.moment (-1 / 2) = q.m * q.b * exp (-q.x / 2) * (1 - exp (-q.ℓ)) := by
  have hfun : (∫ t in q.band, q.f t * q.bankAt t * exp ((-1 / 2) * t)) =
      ∫ t in q.band, (q.m * q.b * exp (q.x / 2)) * exp (-t) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t _
    have hexp : q.f t * q.bankAt t * exp ((-1 / 2) * t) =
        (q.m * q.b) * exp ((q.x - t) + (t - q.x) / 2 + (-1 / 2) * t) := by
      unfold Strip.f Strip.bankAt
      rw [exp_add, exp_add]
      ring
    show q.f t * q.bankAt t * exp ((-1 / 2) * t) =
      (q.m * q.b * exp (q.x / 2)) * exp (-t)
    rw [hexp,
      show (q.x - t) + (t - q.x) / 2 + (-1 / 2) * t = q.x / 2 + (-t) by ring,
      exp_add]
    ring
  unfold Strip.moment
  rw [hfun, band_integral_exp_neg]
  have h1 : exp (q.x / 2) * exp (-q.x) = exp (-q.x / 2) := by
    rw [← exp_add]
    congr 1
    ring
  have h2 : exp (q.x / 2) * exp (-(q.x + q.ℓ)) =
      exp (-q.x / 2) * exp (-q.ℓ) := by
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  calc q.m * q.b * exp (q.x / 2) * (exp (-q.x) - exp (-(q.x + q.ℓ)))
      = q.m * q.b * (exp (q.x / 2) * exp (-q.x) -
          exp (q.x / 2) * exp (-(q.x + q.ℓ))) := by ring
    _ = q.m * q.b * exp (-q.x / 2) * (1 - exp (-q.ℓ)) := by
        rw [h1, h2]; ring

lemma moment_product (q : Strip) :
    q.moment (-1 / 2) * q.moment (1 / 2) =
      (q.m * q.b) ^ 2 * q.ℓ * (1 - exp (-q.ℓ)) := by
  rw [moment_neg_half, moment_half]
  have h : exp (-q.x / 2) * exp (q.x / 2) = 1 := by
    rw [← exp_add, show -q.x / 2 + q.x / 2 = 0 by ring, exp_zero]
  calc q.m * q.b * exp (-q.x / 2) * (1 - exp (-q.ℓ)) *
        (q.m * q.b * exp (q.x / 2) * q.ℓ)
      = (q.m * q.b) ^ 2 * q.ℓ * (1 - exp (-q.ℓ)) *
          (exp (-q.x / 2) * exp (q.x / 2)) := by ring
    _ = (q.m * q.b) ^ 2 * q.ℓ * (1 - exp (-q.ℓ)) := by rw [h]; ring

end ClosureHwStripMomentMassAux

open ClosureHwStripMomentMassAux in
theorem Conjectures.Bsd.ClosureHwStripMomentMass : (∀ (q : OAI.NumberTheory.RankCircuits.Assembly.Strip), q.mass = q.m * (1 - Real.exp (-q.ℓ)) ∧ q.moment (1 / 2) = q.m * q.b * Real.exp (q.x / 2) * q.ℓ ∧ q.moment (-1 / 2) = q.m * q.b * Real.exp (-q.x / 2) * (1 - Real.exp (-q.ℓ)) ∧ q.moment (-1 / 2) * q.moment (1 / 2) = (q.m * q.b) ^ 2 * q.ℓ * (1 - Real.exp (-q.ℓ)) ∧ 0 ≤ 1 - Real.exp (-q.ℓ) ∧ 1 - Real.exp (-q.ℓ) ≤ q.ℓ) ∧ (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) (i : I × Bool), ((L.slot i).m * (L.slot i).b) ^ 2 * (L.slot i).ℓ * (1 - Real.exp (-(L.slot i).ℓ)) ≤ L.cover) := by
  refine ⟨?_, ?_⟩
  · intro q
    refine ⟨mass_formula q, moment_half q, moment_neg_half q,
      moment_product q, ?_, ?_⟩
    · have h : exp (-q.ℓ) ≤ 1 := by
        rw [← exp_zero]
        exact exp_le_exp.mpr (by linarith [q.pos.le])
      linarith only [h]
    · have h := Real.add_one_le_exp (-q.ℓ)
      linarith only [h]
  · intro I E _ _ L i
    have ha : (L.slot i).moment (-1 / 2) ≤ L.moment (-1 / 2) := by
      unfold Layout.moment
      exact Finset.single_le_sum
        (fun j _ => slot_moment_nonneg (L.slot j) _) (Finset.mem_univ i)
    have hb : (L.slot i).moment (1 / 2) ≤ L.moment (1 / 2) := by
      unfold Layout.moment
      exact Finset.single_le_sum
        (fun j _ => slot_moment_nonneg (L.slot j) _) (Finset.mem_univ i)
    rw [← moment_product (L.slot i)]
    unfold Layout.cover
    exact mul_le_mul ha hb (slot_moment_nonneg _ _) (moment_nonneg L _)
