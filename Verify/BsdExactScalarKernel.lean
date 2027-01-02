import Mathlib
import Verify.BsdBalletExactScores
import Conjectures.Bsd.ClosureHwClutchScalarKmono

/- BSD exactScalar attack 2027-01-02.
   Infrastructure toward the uniform exact scalar bound:
   - exactScalar is monotone in K (K may be raised freely);
   - slot mass/moments in closed form, 10^6 * mass^2 <= cover;
   - canonical Gaussian tracks exist for every S, theta, with the
     per-step reward factorising over the meet (prime-kernel form).
   No unconditional supply is claimed: the remaining core is the
   prime-kernel estimate for the sum over steps. -/

noncomputable section

open MeasureTheory Real
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.SeedTests.Window
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir
open BalletExact

namespace ExactScalarKernel

variable {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
variable {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}

/-- exactScalar is monotone in `K`. -/
theorem exactScalar_mono (G : Gear r) (R : Tracks S θ) (χ : Color)
    {K K' : ℝ} (hK : K ≤ K') (h : exactScalar L G R χ K) :
    exactScalar L G R χ K' := by
  have hprice := Conjectures.Bsd.ClosureHwClutchScalarKmono.1
  have hcover := (Conjectures.Bsd.ClosureHwClutchScalarKmono.2.1 L θ).2.1
  have hwind := (Conjectures.Bsd.ClosureHwClutchScalarKmono.2.2.1 L G).2.2.1
  have hblem : 0 ≤ layoutBlemish L :=
    Finset.sum_nonneg fun i _ => (hprice (L.slot i) L.d).1
  have hbuy : 0 ≤ ∑ i, buy (L.slot i) * loss (L.slot i) L.d :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (hprice (L.slot i) L.d).2.1.le (hprice (L.slot i) L.d).2.2.1
  unfold exactScalar at h ⊢
  have h1 : wind L.d * (L.reward R χ - L.cover - K' * layoutError L θ) ≤
      wind L.d * (L.reward R χ - L.cover - K * layoutError L θ) := by
    have hw : 0 ≤ wind L.d := by linarith only [hwind]
    have : (0:ℝ) ≤ wind L.d * ((K' - K) * layoutError L θ) :=
      mul_nonneg hw (mul_nonneg (sub_nonneg.mpr hK) hcover)
    linarith only [this]
  have h2 : (0:ℝ) ≤ (K' - K) * ((5 / 4) * layoutBlemish L +
      2 * ∑ i, buy (L.slot i) * loss (L.slot i) L.d) :=
    mul_nonneg (sub_nonneg.mpr hK) (by linarith only [hblem, hbuy])
  linarith only [h, h1, h2]

private lemma integral_exp_neg_Ioc (a b : ℝ) :
    ∫ x in Set.Ioc a b, Real.exp (-x) = Real.exp (-a) - Real.exp (-b) := by
  rw [← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact integral_exp_neg_Icc a b

/-- Slot mass in closed form. -/
theorem strip_mass_eq (q : Strip) :
    q.mass = q.m * (1 - Real.exp (-q.ℓ)) := by
  unfold Strip.mass Strip.band
  have hfun : (fun x => q.f x) =
      fun x => (q.m * Real.exp q.x) * Real.exp (-x) := by
    funext x
    unfold Strip.f
    rw [Real.exp_sub]
    ring
  rw [hfun, MeasureTheory.integral_const_mul, integral_exp_neg_Ioc]
  rw [Real.exp_sub]
  field_simp
  ring

/-- Slot negative moment in closed form. -/
theorem strip_moment_neg_eq (q : Strip) :
    q.moment (-1 / 2) =
      q.b * q.m * Real.exp (-q.x / 2) * (1 - Real.exp (-q.ℓ)) := by
  unfold Strip.moment Strip.band
  have hfun : (fun x => q.f x * q.bankAt x * Real.exp (-1 / 2 * x)) =
      fun x => (q.b * q.m * Real.exp (q.x / 2)) * Real.exp (-x) := by
    funext x
    unfold Strip.f Strip.bankAt
    have hexp : Real.exp (q.x - x) * Real.exp ((x - q.x) / 2) *
        Real.exp (-1 / 2 * x) = Real.exp (q.x / 2) * Real.exp (-x) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc q.m * Real.exp (q.x - x) * (q.b * Real.exp ((x - q.x) / 2)) *
          Real.exp (-1 / 2 * x)
        = (q.b * q.m) * (Real.exp (q.x - x) * Real.exp ((x - q.x) / 2) *
            Real.exp (-1 / 2 * x)) := by ring
      _ = (q.b * q.m * Real.exp (q.x / 2)) * Real.exp (-x) := by
          rw [hexp]; ring
  rw [hfun, MeasureTheory.integral_const_mul, integral_exp_neg_Ioc]
  rw [Real.exp_sub, Real.exp_sub]
  have he : Real.exp (q.x / 2) * Real.exp (-q.x) = Real.exp (-q.x / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (q.x / 2) * (Real.exp (-q.x) * Real.exp (-q.ℓ)) =
      Real.exp (-q.x / 2) * Real.exp (-q.ℓ) := by
    rw [← mul_assoc, he]
  calc q.b * q.m * Real.exp (q.x / 2) *
        (Real.exp (-q.x) - Real.exp (-q.x) * Real.exp (-q.ℓ))
      = q.b * q.m * (Real.exp (q.x / 2) * Real.exp (-q.x) -
          Real.exp (q.x / 2) * (Real.exp (-q.x) * Real.exp (-q.ℓ))) := by ring
    _ = q.b * q.m * Real.exp (-q.x / 2) * (1 - Real.exp (-q.ℓ)) := by
        rw [he, he2]; ring

/-- Slot positive moment in closed form. -/
theorem strip_moment_pos_eq (q : Strip) :
    q.moment (1 / 2) = q.b * q.m * Real.exp (q.x / 2) * q.ℓ := by
  unfold Strip.moment Strip.band
  have hfun : (fun x => q.f x * q.bankAt x * Real.exp (1 / 2 * x)) =
      fun _ => q.b * q.m * Real.exp (q.x / 2) := by
    funext x
    unfold Strip.f Strip.bankAt
    have hexp : Real.exp (q.x - x) * Real.exp ((x - q.x) / 2) *
        Real.exp (1 / 2 * x) = Real.exp (q.x / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc q.m * Real.exp (q.x - x) * (q.b * Real.exp ((x - q.x) / 2)) *
          Real.exp (1 / 2 * x)
        = (q.b * q.m) * (Real.exp (q.x - x) * Real.exp ((x - q.x) / 2) *
            Real.exp (1 / 2 * x)) := by ring
      _ = q.b * q.m * Real.exp (q.x / 2) := by rw [hexp]; ring
  rw [hfun, MeasureTheory.integral_const, Real.volume_Ioc]
  simp [smul_eq_mul]
  ring

private lemma strip_moment_nonneg (q : Strip) (a : ℝ) :
    0 ≤ q.moment a := by
  unfold Strip.moment
  apply MeasureTheory.integral_nonneg
  intro x
  have hb : 0 < q.b := lt_of_lt_of_le zero_lt_one q.bank_one
  unfold Strip.f Strip.bankAt
  positivity

private lemma strip_mass_nonneg (q : Strip) : 0 ≤ q.mass := by
  rw [strip_mass_eq]
  have h : Real.exp (-q.ℓ) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith only [q.pos.le]
  exact mul_nonneg q.weight.le (by linarith only [h])

/-- Per-slot moment product dominates `10^6 * mass^2`
    (bank `b >= 1000`, and `ℓ >= 1 - exp (-ℓ)`). -/
theorem strip_moment_prod_ge (q : Strip) :
    1000000 * q.mass ^ 2 ≤ q.moment (-1 / 2) * q.moment (1 / 2) := by
  rw [strip_mass_eq, strip_moment_neg_eq, strip_moment_pos_eq]
  have hb : (1000:ℝ) ≤ q.b := by linarith only [q.bank, q.clip.le]
  have hℓ : 0 ≤ 1 - Real.exp (-q.ℓ) := by
    have h : Real.exp (-q.ℓ) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith only [q.pos.le]
    linarith only [h]
  have hℓ2 : 1 - Real.exp (-q.ℓ) ≤ q.ℓ := by
    have h := Real.add_one_le_exp (-q.ℓ)
    linarith only [h]
  have hexp : Real.exp (-q.x / 2) * Real.exp (q.x / 2) = 1 := by
    rw [← Real.exp_add]
    simp
  have hprod : q.b * q.m * Real.exp (-q.x / 2) * (1 - Real.exp (-q.ℓ)) *
        (q.b * q.m * Real.exp (q.x / 2) * q.ℓ) =
      q.b ^ 2 * q.m ^ 2 * (1 - Real.exp (-q.ℓ)) * q.ℓ := by
    calc _ = (q.b ^ 2 * q.m ^ 2 * (1 - Real.exp (-q.ℓ)) * q.ℓ) *
          (Real.exp (-q.x / 2) * Real.exp (q.x / 2)) := by ring
      _ = _ := by rw [hexp, mul_one]
  rw [hprod]
  have hm : (0:ℝ) ≤ q.m ^ 2 * (1 - Real.exp (-q.ℓ)) :=
    mul_nonneg (sq_nonneg _) hℓ
  calc 1000000 * (q.m * (1 - Real.exp (-q.ℓ))) ^ 2
      = 1000000 * (q.m ^ 2 * (1 - Real.exp (-q.ℓ))) *
          (1 - Real.exp (-q.ℓ)) := by ring
    _ ≤ q.b ^ 2 * (q.m ^ 2 * (1 - Real.exp (-q.ℓ))) * q.ℓ := by
        apply mul_le_mul _ hℓ2 hℓ (by positivity)
        have hb2 : (1000000:ℝ) ≤ q.b ^ 2 := by nlinarith only [hb]
        exact mul_le_mul_of_nonneg_right hb2 hm
    _ = q.b ^ 2 * q.m ^ 2 * (1 - Real.exp (-q.ℓ)) * q.ℓ := by ring

/-- Cover dominates `10^6 * mass^2` (Cauchy--Schwarz over slots).
    This is the quadratic cover help against the linear debit term;
    it alone does not absorb debit when `g^2 >> charge`, which needs
    the spread/blemish tradeoff or the kernel estimate. -/
theorem mass_sq_le_cover : 1000000 * L.mass ^ 2 ≤ L.cover := by
  have hslot : ∀ i : I × Bool,
      1000 * (L.slot i).mass ≤
        Real.sqrt ((L.slot i).moment (-1 / 2)) *
          Real.sqrt ((L.slot i).moment (1 / 2)) := by
    intro i
    rw [← Real.sqrt_mul (strip_moment_nonneg _ _)]
    have h := strip_moment_prod_ge (L.slot i)
    have hm := strip_mass_nonneg (L.slot i)
    have hsq : (1000 * (L.slot i).mass) ^ 2 ≤
        (L.slot i).moment (-1 / 2) * (L.slot i).moment (1 / 2) := by
      linarith only [h]
    calc 1000 * (L.slot i).mass
        = Real.sqrt ((1000 * (L.slot i).mass) ^ 2) := by
          rw [Real.sqrt_sq (by linarith only [hm])]
      _ ≤ _ := Real.sqrt_le_sqrt hsq
  have hsum : 1000 * L.mass ≤
      ∑ i, Real.sqrt ((L.slot i).moment (-1 / 2)) *
        Real.sqrt ((L.slot i).moment (1 / 2)) := by
    unfold Layout.mass
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hslot i
  have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt ((L.slot i).moment (-1 / 2)))
    (fun i => Real.sqrt ((L.slot i).moment (1 / 2)))
  rw [Finset.sum_congr rfl (g := fun i => (L.slot i).moment (-1 / 2))
        (fun i _ => Real.sq_sqrt (strip_moment_nonneg _ _)),
      Finset.sum_congr rfl (g := fun i => (L.slot i).moment (1 / 2))
        (fun i _ => Real.sq_sqrt (strip_moment_nonneg _ _))] at hcauchy
  have hmass : 0 ≤ L.mass :=
    Finset.sum_nonneg fun i _ => strip_mass_nonneg (L.slot i)
  unfold Layout.cover Layout.moment
  have hsq : (1000 * L.mass) ^ 2 ≤
      (∑ i, (L.slot i).moment (-1 / 2)) *
        (∑ i, (L.slot i).moment (1 / 2)) :=
    le_trans (sq_le_sq' (by linarith only [hmass, hsum,
      Finset.sum_nonneg (s := Finset.univ)
        (fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))])
      hsum) hcauchy
  linarith only [hsq]

private theorem rot_preserving (φ : ℝ) :
    MeasureTheory.MeasurePreserving (rot φ) (gauss.prod gauss)
      (gauss.prod gauss) := by
  have h : rot φ = ⇑(ContinuousLinearMap.rotation (E := ℝ) φ) := by
    funext v
    rfl
  rw [h]
  refine ⟨(ContinuousLinearMap.rotation (E := ℝ) φ).measurable, ?_⟩
  exact ProbabilityTheory.IsGaussian.map_rotation_eq_self
    (by simp [ProbabilityTheory.integral_id_gaussianReal]) φ

/-- Canonical Gaussian tracks for every `S`, `θ`. -/
def canonicalTracks (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) :
    Tracks S θ where
  rail p _ := {
    μ := MeasureTheory.volume.prod (gauss.prod gauss)
    marginal := (MeasureTheory.MeasurePreserving.id
      MeasureTheory.volume).prod MeasureTheory.measurePreserving_fst
    invariant := (MeasureTheory.measurePreserving_add_right
      MeasureTheory.volume (logp p)).prod (rot_preserving (θ p)) }

theorem canonicalTracks_μ (p : Nat.Primes) (hp : p ∈ S) :
    ((canonicalTracks S θ).rail p hp).μ =
      MeasureTheory.volume.prod (gauss.prod gauss) := rfl

#check @exactScalar_mono
#check @strip_mass_eq
#check @strip_moment_prod_ge
#check @mass_sq_le_cover
#check @canonicalTracks

end ExactScalarKernel

end
