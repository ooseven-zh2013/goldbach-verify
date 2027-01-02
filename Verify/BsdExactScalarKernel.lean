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

private lemma integral_exp_neg_Ioc {a b : ℝ} (h : a ≤ b) :
    ∫ x in Set.Ioc a b, Real.exp (-x) = Real.exp (-a) - Real.exp (-b) := by
  rw [← intervalIntegral.integral_of_le h]
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun x => -Real.exp (-x)) (Real.exp (-x)) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x))
        (-Real.exp (-x)) x := by
      have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      simpa only [Function.comp_def, mul_neg, mul_one] using h
    have h2 := h1.const_mul (-1 : ℝ)
    convert h2 using 1
    · funext y
      ring
    · ring
  have hint : IntervalIntegrable (fun x => Real.exp (-x))
      MeasureTheory.volume a b :=
    (by fun_prop : Continuous fun x => Real.exp (-x)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Slot mass in closed form. -/
theorem strip_mass_eq (q : Strip) :
    q.mass = q.m * (1 - Real.exp (-q.ℓ)) := by
  unfold Strip.mass Strip.band
  have hfun : (fun x => q.f x) =
      fun x => (q.m * Real.exp q.x) * Real.exp (-x) := by
    funext x
    unfold Strip.f
    have hexp : Real.exp (q.x - x) = Real.exp q.x * Real.exp (-x) := by
      rw [← Real.exp_add, show q.x + -x = q.x - x by ring]
    rw [hexp]
    exact (mul_assoc _ _ _).symm
  have hexpint : ∫ x in Set.Ioc q.x (q.x + q.ℓ), Real.exp (-x) =
      Real.exp (-q.x) - Real.exp (-(q.x + q.ℓ)) :=
    integral_exp_neg_Ioc (by linarith only [q.pos.le])
  simp only [hfun, MeasureTheory.integral_const_mul, hexpint]
  have hsplit : Real.exp (-(q.x + q.ℓ)) =
      Real.exp (-q.x) * Real.exp (-q.ℓ) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : Real.exp q.x * Real.exp (-q.x) = 1 := by
    rw [← Real.exp_add]; simp
  rw [hsplit]
  calc q.m * Real.exp q.x *
        (Real.exp (-q.x) - Real.exp (-q.x) * Real.exp (-q.ℓ))
      = q.m * (Real.exp q.x * Real.exp (-q.x)) *
          (1 - Real.exp (-q.ℓ)) := by ring
    _ = q.m * (1 - Real.exp (-q.ℓ)) := by rw [h1]; ring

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
  rw [hfun, MeasureTheory.integral_const_mul, integral_exp_neg_Ioc (by linarith only [q.pos.le])]
  have hsplit : Real.exp (-(q.x + q.ℓ)) =
      Real.exp (-q.x) * Real.exp (-q.ℓ) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]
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
      _ = q.b * q.m * Real.exp (q.x / 2) := by rw [hexp]
  rw [hfun, MeasureTheory.integral_const, MeasureTheory.Measure.real,
    MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioc,
    show q.x + q.ℓ - q.x = q.ℓ by ring,
    ENNReal.toReal_ofReal q.pos.le, smul_eq_mul]
  ring

private lemma strip_moment_nonneg (q : Strip) (a : ℝ) :
    0 ≤ q.moment a := by
  unfold Strip.moment
  apply MeasureTheory.integral_nonneg
  intro x
  have hb : 0 < q.b := lt_of_lt_of_le zero_lt_one q.bank_one
  unfold Strip.f Strip.bankAt
  exact mul_nonneg (mul_nonneg (mul_nonneg q.weight.le
    (Real.exp_pos _).le) (mul_nonneg hb.le (Real.exp_pos _).le))
    (Real.exp_pos _).le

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
    rw [← Real.exp_add, show -q.x / 2 + q.x / 2 = (0:ℝ) by ring,
      Real.exp_zero]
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
  have hsq1 : (∑ i, Real.sqrt ((L.slot i).moment (-1 / 2)) ^ 2) =
      ∑ i, (L.slot i).moment (-1 / 2) :=
    Finset.sum_congr rfl fun i _ =>
      Real.sq_sqrt (strip_moment_nonneg _ _)
  have hsq2 : (∑ i, Real.sqrt ((L.slot i).moment (1 / 2)) ^ 2) =
      ∑ i, (L.slot i).moment (1 / 2) :=
    Finset.sum_congr rfl fun i _ =>
      Real.sq_sqrt (strip_moment_nonneg _ _)
  rw [hsq1, hsq2] at hcauchy
  have hmass : 0 ≤ L.mass :=
    Finset.sum_nonneg fun i _ => strip_mass_nonneg (L.slot i)
  unfold Layout.cover Layout.moment
  have hsumnonneg : 0 ≤ ∑ i, Real.sqrt ((L.slot i).moment (-1 / 2)) *
      Real.sqrt ((L.slot i).moment (1 / 2)) :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq : (1000 * L.mass) ^ 2 ≤
      (∑ i, (L.slot i).moment (-1 / 2)) *
        (∑ i, (L.slot i).moment (1 / 2)) :=
    le_trans (sq_le_sq' (by linarith only [hmass, hsumnonneg]) hsum)
      hcauchy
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


private lemma clip_continuous (a : ℝ) : Continuous (clip a) := by
  unfold clip
  fun_prop

private lemma clip_integral (φ a b : ℝ) :
    ∫ y : ℝ × ℝ, clip a y.1 * clip b (rot φ y).1
        ∂(gauss.prod gauss) = clipCov φ a b := by
  unfold clipCov pair
  rw [MeasureTheory.integral_map]
  · apply MeasureTheory.integral_congr_ae
    filter_upwards with y
    rfl
  · unfold pairAt
    fun_prop
  · exact (((clip_continuous a).comp continuous_fst).mul
      ((clip_continuous b).comp continuous_snd)).aestronglyMeasurable

private lemma clip_prod_integrable (φ a b : ℝ) :
    Integrable (fun y : ℝ × ℝ => clip a y.1 * clip b (rot φ y).1)
      (gauss.prod gauss) := by
  have hcont : Continuous
      (fun y : ℝ × ℝ => clip a y.1 * clip b (rot φ y).1) :=
    ((clip_continuous a).comp continuous_fst).mul
      ((clip_continuous b).comp (by unfold rot; fun_prop))
  refine MeasureTheory.Integrable.of_bound hcont.aestronglyMeasurable
    (|a| * |b|) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (clip_le_left a y.1) (clip_le_left b _)
    (abs_nonneg _) (abs_nonneg _)

private lemma f_le_of_mem {q : Strip} {x : ℝ} (hx : x ∈ q.band) :
    q.f x ≤ q.m := by
  unfold Strip.f
  have hexp : Real.exp (q.x - x) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have h1 : q.x < x := hx.1
    linarith only [h1.le]
  calc q.m * Real.exp (q.x - x) ≤ q.m * 1 :=
        mul_le_mul_of_nonneg_left hexp q.weight.le
    _ = q.m := mul_one _

private lemma bankAt_le_of_mem {q : Strip} {x : ℝ} (hx : x ∈ q.band) :
    q.bankAt x ≤ q.b * Real.exp (q.ℓ / 2) := by
  unfold Strip.bankAt
  have hb : 0 < q.b := lt_of_lt_of_le zero_lt_one q.bank_one
  apply mul_le_mul_of_nonneg_left _ hb.le
  apply Real.exp_le_exp.mpr
  have h2 : x ≤ q.x + q.ℓ := hx.2
  linarith only [h2]

private lemma clipAt_le_of_mem {q : Strip} {x : ℝ} (hx : x ∈ q.band) :
    q.clipAt x ≤ q.C * Real.exp (q.ℓ / 2) := by
  unfold Strip.clipAt
  apply mul_le_mul_of_nonneg_left _ q.clip.le
  apply Real.exp_le_exp.mpr
  have h2 : x ≤ q.x + q.ℓ := hx.2
  linarith only [h2]

private lemma f_nonneg' (q : Strip) (x : ℝ) : 0 ≤ q.f x :=
  mul_nonneg q.weight.le (Real.exp_pos _).le

private lemma bankAt_nonneg' (q : Strip) (x : ℝ) : 0 ≤ q.bankAt x :=
  mul_nonneg (lt_of_lt_of_le zero_lt_one q.bank_one).le (Real.exp_pos _).le

private lemma clipAt_nonneg' (q : Strip) (x : ℝ) : 0 ≤ q.clipAt x :=
  mul_nonneg q.clip.le (Real.exp_pos _).le

private lemma hue_abs' (χ : Color) (p : PPIdx) : |hue χ p| = 1 := by
  unfold hue
  rw [abs_pow]
  split <;> simp

/-- Inner Gaussian integral of `pay` is the clipCov expression. -/
private lemma pay_integral (q q' : Strip) (d : Recipe) (χ : Color)
    (p : PPIdx) (x : ℝ) :
    ∫ y : ℝ × ℝ, q.pay q' d (q.σ * q'.σ * hue χ p) x (x + shift p)
        y.1 (rot (ppAngle θ p) y).1 ∂(gauss.prod gauss) =
      q.f x * q'.f (x + shift p) *
        (q.bankAt x * q'.bankAt (x + shift p) +
          (q.σ * q'.σ * hue χ p) *
            clipCov (ppAngle θ p) (q.clipAt x)
              (q'.clipAt (x + shift p)) +
          d.η ^ 2 / 3 *
            clipCov (ppAngle θ p) (q.clipAt x / d.η)
              (q'.clipAt (x + shift p) / d.η)) := by
  have hexpand : (fun y : ℝ × ℝ => q.pay q' d (q.σ * q'.σ * hue χ p)
        x (x + shift p) y.1 (rot (ppAngle θ p) y).1) =
      fun y => (q.f x * q'.f (x + shift p) *
          (q.bankAt x * q'.bankAt (x + shift p))) +
        ((q.f x * q'.f (x + shift p) * (q.σ * q'.σ * hue χ p)) *
          (clip (q.clipAt x) y.1 *
            clip (q'.clipAt (x + shift p)) (rot (ppAngle θ p) y).1) +
        (q.f x * q'.f (x + shift p) * (d.η ^ 2 / 3)) *
          (clip (q.clipAt x / d.η) y.1 *
            clip (q'.clipAt (x + shift p) / d.η)
              (rot (ppAngle θ p) y).1)) := by
    funext y
    unfold Strip.pay
    ring
  have hB : Integrable
      (fun y : ℝ × ℝ => (q.f x * q'.f (x + shift p) *
          (q.σ * q'.σ * hue χ p)) *
        (clip (q.clipAt x) y.1 *
          clip (q'.clipAt (x + shift p)) (rot (ppAngle θ p) y).1))
      (gauss.prod gauss) :=
    (clip_prod_integrable _ _ _).const_mul _
  have hC : Integrable
      (fun y : ℝ × ℝ => (q.f x * q'.f (x + shift p) * (d.η ^ 2 / 3)) *
        (clip (q.clipAt x / d.η) y.1 *
          clip (q'.clipAt (x + shift p) / d.η)
            (rot (ppAngle θ p) y).1))
      (gauss.prod gauss) :=
    (clip_prod_integrable _ _ _).const_mul _
  have hBC : Integrable
      (fun y : ℝ × ℝ =>
        (q.f x * q'.f (x + shift p) * (q.σ * q'.σ * hue χ p)) *
          (clip (q.clipAt x) y.1 *
            clip (q'.clipAt (x + shift p)) (rot (ppAngle θ p) y).1) +
        (q.f x * q'.f (x + shift p) * (d.η ^ 2 / 3)) *
          (clip (q.clipAt x / d.η) y.1 *
            clip (q'.clipAt (x + shift p) / d.η)
              (rot (ppAngle θ p) y).1))
      (gauss.prod gauss) := hB.add hC
  rw [hexpand, MeasureTheory.integral_add
      (MeasureTheory.integrable_const _) hBC,
    MeasureTheory.integral_add hB hC,
    MeasureTheory.integral_const_mul
      (q.f x * q'.f (x + shift p) * (q.σ * q'.σ * hue χ p)),
    MeasureTheory.integral_const_mul
      (q.f x * q'.f (x + shift p) * (d.η ^ 2 / 3)),
    clip_integral, clip_integral]
  simp [MeasureTheory.integral_const]
  ring

private lemma clip_continuous2 :
    Continuous (fun p : ℝ × ℝ => clip p.1 p.2) := by
  unfold clip
  fun_prop

private lemma abs_add_add_le (A B C : ℝ) :
    |A + B + C| ≤ |A| + |B| + |C| :=
  le_trans (abs_add_le _ _) (by linarith only [abs_add_le A B])

set_option maxHeartbeats 800000 in
private lemma pay_norm_le_of_mem (q q' : Strip) (d : Recipe) (χ : Color)
    (p : PPIdx) (x : ℝ) (y : ℝ × ℝ) (hx : x ∈ q.meet q' p) :
    ‖q.pay q' d (q.σ * q'.σ * hue χ p) x (x + shift p) y.1
        (rot (ppAngle θ p) y).1‖ ≤
      q.m * q'.m *
        (q.b * Real.exp (q.ℓ / 2) * (q'.b * Real.exp (q'.ℓ / 2)) +
          q.C * Real.exp (q.ℓ / 2) * (q'.C * Real.exp (q'.ℓ / 2)) +
          (q.C * Real.exp (q.ℓ / 2) *
            (q'.C * Real.exp (q'.ℓ / 2))) / 3) := by
  obtain ⟨hx1, hx2⟩ := hx
  have hA : q.f x * q'.f (x + shift p) ≤ q.m * q'.m :=
    mul_le_mul (f_le_of_mem hx1) (f_le_of_mem hx2)
      (f_nonneg' q' _) q.weight.le
  have hA0 : 0 ≤ q.f x * q'.f (x + shift p) :=
    mul_nonneg (f_nonneg' q x) (f_nonneg' q' _)
  have hbank : q.bankAt x * q'.bankAt (x + shift p) ≤
      q.b * Real.exp (q.ℓ / 2) * (q'.b * Real.exp (q'.ℓ / 2)) :=
    mul_le_mul (bankAt_le_of_mem hx1) (bankAt_le_of_mem hx2)
      (bankAt_nonneg' q' _)
      (mul_nonneg (lt_of_lt_of_le zero_lt_one q.bank_one).le
        (Real.exp_pos _).le)
  have hclip : q.clipAt x * q'.clipAt (x + shift p) ≤
      q.C * Real.exp (q.ℓ / 2) * (q'.C * Real.exp (q'.ℓ / 2)) :=
    mul_le_mul (clipAt_le_of_mem hx1) (clipAt_le_of_mem hx2)
      (clipAt_nonneg' q' _)
      (mul_nonneg q.clip.le (Real.exp_pos _).le)
  have hclip0 : 0 ≤ q.clipAt x * q'.clipAt (x + shift p) :=
    mul_nonneg (clipAt_nonneg' q x) (clipAt_nonneg' q' _)
  have hh : |q.σ * q'.σ * hue χ p| = 1 := by
    rw [abs_mul, abs_mul, hue_abs']
    rcases q.sign with h | h <;> rcases q'.sign with h' | h' <;>
      rw [h, h'] <;> norm_num
  have hterm1 : |(q.σ * q'.σ * hue χ p) *
      (clip (q.clipAt x) y.1 *
        clip (q'.clipAt (x + shift p)) (rot (ppAngle θ p) y).1)| ≤
      q.C * Real.exp (q.ℓ / 2) * (q'.C * Real.exp (q'.ℓ / 2)) := by
    calc _ = |clip (q.clipAt x) y.1 *
            clip (q'.clipAt (x + shift p))
              (rot (ppAngle θ p) y).1| := by
          rw [abs_mul, hh, one_mul]
      _ ≤ |q.clipAt x| * |q'.clipAt (x + shift p)| := by
          rw [abs_mul]
          exact mul_le_mul (clip_le_left _ _) (clip_le_left _ _)
            (abs_nonneg _) (abs_nonneg _)
      _ = q.clipAt x * q'.clipAt (x + shift p) := by
          rw [abs_of_nonneg (clipAt_nonneg' q x),
            abs_of_nonneg (clipAt_nonneg' q' _)]
      _ ≤ _ := hclip
  have hterm2 : |d.η ^ 2 / 3 *
      (clip (q.clipAt x / d.η) y.1 *
        clip (q'.clipAt (x + shift p) / d.η)
          (rot (ppAngle θ p) y).1)| ≤
      (q.C * Real.exp (q.ℓ / 2) *
        (q'.C * Real.exp (q'.ℓ / 2))) / 3 := by
    have hη : d.η ≠ 0 := d.jitter.ne'
    calc _ ≤ d.η ^ 2 / 3 *
            (|q.clipAt x / d.η| * |q'.clipAt (x + shift p) / d.η|) := by
          rw [abs_mul, abs_mul,
            abs_of_nonneg (by positivity : (0:ℝ) ≤ d.η ^ 2 / 3)]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul (clip_le_left _ _) (clip_le_left _ _)
            (abs_nonneg _) (abs_nonneg _)
      _ = (q.clipAt x * q'.clipAt (x + shift p)) / 3 := by
          rw [abs_div, abs_div, abs_of_nonneg (clipAt_nonneg' q x),
            abs_of_nonneg (clipAt_nonneg' q' _), abs_of_pos d.jitter]
          field_simp
      _ ≤ _ := by linarith only [hclip]
  have hinner : |q.bankAt x * q'.bankAt (x + shift p) +
        (q.σ * q'.σ * hue χ p) *
          (clip (q.clipAt x) y.1 *
            clip (q'.clipAt (x + shift p)) (rot (ppAngle θ p) y).1) +
        d.η ^ 2 / 3 *
          (clip (q.clipAt x / d.η) y.1 *
            clip (q'.clipAt (x + shift p) / d.η)
              (rot (ppAngle θ p) y).1)| ≤
      q.b * Real.exp (q.ℓ / 2) * (q'.b * Real.exp (q'.ℓ / 2)) +
        q.C * Real.exp (q.ℓ / 2) * (q'.C * Real.exp (q'.ℓ / 2)) +
        (q.C * Real.exp (q.ℓ / 2) *
          (q'.C * Real.exp (q'.ℓ / 2))) / 3 :=
    le_trans (abs_add_add_le _ _ _) (by
      rw [abs_of_nonneg (mul_nonneg (bankAt_nonneg' q x)
        (bankAt_nonneg' q' _))]
      linarith only [hbank, hterm1, hterm2])
  have hpayeq : q.pay q' d (q.σ * q'.σ * hue χ p) x (x + shift p)
        y.1 (rot (ppAngle θ p) y).1 =
      q.f x * q'.f (x + shift p) *
        (q.bankAt x * q'.bankAt (x + shift p) +
          (q.σ * q'.σ * hue χ p) *
            (clip (q.clipAt x) y.1 *
              clip (q'.clipAt (x + shift p))
                (rot (ppAngle θ p) y).1) +
          d.η ^ 2 / 3 *
            (clip (q.clipAt x / d.η) y.1 *
              clip (q'.clipAt (x + shift p) / d.η)
                (rot (ppAngle θ p) y).1)) := rfl
  rw [hpayeq, Real.norm_eq_abs, abs_mul, abs_of_nonneg hA0]
  exact mul_le_mul hA hinner (abs_nonneg _)
    (mul_nonneg q.weight.le q'.weight.le)

private lemma f_continuous (q : Strip) : Continuous q.f := by
  unfold Strip.f
  fun_prop

private lemma bankAt_continuous (q : Strip) : Continuous q.bankAt := by
  unfold Strip.bankAt
  fun_prop

private lemma clipAt_continuous (q : Strip) : Continuous q.clipAt := by
  unfold Strip.clipAt
  fun_prop

private lemma rot_continuous (φ : ℝ) : Continuous (rot φ) := by
  unfold rot
  fun_prop

set_option maxHeartbeats 1600000 in
private lemma pay_continuous (q q' : Strip) (d : Recipe) (χ : Color)
    (p : PPIdx) :
    Continuous
      (fun z : ℝ × (ℝ × ℝ) => q.pay q' d (q.σ * q'.σ * hue χ p)
        z.1 (z.1 + shift p) z.2.1 (rot (ppAngle θ p) z.2).1) := by
  have hrot : Continuous
      (fun z : ℝ × (ℝ × ℝ) => (rot (ppAngle θ p) z.2).1) :=
    continuous_fst.comp ((rot_continuous _).comp continuous_snd)
  have hf1 : Continuous (fun z : ℝ × (ℝ × ℝ) => q.f z.1) :=
    (f_continuous q).comp continuous_fst
  have hf2 : Continuous
      (fun z : ℝ × (ℝ × ℝ) => q'.f (z.1 + shift p)) :=
    (f_continuous q').comp (continuous_fst.add continuous_const)
  have hb1 : Continuous (fun z : ℝ × (ℝ × ℝ) => q.bankAt z.1) :=
    (bankAt_continuous q).comp continuous_fst
  have hb2 : Continuous
      (fun z : ℝ × (ℝ × ℝ) => q'.bankAt (z.1 + shift p)) :=
    (bankAt_continuous q').comp (continuous_fst.add continuous_const)
  have hc1 : Continuous
      (fun z : ℝ × (ℝ × ℝ) => clip (q.clipAt z.1) z.2.1) :=
    clip_continuous2.comp
      (((clipAt_continuous q).comp continuous_fst).prodMk
        (continuous_fst.comp continuous_snd))
  have hc2 : Continuous
      (fun z : ℝ × (ℝ × ℝ) =>
        clip (q'.clipAt (z.1 + shift p))
          (rot (ppAngle θ p) z.2).1) :=
    clip_continuous2.comp
      (((clipAt_continuous q').comp
        (continuous_fst.add continuous_const)).prodMk hrot)
  have hc3 : Continuous
      (fun z : ℝ × (ℝ × ℝ) => clip (q.clipAt z.1 / d.η) z.2.1) :=
    clip_continuous2.comp
      ((((clipAt_continuous q).comp continuous_fst).div_const
        d.η).prodMk (continuous_fst.comp continuous_snd))
  have hc4 : Continuous
      (fun z : ℝ × (ℝ × ℝ) =>
        clip (q'.clipAt (z.1 + shift p) / d.η)
          (rot (ppAngle θ p) z.2).1) :=
    clip_continuous2.comp
      ((((clipAt_continuous q').comp
        (continuous_fst.add continuous_const)).div_const d.η).prodMk
        hrot)
  unfold Strip.pay
  exact (hf1.mul hf2).mul
    (((hb1.mul hb2).add
      (continuous_const.mul (hc1.mul hc2))).add
        (continuous_const.mul (hc3.mul hc4)))

set_option maxHeartbeats 800000 in
/-- Per-step reward with canonical tracks, in prime-kernel form. -/
theorem strip_reward_canonical (q q' : Strip) (d : Recipe) (χ : Color)
    (p : PPIdx) (hp : p.1 ∈ S) :
    q.reward q' d (canonicalTracks S θ) χ p =
      weight p * ∫ x in q.meet q' p,
        q.f x * q'.f (x + shift p) *
          (q.bankAt x * q'.bankAt (x + shift p) +
            (q.σ * q'.σ * hue χ p) *
              clipCov (ppAngle θ p) (q.clipAt x)
                (q'.clipAt (x + shift p)) +
            d.η ^ 2 / 3 *
              clipCov (ppAngle θ p) (q.clipAt x / d.η)
                (q'.clipAt (x + shift p) / d.η)) := by
  have hmeet : MeasurableSet (q.meet q' p) := by
    unfold Strip.meet Strip.band
    exact measurableSet_Ioc.inter
      (measurableSet_Ioc.preimage (measurable_id.add_const _))
  have hfin : IsFiniteMeasure
      (MeasureTheory.volume.restrict (q.meet q' p)) := by
    refine ⟨?_⟩
    calc MeasureTheory.volume.restrict (q.meet q' p) Set.univ
        = MeasureTheory.volume (q.meet q' p) := by
          rw [MeasureTheory.Measure.restrict_apply_univ]
      _ ≤ MeasureTheory.volume q.band :=
          MeasureTheory.measure_mono fun x hx => hx.1
      _ < ⊤ := by
          unfold Strip.band
          rw [Real.volume_Ioc]
          exact ENNReal.ofReal_lt_top
  have hstrip : (canonicalTracks S θ).strip p.1 (q.meet q' p) =
      (MeasureTheory.volume.restrict (q.meet q' p)).prod
        (gauss.prod gauss) := by
    unfold Tracks.strip
    rw [dif_pos hp]
    unfold Rail.strip
    rw [canonicalTracks_μ]
    calc (MeasureTheory.volume.prod (gauss.prod gauss)).restrict
          (Prod.fst ⁻¹' q.meet q' p)
        = (MeasureTheory.volume.prod (gauss.prod gauss)).restrict
            (q.meet q' p ×ˢ Set.univ) := by
          congr 1
          ext z
          simp
      _ = (MeasureTheory.volume.restrict (q.meet q' p)).prod
            ((gauss.prod gauss).restrict Set.univ) :=
          (MeasureTheory.Measure.prod_restrict (q.meet q' p) Set.univ).symm
      _ = (MeasureTheory.volume.restrict (q.meet q' p)).prod
            (gauss.prod gauss) := by
          rw [MeasureTheory.Measure.restrict_univ]
  set C0 : ℝ := q.m * q'.m *
    (q.b * Real.exp (q.ℓ / 2) * (q'.b * Real.exp (q'.ℓ / 2)) +
      q.C * Real.exp (q.ℓ / 2) * (q'.C * Real.exp (q'.ℓ / 2)) +
      (q.C * Real.exp (q.ℓ / 2) *
        (q'.C * Real.exp (q'.ℓ / 2))) / 3) with hC0
  have hbound : ∀ x ∈ q.meet q' p, ∀ y : ℝ × ℝ,
      ‖q.pay q' d (q.σ * q'.σ * hue χ p) x (x + shift p) y.1
          (rot (ppAngle θ p) y).1‖ ≤ C0 :=
    fun x hx y => pay_norm_le_of_mem q q' d χ p x y hx
  have hint : Integrable
      (fun z : ℝ × (ℝ × ℝ) => q.pay q' d (q.σ * q'.σ * hue χ p)
        z.1 (z.1 + shift p) z.2.1 (rot (ppAngle θ p) z.2).1)
      ((MeasureTheory.volume.restrict (q.meet q' p)).prod
        (gauss.prod gauss)) := by
    have hcont := pay_continuous (θ := θ) q q' d χ p
    refine MeasureTheory.Integrable.of_bound hcont.aestronglyMeasurable
      C0 ?_
    have hmem : ∀ᵐ z ∂(MeasureTheory.volume.restrict
        (q.meet q' p)).prod (gauss.prod gauss), z.1 ∈ q.meet q' p := by
      rw [← hstrip]
      unfold Tracks.strip
      rw [dif_pos hp]
      unfold Rail.strip
      rw [canonicalTracks_μ]
      exact MeasureTheory.ae_restrict_mem
        (hmeet.preimage measurable_fst)
    filter_upwards [hmem] with z hz
    exact hbound z.1 hz z.2
  unfold Strip.reward
  rw [hstrip, MeasureTheory.integral_prod _ hint]
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards [MeasureTheory.ae_restrict_mem hmeet] with x _
  exact pay_integral q q' d χ p x

/-- Layout reward with canonical tracks as a sum over steps of
    prime-kernel meet integrals. -/
theorem reward_canonical_eq (χ : Color)
    (hedges : ∀ a, (L.step a).q.1 ∈ S) :
    L.reward (canonicalTracks S θ) χ =
      ∑ a, weight (L.step a).q *
        ∫ x in (L.slot (L.step a).low).meet (L.slot (L.step a).high)
            (L.step a).q,
          (L.slot (L.step a).low).f x *
            (L.slot (L.step a).high).f (x + shift (L.step a).q) *
            ((L.slot (L.step a).low).bankAt x *
                (L.slot (L.step a).high).bankAt
                  (x + shift (L.step a).q) +
              ((L.slot (L.step a).low).σ *
                  (L.slot (L.step a).high).σ *
                  hue χ (L.step a).q) *
                clipCov (ppAngle θ (L.step a).q)
                  ((L.slot (L.step a).low).clipAt x)
                  ((L.slot (L.step a).high).clipAt
                    (x + shift (L.step a).q)) +
              L.d.η ^ 2 / 3 *
                clipCov (ppAngle θ (L.step a).q)
                  ((L.slot (L.step a).low).clipAt x / L.d.η)
                  ((L.slot (L.step a).high).clipAt
                    (x + shift (L.step a).q) / L.d.η)) := by
  unfold Layout.reward
  exact Finset.sum_congr rfl fun a _ =>
    strip_reward_canonical _ _ _ _ _ (hedges a)


#check @exactScalar_mono
#check @strip_reward_canonical
#check @reward_canonical_eq
#check @strip_mass_eq
#check @strip_moment_prod_ge
#check @mass_sq_le_cover
#check @canonicalTracks

end ExactScalarKernel

end
