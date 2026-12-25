import Mathlib
import Conjectures.Bsd.ClosureHwGaussianStripRewardClipcov

/- Gaussian reward integral bounds and step-sum kernel splitting for the
two-color scalar bound behind `ClutchGameSupply`.  On the meet interval the
Gaussian kernel integrand splits into bank, clip and eta pieces, each
integrable; the clip pieces are bounded in absolute value by `2` resp.
`2 * eta ^ 2 / 3` times the `f * f'` integral, the bank piece by
`(b * exp 1) * (b' * exp 1)` times it, and the `f * f'` integral itself by
`m' * mass`, `m * m' * ell` and `m * m' * ell'`.  Hence the Gaussian strip
reward is trapped between `weight * (bankInt plus/minus (2 + 2 * eta^2/3) * ffInt)`
and the layout reward is the step sum of the three kernel pieces with the
corresponding aggregated bounds. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly

namespace ClosureHwGaussianRewardIntegralBoundAux

def ff (q q' : Strip) (p : PPIdx) (x : ℝ) : ℝ :=
  q.f x * q'.f (x + shift p)

def bankPiece (q q' : Strip) (p : PPIdx) (x : ℝ) : ℝ :=
  ff q q' p x * (q.bankAt x * q'.bankAt (x + shift p))

def clipPiece (q q' : Strip) (χ : Color) (p : PPIdx) (θ : Nat.Primes → ℝ)
    (x : ℝ) : ℝ :=
  ff q q' p x * (q.σ * q'.σ * hue χ p *
    clipCov (ppAngle θ p) (q.clipAt x) (q'.clipAt (x + shift p)))

def etaPiece (q q' : Strip) (d : Recipe) (p : PPIdx) (θ : Nat.Primes → ℝ)
    (x : ℝ) : ℝ :=
  ff q q' p x * (d.η ^ 2 / 3 *
    clipCov (ppAngle θ p) (q.clipAt x / d.η) (q'.clipAt (x + shift p) / d.η))

def kernel (q q' : Strip) (d : Recipe) (χ : Color) (p : PPIdx)
    (θ : Nat.Primes → ℝ) (x : ℝ) : ℝ :=
  ff q q' p x * (q.bankAt x * q'.bankAt (x + shift p) +
    q.σ * q'.σ * hue χ p *
      clipCov (ppAngle θ p) (q.clipAt x) (q'.clipAt (x + shift p)) +
    d.η ^ 2 / 3 *
      clipCov (ppAngle θ p) (q.clipAt x / d.η)
        (q'.clipAt (x + shift p) / d.η))

lemma strip_b_pos (q : Strip) : 0 < q.b := by linarith [q.bank, q.clip]

lemma f_nonneg (q : Strip) (x : ℝ) : 0 ≤ q.f x :=
  mul_nonneg q.weight.le (exp_pos _).le

lemma bankAt_nonneg (q : Strip) (x : ℝ) : 0 ≤ q.bankAt x :=
  mul_nonneg (strip_b_pos q).le (exp_pos _).le

lemma f_le_of_mem {q : Strip} {x : ℝ} (hx : x ∈ q.band) : q.f x ≤ q.m := by
  unfold Strip.f Strip.band at *
  refine mul_le_of_le_one_right q.weight.le ?_
  rw [← exp_zero]
  exact exp_le_exp.mpr (by linarith [hx.1])

lemma bankAt_le_of_mem {q : Strip} {x : ℝ} (hx : x ∈ q.band) :
    q.bankAt x ≤ q.b * exp 1 := by
  unfold Strip.bankAt Strip.band at *
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith [hx.2, q.short])) (strip_b_pos q).le

lemma cont_f (q : Strip) : Continuous q.f := by
  unfold Strip.f
  fun_prop

lemma cont_bankAt (q : Strip) : Continuous q.bankAt := by
  unfold Strip.bankAt
  fun_prop

lemma cont_clipAt (q : Strip) : Continuous q.clipAt := by
  unfold Strip.clipAt
  fun_prop

lemma cont_ff (q q' : Strip) (p : PPIdx) : Continuous (ff q q' p) :=
  (cont_f q).mul ((cont_f q').comp (continuous_id.add_const _))

lemma cont_bankPiece (q q' : Strip) (p : PPIdx) :
    Continuous (bankPiece q q' p) :=
  (cont_ff q q' p).mul
    ((cont_bankAt q).mul ((cont_bankAt q').comp (continuous_id.add_const _)))

lemma cont_clipCov_term (q q' : Strip) (p : PPIdx) (θ : Nat.Primes → ℝ) :
    Continuous (fun x => clipCov (ppAngle θ p) (q.clipAt x)
      (q'.clipAt (x + shift p))) := by
  have h := continuous_clipCov (ppAngle θ p)
  have h1 := cont_clipAt q
  have h2 := cont_clipAt q'
  fun_prop

lemma cont_clipCov_eta_term (q q' : Strip) (d : Recipe) (p : PPIdx)
    (θ : Nat.Primes → ℝ) :
    Continuous (fun x => clipCov (ppAngle θ p) (q.clipAt x / d.η)
      (q'.clipAt (x + shift p) / d.η)) := by
  have h := continuous_clipCov (ppAngle θ p)
  have h1 := cont_clipAt q
  have h2 := cont_clipAt q'
  fun_prop

lemma cont_clipPiece (q q' : Strip) (χ : Color) (p : PPIdx)
    (θ : Nat.Primes → ℝ) : Continuous (clipPiece q q' χ p θ) :=
  (cont_ff q q' p).mul (continuous_const.mul (cont_clipCov_term q q' p θ))

lemma cont_etaPiece (q q' : Strip) (d : Recipe) (p : PPIdx)
    (θ : Nat.Primes → ℝ) : Continuous (etaPiece q q' d p θ) :=
  (cont_ff q q' p).mul
    (continuous_const.mul (cont_clipCov_eta_term q q' d p θ))

lemma cont_kernel (q q' : Strip) (d : Recipe) (χ : Color) (p : PPIdx)
    (θ : Nat.Primes → ℝ) : Continuous (kernel q q' d χ p θ) :=
  (cont_ff q q' p).mul
    (((cont_bankAt q).mul ((cont_bankAt q').comp
        (continuous_id.add_const _))).add
      (continuous_const.mul (cont_clipCov_term q q' p θ)) |>.add
      (continuous_const.mul (cont_clipCov_eta_term q q' d p θ)))

lemma meet_measurable (q q' : Strip) (p : PPIdx) :
    MeasurableSet (q.meet q' p) := by
  unfold Strip.meet Strip.band
  exact measurableSet_Ioc.inter
    (measurableSet_Ioc.preimage (measurable_id.add_const _))

lemma meet_subset_band (q q' : Strip) (p : PPIdx) :
    q.meet q' p ⊆ q.band := fun _ hx => hx.1

lemma finite_restrict_subset_band {q : Strip} {s : Set ℝ} (hs : s ⊆ q.band) :
    IsFiniteMeasure (volume.restrict s) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  refine lt_of_le_of_lt (measure_mono hs) ?_
  unfold Strip.band
  exact measure_Ioc_lt_top

lemma integrableOn_of_cont_bound {q : Strip} {s : Set ℝ} (hs : s ⊆ q.band)
    (hsm : MeasurableSet s) {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ x ∈ s, |g x| ≤ C) :
    Integrable g (volume.restrict s) := by
  haveI := finite_restrict_subset_band hs
  refine Integrable.mono' (integrable_const C)
    hg.measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hsm] with x hx
  rw [Real.norm_eq_abs]
  exact hC x hx


lemma ff_nonneg (q q' : Strip) (p : PPIdx) (x : ℝ) : 0 ≤ ff q q' p x :=
  mul_nonneg (f_nonneg q x) (f_nonneg q' _)

lemma ff_le_of_mem {q q' : Strip} {p : PPIdx} {x : ℝ}
    (hx : x ∈ q.meet q' p) : ff q q' p x ≤ q.m * q'.m :=
  mul_le_mul (f_le_of_mem hx.1) (f_le_of_mem hx.2) (f_nonneg q' _)
    q.weight.le

lemma hue_abs (χ : Color) (p : PPIdx) : |hue χ p| = 1 := by
  unfold hue
  rw [abs_pow]
  by_cases h : χ p.1 <;> simp [h]

lemma coeff_abs_le (q q' : Strip) (χ : Color) (p : PPIdx) :
    |q.σ * q'.σ * hue χ p| ≤ 1 := by
  rw [abs_mul, abs_mul, hue_abs]
  rcases q.sign with h | h <;> rcases q'.sign with h' | h' <;>
    rw [h, h'] <;> norm_num

lemma clipPiece_abs_le (q q' : Strip) (χ : Color) (p : PPIdx)
    (θ : Nat.Primes → ℝ) (x : ℝ) :
    |clipPiece q q' χ p θ x| ≤ 2 * ff q q' p x := by
  unfold clipPiece
  rw [abs_mul, abs_of_nonneg (ff_nonneg q q' p x)]
  have h : |q.σ * q'.σ * hue χ p *
      clipCov (ppAngle θ p) (q.clipAt x) (q'.clipAt (x + shift p))| ≤ 2 := by
    rw [abs_mul]
    calc |q.σ * q'.σ * hue χ p| *
          |clipCov (ppAngle θ p) (q.clipAt x) (q'.clipAt (x + shift p))|
        ≤ 1 * 2 :=
          mul_le_mul (coeff_abs_le q q' χ p) (clipCov_le _ _ _)
            (abs_nonneg _) zero_le_one
      _ = 2 := one_mul 2
  calc ff q q' p x * |q.σ * q'.σ * hue χ p *
        clipCov (ppAngle θ p) (q.clipAt x) (q'.clipAt (x + shift p))|
      ≤ ff q q' p x * 2 :=
        mul_le_mul_of_nonneg_left h (ff_nonneg q q' p x)
    _ = 2 * ff q q' p x := by ring

lemma etaPiece_abs_le (q q' : Strip) (d : Recipe) (p : PPIdx)
    (θ : Nat.Primes → ℝ) (x : ℝ) :
    |etaPiece q q' d p θ x| ≤ (2 * (d.η ^ 2 / 3)) * ff q q' p x := by
  unfold etaPiece
  rw [abs_mul, abs_of_nonneg (ff_nonneg q q' p x), abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ d.η ^ 2 / 3)]
  have h := clipCov_le (ppAngle θ p) (q.clipAt x / d.η)
    (q'.clipAt (x + shift p) / d.η)
  have hη : (0 : ℝ) ≤ d.η ^ 2 / 3 := by positivity
  calc ff q q' p x * (d.η ^ 2 / 3 *
        |clipCov (ppAngle θ p) (q.clipAt x / d.η)
          (q'.clipAt (x + shift p) / d.η)|)
      ≤ ff q q' p x * (d.η ^ 2 / 3 * 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h hη) (ff_nonneg q q' p x)
    _ = (2 * (d.η ^ 2 / 3)) * ff q q' p x := by ring

lemma bankPiece_nonneg (q q' : Strip) (p : PPIdx) (x : ℝ) :
    0 ≤ bankPiece q q' p x :=
  mul_nonneg (ff_nonneg q q' p x)
    (mul_nonneg (bankAt_nonneg q x) (bankAt_nonneg q' _))

lemma bankPiece_le_of_mem {q q' : Strip} {p : PPIdx} {x : ℝ}
    (hx : x ∈ q.meet q' p) :
    bankPiece q q' p x ≤
      ((q.b * exp 1) * (q'.b * exp 1)) * ff q q' p x := by
  unfold bankPiece
  have hprod : q.bankAt x * q'.bankAt (x + shift p) ≤
      (q.b * exp 1) * (q'.b * exp 1) :=
    mul_le_mul (bankAt_le_of_mem hx.1) (bankAt_le_of_mem hx.2)
      (bankAt_nonneg q' _)
      (mul_nonneg (strip_b_pos q).le (exp_pos 1).le)
  calc ff q q' p x * (q.bankAt x * q'.bankAt (x + shift p))
      ≤ ff q q' p x * ((q.b * exp 1) * (q'.b * exp 1)) :=
        mul_le_mul_of_nonneg_left hprod (ff_nonneg q q' p x)
    _ = ((q.b * exp 1) * (q'.b * exp 1)) * ff q q' p x := by ring

lemma kernel_eq_pieces (q q' : Strip) (d : Recipe) (χ : Color) (p : PPIdx)
    (θ : Nat.Primes → ℝ) (x : ℝ) :
    kernel q q' d χ p θ x =
      bankPiece q q' p x + clipPiece q q' χ p θ x +
        etaPiece q q' d p θ x := by
  unfold kernel bankPiece clipPiece etaPiece
  ring

lemma integrable_ff (q q' : Strip) (p : PPIdx) :
    Integrable (ff q q' p) (volume.restrict (q.meet q' p)) :=
  integrableOn_of_cont_bound (C := q.m * q'.m) (meet_subset_band q q' p)
    (meet_measurable q q' p) (cont_ff q q' p)
    (fun x hx => by
      rw [abs_of_nonneg (ff_nonneg q q' p x)]
      exact ff_le_of_mem hx)

lemma integrable_bankPiece (q q' : Strip) (p : PPIdx) :
    Integrable (bankPiece q q' p) (volume.restrict (q.meet q' p)) :=
  integrableOn_of_cont_bound (C := ((q.b * exp 1) * (q'.b * exp 1)) * (q.m * q'.m))
    (meet_subset_band q q' p) (meet_measurable q q' p) (cont_bankPiece q q' p)
    (fun x hx => by
      rw [abs_of_nonneg (bankPiece_nonneg q q' p x)]
      refine (bankPiece_le_of_mem hx).trans ?_
      have hcoeff : (0 : ℝ) ≤ (q.b * exp 1) * (q'.b * exp 1) :=
        mul_nonneg (mul_nonneg (strip_b_pos q).le (exp_pos 1).le)
          (mul_nonneg (strip_b_pos q').le (exp_pos 1).le)
      exact mul_le_mul_of_nonneg_left (ff_le_of_mem hx) hcoeff)

lemma integrable_clipPiece (q q' : Strip) (χ : Color) (p : PPIdx)
    (θ : Nat.Primes → ℝ) :
    Integrable (clipPiece q q' χ p θ) (volume.restrict (q.meet q' p)) :=
  integrableOn_of_cont_bound (C := 2 * (q.m * q'.m)) (meet_subset_band q q' p)
    (meet_measurable q q' p) (cont_clipPiece q q' χ p θ)
    (fun x hx => (clipPiece_abs_le q q' χ p θ x).trans
      (by
        have := mul_le_mul_of_nonneg_left (ff_le_of_mem hx)
          (by norm_num : (0 : ℝ) ≤ 2)
        linarith only [this]))

lemma integrable_etaPiece (q q' : Strip) (d : Recipe) (p : PPIdx)
    (θ : Nat.Primes → ℝ) :
    Integrable (etaPiece q q' d p θ) (volume.restrict (q.meet q' p)) :=
  integrableOn_of_cont_bound (C := (2 * (d.η ^ 2 / 3)) * (q.m * q'.m))
    (meet_subset_band q q' p) (meet_measurable q q' p) (cont_etaPiece q q' d p θ)
    (fun x hx => (etaPiece_abs_le q q' d p θ x).trans
      (mul_le_mul_of_nonneg_left (ff_le_of_mem hx) (by positivity)))

lemma integrable_kernel (q q' : Strip) (d : Recipe) (χ : Color) (p : PPIdx)
    (θ : Nat.Primes → ℝ) :
    Integrable (kernel q q' d χ p θ) (volume.restrict (q.meet q' p)) := by
  refine ((integrable_bankPiece q q' p).add
    (integrable_clipPiece q q' χ p θ) |>.add
    (integrable_etaPiece q q' d p θ)).congr ?_
  exact ae_of_all _ fun x => (kernel_eq_pieces q q' d χ p θ x).symm

lemma kernel_integral_split (q q' : Strip) (d : Recipe) (χ : Color)
    (p : PPIdx) (θ : Nat.Primes → ℝ) :
    (∫ x in q.meet q' p, kernel q q' d χ p θ x) =
      (∫ x in q.meet q' p, bankPiece q q' p x) +
        (∫ x in q.meet q' p, clipPiece q q' χ p θ x) +
        (∫ x in q.meet q' p, etaPiece q q' d p θ x) := by
  have hfun : (fun x => kernel q q' d χ p θ x) =
      fun x => bankPiece q q' p x + clipPiece q q' χ p θ x +
        etaPiece q q' d p θ x :=
    funext fun x => kernel_eq_pieces q q' d χ p θ x
  calc (∫ x in q.meet q' p, kernel q q' d χ p θ x)
      = ∫ x in q.meet q' p, bankPiece q q' p x + clipPiece q q' χ p θ x +
          etaPiece q q' d p θ x := by rw [hfun]
    _ = (∫ x in q.meet q' p, bankPiece q q' p x + clipPiece q q' χ p θ x) +
          ∫ x in q.meet q' p, etaPiece q q' d p θ x :=
        integral_add ((integrable_bankPiece q q' p).add
          (integrable_clipPiece q q' χ p θ)) (integrable_etaPiece q q' d p θ)
    _ = (∫ x in q.meet q' p, bankPiece q q' p x) +
          (∫ x in q.meet q' p, clipPiece q q' χ p θ x) +
          ∫ x in q.meet q' p, etaPiece q q' d p θ x := by
        rw [integral_add (integrable_bankPiece q q' p)
          (integrable_clipPiece q q' χ p θ)]

lemma abs_integral_le_of_pointwise {q q' : Strip} {p : PPIdx}
    {g : ℝ → ℝ} (hg : Integrable g (volume.restrict (q.meet q' p)))
    {C : ℝ} (hC : ∀ x, |g x| ≤ C * ff q q' p x) :
    |∫ x in q.meet q' p, g x| ≤ C * ∫ x in q.meet q' p, ff q q' p x := by
  have hbound_int : Integrable (fun x => C * ff q q' p x)
      (volume.restrict (q.meet q' p)) :=
    (integrable_ff q q' p).const_mul C
  have hupper : (∫ x in q.meet q' p, g x) ≤
      C * ∫ x in q.meet q' p, ff q q' p x := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hg hbound_int (meet_measurable q q' p)
      fun x _ => (abs_le.mp (hC x)).2
  have hlower : -(C * ∫ x in q.meet q' p, ff q q' p x) ≤
      ∫ x in q.meet q' p, g x := by
    have hneg : Integrable (fun x => -(C * ff q q' p x))
        (volume.restrict (q.meet q' p)) := hbound_int.neg
    have h := setIntegral_mono_on hneg hg (meet_measurable q q' p)
      fun x _ => (abs_le.mp (hC x)).1
    rwa [integral_neg, integral_const_mul] at h
  exact abs_le.mpr ⟨hlower, hupper⟩

lemma ff_integral_nonneg (q q' : Strip) (p : PPIdx) :
    0 ≤ ∫ x in q.meet q' p, ff q q' p x :=
  integral_nonneg fun x => ff_nonneg q q' p x

lemma bank_integral_nonneg (q q' : Strip) (p : PPIdx) :
    0 ≤ ∫ x in q.meet q' p, bankPiece q q' p x :=
  integral_nonneg fun x => bankPiece_nonneg q q' p x

lemma bank_integral_le (q q' : Strip) (p : PPIdx) :
    (∫ x in q.meet q' p, bankPiece q q' p x) ≤
      (q.b * exp 1) * (q'.b * exp 1) *
        ∫ x in q.meet q' p, ff q q' p x := by
  have hbound_int : Integrable
      (fun x => ((q.b * exp 1) * (q'.b * exp 1)) * ff q q' p x)
      (volume.restrict (q.meet q' p)) :=
    (integrable_ff q q' p).const_mul _
  have h := setIntegral_mono_on (integrable_bankPiece q q' p) hbound_int
    (meet_measurable q q' p) fun x hx => bankPiece_le_of_mem hx
  rwa [integral_const_mul] at h

lemma ff_integral_le_mass (q q' : Strip) (p : PPIdx) :
    (∫ x in q.meet q' p, ff q q' p x) ≤ q'.m * q.mass := by
  have hband_int : Integrable (fun x => q'.m * q.f x)
      (volume.restrict q.band) :=
    integrableOn_of_cont_bound (C := q'.m * q.m) (Set.Subset.refl _)
      (by unfold Strip.band; exact measurableSet_Ioc)
      (continuous_const.mul (cont_f q))
      (fun x hx => by
        rw [abs_of_nonneg (mul_nonneg q'.weight.le (f_nonneg q x))]
        exact mul_le_mul_of_nonneg_left (f_le_of_mem hx) q'.weight.le)
  have hmeet_int : Integrable (fun x => q'.m * q.f x)
      (volume.restrict (q.meet q' p)) :=
    integrableOn_of_cont_bound (C := q'.m * q.m) (meet_subset_band q q' p)
      (meet_measurable q q' p) (continuous_const.mul (cont_f q))
      (fun x hx => by
        rw [abs_of_nonneg (mul_nonneg q'.weight.le (f_nonneg q x))]
        exact mul_le_mul_of_nonneg_left (f_le_of_mem hx.1) q'.weight.le)
  have h1 : (∫ x in q.meet q' p, ff q q' p x) ≤
      ∫ x in q.meet q' p, q'.m * q.f x :=
    setIntegral_mono_on (integrable_ff q q' p) hmeet_int
      (meet_measurable q q' p) fun x hx => by
        unfold ff
        calc q.f x * q'.f (x + shift p) ≤ q.f x * q'.m :=
              mul_le_mul_of_nonneg_left (f_le_of_mem hx.2) (f_nonneg q x)
          _ = q'.m * q.f x := by ring
  have h2 : (∫ x in q.meet q' p, q'.m * q.f x) ≤
      ∫ x in q.band, q'.m * q.f x :=
    setIntegral_mono_set hband_int
      (ae_of_all _ fun x => mul_nonneg q'.weight.le (f_nonneg q x))
      (by
        filter_upwards with x hx
        exact meet_subset_band q q' p hx)
  have h3 : (∫ x in q.band, q'.m * q.f x) = q'.m * q.mass := by
    rw [integral_const_mul]
    rfl
  linarith only [h1, h2, h3.le]

lemma meet_volume_toReal_le_ell (q q' : Strip) (p : PPIdx) :
    (volume (q.meet q' p)).toReal ≤ q.ℓ := by
  have hle : volume (q.meet q' p) ≤ ENNReal.ofReal q.ℓ := by
    refine (measure_mono (meet_subset_band q q' p)).trans_eq ?_
    unfold Strip.band
    rw [Real.volume_Ioc, add_sub_cancel_left]
  calc (volume (q.meet q' p)).toReal ≤ (ENNReal.ofReal q.ℓ).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = q.ℓ := ENNReal.toReal_ofReal q.pos.le

lemma meet_volume_toReal_le_ell' (q q' : Strip) (p : PPIdx) :
    (volume (q.meet q' p)).toReal ≤ q'.ℓ := by
  have hsub : q.meet q' p ⊆ Set.Ioc (q'.x - shift p) (q'.x + q'.ℓ - shift p) := by
    intro x hx
    have h2 := hx.2
    unfold Strip.band at h2
    constructor <;> linarith only [h2.1, h2.2]
  have hle : volume (q.meet q' p) ≤ ENNReal.ofReal q'.ℓ := by
    refine (measure_mono hsub).trans_eq ?_
    rw [Real.volume_Ioc]
    congr 1
    ring
  calc (volume (q.meet q' p)).toReal ≤ (ENNReal.ofReal q'.ℓ).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = q'.ℓ := ENNReal.toReal_ofReal q'.pos.le

lemma ff_integral_le_ell (q q' : Strip) (p : PPIdx) :
    (∫ x in q.meet q' p, ff q q' p x) ≤ q.m * q'.m * q.ℓ := by
  have hconst_int : Integrable (fun _ : ℝ => q.m * q'.m)
      (volume.restrict (q.meet q' p)) := by
    haveI := finite_restrict_subset_band (meet_subset_band q q' p)
    exact integrable_const _
  have h1 : (∫ x in q.meet q' p, ff q q' p x) ≤
      ∫ _x in q.meet q' p, q.m * q'.m :=
    setIntegral_mono_on (integrable_ff q q' p) hconst_int
      (meet_measurable q q' p) fun x hx => ff_le_of_mem hx
  rw [setIntegral_const, smul_eq_mul] at h1
  refine h1.trans ?_
  have hmm : (0 : ℝ) ≤ q.m * q'.m := mul_nonneg q.weight.le q'.weight.le
  calc (volume (q.meet q' p)).toReal * (q.m * q'.m)
      ≤ q.ℓ * (q.m * q'.m) :=
        mul_le_mul_of_nonneg_right (meet_volume_toReal_le_ell q q' p) hmm
    _ = q.m * q'.m * q.ℓ := by ring

lemma ff_integral_le_ell' (q q' : Strip) (p : PPIdx) :
    (∫ x in q.meet q' p, ff q q' p x) ≤ q.m * q'.m * q'.ℓ := by
  have hconst_int : Integrable (fun _ : ℝ => q.m * q'.m)
      (volume.restrict (q.meet q' p)) := by
    haveI := finite_restrict_subset_band (meet_subset_band q q' p)
    exact integrable_const _
  have h1 : (∫ x in q.meet q' p, ff q q' p x) ≤
      ∫ _x in q.meet q' p, q.m * q'.m :=
    setIntegral_mono_on (integrable_ff q q' p) hconst_int
      (meet_measurable q q' p) fun x hx => ff_le_of_mem hx
  rw [setIntegral_const, smul_eq_mul] at h1
  refine h1.trans ?_
  have hmm : (0 : ℝ) ≤ q.m * q'.m := mul_nonneg q.weight.le q'.weight.le
  calc (volume (q.meet q' p)).toReal * (q.m * q'.m)
      ≤ q'.ℓ * (q.m * q'.m) :=
        mul_le_mul_of_nonneg_right (meet_volume_toReal_le_ell' q q' p) hmm
    _ = q.m * q'.m * q'.ℓ := by ring

lemma clip_integrand_bounds (q q' : Strip) (d : Recipe) (χ : Color)
    (p : PPIdx) (θ : Nat.Primes → ℝ) (x : ℝ) :
    ff q q' p x * (q.bankAt x * q'.bankAt (x + shift p) -
        (2 + 2 * (d.η ^ 2 / 3))) ≤ kernel q q' d χ p θ x ∧
    kernel q q' d χ p θ x ≤
      ff q q' p x * (q.bankAt x * q'.bankAt (x + shift p) +
        (2 + 2 * (d.η ^ 2 / 3))) := by
  have hclip := abs_le.mp (clipPiece_abs_le q q' χ p θ x)
  have heta := abs_le.mp (etaPiece_abs_le q q' d p θ x)
  have hff := ff_nonneg q q' p x
  rw [kernel_eq_pieces]
  constructor <;> unfold bankPiece clipPiece etaPiece ff at *
  · have h1 : -(2 * (q.f x * q'.f (x + shift p))) ≤
        q.f x * q'.f (x + shift p) * (q.σ * q'.σ * hue χ p *
          clipCov (ppAngle θ p) (q.clipAt x) (q'.clipAt (x + shift p))) :=
      hclip.1
    have h2 : -((2 * (d.η ^ 2 / 3)) * (q.f x * q'.f (x + shift p))) ≤
        q.f x * q'.f (x + shift p) * (d.η ^ 2 / 3 *
          clipCov (ppAngle θ p) (q.clipAt x / d.η)
            (q'.clipAt (x + shift p) / d.η)) := heta.1
    linarith only [h1, h2]
  · have h1 : q.f x * q'.f (x + shift p) * (q.σ * q'.σ * hue χ p *
          clipCov (ppAngle θ p) (q.clipAt x) (q'.clipAt (x + shift p))) ≤
        2 * (q.f x * q'.f (x + shift p)) := hclip.2
    have h2 : q.f x * q'.f (x + shift p) * (d.η ^ 2 / 3 *
          clipCov (ppAngle θ p) (q.clipAt x / d.η)
            (q'.clipAt (x + shift p) / d.η)) ≤
        (2 * (d.η ^ 2 / 3)) * (q.f x * q'.f (x + shift p)) := heta.2
    linarith only [h1, h2]

lemma bound_integral_eq (q q' : Strip) (d : Recipe) (p : PPIdx)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (∫ x in q.meet q' p, ff q q' p x *
        (q.bankAt x * q'.bankAt (x + shift p) +
          s * (2 + 2 * (d.η ^ 2 / 3)))) =
      (∫ x in q.meet q' p, bankPiece q q' p x) +
        s * ((2 + 2 * (d.η ^ 2 / 3)) *
          ∫ x in q.meet q' p, ff q q' p x) := by
  have hfun : (fun x => ff q q' p x *
        (q.bankAt x * q'.bankAt (x + shift p) +
          s * (2 + 2 * (d.η ^ 2 / 3)))) =
      fun x => bankPiece q q' p x +
        (s * (2 + 2 * (d.η ^ 2 / 3))) * ff q q' p x := by
    funext x
    unfold bankPiece
    ring
  rw [hfun, integral_add (integrable_bankPiece q q' p)
    ((integrable_ff q q' p).const_mul _), integral_const_mul]
  ring

lemma kernel_integral_bounds (q q' : Strip) (d : Recipe) (χ : Color)
    (p : PPIdx) (θ : Nat.Primes → ℝ) :
    (∫ x in q.meet q' p, ff q q' p x *
        (q.bankAt x * q'.bankAt (x + shift p) -
          (2 + 2 * (d.η ^ 2 / 3)))) ≤
      ∫ x in q.meet q' p, kernel q q' d χ p θ x ∧
    (∫ x in q.meet q' p, kernel q q' d χ p θ x) ≤
      ∫ x in q.meet q' p, ff q q' p x *
        (q.bankAt x * q'.bankAt (x + shift p) +
          (2 + 2 * (d.η ^ 2 / 3))) := by
  have hint_lower : Integrable (fun x => ff q q' p x *
      (q.bankAt x * q'.bankAt (x + shift p) - (2 + 2 * (d.η ^ 2 / 3))))
      (volume.restrict (q.meet q' p)) := by
    refine ((integrable_bankPiece q q' p).sub
      ((integrable_ff q q' p).const_mul (2 + 2 * (d.η ^ 2 / 3)))).congr ?_
    exact ae_of_all _ fun x => by simp only [Pi.sub_apply, Pi.add_apply]; unfold bankPiece; ring
  have hint_upper : Integrable (fun x => ff q q' p x *
      (q.bankAt x * q'.bankAt (x + shift p) + (2 + 2 * (d.η ^ 2 / 3))))
      (volume.restrict (q.meet q' p)) := by
    refine ((integrable_bankPiece q q' p).add
      ((integrable_ff q q' p).const_mul (2 + 2 * (d.η ^ 2 / 3)))).congr ?_
    exact ae_of_all _ fun x => by simp only [Pi.sub_apply, Pi.add_apply]; unfold bankPiece; ring
  constructor
  · exact setIntegral_mono_on hint_lower (integrable_kernel q q' d χ p θ)
      (meet_measurable q q' p)
      fun x _ => (clip_integrand_bounds q q' d χ p θ x).1
  · exact setIntegral_mono_on (integrable_kernel q q' d χ p θ) hint_upper
      (meet_measurable q q' p)
      fun x _ => (clip_integrand_bounds q q' d χ p θ x).2

lemma kernel_integral_bank_bounds (q q' : Strip) (d : Recipe) (χ : Color)
    (p : PPIdx) (θ : Nat.Primes → ℝ) :
    (∫ x in q.meet q' p, bankPiece q q' p x) -
        (2 + 2 * (d.η ^ 2 / 3)) * ∫ x in q.meet q' p, ff q q' p x ≤
      ∫ x in q.meet q' p, kernel q q' d χ p θ x ∧
    (∫ x in q.meet q' p, kernel q q' d χ p θ x) ≤
      (∫ x in q.meet q' p, bankPiece q q' p x) +
        (2 + 2 * (d.η ^ 2 / 3)) * ∫ x in q.meet q' p, ff q q' p x := by
  have hsplit := kernel_integral_split q q' d χ p θ
  have hclip := abs_le.mp (abs_integral_le_of_pointwise
    (integrable_clipPiece q q' χ p θ)
    (fun x => clipPiece_abs_le q q' χ p θ x))
  have heta := abs_le.mp (abs_integral_le_of_pointwise
    (integrable_etaPiece q q' d p θ)
    (fun x => etaPiece_abs_le q q' d p θ x))
  constructor <;> linarith only [hsplit.le, hsplit.ge, hclip.1, hclip.2,
    heta.1, heta.2]

end ClosureHwGaussianRewardIntegralBoundAux

open ClosureHwGaussianRewardIntegralBoundAux in
theorem Conjectures.Bsd.ClosureHwGaussianRewardIntegralBound : (∀ (q q' : OAI.NumberTheory.RankCircuits.Assembly.Strip) (d : OAI.NumberTheory.RankCircuits.Assembly.Recipe) (χ : Conjectures.Bsd.SeedTests.Window.Color) (p : Conjectures.Bsd.SeedTests.Window.PPIdx) (θ : Nat.Primes → ℝ), MeasureTheory.Integrable (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p)) (MeasureTheory.volume.restrict (q.meet q' p)) ∧ MeasureTheory.Integrable (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (q.bankAt x * q'.bankAt (x + Conjectures.Bsd.SeedTests.Window.shift p))) (MeasureTheory.volume.restrict (q.meet q' p)) ∧ MeasureTheory.Integrable (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (q.σ * q'.σ * Conjectures.Bsd.SeedTests.Window.hue χ p * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) (q.clipAt x) (q'.clipAt (x + Conjectures.Bsd.SeedTests.Window.shift p)))) (MeasureTheory.volume.restrict (q.meet q' p)) ∧ MeasureTheory.Integrable (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (d.η ^ 2 / 3 * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) (q.clipAt x / d.η) (q'.clipAt (x + Conjectures.Bsd.SeedTests.Window.shift p) / d.η))) (MeasureTheory.volume.restrict (q.meet q' p)) ∧ MeasureTheory.Integrable (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (q.bankAt x * q'.bankAt (x + Conjectures.Bsd.SeedTests.Window.shift p) + q.σ * q'.σ * Conjectures.Bsd.SeedTests.Window.hue χ p * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) (q.clipAt x) (q'.clipAt (x + Conjectures.Bsd.SeedTests.Window.shift p)) + d.η ^ 2 / 3 * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) (q.clipAt x / d.η) (q'.clipAt (x + Conjectures.Bsd.SeedTests.Window.shift p) / d.η))) (MeasureTheory.volume.restrict (q.meet q' p)) ∧ MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (q.bankAt x * q'.bankAt (x + Conjectures.Bsd.SeedTests.Window.shift p) + q.σ * q'.σ * Conjectures.Bsd.SeedTests.Window.hue χ p * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) (q.clipAt x) (q'.clipAt (x + Conjectures.Bsd.SeedTests.Window.shift p)) + d.η ^ 2 / 3 * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) (q.clipAt x / d.η) (q'.clipAt (x + Conjectures.Bsd.SeedTests.Window.shift p) / d.η))) = MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (q.bankAt x * q'.bankAt (x + Conjectures.Bsd.SeedTests.Window.shift p))) + MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (q.σ * q'.σ * Conjectures.Bsd.SeedTests.Window.hue χ p * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) (q.clipAt x) (q'.clipAt (x + Conjectures.Bsd.SeedTests.Window.shift p)))) + MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (d.η ^ 2 / 3 * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) (q.clipAt x / d.η) (q'.clipAt (x + Conjectures.Bsd.SeedTests.Window.shift p) / d.η))) ∧ MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (q.bankAt x * q'.bankAt (x + Conjectures.Bsd.SeedTests.Window.shift p) - (2 + 2 * (d.η ^ 2 / 3)))) ≤ MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (q.bankAt x * q'.bankAt (x + Conjectures.Bsd.SeedTests.Window.shift p) + q.σ * q'.σ * Conjectures.Bsd.SeedTests.Window.hue χ p * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) (q.clipAt x) (q'.clipAt (x + Conjectures.Bsd.SeedTests.Window.shift p)) + d.η ^ 2 / 3 * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) (q.clipAt x / d.η) (q'.clipAt (x + Conjectures.Bsd.SeedTests.Window.shift p) / d.η))) ∧ MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (q.bankAt x * q'.bankAt (x + Conjectures.Bsd.SeedTests.Window.shift p) + q.σ * q'.σ * Conjectures.Bsd.SeedTests.Window.hue χ p * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) (q.clipAt x) (q'.clipAt (x + Conjectures.Bsd.SeedTests.Window.shift p)) + d.η ^ 2 / 3 * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) (q.clipAt x / d.η) (q'.clipAt (x + Conjectures.Bsd.SeedTests.Window.shift p) / d.η))) ≤ MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (q.bankAt x * q'.bankAt (x + Conjectures.Bsd.SeedTests.Window.shift p) + (2 + 2 * (d.η ^ 2 / 3)))) ∧ MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (q.bankAt x * q'.bankAt (x + Conjectures.Bsd.SeedTests.Window.shift p))) - (2 + 2 * (d.η ^ 2 / 3)) * MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p)) ≤ MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (q.bankAt x * q'.bankAt (x + Conjectures.Bsd.SeedTests.Window.shift p) + q.σ * q'.σ * Conjectures.Bsd.SeedTests.Window.hue χ p * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) (q.clipAt x) (q'.clipAt (x + Conjectures.Bsd.SeedTests.Window.shift p)) + d.η ^ 2 / 3 * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) (q.clipAt x / d.η) (q'.clipAt (x + Conjectures.Bsd.SeedTests.Window.shift p) / d.η))) ∧ MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (q.bankAt x * q'.bankAt (x + Conjectures.Bsd.SeedTests.Window.shift p) + q.σ * q'.σ * Conjectures.Bsd.SeedTests.Window.hue χ p * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) (q.clipAt x) (q'.clipAt (x + Conjectures.Bsd.SeedTests.Window.shift p)) + d.η ^ 2 / 3 * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) (q.clipAt x / d.η) (q'.clipAt (x + Conjectures.Bsd.SeedTests.Window.shift p) / d.η))) ≤ MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (q.bankAt x * q'.bankAt (x + Conjectures.Bsd.SeedTests.Window.shift p))) + (2 + 2 * (d.η ^ 2 / 3)) * MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p)) ∧ 0 ≤ MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p)) ∧ MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p)) ≤ q'.m * q.mass ∧ MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p)) ≤ q.m * q'.m * q.ℓ ∧ MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p)) ≤ q.m * q'.m * q'.ℓ ∧ 0 ≤ MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (q.bankAt x * q'.bankAt (x + Conjectures.Bsd.SeedTests.Window.shift p))) ∧ MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (q.bankAt x * q'.bankAt (x + Conjectures.Bsd.SeedTests.Window.shift p))) ≤ (q.b * Real.exp 1) * (q'.b * Real.exp 1) * MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p)) ∧ |MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (q.σ * q'.σ * Conjectures.Bsd.SeedTests.Window.hue χ p * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) (q.clipAt x) (q'.clipAt (x + Conjectures.Bsd.SeedTests.Window.shift p))))| ≤ 2 * MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p)) ∧ |MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (d.η ^ 2 / 3 * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) (q.clipAt x / d.η) (q'.clipAt (x + Conjectures.Bsd.SeedTests.Window.shift p) / d.η)))| ≤ (2 * (d.η ^ 2 / 3)) * MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p))) ∧ (∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ (∀ (q q' : OAI.NumberTheory.RankCircuits.Assembly.Strip) (d : OAI.NumberTheory.RankCircuits.Assembly.Recipe) (χ : Conjectures.Bsd.SeedTests.Window.Color) (p : Conjectures.Bsd.SeedTests.Window.PPIdx), p.1 ∈ S → Conjectures.Bsd.SeedTests.Window.weight p * (MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (q.bankAt x * q'.bankAt (x + Conjectures.Bsd.SeedTests.Window.shift p))) - (2 + 2 * (d.η ^ 2 / 3)) * MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p))) ≤ q.reward q' d R χ p ∧ q.reward q' d R χ p ≤ Conjectures.Bsd.SeedTests.Window.weight p * (MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (q.bankAt x * q'.bankAt (x + Conjectures.Bsd.SeedTests.Window.shift p))) + (2 + 2 * (d.η ^ 2 / 3)) * MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p))) ∧ q.reward q' d R χ p ≤ Conjectures.Bsd.SeedTests.Window.weight p * (((q.b * Real.exp 1) * (q'.b * Real.exp 1) + (2 + 2 * (d.η ^ 2 / 3))) * MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p))) ∧ Conjectures.Bsd.SeedTests.Window.weight p * (-((2 + 2 * (d.η ^ 2 / 3)) * MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p)))) ≤ q.reward q' d R χ p) ∧ (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) (χ : Conjectures.Bsd.SeedTests.Window.Color), (∀ a, (L.step a).q.1 ∈ S) → L.reward R χ = ∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * (MeasureTheory.integral (MeasureTheory.volume.restrict ((L.slot (L.step a).low).meet (L.slot (L.step a).high) (L.step a).q)) (fun x => (L.slot (L.step a).low).f x * (L.slot (L.step a).high).f (x + Conjectures.Bsd.SeedTests.Window.shift (L.step a).q) * ((L.slot (L.step a).low).bankAt x * (L.slot (L.step a).high).bankAt (x + Conjectures.Bsd.SeedTests.Window.shift (L.step a).q))) + MeasureTheory.integral (MeasureTheory.volume.restrict ((L.slot (L.step a).low).meet (L.slot (L.step a).high) (L.step a).q)) (fun x => (L.slot (L.step a).low).f x * (L.slot (L.step a).high).f (x + Conjectures.Bsd.SeedTests.Window.shift (L.step a).q) * ((L.slot (L.step a).low).σ * (L.slot (L.step a).high).σ * Conjectures.Bsd.SeedTests.Window.hue χ (L.step a).q * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ (L.step a).q) ((L.slot (L.step a).low).clipAt x) ((L.slot (L.step a).high).clipAt (x + Conjectures.Bsd.SeedTests.Window.shift (L.step a).q)))) + MeasureTheory.integral (MeasureTheory.volume.restrict ((L.slot (L.step a).low).meet (L.slot (L.step a).high) (L.step a).q)) (fun x => (L.slot (L.step a).low).f x * (L.slot (L.step a).high).f (x + Conjectures.Bsd.SeedTests.Window.shift (L.step a).q) * (L.d.η ^ 2 / 3 * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ (L.step a).q) ((L.slot (L.step a).low).clipAt x / L.d.η) ((L.slot (L.step a).high).clipAt (x + Conjectures.Bsd.SeedTests.Window.shift (L.step a).q) / L.d.η)))) ∧ ∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * (MeasureTheory.integral (MeasureTheory.volume.restrict ((L.slot (L.step a).low).meet (L.slot (L.step a).high) (L.step a).q)) (fun x => (L.slot (L.step a).low).f x * (L.slot (L.step a).high).f (x + Conjectures.Bsd.SeedTests.Window.shift (L.step a).q) * ((L.slot (L.step a).low).bankAt x * (L.slot (L.step a).high).bankAt (x + Conjectures.Bsd.SeedTests.Window.shift (L.step a).q))) - (2 + 2 * (L.d.η ^ 2 / 3)) * MeasureTheory.integral (MeasureTheory.volume.restrict ((L.slot (L.step a).low).meet (L.slot (L.step a).high) (L.step a).q)) (fun x => (L.slot (L.step a).low).f x * (L.slot (L.step a).high).f (x + Conjectures.Bsd.SeedTests.Window.shift (L.step a).q))) ≤ L.reward R χ ∧ L.reward R χ ≤ ∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * (MeasureTheory.integral (MeasureTheory.volume.restrict ((L.slot (L.step a).low).meet (L.slot (L.step a).high) (L.step a).q)) (fun x => (L.slot (L.step a).low).f x * (L.slot (L.step a).high).f (x + Conjectures.Bsd.SeedTests.Window.shift (L.step a).q) * ((L.slot (L.step a).low).bankAt x * (L.slot (L.step a).high).bankAt (x + Conjectures.Bsd.SeedTests.Window.shift (L.step a).q))) + (2 + 2 * (L.d.η ^ 2 / 3)) * MeasureTheory.integral (MeasureTheory.volume.restrict ((L.slot (L.step a).low).meet (L.slot (L.step a).high) (L.step a).q)) (fun x => (L.slot (L.step a).low).f x * (L.slot (L.step a).high).f (x + Conjectures.Bsd.SeedTests.Window.shift (L.step a).q))) ∧ L.reward R χ ≤ ∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * ((((L.slot (L.step a).low).b * Real.exp 1) * ((L.slot (L.step a).high).b * Real.exp 1) + (2 + 2 * (L.d.η ^ 2 / 3))) * ((L.slot (L.step a).high).m * (L.slot (L.step a).low).mass)))) := by
  refine ⟨?_, ?_⟩
  · intro q q' d χ p θ
    exact ⟨integrable_ff q q' p, integrable_bankPiece q q' p,
      integrable_clipPiece q q' χ p θ, integrable_etaPiece q q' d p θ,
      integrable_kernel q q' d χ p θ,
      kernel_integral_split q q' d χ p θ,
      (kernel_integral_bounds q q' d χ p θ).1,
      (kernel_integral_bounds q q' d χ p θ).2,
      (kernel_integral_bank_bounds q q' d χ p θ).1,
      (kernel_integral_bank_bounds q q' d χ p θ).2,
      ff_integral_nonneg q q' p, ff_integral_le_mass q q' p,
      ff_integral_le_ell q q' p, ff_integral_le_ell' q q' p,
      bank_integral_nonneg q q' p, bank_integral_le q q' p,
      abs_integral_le_of_pointwise (integrable_clipPiece q q' χ p θ)
        (fun x => clipPiece_abs_le q q' χ p θ x),
      abs_integral_le_of_pointwise (integrable_etaPiece q q' d p θ)
        (fun x => etaPiece_abs_le q q' d p θ x)⟩
  · intro S θ
    obtain ⟨R, hμ, hstrip, hlayout⟩ :=
      Conjectures.Bsd.ClosureHwGaussianStripRewardClipcov S θ
    refine ⟨R, hμ, ?_, ?_⟩
    · intro q q' d χ p hp
      rw [hstrip q q' d χ p hp]
      have hw : (0 : ℝ) ≤ weight p := (weight_pos p).le
      have hb := kernel_integral_bank_bounds q q' d χ p θ
      have hbank := bank_integral_le q q' p
      have hbanknn := bank_integral_nonneg q q' p
      refine ⟨mul_le_mul_of_nonneg_left hb.1 hw,
        mul_le_mul_of_nonneg_left hb.2 hw, ?_, ?_⟩
      · refine mul_le_mul_of_nonneg_left ?_ hw
        show (∫ x in q.meet q' p, kernel q q' d χ p θ x) ≤
          ((q.b * exp 1) * (q'.b * exp 1) + (2 + 2 * (d.η ^ 2 / 3))) *
            ∫ x in q.meet q' p, ff q q' p x
        linarith only [hb.2, hbank]
      · refine mul_le_mul_of_nonneg_left ?_ hw
        show -((2 + 2 * (d.η ^ 2 / 3)) *
            ∫ x in q.meet q' p, ff q q' p x) ≤
          ∫ x in q.meet q' p, kernel q q' d χ p θ x
        linarith only [hb.1, hbanknn]
    · intro I E _ _ L χ hsteps
      have hform := hlayout L χ hsteps
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hform]
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        exact kernel_integral_split (L.slot (L.step a).low)
          (L.slot (L.step a).high) L.d χ (L.step a).q θ
      · rw [hform]
        refine Finset.sum_le_sum fun a _ => ?_
        exact mul_le_mul_of_nonneg_left
          (kernel_integral_bank_bounds (L.slot (L.step a).low)
            (L.slot (L.step a).high) L.d χ (L.step a).q θ).1
          (weight_pos _).le
      · rw [hform]
        refine Finset.sum_le_sum fun a _ => ?_
        exact mul_le_mul_of_nonneg_left
          (kernel_integral_bank_bounds (L.slot (L.step a).low)
            (L.slot (L.step a).high) L.d χ (L.step a).q θ).2
          (weight_pos _).le
      · rw [hform]
        refine Finset.sum_le_sum fun a _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (weight_pos _).le
        have hb := (kernel_integral_bank_bounds (L.slot (L.step a).low)
          (L.slot (L.step a).high) L.d χ (L.step a).q θ).2
        have hbank := bank_integral_le (L.slot (L.step a).low)
          (L.slot (L.step a).high) (L.step a).q
        have hffmass := ff_integral_le_mass (L.slot (L.step a).low)
          (L.slot (L.step a).high) (L.step a).q
        have hcoeff : (0 : ℝ) ≤ ((L.slot (L.step a).low).b * exp 1) *
            ((L.slot (L.step a).high).b * exp 1) +
            (2 + 2 * (L.d.η ^ 2 / 3)) := by
          have h1 : (0 : ℝ) ≤ ((L.slot (L.step a).low).b * exp 1) *
              ((L.slot (L.step a).high).b * exp 1) :=
            mul_nonneg (mul_nonneg (strip_b_pos _).le (exp_pos 1).le)
              (mul_nonneg (strip_b_pos _).le (exp_pos 1).le)
          have h2 : (0 : ℝ) ≤ 2 + 2 * (L.d.η ^ 2 / 3) := by positivity
          linarith only [h1, h2]
        have hmul := mul_le_mul_of_nonneg_left hffmass hcoeff
        show (∫ x in (L.slot (L.step a).low).meet (L.slot (L.step a).high)
              (L.step a).q, kernel (L.slot (L.step a).low)
              (L.slot (L.step a).high) L.d χ (L.step a).q θ x) ≤
            (((L.slot (L.step a).low).b * exp 1) *
              ((L.slot (L.step a).high).b * exp 1) +
              (2 + 2 * (L.d.η ^ 2 / 3))) *
              ((L.slot (L.step a).high).m * (L.slot (L.step a).low).mass)
        linarith only [hb, hbank, hmul]
