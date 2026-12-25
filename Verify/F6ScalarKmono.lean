import Mathlib
import Conjectures.Bsd.ClosureUpperAirClutchV1.AcStadiumClutchIfaces

/- Scalar-bound infrastructure for `ClutchGameSupply` via the allocation
ansatz: the per-slot price quantities are nonnegative with the exact
identity `buy * loss = 8 * N * diag + lin`; `cover`, `layoutError` and
`mass` are nonnegative and each slot moment product is bounded by
`cover`; the debit term is dominated by `recipeEdge * mass`; the
two-color scalar bound
`wind * (reward - cover - K * layoutError) <=
  sum i, charge * rush none + K * (blemish + 2 * buy * loss)
    - recipeEdge * mass`
is monotone in `K` (so `K` may be raised freely, e.g. to `3200`, once
the bound is proved at some `K`); and the Gaussian `clipCov` integrand
is pointwise bounded by the bank term plus `2 + 2 * eta ^ 2 / 3`. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwClutchScalarKmonoAux

lemma buy_pos (q : Strip) : 0 < buy q := by
  unfold buy Strip.s
  exact mul_pos (mul_pos q.weight (exp_pos _)) q.pos

lemma blemish_nonneg (q : Strip) : 0 ≤ blemish q := by
  unfold blemish hor invWidth Strip.s
  refine mul_nonneg (mul_nonneg q.amp_pos.le ?_) ?_
  · refine mul_nonneg q.amp_pos.le (sub_nonneg.mpr ?_)
    exact inv_anti₀ (exp_pos _) (exp_le_exp.mpr (by linarith [q.pos.le]))
  · exact Real.log_nonneg ((le_div_iff₀ q.pos).mpr (by linarith [q.short]))

lemma taxLog_nonneg (q : Strip) (d : Recipe) : 0 ≤ q.taxLog d := by
  unfold Strip.taxLog
  apply Real.log_nonneg
  rw [le_div_iff₀ (mul_pos d.jitter q.pos)]
  have hn : (1 : ℝ) ≤ d.N := d.casts
  have hηℓ : d.η * q.ℓ ≤ 1 / 100 := by
    calc d.η * q.ℓ ≤ (1 / 10) * (1 / 10) :=
          mul_le_mul d.small q.short q.pos.le (by norm_num)
      _ = 1 / 100 := by norm_num
  linarith only [hn, hηℓ]

lemma diag_nonneg (q : Strip) (d : Recipe) : 0 ≤ q.diag d := by
  unfold Strip.diag
  exact mul_nonneg (mul_nonneg q.pos.le (sq_nonneg _)) (taxLog_nonneg q d)

lemma tail_nonneg (q : Strip) : 0 ≤ q.tail := by
  unfold Strip.tail
  exact inv_nonneg.mpr (sq_nonneg _)

lemma lin_nonneg (q : Strip) (d : Recipe) : 0 ≤ q.lin d := by
  have hb : 0 < q.b := lt_of_lt_of_le zero_lt_one q.bank_one
  unfold Strip.lin
  refine mul_nonneg (mul_nonneg (mul_nonneg q.pos.le q.weight.le) hb.le) ?_
  exact add_nonneg (add_nonneg (div_nonneg hb.le (Nat.cast_nonneg _))
    (tail_nonneg q)) (Real.sqrt_nonneg _)

lemma buy_loss (q : Strip) (d : Recipe) :
    buy q * loss q d = 8 * (d.N : ℝ) * q.diag d + q.lin d := by
  have hs := Real.sqrt_pos.mpr q.s_pos
  unfold buy loss store premium Strip.amp Strip.diag Strip.lin
  rw [← Real.sq_sqrt q.s_pos.le]
  simp only [Real.sqrt_sq hs.le]
  field_simp <;> ring

lemma loss_nonneg (q : Strip) (d : Recipe) : 0 ≤ loss q d := by
  have hb : 0 < q.b := lt_of_lt_of_le zero_lt_one q.bank_one
  unfold loss store premium
  refine mul_nonneg (div_nonneg hb.le (Real.sqrt_nonneg _)) ?_
  refine add_nonneg ?_ ?_
  · exact mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      q.amp_pos.le) q.s_pos.le) (taxLog_nonneg q d)
  · exact div_nonneg (add_nonneg (add_nonneg
      (div_nonneg hb.le (Nat.cast_nonneg _)) (tail_nonneg q))
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

lemma f_nonneg (q : Strip) (x : ℝ) : 0 ≤ q.f x :=
  mul_nonneg q.weight.le (exp_pos _).le

lemma bankAt_nonneg (q : Strip) (x : ℝ) : 0 ≤ q.bankAt x :=
  mul_nonneg (lt_of_lt_of_le zero_lt_one q.bank_one).le (exp_pos _).le

lemma moment_nonneg {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    (a : ℝ) : 0 ≤ L.moment a := by
  unfold Layout.moment
  refine Finset.sum_nonneg fun i _ => ?_
  unfold Strip.moment
  apply MeasureTheory.integral_nonneg
  intro x
  exact mul_nonneg (mul_nonneg (f_nonneg _ x) (bankAt_nonneg _ x))
    (exp_pos _).le

lemma slot_moment_nonneg (q : Strip) (a : ℝ) : 0 ≤ q.moment a := by
  unfold Strip.moment
  apply MeasureTheory.integral_nonneg
  intro x
  exact mul_nonneg (mul_nonneg (f_nonneg q x) (bankAt_nonneg q x))
    (exp_pos _).le

lemma cover_nonneg {I E : Type} [Fintype I] [Fintype E] (L : Layout I E) :
    0 ≤ L.cover :=
  mul_nonneg (moment_nonneg L _) (moment_nonneg L _)

lemma layoutError_nonneg {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) (θ : Nat.Primes → ℝ) : 0 ≤ layoutError L θ := by
  have he : 0 ≤ L.ret.error L.d θ := by
    unfold Return.error
    have hj := L.d.jitter
    rcases L.ret.sign with h | h <;> rw [h] <;> norm_num <;> positivity
  exact mul_nonneg he (cover_nonneg L)

lemma mass_nonneg {I E : Type} [Fintype I] [Fintype E] (L : Layout I E) :
    0 ≤ L.mass := by
  unfold Layout.mass
  refine Finset.sum_nonneg fun i _ => ?_
  unfold Strip.mass
  apply MeasureTheory.integral_nonneg
  intro x
  exact f_nonneg _ x

lemma wind_bounds (d : Recipe) :
    1 / 2 ≤ wind d ∧ wind d ≤ 1 ∧ (2 - 2 / (d.N : ℝ)) * wind d ≤ 1 := by
  have hn := d.casts
  refine ⟨?_, ?_, ?_⟩ <;> unfold wind
  · field_simp <;> linarith only [hn]
  · field_simp <;> linarith only [hn]
  · field_simp <;> nlinarith only [hn]

lemma wind_pos (d : Recipe) : 0 < wind d :=
  lt_of_lt_of_le (by norm_num) (wind_bounds d).1

lemma debit_le {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    {r : ℝ} (G : Gear r) :
    wind L.d * L.debit G ≤ recipeEdge L.d G * L.mass := by
  have hm := mass_nonneg L
  unfold Layout.debit recipeEdge
  split
  · have hw := (wind_bounds L.d).2.2
    linarith only [mul_le_mul_of_nonneg_right hw (mul_nonneg G.hg.le hm)]
  · simp

lemma scalar_mono {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (G : Gear r) (R : Tracks S θ) (χ : Color) {K K' : ℝ} (hK : K ≤ K')
    (h : wind L.d * (L.reward R χ - L.cover - K * layoutError L θ) ≤
      ∑ i, (G.charge * rush L.d none +
        K * (blemish (L.slot i) + 2 * buy (L.slot i) * loss (L.slot i) L.d) -
        recipeEdge L.d G * (L.slot i).mass)) :
    wind L.d * (L.reward R χ - L.cover - K' * layoutError L θ) ≤
      ∑ i, (G.charge * rush L.d none +
        K' * (blemish (L.slot i) + 2 * buy (L.slot i) * loss (L.slot i) L.d) -
        recipeEdge L.d G * (L.slot i).mass) := by
  have hcoeff : 0 ≤ ∑ i, (blemish (L.slot i) +
      2 * buy (L.slot i) * loss (L.slot i) L.d) := by
    refine Finset.sum_nonneg fun i _ => add_nonneg (blemish_nonneg _) ?_
    exact mul_nonneg (mul_nonneg (by norm_num) (buy_pos _).le)
      (loss_nonneg _ _)
  have hdiff : (∑ i, (G.charge * rush L.d none +
        K' * (blemish (L.slot i) + 2 * buy (L.slot i) * loss (L.slot i) L.d) -
        recipeEdge L.d G * (L.slot i).mass)) =
      (∑ i, (G.charge * rush L.d none +
        K * (blemish (L.slot i) + 2 * buy (L.slot i) * loss (L.slot i) L.d) -
        recipeEdge L.d G * (L.slot i).mass)) +
      (K' - K) * ∑ i, (blemish (L.slot i) +
        2 * buy (L.slot i) * loss (L.slot i) L.d) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hlhs : wind L.d * (L.reward R χ - L.cover - K' * layoutError L θ) =
      wind L.d * (L.reward R χ - L.cover - K * layoutError L θ) -
      wind L.d * (K' - K) * layoutError L θ := by ring
  rw [hlhs, hdiff]
  have h1 : 0 ≤ (K' - K) * ∑ i, (blemish (L.slot i) +
      2 * buy (L.slot i) * loss (L.slot i) L.d) :=
    mul_nonneg (sub_nonneg.mpr hK) hcoeff
  have h2 : 0 ≤ wind L.d * (K' - K) * layoutError L θ :=
    mul_nonneg (mul_nonneg (wind_pos L.d).le (sub_nonneg.mpr hK))
      (layoutError_nonneg L θ)
  linarith only [h, h1, h2]

lemma hue_abs (χ : Color) (p : PPIdx) : |hue χ p| = 1 := by
  unfold hue
  rw [abs_pow]
  by_cases h : χ p.1 <;> simp [h]

lemma clip_integrand (q q' : Strip) (d : Recipe) (χ : Color) (p : PPIdx)
    (θ : Nat.Primes → ℝ) (x : ℝ) :
    q.f x * q'.f (x + shift p) *
        (q.bankAt x * q'.bankAt (x + shift p) - 2 - 2 * (d.η ^ 2 / 3)) ≤
      q.f x * q'.f (x + shift p) *
        (q.bankAt x * q'.bankAt (x + shift p) +
          q.σ * q'.σ * hue χ p *
            clipCov (ppAngle θ p) (q.clipAt x) (q'.clipAt (x + shift p)) +
          d.η ^ 2 / 3 *
            clipCov (ppAngle θ p) (q.clipAt x / d.η)
              (q'.clipAt (x + shift p) / d.η)) ∧
    q.f x * q'.f (x + shift p) *
        (q.bankAt x * q'.bankAt (x + shift p) +
          q.σ * q'.σ * hue χ p *
            clipCov (ppAngle θ p) (q.clipAt x) (q'.clipAt (x + shift p)) +
          d.η ^ 2 / 3 *
            clipCov (ppAngle θ p) (q.clipAt x / d.η)
              (q'.clipAt (x + shift p) / d.η)) ≤
      q.f x * q'.f (x + shift p) *
        (q.bankAt x * q'.bankAt (x + shift p) + 2 + 2 * (d.η ^ 2 / 3)) := by
  have hf : 0 ≤ q.f x * q'.f (x + shift p) :=
    mul_nonneg (f_nonneg q x) (f_nonneg q' _)
  have hσ : |q.σ * q'.σ * hue χ p| ≤ 1 := by
    rw [abs_mul, abs_mul, hue_abs]
    rcases q.sign with h | h <;> rcases q'.sign with h' | h' <;>
      rw [h, h'] <;> norm_num
  have hclip : |q.σ * q'.σ * hue χ p *
      clipCov (ppAngle θ p) (q.clipAt x) (q'.clipAt (x + shift p))| ≤ 2 := by
    rw [abs_mul]
    calc |q.σ * q'.σ * hue χ p| *
          |clipCov (ppAngle θ p) (q.clipAt x) (q'.clipAt (x + shift p))|
        ≤ 1 * 2 :=
          mul_le_mul hσ (clipCov_le _ _ _) (abs_nonneg _) zero_le_one
      _ = 2 := one_mul 2
  have hη : (0 : ℝ) ≤ d.η ^ 2 / 3 := by positivity
  have hclip2 := abs_le.mp (clipCov_le (ppAngle θ p) (q.clipAt x / d.η)
    (q'.clipAt (x + shift p) / d.η))
  obtain ⟨hc1, hc2⟩ := abs_le.mp hclip
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ hf
    have hterm : -(2 * (d.η ^ 2 / 3)) ≤ d.η ^ 2 / 3 *
        clipCov (ppAngle θ p) (q.clipAt x / d.η)
          (q'.clipAt (x + shift p) / d.η) := by
      have := mul_le_mul_of_nonneg_left hclip2.1 hη
      linarith only [this]
    linarith only [hc1, hterm]
  · refine mul_le_mul_of_nonneg_left ?_ hf
    have hterm : d.η ^ 2 / 3 *
        clipCov (ppAngle θ p) (q.clipAt x / d.η)
          (q'.clipAt (x + shift p) / d.η) ≤ 2 * (d.η ^ 2 / 3) := by
      have := mul_le_mul_of_nonneg_left hclip2.2 hη
      linarith only [this]
    linarith only [hc2, hterm]

end ClosureHwClutchScalarKmonoAux

open ClosureHwClutchScalarKmonoAux in
theorem Conjectures.Bsd.ClosureHwClutchScalarKmono : (∀ (q : OAI.NumberTheory.RankCircuits.Assembly.Strip) (d : OAI.NumberTheory.RankCircuits.Assembly.Recipe), 0 ≤ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish q ∧ 0 < Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy q ∧ 0 ≤ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss q d ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy q * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss q d = 8 * (d.N : ℝ) * q.diag d + q.lin d ∧ 0 ≤ q.diag d ∧ 0 ≤ q.lin d) ∧ (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) (θ : Nat.Primes → ℝ), 0 ≤ L.cover ∧ 0 ≤ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ ∧ 0 ≤ L.mass ∧ ∀ i : I × Bool, (L.slot i).moment (-1 / 2) * (L.slot i).moment (1 / 2) ≤ L.cover) ∧ (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r), Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind L.d * L.debit G ≤ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * L.mass ∧ (∑ i : I × Bool, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) = Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * L.mass ∧ 1 / 2 ≤ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind L.d ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind L.d ≤ 1) ∧ (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r) (R : Conjectures.Bsd.SeedTests.Window.Tracks S θ) (χ : Conjectures.Bsd.SeedTests.Window.Color) {K K' : ℝ}, K ≤ K' → Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind L.d * (L.reward R χ - L.cover - K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ) ≤ ∑ i, (G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none + K * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish (L.slot i) + 2 * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) - Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) → Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind L.d * (L.reward R χ - L.cover - K' * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ) ≤ ∑ i, (G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none + K' * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish (L.slot i) + 2 * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) - Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass)) ∧ (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r) (R : Conjectures.Bsd.SeedTests.Window.Tracks S θ) (χ : Conjectures.Bsd.SeedTests.Window.Color) (K : ℝ), Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind L.d * (L.reward R χ - L.cover - K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ) ≤ ∑ i, (G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none + K * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish (L.slot i) + 2 * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) - Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) → ∃ K' : ℝ, K ≤ K' ∧ 3200 ≤ K' ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind L.d * (L.reward R χ - L.cover - K' * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ) ≤ ∑ i, (G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none + K' * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish (L.slot i) + 2 * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) - Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass)) ∧ (∀ (q q' : OAI.NumberTheory.RankCircuits.Assembly.Strip) (d : OAI.NumberTheory.RankCircuits.Assembly.Recipe) (χ : Conjectures.Bsd.SeedTests.Window.Color) (p : Conjectures.Bsd.SeedTests.Window.PPIdx) (θ : Nat.Primes → ℝ) (x : ℝ), q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (q.bankAt x * q'.bankAt (x + Conjectures.Bsd.SeedTests.Window.shift p) - 2 - 2 * (d.η ^ 2 / 3)) ≤ q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (q.bankAt x * q'.bankAt (x + Conjectures.Bsd.SeedTests.Window.shift p) + q.σ * q'.σ * Conjectures.Bsd.SeedTests.Window.hue χ p * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) (q.clipAt x) (q'.clipAt (x + Conjectures.Bsd.SeedTests.Window.shift p)) + d.η ^ 2 / 3 * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) (q.clipAt x / d.η) (q'.clipAt (x + Conjectures.Bsd.SeedTests.Window.shift p) / d.η)) ∧ q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (q.bankAt x * q'.bankAt (x + Conjectures.Bsd.SeedTests.Window.shift p) + q.σ * q'.σ * Conjectures.Bsd.SeedTests.Window.hue χ p * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) (q.clipAt x) (q'.clipAt (x + Conjectures.Bsd.SeedTests.Window.shift p)) + d.η ^ 2 / 3 * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) (q.clipAt x / d.η) (q'.clipAt (x + Conjectures.Bsd.SeedTests.Window.shift p) / d.η)) ≤ q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (q.bankAt x * q'.bankAt (x + Conjectures.Bsd.SeedTests.Window.shift p) + 2 + 2 * (d.η ^ 2 / 3))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q d
    exact ⟨blemish_nonneg q, buy_pos q, loss_nonneg q d, buy_loss q d,
      diag_nonneg q d, lin_nonneg q d⟩
  · intro I E _ _ L θ
    refine ⟨cover_nonneg L, layoutError_nonneg L θ, mass_nonneg L, fun i => ?_⟩
    have ha : (L.slot i).moment (-1 / 2) ≤ L.moment (-1 / 2) := by
      unfold Layout.moment
      exact Finset.single_le_sum
        (fun j _ => slot_moment_nonneg (L.slot j) _) (Finset.mem_univ i)
    have hb : (L.slot i).moment (1 / 2) ≤ L.moment (1 / 2) := by
      unfold Layout.moment
      exact Finset.single_le_sum
        (fun j _ => slot_moment_nonneg (L.slot j) _) (Finset.mem_univ i)
    unfold Layout.cover
    exact mul_le_mul ha hb (slot_moment_nonneg _ _) (moment_nonneg L _)
  · intro I E _ _ L r G
    refine ⟨debit_le L G, ?_, (wind_bounds L.d).1, (wind_bounds L.d).2.1⟩
    rw [Layout.mass, Finset.mul_sum]
  · intro I E _ _ L r S θ G R χ K K' hK h
    exact scalar_mono L G R χ hK h
  · intro I E _ _ L r S θ G R χ K h
    exact ⟨max K 3200, le_max_left _ _, le_max_right _ _,
      scalar_mono L G R χ (le_max_left _ _) h⟩
  · intro q q' d χ p θ x
    exact clip_integrand q q' d χ p θ x
