import Mathlib

theorem Conjectures.MolsTen.BTreeOccupancyCountingBound : ∀ (k : ℕ) (a : Fin k → ℕ) (m : ℕ), (∀ i, m ≤ a i) → (∀ i, a i ≤ 2 * m) → k * m ≤ ∑ i, a i ∧ ∑ i, a i ≤ k * (2 * m) := by
  intro k a m hlow hhigh
  constructor
  · calc k * m = ∑ _i : Fin k, m := by
          simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i, a i := Finset.sum_le_sum fun i _ => hlow i
  · calc ∑ i, a i ≤ ∑ _i : Fin k, 2 * m :=
          Finset.sum_le_sum fun i _ => hhigh i
      _ = k * (2 * m) := by
          simp [Finset.sum_const, smul_eq_mul]

theorem Conjectures.MolsTen.KalmanGainPosteriorVarianceIdentity : ∀ (p r : ℝ), 0 < p → 0 < r → 0 ≤ p / (p + r) ∧ p / (p + r) ≤ 1 ∧ (1 - p / (p + r)) * p = p * r / (p + r) ∧ p * r / (p + r) ≤ p ∧ 0 ≤ p * r / (p + r) := by
  intro p r hp hr
  have hsum : (0 : ℝ) < p + r := by linarith
  refine ⟨div_nonneg (le_of_lt hp) (le_of_lt hsum),
    (div_le_iff₀ hsum).mpr (by linarith),
    by field_simp; ring,
    (div_le_iff₀ hsum).mpr (by nlinarith [mul_pos hp hp]),
    div_nonneg (mul_nonneg (le_of_lt hp) (le_of_lt hr))
      (le_of_lt hsum)⟩

theorem Conjectures.MolsTen.OkapiSaturationMonotonicityBound : ∀ (k t1 t2 : ℝ), 0 < k → 0 ≤ t1 → t1 ≤ t2 → t1 * (k + 1) / (t1 + k) ≤ t2 * (k + 1) / (t2 + k) ∧ t2 * (k + 1) / (t2 + k) ≤ k + 1 ∧ 0 ≤ t1 * (k + 1) / (t1 + k) := by
  intro k t1 t2 hk ht1 ht12
  have hd1 : (0 : ℝ) < t1 + k := by linarith
  have hd2 : (0 : ℝ) < t2 + k :=
    by linarith
  refine ⟨(div_le_div_iff hd1 hd2).mpr ?_,
    (div_le_iff₀ hd2).mpr (by nlinarith [mul_pos hk hk,
      mul_nonneg (le_of_lt hk) (le_trans ht1 ht12)]),
    div_nonneg (mul_nonneg ht1 (by linarith)) (le_of_lt hd1)⟩
  nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ k + 1 by linarith)
    (le_of_lt hk)) (sub_nonneg.mpr ht12)]

theorem Conjectures.MolsTen.FlashAttentionOnlineSoftmaxIdentity : ∀ (a b m : ℝ), Real.exp (a - m) + Real.exp (b - m) = Real.exp (-m) * (Real.exp a + Real.exp b) ∧ Real.exp (a - m) / (Real.exp (a - m) + Real.exp (b - m)) = Real.exp a / (Real.exp a + Real.exp b) ∧ 0 < Real.exp (a - m) + Real.exp (b - m) := by
  intro a b m
  have ha : Real.exp (a - m) = Real.exp (-m) * Real.exp a := by
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  have hb : Real.exp (b - m) = Real.exp (-m) * Real.exp b := by
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  refine ⟨by rw [ha, hb]; ring, ?_,
    by positivity⟩
  rw [ha, hb]
  have hden : Real.exp (-m) * Real.exp a + Real.exp (-m) * Real.exp b
      = Real.exp (-m) * (Real.exp a + Real.exp b) := by ring
  rw [hden, mul_div_mul_left _ _ (Real.exp_ne_zero (-m))]

theorem Conjectures.MolsTen.BeaverTripleMultiplicationIdentity : ∀ (n : ℕ) (a b : Fin n → ℝ) (x y : ℝ), ∑ i, (a i + x) * (b i + y) = ∑ i, a i * b i + y * ∑ i, a i + x * ∑ i, b i + (n : ℝ) * (x * y) ∧ ∀ (u v : ℝ), (u + x) * (v + y) - (u * y + x * v + x * y) = u * v := by
  intro n a b x y
  refine ⟨?_, fun u v => by ring⟩
  calc ∑ i, (a i + x) * (b i + y)
      = ∑ i, (a i * b i + y * a i + x * b i + x * y) :=
        Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i, a i * b i + y * ∑ i, a i + x * ∑ i, b i
        + (n : ℝ) * (x * y) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

theorem Conjectures.MolsTen.JackknifeLeaveOneOutIdentity : ∀ (n : ℕ) (x : Fin n → ℝ), ∑ i, ((∑ j, x j) - x i) = ((n : ℝ) - 1) * ∑ j, x j ∧ ∑ i, x i + ∑ i, ((∑ j, x j) - x i) = (n : ℝ) * ∑ j, x j := by
  intro n x
  have h1 : ∑ i, ((∑ j, x j) - x i) = ((n : ℝ) - 1) * ∑ j, x j := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  exact ⟨h1, by linarith [h1]⟩
