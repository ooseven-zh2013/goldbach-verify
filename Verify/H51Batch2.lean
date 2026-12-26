import Mathlib

theorem Conjectures.MolsTen.RungeKuttaStabilityPolynomialBound : ∀ z : ℝ, 0 ≤ z → z ≤ 2 → 0 ≤ 1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24 ∧ 1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24 ≤ 1 := by
  intro z hz0 hz2
  have hquad : (0 : ℝ) ≤ z ^ 2 - 2 * z + 8 := by
    nlinarith [sq_nonneg (z - 1)]
  constructor
  · nlinarith [sq_nonneg (z ^ 2 - 2 * z), sq_nonneg (z - 1)]
  · nlinarith [(mul_nonneg hz0
      (mul_nonneg (sub_nonneg.mpr hz2) hquad))]

theorem Conjectures.MolsTen.BetaPosteriorMediantBound : ∀ (a b c d : ℝ), 0 ≤ a → 0 ≤ c → 0 < b → 0 < d → a / b ≤ c / d → a / b ≤ (a + c) / (b + d) ∧ (a + c) / (b + d) ≤ c / d ∧ 0 ≤ (a + c) / (b + d) := by
  intro a b c d ha hc hb hd h
  have hcross : a * d ≤ c * b := by
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hd)
    rw [div_mul_cancel₀ _ (ne_of_gt hd)] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hb)
    have heq : (a / b * d) * b = a * d := by
      field_simp
      ring
    rw [heq] at h2
    exact h2
  refine ⟨?_, ?_, div_nonneg (by linarith) (by linarith)⟩
  · refine (div_le_iff₀ hb).mpr ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : (0 : ℝ) < b + d)]
    linarith
  · refine (div_le_iff₀ (by linarith : (0 : ℝ) < b + d)).mpr ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    linarith

theorem Conjectures.MolsTen.GaussianProcessPosteriorVarianceBound : ∀ (v k s : ℝ), 0 ≤ v → 0 < s → k ^ 2 ≤ v * s → 0 ≤ v - k ^ 2 / s ∧ v - k ^ 2 / s ≤ v ∧ (v - k ^ 2 / s) * s = v * s - k ^ 2 := by
  intro v k s hv hs hk
  have hle : k ^ 2 / s ≤ v := (div_le_iff₀ hs).mpr hk
  refine ⟨by linarith,
    by have := div_nonneg (sq_nonneg k) (le_of_lt hs); linarith, ?_⟩
  rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hs)]

theorem Conjectures.MolsTen.HashingAmplificationIdentity : ∀ (p q : ℝ), 0 ≤ p → p ≤ q → q ≤ 1 → p ^ 2 ≤ p ∧ p ≤ 2 * p - p ^ 2 ∧ 2 * p - p ^ 2 ≤ 2 * q - q ^ 2 ∧ (2 * p - p ^ 2) + (1 - p) ^ 2 = 1 := by
  intro p q hp hpq hq
  have hp1 : p ≤ 1 := le_trans hpq hq
  refine ⟨by nlinarith [mul_nonneg hp (sub_nonneg.mpr hp1)],
    by nlinarith [mul_nonneg hp (sub_nonneg.mpr hp1)],
    by nlinarith [(mul_nonneg (sub_nonneg.mpr hpq)
      (show (0 : ℝ) ≤ 2 - p - q by linarith))],
    by ring⟩

theorem Conjectures.MolsTen.AttentionConvexCombinationBound : ∀ (n : ℕ) (w x : Fin n → ℝ) (m M : ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → (∀ i, m ≤ x i) → (∀ i, x i ≤ M) → m ≤ ∑ i, w i * x i ∧ ∑ i, w i * x i ≤ M ∧ ∑ i, w i * (x i - m) = ∑ i, w i * x i - m ∧ ∑ i, w i * (M - x i) = M - ∑ i, w i * x i := by
  intro n w x m M hw hsum hxm hxM
  have hwm : ∑ i, w i * m = m := by
    rw [← Finset.sum_mul, hsum, one_mul]
  have hwM : ∑ i, w i * M = M := by
    rw [← Finset.sum_mul, hsum, one_mul]
  have hlow : ∑ i, w i * m ≤ ∑ i, w i * x i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hxm i) (hw i)
  have hhigh : ∑ i, w i * x i ≤ ∑ i, w i * M :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hxM i) (hw i)
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · calc ∑ i, w i * (x i - m) = ∑ i, (w i * x i - w i * m) :=
        Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, w i * x i - m := by
          rw [Finset.sum_sub_distrib, hwm]
  · calc ∑ i, w i * (M - x i) = ∑ i, (w i * M - w i * x i) :=
        Finset.sum_congr rfl fun i _ => by ring
      _ = M - ∑ i, w i * x i := by
          rw [Finset.sum_sub_distrib, hwM]

theorem Conjectures.MolsTen.GradientClippingCoordinateBound : ∀ (x c : ℝ), 0 ≤ c → |min (max x (-c)) c| ≤ c ∧ (min (max x (-c)) c) ^ 2 ≤ c ^ 2 ∧ (min (max x (-c)) c) ^ 2 ≤ x ^ 2 := by
  intro x c hc
  set y := min (max x (-c)) c with hy
  have hy1 : -c ≤ y :=
    le_min (le_max_right x (-c)) (by linarith)
  have hy2 : y ≤ c := min_le_right _ _
  refine ⟨abs_le.mpr ⟨hy1, hy2⟩,
    by nlinarith [(mul_nonneg (sub_nonneg.mpr hy2)
      (show (0 : ℝ) ≤ c + y by linarith))], ?_⟩
  by_cases h1 : x ≤ -c
  · have hyx : y = -c := by
      rw [hy, max_eq_right h1, min_eq_left (by linarith)]
    rw [hyx]
    nlinarith [mul_nonneg hc (show (0 : ℝ) ≤ -x - c by linarith),
      sq_nonneg (x + c)]
  · by_cases h2 : c ≤ x
    · have hyx : y = c := by
        rw [hy, max_eq_left (by linarith), min_eq_right h2]
      rw [hyx]
      nlinarith [mul_nonneg hc (show (0 : ℝ) ≤ x - c by linarith),
        sq_nonneg (x - c)]
    · have hyx : y = x := by
        rw [hy, max_eq_left (by linarith), min_eq_left (by linarith)]
      rw [hyx]
