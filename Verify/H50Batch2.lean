import Mathlib


theorem Conjectures.MolsTen.EmEvidenceLowerBoundCertificate : ∀ (n : ℕ) (q f : Fin n → ℝ) (m : ℝ), (∀ i, 0 ≤ q i) → ∑ i, q i = 1 → (∀ i, m ≤ f i) → m ≤ ∑ i, q i * f i ∧ ∑ i, q i * (f i - m) = ∑ i, q i * f i - m := by
  intro n q f m hq hsum hf
  have hqm : ∑ i, q i * m = m := by
    rw [← Finset.sum_mul, hsum, one_mul]
  have hle : ∑ i, q i * m ≤ ∑ i, q i * f i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (hq i)
  refine ⟨by linarith, ?_⟩
  calc ∑ i, q i * (f i - m) = ∑ i, (q i * f i - q i * m) :=
        Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i, q i * f i - m := by
        rw [Finset.sum_sub_distrib, hqm]


theorem Conjectures.MolsTen.NewtonDecrementQuadraticBound : ∀ (n : ℕ) (d g : Fin n → ℝ) (D : ℝ), (∀ i, 0 ≤ d i) → (∀ i, d i ≤ D) → 0 ≤ ∑ i, d i * (g i) ^ 2 ∧ ∑ i, d i * (g i) ^ 2 ≤ D * ∑ i, (g i) ^ 2 := by
  intro n d g D hd hdD
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hd i) (sq_nonneg _), ?_⟩
  calc ∑ i, d i * (g i) ^ 2 ≤ ∑ i, D * (g i) ^ 2 :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hdD i) (sq_nonneg _)
    _ = D * ∑ i, (g i) ^ 2 := by rw [← Finset.mul_sum]


theorem Conjectures.MolsTen.SimplexPivotRatioCertificate : ∀ (n : ℕ) (a b : Fin n → ℝ), 0 < n → (∀ i, 0 < a i) → ∃ i, (∀ j, b i / a i ≤ b j / a j) ∧ ∀ j, (b i / a i) * a j ≤ b j := by
  intro n a b hn ha
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
    (fun i => b i / a i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨i, fun j => hi j (Finset.mem_univ j), fun j => ?_⟩
  calc (b i / a i) * a j ≤ (b j / a j) * a j :=
        mul_le_mul_of_nonneg_right (hi j (Finset.mem_univ j))
          (le_of_lt (ha j))
    _ = b j := div_mul_cancel₀ _ (ne_of_gt (ha j))


theorem Conjectures.MolsTen.PolarCodeBhattacharyyaRecursionBound : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → z ^ 2 ≤ z ∧ z ≤ 2 * z - z ^ 2 ∧ 2 * z - z ^ 2 ≤ 1 ∧ (2 * z - z ^ 2) + z ^ 2 = 2 * z := by
  intro z hz0 hz1
  have h := mul_nonneg hz0 (sub_nonneg.mpr hz1)
  refine ⟨by nlinarith, by nlinarith, by nlinarith [sq_nonneg (z - 1)], by ring⟩


theorem Conjectures.MolsTen.KmpPotentialAmortizedBound : ∀ (n : ℕ) (c Φ : ℕ → ℝ), (∀ i, c i + Φ (i + 1) - Φ i ≤ 1) → ∑ i ∈ Finset.range n, c i ≤ (n : ℝ) + Φ 0 - Φ n := by
  intro n c Φ h
  have hsum : ∑ i ∈ Finset.range n, (c i + Φ (i + 1) - Φ i)
      ≤ ∑ i ∈ Finset.range n, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ => h i
  have hsplit : ∑ i ∈ Finset.range n, (c i + Φ (i + 1) - Φ i)
      = ∑ i ∈ Finset.range n, c i + (Φ n - Φ 0) := by
    rw [Finset.sum_congr rfl (g := fun i => c i + (Φ (i + 1) - Φ i))
      (fun i _ => by ring), Finset.sum_add_distrib,
      Finset.sum_range_sub Φ n]
  rw [hsplit] at hsum
  simp [Finset.sum_const, Finset.card_range] at hsum
  linarith


theorem Conjectures.MolsTen.UnionFindRankDoublingBound : ∀ (r a b : ℕ), 2 ^ r ≤ a → 2 ^ r ≤ b → 2 ^ (r + 1) ≤ a + b ∧ 2 ^ r ≤ a + b := by
  intro r a b ha hb
  have h : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by
    rw [pow_succ]
    ring
  refine ⟨by omega, by omega⟩
