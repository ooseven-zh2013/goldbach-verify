import Mathlib


theorem Conjectures.MolsTen.HardyWeinbergInvariantIdentity : ∀ (p q : ℝ), p + q = 1 → 0 ≤ p → 0 ≤ q → p ^ 2 + p * q = p ∧ q ^ 2 + p * q = q ∧ (p ^ 2 + p * q) ^ 2 + 2 * (p ^ 2 + p * q) * (q ^ 2 + p * q) + (q ^ 2 + p * q) ^ 2 = 1 := by
  intro p q hsum hp hq
  have hpp : p ^ 2 + p * q = p := by
    have h1 : p ^ 2 + p * q = p * (p + q) := by ring
    rw [h1, hsum, mul_one]
  have hqq : q ^ 2 + p * q = q := by
    have h1 : q ^ 2 + p * q = q * (p + q) := by ring
    rw [h1, hsum, mul_one]
  refine ⟨hpp, hqq, ?_⟩
  rw [hpp, hqq]
  have h2 : p ^ 2 + 2 * p * q + q ^ 2 = (p + q) ^ 2 := by ring
  rw [h2, hsum]
  norm_num


theorem Conjectures.MolsTen.PeierlsContourGeometricSumBound : ∀ (n : ℕ) (r : ℝ), 0 ≤ r → r < 1 → ∑ i ∈ Finset.range n, r ^ i = (1 - r ^ n) / (1 - r) ∧ ∑ i ∈ Finset.range n, r ^ i ≤ 1 / (1 - r) := by
  intro n r hr0 hr1
  have heq : ∑ i ∈ Finset.range n, r ^ i = (1 - r ^ n) / (1 - r) := by
    rw [geom_sum_eq (ne_of_lt hr1)]
    have h1 : r - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hr1)
    have h2 : (1 : ℝ) - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt hr1)
    field_simp
    ring
  refine ⟨heq, ?_⟩
  rw [heq, div_le_iff₀ (by linarith : (0 : ℝ) < 1 - r),
    div_mul_cancel₀ 1 (sub_ne_zero.mpr (ne_of_gt hr1))]
  have h := pow_nonneg hr0 n
  linarith


theorem Conjectures.MolsTen.FeketeSubadditiveMultipleBound : ∀ (a : ℕ → ℝ), a 0 ≤ 0 → (∀ m n, a (m + n) ≤ a m + a n) → ∀ k n, a (k * n) ≤ (k : ℝ) * a n := by
  intro a ha0 hsub k n
  induction k with
  | zero => simpa using ha0
  | succ k ih =>
      have hsplit : (k + 1) * n = k * n + n := by ring
      calc a ((k + 1) * n) = a (k * n + n) := by rw [hsplit]
        _ ≤ a (k * n) + a n := hsub _ _
        _ ≤ (k : ℝ) * a n + a n := by linarith
        _ = ((k + 1 : ℕ) : ℝ) * a n := by
            push_cast
            ring


theorem Conjectures.MolsTen.BurnsideOrbitCountingIdentity : ∀ (m n : ℕ) (a : Fin m → Fin n → ℝ) (F : Fin m → ℝ) (S : Fin n → ℝ), (∀ g, ∑ x, a g x = F g) → (∀ x, ∑ g, a g x = S x) → ∑ g, F g = ∑ x, S x := by
  intro m n a F S hF hS
  calc ∑ g, F g = ∑ g, ∑ x, a g x :=
        Finset.sum_congr rfl fun g _ => (hF g).symm
    _ = ∑ x, ∑ g, a g x := Finset.sum_comm
    _ = ∑ x, S x := Finset.sum_congr rfl fun x _ => hS x


theorem Conjectures.MolsTen.AdaGradAccumulatorConservationBound : ∀ (n : ℕ) (g G : ℕ → ℝ), (∀ i, G (i + 1) = G i + (g i) ^ 2) → G n = G 0 + ∑ i ∈ Finset.range n, (g i) ^ 2 ∧ G 0 ≤ G n ∧ ∀ i ∈ Finset.range n, (g i) ^ 2 ≤ G n - G 0 := by
  intro n g G hG
  have hid : ∀ k, G k = G 0 + ∑ i ∈ Finset.range k, (g i) ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [hG k, ih, Finset.sum_range_succ]
        ring
  have hsum : 0 ≤ ∑ i ∈ Finset.range n, (g i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  refine ⟨hid n, by rw [hid n]; linarith, fun i hi => ?_⟩
  rw [hid n]
  have h := Finset.single_le_sum (fun j _ => sq_nonneg (g j)) hi
  linarith


theorem Conjectures.MolsTen.KempeChainSwapInvolutionIdentity : ∀ (n : ℕ) (x s : Fin n → ℝ) (a b : ℝ), (∀ i, (s i) ^ 2 = s i) → (∀ i, (x i + s i * (a + b - 2 * x i)) + s i * (a + b - 2 * (x i + s i * (a + b - 2 * x i))) = x i) ∧ ∑ i, (x i + s i * (a + b - 2 * x i)) = ∑ i, x i + (a + b) * ∑ i, s i - 2 * ∑ i, s i * x i := by
  intro n x s a b hs
  refine ⟨fun i => ?_, ?_⟩
  · linear_combination (-2 * (a + b - 2 * x i)) * hs i
  · calc ∑ i, (x i + s i * (a + b - 2 * x i))
        = ∑ i, (x i + ((a + b) * s i - 2 * (s i * x i))) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, x i + (a + b) * ∑ i, s i - 2 * ∑ i, s i * x i := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum]
          ring
