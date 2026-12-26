import Mathlib


theorem Conjectures.MolsTen.CrtIdempotentReconstructionIdentity : ∀ (m n a b e1 e2 x : ℤ), e1 ≡ 1 [ZMOD m] → e2 ≡ 0 [ZMOD m] → e1 ≡ 0 [ZMOD n] → e2 ≡ 1 [ZMOD n] → x = a * e1 + b * e2 → x ≡ a [ZMOD m] ∧ x ≡ b [ZMOD n] := by
  intro m n a b e1 e2 x h1 h2 h3 h4 hx
  subst hx
  constructor
  · have h := (Int.ModEq.mul_left a h1).add (Int.ModEq.mul_left b h2)
    simpa using h
  · have h := (Int.ModEq.mul_left a h3).add (Int.ModEq.mul_left b h4)
    simpa using h


theorem Conjectures.MolsTen.BabaiNearestPlaneBound : ∀ (n : ℕ) (mu B r : Fin n → ℝ), (∀ i, |mu i| ≤ 1 / 2) → (∀ i, r i = mu i * B i) → (∀ i, (r i) ^ 2 ≤ (1 / 4) * (B i) ^ 2) ∧ ∑ i, (r i) ^ 2 ≤ (1 / 4) * ∑ i, (B i) ^ 2 := by
  intro n mu B r hmu hr
  have hpoint : ∀ i, (r i) ^ 2 ≤ (1 / 4) * (B i) ^ 2 := by
    intro i
    have habs := abs_le.mp (hmu i)
    have hmu2 : (mu i) ^ 2 ≤ 1 / 4 := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 / 2 - mu i by linarith)
        (show (0 : ℝ) ≤ 1 / 2 + mu i by linarith)]
    rw [hr i]
    nlinarith [mul_nonneg (sub_nonneg.mpr hmu2) (sq_nonneg (B i))]
  refine ⟨hpoint, ?_⟩
  calc ∑ i, (r i) ^ 2 ≤ ∑ i, (1 / 4) * (B i) ^ 2 :=
        Finset.sum_le_sum fun i _ => hpoint i
    _ = (1 / 4) * ∑ i, (B i) ^ 2 := by rw [← Finset.mul_sum]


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
