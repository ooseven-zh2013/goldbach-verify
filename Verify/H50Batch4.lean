import Mathlib


theorem Conjectures.MolsTen.WalshHadamardOrthogonalityIdentity : ∀ (n : ℕ) (s t : Fin n → ℝ), (∀ i, (s i) ^ 2 = 1) → (∀ i, (t i) ^ 2 = 1) → ∑ i, s i * t i = 0 → ∑ i, (s i + t i) ^ 2 = 2 * (n : ℝ) ∧ ∑ i, (s i - t i) ^ 2 = 2 * (n : ℝ) := by
  intro n s t hs ht horth
  constructor
  · calc ∑ i, (s i + t i) ^ 2 = ∑ i, (2 + 2 * (s i * t i)) :=
          Finset.sum_congr rfl fun i _ => by
            linear_combination hs i + ht i
      _ = 2 * (n : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, horth,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
  · calc ∑ i, (s i - t i) ^ 2 = ∑ i, (2 - 2 * (s i * t i)) :=
          Finset.sum_congr rfl fun i _ => by
            linear_combination hs i + ht i
      _ = 2 * (n : ℝ) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, horth,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring


theorem Conjectures.MolsTen.KaplanMeierSurvivalMonotonicityBound : ∀ (n : ℕ) (S p : ℕ → ℝ), S 0 = 1 → (∀ i, S (i + 1) = S i * p i) → (∀ i, 0 ≤ p i) → (∀ i, p i ≤ 1) → 0 ≤ S n ∧ S n ≤ 1 ∧ ∀ i, S (i + 1) ≤ S i := by
  intro n S p hS0 hstep hp0 hp1
  have key : ∀ k, 0 ≤ S k ∧ S k ≤ 1 := by
    intro k
    induction k with
    | zero => rw [hS0]; norm_num
    | succ k ih =>
        rw [hstep k]
        refine ⟨mul_nonneg ih.1 (hp0 k), ?_⟩
        have h := mul_le_mul ih.2 (hp1 k) (hp0 k) (by norm_num)
        simpa using h
  refine ⟨(key n).1, (key n).2, fun i => ?_⟩
  rw [hstep i]
  have h := mul_nonneg (key i).1 (sub_nonneg.mpr (hp1 i))
  nlinarith


theorem Conjectures.MolsTen.MinHashJaccardCollisionIdentity : ∀ (a b : ℝ), 0 ≤ a → a ≤ b → 0 < b → 0 ≤ a / b ∧ a / b ≤ 1 ∧ a / b + (b - a) / b = 1 := by
  intro a b ha hab hb
  refine ⟨div_nonneg ha (le_of_lt hb),
    (div_le_iff₀ hb).mpr (by simpa using hab), ?_⟩
  field_simp
  ring


theorem Conjectures.MolsTen.SpeculativeDecodingAcceptanceIdentity : ∀ (n : ℕ) (p q : Fin n → ℝ), (∀ i, 0 < q i) → ∑ i, q i * min 1 (p i / q i) = ∑ i, min (q i) (p i) ∧ ∀ i, min (q i) (p i) ≤ q i := by
  intro n p q hq
  refine ⟨Finset.sum_congr rfl fun i _ => ?_,
    fun i => min_le_left _ _⟩
  by_cases h : p i ≤ q i
  · have hdiv : p i / q i ≤ 1 :=
      (div_le_iff₀ (hq i)).mpr (by simpa using h)
    rw [min_eq_right hdiv, min_eq_right h]
    exact mul_div_cancel₀ _ (ne_of_gt (hq i))
  · push_neg at h
    have hdiv : (1 : ℝ) ≤ p i / q i :=
      (le_div_iff₀ (hq i)).mpr (by simpa using le_of_lt h)
    rw [min_eq_left hdiv, min_eq_left (le_of_lt h), mul_one]


theorem Conjectures.MolsTen.ChordRoutingDistanceHalvingBound : ∀ (d : ℕ → ℕ) (k : ℕ), (∀ i, 2 * d (i + 1) ≤ d i) → 2 ^ k * d k ≤ d 0 ∧ d k ≤ d 0 := by
  intro d k h
  have key : ∀ k, 2 ^ k * d k ≤ d 0 ∧ d k ≤ d 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        refine ⟨?_, by have := h k; omega⟩
        calc 2 ^ (k + 1) * d (k + 1) = 2 ^ k * (2 * d (k + 1)) := by
              rw [pow_succ]
              ring
          _ ≤ 2 ^ k * d k := Nat.mul_le_mul_left _ (h k)
          _ ≤ d 0 := ih.1
  exact key k


theorem Conjectures.MolsTen.RotaryEmbeddingNormPreservationIdentity : ∀ (x y u v c s : ℝ), c ^ 2 + s ^ 2 = 1 → (c * x - s * y) ^ 2 + (s * x + c * y) ^ 2 = x ^ 2 + y ^ 2 ∧ (c * x - s * y) * (c * u - s * v) + (s * x + c * y) * (s * u + c * v) = x * u + y * v := by
  intro x y u v c s h
  refine ⟨by linear_combination (x ^ 2 + y ^ 2) * h,
    by linear_combination (x * u + y * v) * h⟩
