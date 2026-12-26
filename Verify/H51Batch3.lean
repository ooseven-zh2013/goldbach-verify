import Mathlib

theorem Conjectures.MolsTen.DropoutScalingVarianceIdentity : ∀ (p x : ℝ), 0 < p → p ≤ 1 → p * (x / p) ^ 2 = x ^ 2 / p ∧ p * (x / p - x) ^ 2 + (1 - p) * (0 - x) ^ 2 = x ^ 2 * (1 - p) / p ∧ x ^ 2 ≤ x ^ 2 / p := by
  intro p x hp hp1
  have hp' : p ≠ 0 := ne_of_gt hp
  have hdiff : x ^ 2 / p - x ^ 2 = x ^ 2 * (1 - p) / p := by
    field_simp <;> ring
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, ?_⟩
  have hnn : 0 ≤ x ^ 2 * (1 - p) / p :=
    div_nonneg (mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hp1))
      (le_of_lt hp)
  linarith

theorem Conjectures.MolsTen.QuantizationErrorCountingBound : ∀ (n : ℕ) (e : Fin n → ℝ) (Δ : ℝ), 0 ≤ Δ → (∀ i, |e i| ≤ Δ / 2) → ∑ i, (e i) ^ 2 ≤ (n : ℝ) * (Δ / 2) ^ 2 ∧ |∑ i, e i| ≤ (n : ℝ) * (Δ / 2) ∧ ∑ i, |e i| ≤ (n : ℝ) * (Δ / 2) := by
  intro n e Δ hΔ he
  have hsq : ∑ i, (e i) ^ 2 ≤ (n : ℝ) * (Δ / 2) ^ 2 := by
    calc ∑ i, (e i) ^ 2 ≤ ∑ _i : Fin n, (Δ / 2) ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            have h := abs_le.mp (he i)
            nlinarith [(mul_nonneg (sub_nonneg.mpr h.2)
              (show (0 : ℝ) ≤ Δ / 2 + e i by linarith [h.1]))]
      _ = (n : ℝ) * (Δ / 2) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have habs : ∑ i, |e i| ≤ (n : ℝ) * (Δ / 2) := by
    calc ∑ i, |e i| ≤ ∑ _i : Fin n, Δ / 2 :=
          Finset.sum_le_sum fun i _ => he i
      _ = (n : ℝ) * (Δ / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  refine ⟨hsq, le_trans (Finset.abs_sum_le_sum_abs e Finset.univ) habs,
    habs⟩

theorem Conjectures.MolsTen.EllipsoidVolumeContractionBound : ∀ (V : ℕ → ℝ) (q : ℝ), 0 ≤ V 0 → 0 ≤ q → q ≤ 1 → (∀ i, V (i + 1) = q * V i) → ∀ k, V k = q ^ k * V 0 ∧ 0 ≤ V k ∧ V k ≤ V 0 := by
  intro V q hV0 hq0 hq1 hstep k
  induction k with
  | zero => exact ⟨by simp, hV0, le_refl _⟩
  | succ k ih =>
      refine ⟨by rw [hstep k, ih.1, pow_succ]; ring,
        by rw [hstep k]; exact mul_nonneg hq0 ih.2.1, ?_⟩
      rw [hstep k]
      calc q * V k ≤ q * V 0 :=
            mul_le_mul_of_nonneg_left ih.2.2 hq0
        _ ≤ V 0 := by
            nlinarith [(mul_nonneg (sub_nonneg.mpr hq1) hV0)]

theorem Conjectures.MolsTen.AlphaBetaPruningWindowCertificate : ∀ (n : ℕ) (x : Fin n → ℝ) (α β : ℝ), β ≤ α → (∀ i, β ≤ x i) → (∀ i, x i ≤ α) → (n : ℝ) * β ≤ ∑ i, x i ∧ ∑ i, x i ≤ (n : ℝ) * α := by
  intro n x α β hβα hβ hα
  constructor
  · calc (n : ℝ) * β = ∑ _i : Fin n, β := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ ∑ i, x i := Finset.sum_le_sum fun i _ => hβ i
  · calc ∑ i, x i ≤ ∑ _i : Fin n, α :=
          Finset.sum_le_sum fun i _ => hα i
      _ = (n : ℝ) * α := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]

theorem Conjectures.MolsTen.MonteCarloTreeSearchConfidenceBound : ∀ (q c L n : ℝ), 0 ≤ c → 0 ≤ L → 0 < n → (c * Real.sqrt (L / n)) ^ 2 = c ^ 2 * (L / n) ∧ q ≤ q + c * Real.sqrt (L / n) ∧ 0 ≤ c * Real.sqrt (L / n) := by
  intro q c L n hc hL hn
  have hnn : 0 ≤ c * Real.sqrt (L / n) :=
    mul_nonneg hc (Real.sqrt_nonneg _)
  refine ⟨?_, by linarith, hnn⟩
  calc (c * Real.sqrt (L / n)) ^ 2
      = c ^ 2 * (Real.sqrt (L / n)) ^ 2 := by ring
    _ = c ^ 2 * (L / n) := by
        rw [Real.sq_sqrt (div_nonneg hL (le_of_lt hn))]

theorem Conjectures.MolsTen.DifferentialEvolutionSelectionBound : ∀ (f trial : ℕ → ℝ), (∀ i, f (i + 1) = min (f i) (trial i)) → (∀ k, f k ≤ f 0) ∧ (∀ i, f (i + 1) ≤ f i) ∧ (∀ k, f (k + 1) ≤ trial k) := by
  intro f trial hstep
  have hmono : ∀ i, f (i + 1) ≤ f i := by
    intro i
    rw [hstep i]
    exact min_le_left _ _
  refine ⟨fun k => ?_, hmono, fun k => by
    rw [hstep k]; exact min_le_right _ _⟩
  induction k with
  | zero => exact le_refl _
  | succ k ih => exact le_trans (hmono k) ih
