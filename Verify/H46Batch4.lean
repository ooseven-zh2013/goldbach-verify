import Mathlib


theorem Conjectures.MolsTen.MedianAbsoluteDeviationOptimality : ∀ (n : ℕ) (p d : Fin n → ℝ) (q : ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → ∑ i ∈ Finset.univ.filter (fun i => d i < q), p i ≤ 1 / 2 → ∑ i ∈ Finset.univ.filter (fun i => q < d i), p i ≤ 1 / 2 → ∀ q', ∑ i, p i * |d i - q| ≤ ∑ i, p i * |d i - q'| := by
  intro n p d q hp hsum hleft hright q'
  rcases le_total q q' with hqq | hqq
  · have hpoint : ∀ i, p i * |d i - q| + (q' - q) * p i
        - 2 * (if q < d i then p i * (q' - q) else 0)
        ≤ p i * |d i - q'| := by
      intro i
      by_cases hd : q < d i
      · rw [if_pos hd]
        have habs : |d i - q| - (q' - q) ≤ |d i - q'| := by
          rcases le_total q' (d i) with h1 | h1
          · rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ d i - q),
              abs_of_nonneg (by linarith : (0:ℝ) ≤ d i - q')]
            linarith
          · rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ d i - q),
              abs_of_nonpos (by linarith : d i - q' ≤ 0)]
            linarith
        have hmul := mul_le_mul_of_nonneg_left habs (hp i)
        nlinarith [hmul]
      · rw [if_neg hd]
        push_neg at hd
        have heq : |d i - q'| = |d i - q| + (q' - q) := by
          rw [abs_of_nonpos (by linarith : d i - q' ≤ 0),
            abs_of_nonpos (by linarith : d i - q ≤ 0)]
          ring
        rw [heq]
        nlinarith [hp i, hqq]
    have hsum_point : ∑ i, (p i * |d i - q| + (q' - q) * p i
        - 2 * (if q < d i then p i * (q' - q) else 0))
        ≤ ∑ i, p i * |d i - q'| :=
      Finset.sum_le_sum (fun i _ => hpoint i)
    have hite : ∑ i, (if q < d i then p i * (q' - q) else 0)
        = (∑ i ∈ Finset.univ.filter (fun i => q < d i), p i) * (q' - q) := by
      rw [← Finset.sum_filter, Finset.sum_mul]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_point
    simp only [← Finset.mul_sum] at hsum_point
    rw [hsum, hite] at hsum_point
    nlinarith [hsum_point, hright, hqq]
  · have hpoint : ∀ i, p i * |d i - q| + (q - q') * p i
        - 2 * (if d i < q then p i * (q - q') else 0)
        ≤ p i * |d i - q'| := by
      intro i
      by_cases hd : d i < q
      · rw [if_pos hd]
        have habs : |d i - q| - (q - q') ≤ |d i - q'| := by
          rcases le_total (d i) q' with h1 | h1
          · rw [abs_of_nonpos (by linarith : d i - q ≤ 0),
              abs_of_nonpos (by linarith : d i - q' ≤ 0)]
            linarith
          · rw [abs_of_nonpos (by linarith : d i - q ≤ 0),
              abs_of_nonneg (by linarith : (0:ℝ) ≤ d i - q')]
            linarith
        have hmul := mul_le_mul_of_nonneg_left habs (hp i)
        nlinarith [hmul]
      · rw [if_neg hd]
        push_neg at hd
        have heq : |d i - q'| = |d i - q| + (q - q') := by
          rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ d i - q'),
            abs_of_nonneg (by linarith : (0:ℝ) ≤ d i - q)]
          ring
        rw [heq]
        nlinarith [hp i, hqq]
    have hsum_point : ∑ i, (p i * |d i - q| + (q - q') * p i
        - 2 * (if d i < q then p i * (q - q') else 0))
        ≤ ∑ i, p i * |d i - q'| :=
      Finset.sum_le_sum (fun i _ => hpoint i)
    have hite : ∑ i, (if d i < q then p i * (q - q') else 0)
        = (∑ i ∈ Finset.univ.filter (fun i => d i < q), p i) * (q - q') := by
      rw [← Finset.sum_filter, Finset.sum_mul]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_point
    simp only [← Finset.mul_sum] at hsum_point
    rw [hsum, hite] at hsum_point
    nlinarith [hsum_point, hleft, hqq]


theorem Conjectures.MolsTen.LeverageScoreTraceIdentity : ∀ (n : ℕ) (P : Fin n → Fin n → ℝ), (∀ i j, P i j = P j i) → (∀ i j, ∑ k, P i k * P k j = P i j) → ∑ i, P i i = ∑ i, ∑ j, (P i j) ^ 2 := by
  intro n P hsym hidem
  apply Finset.sum_congr rfl
  intro i _
  rw [← hidem i i]
  apply Finset.sum_congr rfl
  intro j _
  rw [hsym j i]
  ring


theorem Conjectures.MolsTen.DobrushinInfluenceUniqueness : ∀ (n : ℕ) (C : Fin n → Fin n → ℝ) (d : Fin n → ℝ) (rho : ℝ), 0 < n → (∀ i j, 0 ≤ C i j) → (∀ i, ∑ j, C i j ≤ rho) → rho < 1 → (∀ i, 0 ≤ d i) → (∀ i, d i ≤ ∑ j, C i j * d j) → ∀ i, d i = 0 := by
  intro n C d rho hn hC hrow hrho hd hcontract i
  obtain ⟨i1, _, hmax⟩ := Finset.exists_max_image Finset.univ d
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hM_nonneg : 0 ≤ d i1 := hd i1
  have hbound : ∑ j, C i1 j * d j ≤ rho * d i1 := by
    calc ∑ j, C i1 j * d j
        ≤ ∑ j, C i1 j * d i1 := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_left
            (hmax j (Finset.mem_univ j)) (hC i1 j)
      _ = (∑ j, C i1 j) * d i1 := by rw [Finset.sum_mul]
      _ ≤ rho * d i1 :=
          mul_le_mul_of_nonneg_right (hrow i1) hM_nonneg
  have hM : d i1 = 0 := by
    by_contra hne
    have hpos : 0 < d i1 := lt_of_le_of_ne hM_nonneg (Ne.symm hne)
    have hlt : rho * d i1 < d i1 := by
      have h := mul_lt_mul_of_pos_right hrho hpos
      simpa using h
    linarith [hcontract i1, hbound, hlt]
  have hi_le : d i ≤ d i1 := hmax i (Finset.mem_univ i)
  linarith [hd i, hi_le, hM]


theorem Conjectures.MolsTen.WassersteinDualCertificate : ∀ (m n : ℕ) (pi : Fin m → Fin n → ℝ) (mu alpha : Fin m → ℝ) (nu beta : Fin n → ℝ) (c : Fin m → Fin n → ℝ), (∀ i j, 0 ≤ pi i j) → (∀ i, ∑ j, pi i j = mu i) → (∀ j, ∑ i, pi i j = nu j) → (∀ i j, alpha i + beta j ≤ c i j) → (∑ i, alpha i * mu i) + ∑ j, beta j * nu j ≤ ∑ i, ∑ j, pi i j * c i j := by
  intro m n pi mu alpha nu beta c hpi hrow hcol hdual
  have hexpand : (∑ i, alpha i * mu i) + ∑ j, beta j * nu j
      = ∑ i, ∑ j, pi i j * (alpha i + beta j) := by
    have h1 : ∑ i, alpha i * mu i = ∑ i, ∑ j, pi i j * alpha i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← hrow i, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have h2 : ∑ j, beta j * nu j = ∑ i, ∑ j, pi i j * beta j := by
      calc ∑ j, beta j * nu j
          = ∑ j, ∑ i, pi i j * beta j := by
            apply Finset.sum_congr rfl
            intro j _
            rw [← hcol j, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
        _ = ∑ i, ∑ j, pi i j * beta j := Finset.sum_comm
    rw [h1, h2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hexpand]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (hdual i j) (hpi i j)
