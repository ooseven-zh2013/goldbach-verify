import Mathlib


theorem Conjectures.MolsTen.ExpanderMixingSpectralCertificate : ∀ (n : ℕ) (k0 : Fin n) (lam a b : Fin n → ℝ) (e d s t L : ℝ), e = ∑ k, lam k * a k * b k → lam k0 * a k0 * b k0 = d * s * t / n → (∀ k, k ≠ k0 → |lam k| ≤ L) → 0 ≤ L → ∑ k ∈ Finset.univ.erase k0, (a k) ^ 2 ≤ s → ∑ k ∈ Finset.univ.erase k0, (b k) ^ 2 ≤ t → 0 ≤ s → 0 ≤ t → |e - d * s * t / n| ≤ L * Real.sqrt (s * t) := by
  intro n k0 lam a b e d s t L he hmain hlam hL ha hb hs ht
  have hdiff : e - d * s * t / n
      = ∑ k ∈ Finset.univ.erase k0, lam k * a k * b k := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun k => lam k * a k * b k) (Finset.mem_univ k0)
    rw [he, ← hmain]
    linarith [hsplit]
  have hcauchy : (∑ k ∈ Finset.univ.erase k0, |a k| * |b k|) ^ 2 ≤ s * t := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase k0)
      (fun k => |a k|) (fun k => |b k|)
    simp only [sq_abs] at h
    have ha_nonneg : (0:ℝ) ≤ ∑ k ∈ Finset.univ.erase k0, (a k) ^ 2 := by
      apply Finset.sum_nonneg
      intro k _
      exact sq_nonneg _
    have hb_nonneg : (0:ℝ) ≤ ∑ k ∈ Finset.univ.erase k0, (b k) ^ 2 := by
      apply Finset.sum_nonneg
      intro k _
      exact sq_nonneg _
    exact le_trans h (mul_le_mul ha hb hb_nonneg hs)
  have habs : ∑ k ∈ Finset.univ.erase k0, |a k| * |b k| ≤ Real.sqrt (s * t) :=
    Real.le_sqrt_of_sq_le hcauchy
  calc |e - d * s * t / n|
      = |∑ k ∈ Finset.univ.erase k0, lam k * a k * b k| := by rw [hdiff]
    _ ≤ ∑ k ∈ Finset.univ.erase k0, |lam k * a k * b k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.univ.erase k0, L * (|a k| * |b k|) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_erase] at hk
        have h1 : |lam k * a k * b k| = |lam k| * (|a k| * |b k|) := by
          rw [abs_mul, abs_mul]
          ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right (hlam k hk.1)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = L * ∑ k ∈ Finset.univ.erase k0, |a k| * |b k| := by
        rw [Finset.mul_sum]
    _ ≤ L * Real.sqrt (s * t) := mul_le_mul_of_nonneg_left habs hL


theorem Conjectures.MolsTen.JohnTheoremContactDecomposition : ∀ (m d : ℕ) (c : Fin m → ℝ) (u : Fin m → Fin d → ℝ), (∀ i, 0 ≤ c i) → (∀ i, ∑ j, (u i j) ^ 2 = 1) → (∀ j, ∑ i, c i * u i j = 0) → (∀ j k, ∑ i, c i * u i j * u i k = if j = k then 1 else 0) → (∑ i, c i = d) ∧ ∀ x : Fin d → ℝ, ∑ i, c i * (∑ j, u i j * x j) ^ 2 = ∑ j, (x j) ^ 2 := by
  intro m d c u hc hu hcenter hmat
  constructor
  · calc ∑ i, c i
        = ∑ i, c i * ∑ j, (u i j) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hu i, mul_one]
      _ = ∑ i, ∑ j, c i * (u i j) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
      _ = ∑ j, ∑ i, c i * (u i j) ^ 2 := Finset.sum_comm
      _ = ∑ j, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro j _
          have h := hmat j j
          rw [if_pos rfl] at h
          rw [← h]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = d := by simp
  · intro x
    have hexp : ∀ i, c i * (∑ j, u i j * x j) ^ 2
        = ∑ j, ∑ k, c i * u i j * u i k * (x j * x k) := by
      intro i
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    calc ∑ i, c i * (∑ j, u i j * x j) ^ 2
        = ∑ i, ∑ j, ∑ k, c i * u i j * u i k * (x j * x k) := by
          apply Finset.sum_congr rfl
          intro i _
          exact hexp i
      _ = ∑ j, ∑ k, ∑ i, c i * u i j * u i k * (x j * x k) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          exact Finset.sum_comm
      _ = ∑ j, ∑ k, (if j = k then (1:ℝ) else 0) * (x j * x k) := by
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro k _
          rw [← Finset.sum_mul, hmat j k]
      _ = ∑ j, (x j) ^ 2 := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_eq_single j]
          · rw [if_pos rfl]
            ring
          · intro k _ hk
            rw [if_neg (Ne.symm hk)]
            ring
          · intro h
            exact absurd (Finset.mem_univ j) h


theorem Conjectures.MolsTen.MyersonPaymentIncentiveCompatibility : ∀ (n : ℕ) (a : ℕ → ℝ), (∀ i j, i ≤ j → j < n → a i ≤ a j) → ∀ i j, i < n → j < n → (i : ℝ) * a j - ((j : ℝ) * a j - ∑ k ∈ Finset.range j, a k) ≤ ∑ k ∈ Finset.range i, a k := by
  intro n a hmono i j hi hj
  rcases le_total i j with hij | hji
  · have hsplit : ∑ k ∈ Finset.range i, a k
        + ∑ k ∈ Finset.Ico i j, a k = ∑ k ∈ Finset.range j, a k :=
      Finset.sum_range_add_sum_Ico a hij
    have hbound : ∑ k ∈ Finset.Ico i j, a k
        ≤ ∑ k ∈ Finset.Ico i j, a j := by
      apply Finset.sum_le_sum
      intro k hk
      rw [Finset.mem_Ico] at hk
      exact hmono k j (le_of_lt hk.2) hj
    rw [Finset.sum_const, Nat.card_Ico] at hbound
    have hcast : ((j - i : ℕ) : ℝ) = (j : ℝ) - i := Nat.cast_sub hij
    simp only [nsmul_eq_mul] at hbound
    rw [hcast] at hbound
    linarith
  · have hsplit : ∑ k ∈ Finset.range j, a k
        + ∑ k ∈ Finset.Ico j i, a k = ∑ k ∈ Finset.range i, a k :=
      Finset.sum_range_add_sum_Ico a hji
    have hbound : ∑ k ∈ Finset.Ico j i, a j
        ≤ ∑ k ∈ Finset.Ico j i, a k := by
      apply Finset.sum_le_sum
      intro k hk
      rw [Finset.mem_Ico] at hk
      exact hmono j k hk.1 (lt_trans hk.2 hi)
    rw [Finset.sum_const, Nat.card_Ico] at hbound
    have hcast : ((i - j : ℕ) : ℝ) = (i : ℝ) - j := Nat.cast_sub hji
    simp only [nsmul_eq_mul] at hbound
    rw [hcast] at hbound
    linarith


theorem Conjectures.MolsTen.KlDivergenceProductAdditivity : ∀ (m n : ℕ) (p1 q1 : Fin m → ℝ) (p2 q2 : Fin n → ℝ), (∀ i, 0 < p1 i) → (∀ i, 0 < q1 i) → (∀ j, 0 < p2 j) → (∀ j, 0 < q2 j) → ∑ i, p1 i = 1 → ∑ j, p2 j = 1 → ∑ i, ∑ j, p1 i * p2 j * Real.log ((p1 i * p2 j) / (q1 i * q2 j)) = (∑ i, p1 i * Real.log (p1 i / q1 i)) + ∑ j, p2 j * Real.log (p2 j / q2 j) := by
  intro m n p1 q1 p2 q2 hp1 hq1 hp2 hq2 hsum1 hsum2
  have hterm : ∀ i j, p1 i * p2 j * Real.log ((p1 i * p2 j) / (q1 i * q2 j))
      = p1 i * p2 j * Real.log (p1 i / q1 i)
        + p1 i * p2 j * Real.log (p2 j / q2 j) := by
    intro i j
    have hdiv : (p1 i * p2 j) / (q1 i * q2 j)
        = (p1 i / q1 i) * (p2 j / q2 j) := by
      rw [div_mul_div_comm]
    rw [hdiv, Real.log_mul (div_pos (hp1 i) (hq1 i)).ne'
      (div_pos (hp2 j) (hq2 j)).ne']
    ring
  have hfirst : ∑ i, ∑ j, p1 i * p2 j * Real.log (p1 i / q1 i)
      = ∑ i, p1 i * Real.log (p1 i / q1 i) := by
    apply Finset.sum_congr rfl
    intro i _
    calc ∑ j, p1 i * p2 j * Real.log (p1 i / q1 i)
        = (p1 i * Real.log (p1 i / q1 i)) * ∑ j, p2 j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = p1 i * Real.log (p1 i / q1 i) := by rw [hsum2, mul_one]
  have hsecond : ∑ i, ∑ j, p1 i * p2 j * Real.log (p2 j / q2 j)
      = ∑ j, p2 j * Real.log (p2 j / q2 j) := by
    calc ∑ i, ∑ j, p1 i * p2 j * Real.log (p2 j / q2 j)
        = ∑ i, p1 i * ∑ j, p2 j * Real.log (p2 j / q2 j) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = (∑ i, p1 i) * ∑ j, p2 j * Real.log (p2 j / q2 j) := by
          rw [Finset.sum_mul]
      _ = ∑ j, p2 j * Real.log (p2 j / q2 j) := by rw [hsum1, one_mul]
  calc ∑ i, ∑ j, p1 i * p2 j * Real.log ((p1 i * p2 j) / (q1 i * q2 j))
      = ∑ i, ∑ j, (p1 i * p2 j * Real.log (p1 i / q1 i)
          + p1 i * p2 j * Real.log (p2 j / q2 j)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact hterm i j
    _ = (∑ i, ∑ j, p1 i * p2 j * Real.log (p1 i / q1 i))
        + ∑ i, ∑ j, p1 i * p2 j * Real.log (p2 j / q2 j) := by
        simp only [Finset.sum_add_distrib]
    _ = (∑ i, p1 i * Real.log (p1 i / q1 i))
        + ∑ j, p2 j * Real.log (p2 j / q2 j) := by rw [hfirst, hsecond]
