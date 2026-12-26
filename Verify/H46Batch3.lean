import Mathlib


theorem Conjectures.MolsTen.NashWelfareKktCertificate : ∀ (m n : ℕ) (v x x' : Fin m → Fin n → ℝ) (lam : Fin n → ℝ), (∀ i j, 0 ≤ x' i j) → (∀ j, ∑ i, x' i j = 1) → (∀ i, 0 < ∑ j, v i j * x i j) → (∀ i, 0 < ∑ j, v i j * x' i j) → (∀ i j, v i j ≤ lam j * ∑ k, v i k * x i k) → ∑ j, lam j = m → ∑ i, Real.log (∑ j, v i j * x' i j) ≤ ∑ i, Real.log (∑ j, v i j * x i j) := by
  intro m n v x x' lam hx' hcol hu hu' hkkt hlam
  set u : Fin m → ℝ := fun i => ∑ j, v i j * x i j with hu_def
  set u' : Fin m → ℝ := fun i => ∑ j, v i j * x' i j with hu'_def
  have hratio : ∀ i, u' i / u i ≤ ∑ j, lam j * x' i j := by
    intro i
    rw [div_le_iff₀ (hu i)]
    calc u' i
        = ∑ j, v i j * x' i j := rfl
      _ ≤ ∑ j, (lam j * u i) * x' i j := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_right (hkkt i j) (hx' i j)
      _ = (∑ j, lam j * x' i j) * u i := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          ring
  have hsum_ratio : ∑ i, u' i / u i ≤ m := by
    calc ∑ i, u' i / u i
        ≤ ∑ i, ∑ j, lam j * x' i j := by
          apply Finset.sum_le_sum
          intro i _
          exact hratio i
      _ = ∑ j, lam j * ∑ i, x' i j := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
      _ = m := by
          rw [← hlam]
          apply Finset.sum_congr rfl
          intro j _
          rw [hcol j, mul_one]
  have hpoint : ∀ i, Real.log (u' i) ≤ Real.log (u i) + (u' i / u i - 1) := by
    intro i
    have hlog : Real.log (u' i / u i) ≤ u' i / u i - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (hu' i) (hu i))
    rw [Real.log_div (hu' i).ne' (hu i).ne'] at hlog
    linarith
  calc ∑ i, Real.log (u' i)
      ≤ ∑ i, (Real.log (u i) + (u' i / u i - 1)) := by
        apply Finset.sum_le_sum
        intro i _
        exact hpoint i
    _ = (∑ i, Real.log (u i)) + (∑ i, u' i / u i) - m := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        ring
    _ ≤ ∑ i, Real.log (u i) := by linarith [hsum_ratio]


theorem Conjectures.MolsTen.KmeansVarianceDecomposition : ∀ (n d : ℕ) (x : Fin n → Fin d → ℝ) (c m : Fin d → ℝ), (∀ j, ∑ i, x i j = n * m j) → ∑ i, ∑ j, (x i j - c j) ^ 2 = (∑ i, ∑ j, (x i j - m j) ^ 2) + n * ∑ j, (m j - c j) ^ 2 := by
  intro n d x c m hcent
  have hmid : ∑ i, ∑ j, 2 * (m j - c j) * (x i j - m j) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    have hinner : ∑ i, (x i j - m j) = 0 := by
      rw [Finset.sum_sub_distrib, hcent j]
      simp
    calc ∑ i, 2 * (m j - c j) * (x i j - m j)
        = 2 * (m j - c j) * ∑ i, (x i j - m j) := by
          rw [Finset.mul_sum]
      _ = 0 := by rw [hinner, mul_zero]
  have hlast : ∑ i : Fin n, ∑ j, (m j - c j) ^ 2 = n * ∑ j, (m j - c j) ^ 2 := by
    rw [Finset.sum_const]
    simp [nsmul_eq_mul]
  calc ∑ i, ∑ j, (x i j - c j) ^ 2
      = ∑ i, ∑ j, ((x i j - m j) ^ 2 + 2 * (m j - c j) * (x i j - m j)
          + (m j - c j) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = (∑ i, ∑ j, (x i j - m j) ^ 2)
        + (∑ i, ∑ j, 2 * (m j - c j) * (x i j - m j))
        + ∑ i, ∑ j, (m j - c j) ^ 2 := by
        simp only [Finset.sum_add_distrib]
        ring
    _ = (∑ i, ∑ j, (x i j - m j) ^ 2) + n * ∑ j, (m j - c j) ^ 2 := by
        rw [hmid, hlast, add_zero]


theorem Conjectures.MolsTen.GaleRyserFerrersIdentity : ∀ (m k : ℕ) (r : Fin m → ℕ), ∑ i, min k (r i) = ∑ j ∈ Finset.range k, (Finset.univ.filter (fun i => j < r i)).card := by
  intro m k r
  have hmin : ∀ (k r : ℕ), min k r
      = ∑ j ∈ Finset.range k, (if j < r then 1 else 0) := by
    intro k
    induction k with
    | zero => intro r; simp
    | succ k ih =>
      intro r
      rw [Finset.sum_range_succ, ← ih r]
      by_cases h : k < r
      · rw [if_pos h]
        omega
      · rw [if_neg h]
        omega
  calc ∑ i, min k (r i)
      = ∑ i, ∑ j ∈ Finset.range k, (if j < r i then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        exact hmin k (r i)
    _ = ∑ j ∈ Finset.range k, ∑ i, (if j < r i then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ j ∈ Finset.range k, (Finset.univ.filter (fun i => j < r i)).card := by
        apply Finset.sum_congr rfl
        intro j _
        exact Finset.sum_boole _ _


theorem Conjectures.MolsTen.JohnsonCodeAveragingBound : ∀ (n w : ℕ) (C : Finset (Fin n → Bool)), 0 < n → (∀ c ∈ C, (Finset.univ.filter (fun i => c i = true)).card = w) → ∃ i, C.card * w ≤ n * (C.filter (fun c => c i = true)).card := by
  intro n w C hn hweight
  have hdouble : C.card * w
      = ∑ i, (C.filter (fun c => c i = true)).card := by
    calc C.card * w
        = ∑ c ∈ C, w := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ c ∈ C, ∑ i, (if c i = true then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro c hc
          rw [← hweight c hc]
          exact (Finset.sum_boole (fun i => c i = true) Finset.univ).symm
      _ = ∑ i, ∑ c ∈ C, (if c i = true then 1 else 0) := Finset.sum_comm
      _ = ∑ i, (C.filter (fun c => c i = true)).card := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_boole _ _
  by_contra hcon
  push_neg at hcon
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hlt : ∑ i, n * (C.filter (fun c => c i = true)).card
      < ∑ i : Fin n, C.card * w :=
    Finset.sum_lt_sum_of_nonempty hnonempty (fun i _ => hcon i)
  rw [← Finset.mul_sum, ← hdouble] at hlt
  have hsumconst : ∑ i : Fin n, C.card * w = n * (C.card * w) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hsumconst] at hlt
  exact lt_irrefl _ hlt
