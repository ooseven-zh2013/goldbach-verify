import Mathlib


theorem Conjectures.MolsTen.GalerkinCeaPythagorasIdentity : ∀ (n : ℕ) (u uh v : Fin n → ℝ), ∑ i, (u i - uh i) * (uh i - v i) = 0 → ∑ i, (u i - v i) ^ 2 = ∑ i, (u i - uh i) ^ 2 + ∑ i, (uh i - v i) ^ 2 ∧ ∑ i, (u i - uh i) ^ 2 ≤ ∑ i, (u i - v i) ^ 2 := by
  intro n u uh v horth
  have hid : ∑ i, (u i - v i) ^ 2
      = ∑ i, (u i - uh i) ^ 2 + ∑ i, (uh i - v i) ^ 2 := by
    calc ∑ i, (u i - v i) ^ 2
        = ∑ i, (((u i - uh i) ^ 2 + (uh i - v i) ^ 2)
            + 2 * ((u i - uh i) * (uh i - v i))) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i, (u i - uh i) ^ 2 + ∑ i, (uh i - v i) ^ 2)
            + 2 * ∑ i, (u i - uh i) * (uh i - v i) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum]
      _ = ∑ i, (u i - uh i) ^ 2 + ∑ i, (uh i - v i) ^ 2 := by
          rw [horth, mul_zero, add_zero]
  refine ⟨hid, ?_⟩
  have hnn : 0 ≤ ∑ i, (uh i - v i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith


theorem Conjectures.MolsTen.DiscreteHarmonicMaximumPrinciple : ∀ (n : ℕ) (w x : Fin n → ℝ) (M : ℝ), (∀ i, 0 < w i) → ∑ i, w i = 1 → (∀ i, x i ≤ M) → ∑ i, w i * x i = M → ∀ i, x i = M := by
  intro n w x M hwpos hw hx havg
  have hsum : ∑ i, (M * w i - w i * x i) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw, mul_one, havg,
      sub_self]
  have hterm : ∀ i ∈ Finset.univ, M * w i - w i * x i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by
      have h := mul_nonneg (le_of_lt (hwpos i)) (sub_nonneg.mpr (hx i))
      nlinarith)).mp hsum
  intro i
  have hi := hterm i (Finset.mem_univ i)
  rw [mul_comm M (w i)] at hi
  have hfac : w i * (M - x i) = 0 := by
    rw [mul_sub]
    linarith
  rcases mul_eq_zero.mp hfac with h | h
  · exact absurd h (ne_of_gt (hwpos i))
  · linarith


theorem Conjectures.MolsTen.HmmForwardTotalProbabilityIdentity : ∀ (m n : ℕ) (alpha : Fin m → ℝ) (T : Fin m → Fin n → ℝ) (e : Fin n → ℝ), (∀ i, 0 ≤ alpha i) → (∀ i j, 0 ≤ T i j) → (∀ i, ∑ j, T i j = 1) → (∀ j, 0 ≤ e j) → (∀ j, e j ≤ 1) → ∑ j, ∑ i, alpha i * T i j = ∑ i, alpha i ∧ ∑ j, e j * (∑ i, alpha i * T i j) ≤ ∑ i, alpha i := by
  intro m n alpha T e halpha hT hrow he0 he1
  have heq : ∑ j, ∑ i, alpha i * T i j = ∑ i, alpha i := by
    calc ∑ j, ∑ i, alpha i * T i j = ∑ i, ∑ j, alpha i * T i j :=
          Finset.sum_comm
      _ = ∑ i, alpha i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.mul_sum, hrow i, mul_one]
  refine ⟨heq, ?_⟩
  calc ∑ j, e j * (∑ i, alpha i * T i j)
      ≤ ∑ j, ∑ i, alpha i * T i j := by
        apply Finset.sum_le_sum
        intro j _
        have hS : 0 ≤ ∑ i, alpha i * T i j :=
          Finset.sum_nonneg fun i _ => mul_nonneg (halpha i) (hT i j)
        calc e j * (∑ i, alpha i * T i j)
            ≤ 1 * (∑ i, alpha i * T i j) :=
              mul_le_mul_of_nonneg_right (he1 j) hS
          _ = ∑ i, alpha i * T i j := one_mul _
    _ = ∑ i, alpha i := heq


theorem Conjectures.MolsTen.SvmDualMarginCertificate : ∀ (n : ℕ) (alpha y s xi : Fin n → ℝ), (∀ i, 0 ≤ alpha i) → (∀ i, 1 - xi i ≤ y i * s i) → ∑ i, alpha i ≤ ∑ i, alpha i * (y i * s i) + ∑ i, alpha i * xi i := by
  intro n alpha y s xi halpha hmargin
  calc ∑ i, alpha i
      = ∑ i, (alpha i * (1 - xi i) + alpha i * xi i) :=
        Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i, (alpha i * (y i * s i) + alpha i * xi i) := by
        apply Finset.sum_le_sum
        intro i _
        have h := mul_le_mul_of_nonneg_left (hmargin i) (halpha i)
        linarith
    _ = ∑ i, alpha i * (y i * s i) + ∑ i, alpha i * xi i :=
        Finset.sum_add_distrib


theorem Conjectures.MolsTen.LogisticHessianPsdBound : ∀ (n : ℕ) (p a : Fin n → ℝ), (∀ i, 0 ≤ p i) → (∀ i, p i ≤ 1) → 0 ≤ ∑ i, p i * (1 - p i) * (a i) ^ 2 ∧ ∑ i, p i * (1 - p i) * (a i) ^ 2 ≤ (1 / 4) * ∑ i, (a i) ^ 2 := by
  intro n p a hp0 hp1
  constructor
  · exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (hp0 i) (sub_nonneg.mpr (hp1 i))) (sq_nonneg _)
  · calc ∑ i, p i * (1 - p i) * (a i) ^ 2
        ≤ ∑ i, (1 / 4) * (a i) ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          have hple : p i * (1 - p i) ≤ 1 / 4 := by
            nlinarith [sq_nonneg (p i - 1 / 2)]
          exact mul_le_mul_of_nonneg_right hple (sq_nonneg _)
      _ = (1 / 4) * ∑ i, (a i) ^ 2 := by rw [← Finset.mul_sum]


theorem Conjectures.MolsTen.BrierScoreDecompositionIdentity : ∀ (n : ℕ) (f ybar : ℝ) (y : Fin n → ℝ), (n : ℝ) * ybar = ∑ i, y i → ∑ i, (f - y i) ^ 2 = (n : ℝ) * (f - ybar) ^ 2 + ∑ i, (y i - ybar) ^ 2 := by
  intro n f ybar y hmean
  have hcross : ∑ i, (y i - ybar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← hmean, sub_self]
  calc ∑ i, (f - y i) ^ 2
      = ∑ i, (((f - ybar) ^ 2 + (y i - ybar) ^ 2)
          - (2 * (f - ybar)) * (y i - ybar)) :=
        Finset.sum_congr rfl fun i _ => by ring
    _ = ((∑ _i : Fin n, (f - ybar) ^ 2) + ∑ i, (y i - ybar) ^ 2)
          - (2 * (f - ybar)) * ∑ i, (y i - ybar) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum]
    _ = (n : ℝ) * (f - ybar) ^ 2 + ∑ i, (y i - ybar) ^ 2 := by
        rw [hcross, mul_zero, sub_zero, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
