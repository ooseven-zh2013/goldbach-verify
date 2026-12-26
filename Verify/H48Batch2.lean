import Mathlib


theorem Conjectures.MolsTen.MinimaxMixedStrategyCertificate : ∀ (n m : ℕ) (A : Fin n → Fin m → ℝ) (p : Fin n → ℝ) (q : Fin m → ℝ) (v : ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → (∀ j, 0 ≤ q j) → ∑ j, q j = 1 → (∀ j, v ≤ ∑ i, p i * A i j) → (∀ i, ∑ j, q j * A i j ≤ v) → ∑ i, ∑ j, p i * q j * A i j = v := by
  intro n m A p q v hp hpsum hq hqsum hlow hhigh
  have hge : v ≤ ∑ i, ∑ j, p i * q j * A i j := by
    calc v = ∑ j, q j * v := by
          rw [← Finset.sum_mul, hqsum, one_mul]
      _ ≤ ∑ j, q j * (∑ i, p i * A i j) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hlow j) (hq j)
      _ = ∑ i, ∑ j, p i * q j * A i j := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
  have hle : ∑ i, ∑ j, p i * q j * A i j ≤ v := by
    calc ∑ i, ∑ j, p i * q j * A i j
        = ∑ i, p i * (∑ j, q j * A i j) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ ≤ ∑ i, p i * v :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hhigh i) (hp i)
      _ = v := by rw [← Finset.sum_mul, hpsum, one_mul]
  exact le_antisymm hle hge


theorem Conjectures.MolsTen.AdaboostTrainingErrorProductBound : ∀ (n T : ℕ) (F : ℕ → Fin n → ℝ) (Z : ℕ → ℝ), (∀ t, 0 ≤ Z t) → (∀ i, F 0 i = 0) → (∀ t, ∑ i, Real.exp (-F (t + 1) i) ≤ Z t * ∑ i, Real.exp (-F t i)) → ((Finset.univ.filter (fun i => F T i ≤ 0)).card : ℝ) ≤ (n : ℝ) * ∏ t ∈ Finset.range T, Z t := by
  intro n T F Z hZ hF0 hstep
  have hpot : ∀ T, ∑ i, Real.exp (-F T i)
      ≤ (n : ℝ) * ∏ t ∈ Finset.range T, Z t := by
    intro T
    induction T with
    | zero =>
      simp [hF0]
    | succ T ih =>
      calc ∑ i, Real.exp (-F (T + 1) i)
          ≤ Z T * ∑ i, Real.exp (-F T i) := hstep T
        _ ≤ Z T * ((n : ℝ) * ∏ t ∈ Finset.range T, Z t) :=
            mul_le_mul_of_nonneg_left ih (hZ T)
        _ = (n : ℝ) * ∏ t ∈ Finset.range (T + 1), Z t := by
            rw [Finset.prod_range_succ]
            ring
  have hcard : ((Finset.univ.filter (fun i => F T i ≤ 0)).card : ℝ)
      ≤ ∑ i, Real.exp (-F T i) := by
    calc ((Finset.univ.filter (fun i => F T i ≤ 0)).card : ℝ)
        = ∑ _i ∈ Finset.univ.filter (fun i => F T i ≤ 0), (1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i => F T i ≤ 0),
            Real.exp (-F T i) := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' : F T i ≤ 0 := (Finset.mem_filter.mp hi).2
          calc (1 : ℝ) = Real.exp 0 := by simp
            _ ≤ Real.exp (-F T i) :=
                Real.exp_le_exp.mpr (neg_nonneg.mpr hi')
      _ ≤ ∑ i, Real.exp (-F T i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i _ _ => (Real.exp_pos _).le
  exact le_trans hcard (hpot T)


theorem Conjectures.MolsTen.BeTheLeaderRegretLemma : ∀ (n T : ℕ) (l : ℕ → Fin n → ℝ) (x : ℕ → Fin n) (y : Fin n), (∀ t z, ∑ s ∈ Finset.range t, l s (x t) ≤ ∑ s ∈ Finset.range t, l s z) → ∑ t ∈ Finset.range T, l t (x (t + 1)) ≤ ∑ t ∈ Finset.range T, l t y := by
  intro n T l x y hmin
  have hterm : ∀ t, l t (x (t + 1))
      ≤ (∑ s ∈ Finset.range (t + 1), l s (x (t + 1)))
        - (∑ s ∈ Finset.range t, l s (x t)) := by
    intro t
    have h1 := hmin t (x (t + 1))
    have h2 : ∑ s ∈ Finset.range (t + 1), l s (x (t + 1))
        = (∑ s ∈ Finset.range t, l s (x (t + 1))) + l t (x (t + 1)) :=
      Finset.sum_range_succ _ _
    linarith
  calc ∑ t ∈ Finset.range T, l t (x (t + 1))
      ≤ ∑ t ∈ Finset.range T,
          ((∑ s ∈ Finset.range (t + 1), l s (x (t + 1)))
            - (∑ s ∈ Finset.range t, l s (x t))) :=
        Finset.sum_le_sum fun t _ => hterm t
    _ = (∑ s ∈ Finset.range T, l s (x T))
          - (∑ s ∈ Finset.range 0, l s (x 0)) :=
        Finset.sum_range_sub (fun t => ∑ s ∈ Finset.range t, l s (x t)) T
    _ ≤ ∑ t ∈ Finset.range T, l t y := by
        simpa using hmin T y


theorem Conjectures.MolsTen.HaemersTraceCertificate : ∀ (n d : ℕ) (u w : Fin n → Fin d → ℝ), (∀ i, ∑ j, u i j * w i j = 1) → (∀ j, ∑ i, w i j * u i j = 1) → (∀ i k, i ≠ k → ∑ j, u i j * w k j = 0) → (∀ j l, j ≠ l → ∑ i, w i j * u i l = 0) → (n : ℝ) = (d : ℝ) ∧ ∑ i, ∑ k, ∑ j, u i j * w k j = (n : ℝ) ∧ ∑ j, ∑ l, ∑ i, w i j * u i l = (d : ℝ) := by
  intro n d u w hrow hcol hrowoff hcoloff
  have hsum : ∑ i, ∑ j, u i j * w i j = (n : ℝ) := by
    calc ∑ i, ∑ j, u i j * w i j = ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_congr rfl fun i _ => hrow i
      _ = (n : ℝ) := by simp
  have hsum2 : ∑ j, ∑ i, w i j * u i j = (d : ℝ) := by
    calc ∑ j, ∑ i, w i j * u i j = ∑ _j : Fin d, (1 : ℝ) :=
          Finset.sum_congr rfl fun j _ => hcol j
      _ = (d : ℝ) := by simp
  have heq : ∑ i, ∑ j, u i j * w i j = ∑ j, ∑ i, w i j * u i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  refine ⟨by rw [hsum, hsum2] at heq; exact heq, ?_, ?_⟩
  · calc ∑ i, ∑ k, ∑ j, u i j * w k j
        = ∑ i : Fin n, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_eq_single i]
          · exact hrow i
          · intro k _ hk
            exact hrowoff i k (Ne.symm hk)
          · intro hi
            exact absurd (Finset.mem_univ i) hi
      _ = (n : ℝ) := by simp
  · calc ∑ j, ∑ l, ∑ i, w i j * u i l
        = ∑ j : Fin d, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_eq_single j]
          · exact hcol j
          · intro l _ hl
            exact hcoloff j l (Ne.symm hl)
          · intro hj
            exact absurd (Finset.mem_univ j) hj
      _ = (d : ℝ) := by simp


theorem Conjectures.MolsTen.DifferentialPrivacyCompositionBound : ∀ (n : ℕ) (p q e : Fin n → ℝ), (∀ i, 0 ≤ p i) → (∀ i, p i ≤ Real.exp (e i) * q i) → ∏ i, p i ≤ Real.exp (∑ i, e i) * ∏ i, q i := by
  intro n p q e hp h
  calc ∏ i, p i ≤ ∏ i, (Real.exp (e i) * q i) :=
        Finset.prod_le_prod₀ (s := Finset.univ) (f := p) (g := fun i => Real.exp (e i) * q i) (fun i _ => hp i) (fun i _ => h i)
    _ = Real.exp (∑ i, e i) * ∏ i, q i := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum]


theorem Conjectures.MolsTen.SecureAggregationMaskCancellation : ∀ (n : ℕ) (x : Fin n → ℝ) (m : Fin n → Fin n → ℝ), (∀ i j, m i j = -m j i) → ∑ i, (x i + ∑ j, m i j) = ∑ i, x i := by
  intro n x m hm
  have hmask : ∑ i, ∑ j, m i j = 0 := by
    have hneg : ∑ i, ∑ j, m i j = -(∑ i, ∑ j, m i j) := by
      calc ∑ i, ∑ j, m i j = ∑ j, ∑ i, m i j := Finset.sum_comm
        _ = ∑ i, ∑ j, -m i j := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            exact hm j i
        _ = -(∑ i, ∑ j, m i j) := by
            simp [Finset.sum_neg_distrib]
    linarith
  rw [Finset.sum_add_distrib, hmask, add_zero]
