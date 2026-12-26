import Mathlib


theorem Conjectures.MolsTen.MinCostFlowPotentialOptimality : ∀ (n : ℕ) (c f g : Fin n → Fin n → ℝ) (b pi : Fin n → ℝ), (∀ i j, 0 ≤ f i j) → (∀ i j, 0 ≤ g i j) → (∀ i, ∑ j, f i j - ∑ j, f j i = b i) → (∀ i, ∑ j, g i j - ∑ j, g j i = b i) → (∀ i j, 0 ≤ c i j + pi i - pi j) → (∀ i j, g i j * (c i j + pi i - pi j) = 0) → ∑ i, ∑ j, g i j * c i j ≤ ∑ i, ∑ j, f i j * c i j := by
  intro n c f g b pi hf hg hfb hgb hred hcomp
  have hpot : ∀ h : Fin n → Fin n → ℝ,
      (∀ i, ∑ j, h i j - ∑ j, h j i = b i) →
      ∑ i, ∑ j, h i j * (pi i - pi j) = ∑ i, pi i * b i := by
    intro h hh
    have hrow : ∀ i, ∑ j, h i j * (pi i - pi j)
        = (∑ j, h i j) * pi i - ∑ j, h i j * pi j := by
      intro i
      calc ∑ j, h i j * (pi i - pi j)
          = ∑ j, (h i j * pi i - h i j * pi j) := by
            apply Finset.sum_congr rfl
            intro j _
            ring
        _ = (∑ j, h i j * pi i) - ∑ j, h i j * pi j := Finset.sum_sub_distrib _ _
        _ = (∑ j, h i j) * pi i - ∑ j, h i j * pi j := by rw [Finset.sum_mul]
    calc ∑ i, ∑ j, h i j * (pi i - pi j)
        = ∑ i, ((∑ j, h i j) * pi i - ∑ j, h i j * pi j) := by
          apply Finset.sum_congr rfl
          intro i _
          exact hrow i
      _ = (∑ i, (∑ j, h i j) * pi i) - ∑ i, ∑ j, h i j * pi j :=
          Finset.sum_sub_distrib _ _
      _ = (∑ i, (∑ j, h i j) * pi i) - ∑ i, (∑ j, h j i) * pi i := by
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_mul]
      _ = ∑ i, pi i * b i := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          rw [← sub_mul, hh i]
          ring
  have hexpand : ∀ h : Fin n → Fin n → ℝ,
      (∀ i, ∑ j, h i j - ∑ j, h j i = b i) →
      ∑ i, ∑ j, h i j * (c i j + pi i - pi j)
        = (∑ i, ∑ j, h i j * c i j) + ∑ i, pi i * b i := by
    intro h hh
    rw [← hpot h hh, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hf_nonneg : 0 ≤ ∑ i, ∑ j, f i j * (c i j + pi i - pi j) := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (hf i j) (hred i j)
  have hg_zero : ∑ i, ∑ j, g i j * (c i j + pi i - pi j) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    exact hcomp i j
  rw [hexpand f hfb] at hf_nonneg
  rw [hexpand g hgb] at hg_zero
  linarith


theorem Conjectures.MolsTen.BeckFialaSignChoiceBound : ∀ (d : ℕ) (s : Finset ℕ) (v : ℕ → Fin d → ℝ), ∃ eps : ℕ → ℝ, (∀ i ∈ s, eps i = 1 ∨ eps i = -1) ∧ ∑ j, (∑ i ∈ s, eps i * v i j) ^ 2 ≤ ∑ i ∈ s, ∑ j, (v i j) ^ 2 := by
  intro d s v
  induction s using Finset.induction with
  | empty =>
    refine ⟨fun _ => 1, fun i hi => by simp at hi, ?_⟩
    simp
  | insert a s ha ih =>
    obtain ⟨eps, heps, hbound⟩ := ih
    set S : Fin d → ℝ := fun j => ∑ i ∈ s, eps i * v i j with hS
    set T : ℝ := ∑ j, S j * v a j with hT
    set sigma : ℝ := if 0 ≤ T then -1 else 1 with hsigma
    have hsigma_cases : sigma = 1 ∨ sigma = -1 := by
      rw [hsigma]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hsigma_sq : sigma ^ 2 = 1 := by
      rcases hsigma_cases with h | h <;> rw [h] <;> norm_num
    have hsigma_T : sigma * T ≤ 0 := by
      rw [hsigma]
      split_ifs with h
      · nlinarith
      · push_neg at h
        linarith
    refine ⟨Function.update eps a sigma, ?_, ?_⟩
    · intro i hi
      rw [Finset.mem_insert] at hi
      rcases hi with rfl | hi
      · rw [Function.update_self]
        exact hsigma_cases
      · have hia : i ≠ a := fun h => ha (h ▸ hi)
        rw [Function.update_of_ne hia]
        exact heps i hi
    · have hsumj : ∀ j, ∑ i ∈ insert a s, Function.update eps a sigma i * v i j
          = S j + sigma * v a j := by
        intro j
        rw [Finset.sum_insert ha, Function.update_self, add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        have hia : i ≠ a := fun h => ha (h ▸ hi)
        rw [Function.update_of_ne hia]
      have hexp : ∑ j, (S j + sigma * v a j) ^ 2
          = (∑ j, (S j) ^ 2) + 2 * sigma * T + ∑ j, (v a j) ^ 2 := by
        calc ∑ j, (S j + sigma * v a j) ^ 2
            = ∑ j, ((S j) ^ 2 + 2 * sigma * (S j * v a j) + (v a j) ^ 2) := by
              apply Finset.sum_congr rfl
              intro j _
              linear_combination (v a j) ^ 2 * hsigma_sq
          _ = (∑ j, (S j) ^ 2) + (∑ j, 2 * sigma * (S j * v a j))
              + ∑ j, (v a j) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          _ = (∑ j, (S j) ^ 2) + 2 * sigma * T + ∑ j, (v a j) ^ 2 := by
              congr 1
              congr 1
              rw [hT, Finset.mul_sum]
      have hSbound : ∑ j, (S j) ^ 2 ≤ ∑ i ∈ s, ∑ j, (v i j) ^ 2 := hbound
      calc ∑ j, (∑ i ∈ insert a s, Function.update eps a sigma i * v i j) ^ 2
          = ∑ j, (S j + sigma * v a j) ^ 2 := by
            apply Finset.sum_congr rfl
            intro j _
            rw [hsumj j]
        _ ≤ (∑ i ∈ s, ∑ j, (v i j) ^ 2) + ∑ j, (v a j) ^ 2 := by
            rw [hexp]
            have h2 : 2 * sigma * T ≤ 0 := by nlinarith [hsigma_T]
            linarith
        _ = ∑ i ∈ insert a s, ∑ j, (v i j) ^ 2 := by
            rw [Finset.sum_insert ha, add_comm]


theorem Conjectures.MolsTen.BondarevaShapleyCoreCertificate : ∀ (n : ℕ) (v : Finset (Fin n) → ℝ) (x : Fin n → ℝ) (lam : Finset (Fin n) → ℝ), (∀ S, 0 ≤ lam S) → (∀ i, ∑ S ∈ Finset.univ.filter (fun S => i ∈ S), lam S = 1) → (∀ S, v S ≤ ∑ i ∈ S, x i) → ∑ i, x i = v Finset.univ → ∑ S, lam S * v S ≤ v Finset.univ := by
  intro n v x lam hlam hbal hcore htotal
  have hswap : ∑ S, lam S * (∑ i ∈ S, x i) = ∑ i, x i := by
    have hterm : ∀ S : Finset (Fin n), lam S * (∑ i ∈ S, x i)
        = ∑ i, (if i ∈ S then lam S * x i else 0) := by
      intro S
      have hfilter : Finset.univ.filter (fun i => i ∈ S) = S := by
        ext i
        simp
      calc lam S * (∑ i ∈ S, x i)
          = ∑ i ∈ S, lam S * x i := Finset.mul_sum _ _ _
        _ = ∑ i ∈ Finset.univ.filter (fun i => i ∈ S), lam S * x i := by
            rw [hfilter]
        _ = ∑ i, (if i ∈ S then lam S * x i else 0) := Finset.sum_filter _ _
    calc ∑ S, lam S * (∑ i ∈ S, x i)
        = ∑ S, ∑ i, (if i ∈ S then lam S * x i else 0) := by
          apply Finset.sum_congr rfl
          intro S _
          exact hterm S
      _ = ∑ i, ∑ S, (if i ∈ S then lam S * x i else 0) := Finset.sum_comm
      _ = ∑ i, x i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_filter, ← Finset.sum_mul, hbal i, one_mul]
  calc ∑ S, lam S * v S
      ≤ ∑ S, lam S * (∑ i ∈ S, x i) := by
        apply Finset.sum_le_sum
        intro S _
        exact mul_le_mul_of_nonneg_left (hcore S) (hlam S)
    _ = v Finset.univ := by rw [hswap, htotal]


theorem Conjectures.MolsTen.SchurTestOperatorBound : ∀ (m n : ℕ) (K : Fin m → Fin n → ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) (A B : ℝ), (∀ i j, 0 ≤ K i j) → (∀ i, 0 < p i) → (∀ j, 0 < q j) → (∀ i, ∑ j, K i j * q j ≤ A * p i) → (∀ j, ∑ i, K i j * p i ≤ B * q j) → (∑ i, ∑ j, K i j * |x i| * |y j|) ^ 2 ≤ A * B * (∑ i, (x i) ^ 2) * (∑ j, (y j) ^ 2) := by
  intro m n K p q x y A B hK hp hq hrow hcol
  set U : Fin m → Fin n → ℝ := fun i j => Real.sqrt (K i j * q j / p i) * |x i| with hU
  set V : Fin m → Fin n → ℝ := fun i j => Real.sqrt (K i j * p i / q j) * |y j| with hV
  have hprod : ∀ i j, U i j * V i j = K i j * |x i| * |y j| := by
    intro i j
    have h1 : (0:ℝ) ≤ K i j * q j / p i :=
      div_nonneg (mul_nonneg (hK i j) (hq j).le) (hp i).le
    have hab : (K i j * q j / p i) * (K i j * p i / q j) = (K i j) ^ 2 := by
      have hpne : p i ≠ 0 := (hp i).ne'
      have hqne : q j ≠ 0 := (hq j).ne'
      field_simp
      ring
    calc U i j * V i j
        = (Real.sqrt (K i j * q j / p i) * Real.sqrt (K i j * p i / q j))
          * (|x i| * |y j|) := by ring
      _ = K i j * |x i| * |y j| := by
          rw [← Real.sqrt_mul h1, hab, Real.sqrt_sq (hK i j)]
          ring
  have hcauchy : (∑ i, ∑ j, K i j * |x i| * |y j|) ^ 2
      ≤ (∑ i, ∑ j, (U i j) ^ 2) * (∑ i, ∑ j, (V i j) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ ×ˢ Finset.univ)
      (fun z : Fin m × Fin n => U z.1 z.2) (fun z : Fin m × Fin n => V z.1 z.2)
    rw [Finset.sum_product, Finset.sum_product, Finset.sum_product] at h
    have heq : (∑ i, ∑ j, U i j * V i j) = ∑ i, ∑ j, K i j * |x i| * |y j| := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact hprod i j
    rw [heq] at h
    exact h
  have hUbound : ∑ i, ∑ j, (U i j) ^ 2 ≤ A * ∑ i, (x i) ^ 2 := by
    have hterm : ∀ i, ∑ j, (U i j) ^ 2
        = (x i) ^ 2 / p i * ∑ j, K i j * q j := by
      intro i
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have h1 : (0:ℝ) ≤ K i j * q j / p i :=
        div_nonneg (mul_nonneg (hK i j) (hq j).le) (hp i).le
      show (Real.sqrt (K i j * q j / p i) * |x i|) ^ 2 = _
      rw [mul_pow, Real.sq_sqrt h1, sq_abs]
      ring
    calc ∑ i, ∑ j, (U i j) ^ 2
        = ∑ i, (x i) ^ 2 / p i * ∑ j, K i j * q j := by
          apply Finset.sum_congr rfl
          intro i _
          exact hterm i
      _ ≤ ∑ i, (x i) ^ 2 / p i * (A * p i) := by
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul_of_nonneg_left (hrow i)
            (div_nonneg (sq_nonneg _) (hp i).le)
      _ = A * ∑ i, (x i) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          have hpne : p i ≠ 0 := (hp i).ne'
          field_simp
          ring
  have hVbound : ∑ i, ∑ j, (V i j) ^ 2 ≤ B * ∑ j, (y j) ^ 2 := by
    have hterm : ∀ j, ∑ i, (V i j) ^ 2
        = (y j) ^ 2 / q j * ∑ i, K i j * p i := by
      intro j
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have h1 : (0:ℝ) ≤ K i j * p i / q j :=
        div_nonneg (mul_nonneg (hK i j) (hp i).le) (hq j).le
      show (Real.sqrt (K i j * p i / q j) * |y j|) ^ 2 = _
      rw [mul_pow, Real.sq_sqrt h1, sq_abs]
      ring
    calc ∑ i, ∑ j, (V i j) ^ 2
        = ∑ j, ∑ i, (V i j) ^ 2 := Finset.sum_comm
      _ = ∑ j, (y j) ^ 2 / q j * ∑ i, K i j * p i := by
          apply Finset.sum_congr rfl
          intro j _
          exact hterm j
      _ ≤ ∑ j, (y j) ^ 2 / q j * (B * q j) := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_left (hcol j)
            (div_nonneg (sq_nonneg _) (hq j).le)
      _ = B * ∑ j, (y j) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          have hqne : q j ≠ 0 := (hq j).ne'
          field_simp
          ring
  have hUnonneg : (0:ℝ) ≤ ∑ i, ∑ j, (U i j) ^ 2 := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact sq_nonneg _
  have hVnonneg : (0:ℝ) ≤ ∑ i, ∑ j, (V i j) ^ 2 := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact sq_nonneg _
  calc (∑ i, ∑ j, K i j * |x i| * |y j|) ^ 2
      ≤ (∑ i, ∑ j, (U i j) ^ 2) * (∑ i, ∑ j, (V i j) ^ 2) := hcauchy
    _ ≤ (A * ∑ i, (x i) ^ 2) * (B * ∑ j, (y j) ^ 2) :=
        mul_le_mul hUbound hVbound hVnonneg (le_trans hUnonneg hUbound)
    _ = A * B * (∑ i, (x i) ^ 2) * (∑ j, (y j) ^ 2) := by ring
