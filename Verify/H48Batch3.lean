import Mathlib


theorem Conjectures.MolsTen.SinkhornCrossRatioInvariant : ∀ (n : ℕ) (a : Fin n → Fin n → ℝ) (r c : Fin n → ℝ) (i k j l : Fin n), (∀ x y, a x y ≠ 0) → (∀ x, r x ≠ 0) → (∀ x, c x ≠ 0) → (r i * c j * a i j) * (r k * c l * a k l) / ((r i * c l * a i l) * (r k * c j * a k j)) = a i j * a k l / (a i l * a k j) := by
  intro n a r c i k j l ha hr hc
  rw [div_eq_div_iff
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (hr i) (hc l)) (ha i l))
      (mul_ne_zero (mul_ne_zero (hr k) (hc j)) (ha k j)))
    (mul_ne_zero (ha i l) (ha k j))]
  ring


theorem Conjectures.MolsTen.GomoryChvatalCutCertificate : ∀ (n : ℕ) (a x : Fin n → ℤ) (b : ℝ), ∑ i, (a i * x i : ℝ) ≤ b → ∑ i, (a i * x i : ℝ) ≤ (⌊b⌋ : ℝ) := by
  intro n a x b h
  have hsum : ∑ i, (a i * x i : ℝ) = ((∑ i, a i * x i : ℤ) : ℝ) := by
    push_cast
    rfl
  have hle : (∑ i, a i * x i) ≤ ⌊b⌋ := by
    rw [Int.le_floor]
    rw [← hsum]
    exact h
  rw [hsum]
  exact_mod_cast hle


theorem Conjectures.MolsTen.SchnorrSpecialSoundnessExtraction : ∀ (r x s1 s2 c1 c2 : ℝ), s1 = r + c1 * x → s2 = r + c2 * x → c1 ≠ c2 → x = (s1 - s2) / (c1 - c2) ∧ s1 - s2 = (c1 - c2) * x := by
  intro r x s1 s2 c1 c2 h1 h2 hc
  have hdiff : s1 - s2 = (c1 - c2) * x := by
    rw [h1, h2]
    ring
  refine ⟨?_, hdiff⟩
  rw [eq_div_iff (sub_ne_zero.mpr hc)]
  rw [hdiff]
  ring


theorem Conjectures.MolsTen.FairDivisionEnvyFreeBound : ∀ (n : ℕ) (v : Fin n → Fin n → ℝ), (∀ i, ∑ j, v i j = 1) → (∀ i j, v i j ≤ v i i) → ∀ i, 1 ≤ (n : ℝ) * v i i := by
  intro n v hsum henvy i
  calc (1 : ℝ) = ∑ j, v i j := (hsum i).symm
    _ ≤ ∑ _j : Fin n, v i i :=
        Finset.sum_le_sum fun j _ => henvy i j
    _ = (n : ℝ) * v i i := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]


theorem Conjectures.MolsTen.VertexCoverRoundingCertificate : ∀ (n : ℕ) (x : Fin n → ℝ) (E : Finset (Fin n × Fin n)), (∀ i, 0 ≤ x i) → (∀ e ∈ E, 1 ≤ x e.1 + x e.2) → (∀ e ∈ E, e.1 ∈ Finset.univ.filter (fun i => 1 / 2 ≤ x i) ∨ e.2 ∈ Finset.univ.filter (fun i => 1 / 2 ≤ x i)) ∧ ((Finset.univ.filter (fun i => 1 / 2 ≤ x i)).card : ℝ) ≤ 2 * ∑ i, x i := by
  intro n x E hx hE
  refine ⟨?_, ?_⟩
  · intro e he
    by_cases h1 : 1 / 2 ≤ x e.1
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · right
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have h := hE e he
      linarith
  · calc ((Finset.univ.filter (fun i => 1 / 2 ≤ x i)).card : ℝ)
        = ∑ _i ∈ Finset.univ.filter (fun i => 1 / 2 ≤ x i), (1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i => 1 / 2 ≤ x i), 2 * x i := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' : 1 / 2 ≤ x i := (Finset.mem_filter.mp hi).2
          linarith
      _ ≤ ∑ i, 2 * x i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i _ _ => by linarith [hx i]
      _ = 2 * ∑ i, x i := by rw [Finset.mul_sum]


theorem Conjectures.MolsTen.BinPackingDualWeightingCertificate : ∀ (n m : ℕ) (w : Fin n → ℝ) (B : Fin m → Finset (Fin n)), (∀ i, 0 ≤ w i) → (∀ k, ∑ i ∈ B k, w i ≤ 1) → (∀ i, ∃ k, i ∈ B k) → ∑ i, w i ≤ (m : ℝ) := by
  intro n m w B hw hbin hcover
  have hcover1 : ∀ i, (1 : ℝ)
      ≤ ∑ k, (if i ∈ B k then (1 : ℝ) else 0) := by
    intro i
    obtain ⟨k, hk⟩ := hcover i
    calc (1 : ℝ) = (if i ∈ B k then (1 : ℝ) else 0) := (if_pos hk).symm
      _ ≤ ∑ k', (if i ∈ B k' then (1 : ℝ) else 0) :=
          Finset.single_le_sum (f := fun k' => if i ∈ B k' then (1 : ℝ) else 0)
            (fun k' _ => by split_ifs <;> norm_num) (Finset.mem_univ k)
  calc ∑ i, w i = ∑ i, w i * 1 := by simp
    _ ≤ ∑ i, w i * (∑ k, (if i ∈ B k then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hcover1 i) (hw i)
    _ = ∑ k, ∑ i ∈ B k, w i := by
        calc ∑ i, w i * (∑ k, (if i ∈ B k then (1 : ℝ) else 0))
            = ∑ i, ∑ k, w i * (if i ∈ B k then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
          _ = ∑ k, ∑ i, w i * (if i ∈ B k then (1 : ℝ) else 0) :=
              Finset.sum_comm
          _ = ∑ k, ∑ i ∈ B k, w i := by
              apply Finset.sum_congr rfl
              intro k _
              calc ∑ i, w i * (if i ∈ B k then (1 : ℝ) else 0)
                  = ∑ i, (if i ∈ B k then w i else 0) := by
                    apply Finset.sum_congr rfl
                    intro i _
                    by_cases hi : i ∈ B k <;> simp [hi]
                _ = ∑ i ∈ Finset.univ.filter (fun i => i ∈ B k), w i :=
                    (Finset.sum_filter _ _).symm
                _ = ∑ i ∈ B k, w i := by
                    congr 1
                    ext i
                    simp
    _ ≤ ∑ _k : Fin m, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => hbin k
    _ = (m : ℝ) := by simp
