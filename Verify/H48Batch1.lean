import Mathlib


theorem Conjectures.MolsTen.ErdosSzekeresPigeonholeCore : ∀ (n r s : ℕ) (a b : Fin n → ℕ), (∀ i, a i < r) → (∀ i, b i < s) → (∀ i j, a i = a j → b i = b j → i = j) → n ≤ r * s := by
  intro n r s a b ha hb hinj
  have hcard := Fintype.card_le_of_injective
    (fun i : Fin n => ((⟨a i, ha i⟩ : Fin r), (⟨b i, hb i⟩ : Fin s))) (by
      intro i j hij
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hij
      exact hinj i j hij.1 hij.2)
  simpa using hcard


theorem Conjectures.MolsTen.DecisionTreeSortingLowerBound : ∀ (n d : ℕ) (f : Equiv.Perm (Fin n) → (Fin d → Bool)), Function.Injective f → Nat.factorial n ≤ 2 ^ d := by
  intro n d f hf
  have h := Fintype.card_le_of_injective f hf
  have h2 : Fintype.card (Equiv.Perm (Fin n)) = Nat.factorial n := by
    simp [Fintype.card_perm]
  have h3 : Fintype.card (Fin d → Bool) = 2 ^ d := by simp
  rw [h2, h3] at h
  exact h


theorem Conjectures.MolsTen.LittleLawOccupancyCounting : ∀ (m T : ℕ) (a d : Fin m → ℕ), ∑ t ∈ Finset.range T, (Finset.univ.filter (fun i => a i ≤ t ∧ t < d i)).card = ∑ i, (Finset.range T |>.filter (fun t => a i ≤ t ∧ t < d i)).card := by
  intro m T a d
  calc ∑ t ∈ Finset.range T, (Finset.univ.filter (fun i => a i ≤ t ∧ t < d i)).card
      = ∑ t ∈ Finset.range T, ∑ i, (if a i ≤ t ∧ t < d i then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro t _
        exact (Finset.sum_boole (fun i => a i ≤ t ∧ t < d i) Finset.univ).symm
    _ = ∑ i, ∑ t ∈ Finset.range T, (if a i ≤ t ∧ t < d i then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ i, (Finset.range T |>.filter (fun t => a i ≤ t ∧ t < d i)).card := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_boole _ _


theorem Conjectures.MolsTen.IncidencePointLineCountingBound : ∀ (p l : ℕ) (a : Fin p → Fin l → ℝ), (∀ i j, a i j = 0 ∨ a i j = 1) → (∀ j k, j ≠ k → ∑ i, a i j * a i k ≤ 1) → (∑ i, ∑ j, a i j) ^ 2 ≤ (p : ℝ) * ((∑ i, ∑ j, a i j) + (l : ℝ) ^ 2 - (l : ℝ)) := by
  intro p l a ha hpair
  set I := ∑ i, ∑ j, a i j with hI
  have hsq : ∀ i j, a i j * a i j = a i j := by
    intro i j
    rcases ha i j with h | h <;> rw [h] <;> norm_num
  have hdiag : ∀ j, ∑ i, a i j * a i j = ∑ i, a i j :=
    fun j => Finset.sum_congr rfl fun i _ => hsq i j
  have hrowsq : ∑ i, (∑ j, a i j) ^ 2 = ∑ j, ∑ k, ∑ i, a i j * a i k := by
    calc ∑ i, (∑ j, a i j) ^ 2
        = ∑ i, ∑ j, ∑ k, a i j * a i k := by
          apply Finset.sum_congr rfl
          intro i _
          rw [sq, Finset.sum_mul_sum]
      _ = ∑ j, ∑ i, ∑ k, a i j * a i k := Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ i, a i j * a i k := by
          apply Finset.sum_congr rfl
          intro j _
          exact Finset.sum_comm
  have hterm : ∀ j, ∑ k, ∑ i, a i j * a i k
      ≤ (∑ i, a i j) + ((l - 1 : ℕ) : ℝ) := by
    intro j
    have hsplit : ∑ k, ∑ i, a i j * a i k
        = (∑ i, a i j * a i j)
          + ∑ k ∈ Finset.univ.erase j, ∑ i, a i j * a i k :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)).symm
    rw [hsplit, hdiag j]
    have hoff : ∑ k ∈ Finset.univ.erase j, ∑ i, a i j * a i k
        ≤ ((l - 1 : ℕ) : ℝ) := by
      calc ∑ k ∈ Finset.univ.erase j, ∑ i, a i j * a i k
          ≤ ∑ _k ∈ Finset.univ.erase j, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro k hk
            exact hpair j k (Ne.symm (Finset.mem_erase.mp hk).1)
        _ = ((l - 1 : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith
  have hsumterm : ∑ j, ∑ k, ∑ i, a i j * a i k
      ≤ ∑ j, ((∑ i, a i j) + ((l - 1 : ℕ) : ℝ)) :=
    Finset.sum_le_sum fun j _ => hterm j
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsumterm
  have hIeq : (∑ j, ∑ i, a i j) = I := Finset.sum_comm
  have hcast : (l : ℝ) * ((l - 1 : ℕ) : ℝ) ≤ (l : ℝ) ^ 2 - (l : ℝ) := by
    rcases Nat.eq_zero_or_pos l with h | h
    · subst h
      norm_num
    · have h1 : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
        rw [Nat.cast_sub h]
        norm_num
      rw [h1]
      have h2 : (l : ℝ) * ((l : ℝ) - 1) = (l : ℝ) ^ 2 - (l : ℝ) := by ring
      rw [h2]
  have hbound : ∑ j, ∑ k, ∑ i, a i j * a i k
      ≤ I + ((l : ℝ) ^ 2 - (l : ℝ)) := by linarith [hIeq]
  have hcauchy : I ^ 2 ≤ (p : ℝ) * ∑ i, (∑ j, a i j) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin p => (1 : ℝ)) (fun i => ∑ j, a i j)
    simpa [hI] using h
  calc I ^ 2 ≤ (p : ℝ) * ∑ i, (∑ j, a i j) ^ 2 := hcauchy
    _ ≤ (p : ℝ) * (I + ((l : ℝ) ^ 2 - (l : ℝ))) :=
        mul_le_mul_of_nonneg_left (hrowsq ▸ hbound) (Nat.cast_nonneg p)
    _ = (p : ℝ) * (I + (l : ℝ) ^ 2 - (l : ℝ)) := by ring


theorem Conjectures.MolsTen.LassoKktOptimalityCertificate : ∀ (n m : ℕ) (X : Fin m → Fin n → ℝ) (y : Fin m → ℝ) (b b' s : Fin n → ℝ) (lam : ℝ), 0 ≤ lam → (∀ j, |s j| ≤ 1) → (∀ j, s j * b j = |b j|) → (∀ j, ∑ i, X i j * (y i - ∑ k, X i k * b k) = lam * s j) → (1 / 2) * ∑ i, (y i - ∑ k, X i k * b k) ^ 2 + lam * ∑ j, |b j| ≤ (1 / 2) * ∑ i, (y i - ∑ k, X i k * b' k) ^ 2 + lam * ∑ j, |b' j| := by
  intro n m X y b b' s lam hlam hs hsb hkkt
  set r := fun i => y i - ∑ k, X i k * b k with hr
  set d := fun j => b' j - b j with hd
  have hres : ∀ i, y i - ∑ k, X i k * b' k
      = r i - ∑ k, X i k * d k := by
    intro i
    have hsum : ∑ k, X i k * b' k
        = (∑ k, X i k * b k) + ∑ k, X i k * d k := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp only [hd]
      ring
    rw [hsum]
    simp only [hr]
    ring
  have hrkkt : ∀ j, ∑ i, X i j * r i = lam * s j := hkkt
  have hcross : ∑ i, r i * (∑ j, X i j * d j)
      = lam * ∑ j, s j * d j := by
    calc ∑ i, r i * (∑ j, X i j * d j)
        = ∑ i, ∑ j, d j * (X i j * r i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = ∑ j, ∑ i, d j * (X i j * r i) := Finset.sum_comm
      _ = ∑ j, d j * (lam * s j) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [← Finset.mul_sum, hrkkt j]
      _ = lam * ∑ j, s j * d j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
  have hexp : ∑ i, (y i - ∑ k, X i k * b' k) ^ 2
      = ∑ i, (r i) ^ 2 - 2 * (lam * ∑ j, s j * d j)
        + ∑ i, (∑ j, X i j * d j) ^ 2 := by
    calc ∑ i, (y i - ∑ k, X i k * b' k) ^ 2
        = ∑ i, (r i - ∑ j, X i j * d j) ^ 2 :=
          Finset.sum_congr rfl fun i _ => by rw [hres i]
      _ = ∑ i, ((r i) ^ 2 - 2 * (r i * (∑ j, X i j * d j))
            + (∑ j, X i j * d j) ^ 2) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, (r i) ^ 2 - 2 * (lam * ∑ j, s j * d j)
            + ∑ i, (∑ j, X i j * d j) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, hcross]
  have hl1 : ∑ j, |b j| + ∑ j, s j * d j ≤ ∑ j, |b' j| := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    have h1 : s j * b' j ≤ |b' j| := by
      calc s j * b' j ≤ |s j * b' j| := le_abs_self _
        _ = |s j| * |b' j| := abs_mul _ _
        _ ≤ 1 * |b' j| :=
            mul_le_mul_of_nonneg_right (hs j) (abs_nonneg _)
        _ = |b' j| := one_mul _
    have h2 := hsb j
    have h3 : s j * d j = s j * b' j - s j * b j := by
      simp only [hd]
      ring
    rw [h3]
    linarith
  have hnn : 0 ≤ ∑ i, (∑ j, X i j * d j) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hlaml1 := mul_le_mul_of_nonneg_left hl1 hlam
  rw [mul_add] at hlaml1
  show (1 / 2) * ∑ i, (r i) ^ 2 + lam * ∑ j, |b j|
      ≤ (1 / 2) * ∑ i, (y i - ∑ k, X i k * b' k) ^ 2
        + lam * ∑ j, |b' j|
  rw [hexp]
  linarith


theorem Conjectures.MolsTen.PermanentRowSumProductBound : ∀ (n : ℕ) (a : Fin n → Fin n → ℝ), (∀ i j, 0 ≤ a i j) → ∑ σ : Equiv.Perm (Fin n), ∏ i, a i (σ i) ≤ ∏ i, ∑ j, a i j := by
  intro n a ha
  calc ∑ σ : Equiv.Perm (Fin n), ∏ i, a i (σ i)
      = ∑ f ∈ Finset.univ.image
          (fun σ : Equiv.Perm (Fin n) => (σ : Fin n → Fin n)),
          ∏ i, a i (f i) := by
        rw [Finset.sum_image]
        intro σ _ τ _ h
        exact Equiv.ext fun i => congrFun h i
    _ ≤ ∑ f : Fin n → Fin n, ∏ i, a i (f i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun f _ _ => Finset.prod_nonneg fun i _ => ha i (f i)
    _ = ∏ i, ∑ j, a i j := (Fintype.prod_sum (fun i j => a i j)).symm
