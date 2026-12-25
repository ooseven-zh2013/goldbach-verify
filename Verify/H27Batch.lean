import Mathlib

theorem Conjectures.MolsTen.OrthogonalArrayRowCount : ∀ (ι α : Type) [Fintype ι] [Fintype α] [DecidableEq α] (k : ℕ) (s : Finset (Fin k)) (row : ι → Fin k → α) (lam : ℕ), (∀ p : s → α, (Finset.univ.filter (fun r => ∀ i : s, row r i = p i)).card = lam) → Fintype.card ι = lam * Fintype.card α ^ s.card := by
  intro ι α _ _ _ k s row lam h
  classical
  have hpart : Fintype.card ι
      = ∑ p : s → α, (Finset.univ.filter
          (fun r => (fun i : s => row r i) = p)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun r _ => Finset.mem_univ _)
  rw [hpart]
  have hfiber : ∀ p : s → α, (Finset.univ.filter
        (fun r => (fun i : s => row r i) = p)).card = lam := by
    intro p
    have heq : (Finset.univ.filter (fun r => (fun i : s => row r i) = p))
        = Finset.univ.filter (fun r => ∀ i : s, row r i = p i) := by
      ext r
      simp [funext_iff]
    rw [heq]
    exact h p
  rw [Finset.sum_congr rfl (fun p _ => hfiber p)]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hcard : Fintype.card (s → α) = Fintype.card α ^ s.card := by
    rw [Fintype.card_fun, Fintype.card_coe]
  rw [hcard, mul_comm]

theorem Conjectures.MolsTen.QuasigroupIsotopeLatin : ∀ (Q : Type) (op : Q → Q → Q), (∀ x : Q, Function.Bijective (op x)) → (∀ y : Q, Function.Bijective (fun x => op x y)) → ∀ α β γ : Q ≃ Q, (∀ x : Q, Function.Bijective (fun y => γ.symm (op (α x) (β y)))) ∧ (∀ y : Q, Function.Bijective (fun x => γ.symm (op (α x) (β y)))) := by
  intro Q op hleft hright α β γ
  constructor
  · intro x
    exact (Equiv.bijective γ.symm).comp ((hleft (α x)).comp (Equiv.bijective β))
  · intro y
    exact (Equiv.bijective γ.symm).comp ((hright (β y)).comp (Equiv.bijective α))

theorem Conjectures.MolsTen.ResolvableParallelClassCount : ∀ (α : Type) [Fintype α] [DecidableEq α] (blocks : Finset (Finset α)) (k : ℕ), (∀ B ∈ blocks, B.card = k) → (∀ B ∈ blocks, ∀ C ∈ blocks, B ≠ C → Disjoint B C) → blocks.biUnion id = Finset.univ → blocks.card * k = Fintype.card α := by
  intro α _ _ blocks k hcard hdisj hunion
  have h1 : (blocks.biUnion id).card = ∑ B ∈ blocks, B.card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl (fun B _ => rfl)
    · intro B hB C hC hne
      exact hdisj B hB C hC hne
  rw [hunion, Finset.card_univ] at h1
  rw [Finset.sum_congr rfl (fun B hB => hcard B hB), Finset.sum_const,
    smul_eq_mul] at h1
  exact h1.symm

theorem Conjectures.MolsTen.PlotkinComplementaryCodeBound : ∀ (n : ℕ), 0 < n → ∀ C : Finset (Fin n → Bool), (∀ x ∈ C, ∀ y ∈ C, x ≠ y → (Finset.univ.filter (fun i => x i ≠ y i)).card = n) → C.card ≤ 2 := by
  intro n hn C hdist
  classical
  set i0 : Fin n := ⟨0, hn⟩ with hi0
  have hinj : Set.InjOn (fun x : Fin n → Bool => x i0) C := by
    intro x hx y hy hxy
    by_contra hne
    have hd := hdist x hx y hy hne
    have hlt : (Finset.univ.filter (fun i => x i ≠ y i)).card < n := by
      have hss : Finset.univ.filter (fun i => x i ≠ y i) ⊂ Finset.univ := by
        refine Finset.ssubset_iff.mpr ⟨i0, ?_, ?_⟩
        · simp [hxy]
        · intro i _
          exact Finset.mem_univ i
      have := Finset.card_lt_card hss
      rwa [Finset.card_univ, Fintype.card_fin] at this
    omega
  have hle := Finset.card_le_card_of_injOn (fun x : Fin n → Bool => x i0)
    (fun x _ => Finset.mem_univ (x i0)) hinj
  simpa using hle

theorem Conjectures.MolsTen.ProductCodeDistanceAdd : ∀ (m n : ℕ) (α β : Type) [DecidableEq α] [DecidableEq β] (x₁ y₁ : Fin m → α) (x₂ y₂ : Fin n → β), (Finset.univ.filter (fun i : Fin m ⊕ Fin n => Sum.elim (fun i => Sum.inl (x₁ i)) (fun i => Sum.inr (x₂ i)) i ≠ Sum.elim (fun i => Sum.inl (y₁ i)) (fun i => Sum.inr (y₂ i)) i)).card = (Finset.univ.filter (fun i => x₁ i ≠ y₁ i)).card + (Finset.univ.filter (fun i => x₂ i ≠ y₂ i)).card := by
  intro m n α β _ _ x₁ y₁ x₂ y₂
  classical
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
    Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp
  · apply Finset.sum_congr rfl
    intro i _
    simp

theorem Conjectures.MolsTen.DualCodeDimension : ∀ (F : Type) [Field F] (n : ℕ) (C : Submodule F (Fin n → F)), Module.finrank F C + Module.finrank F C.dualAnnihilator = n ∧ C.dualAnnihilator.dualAnnihilator = Module.mapEvalEquiv F (Fin n → F) C := by
  intro F _ n C
  constructor
  · have h := Subspace.finrank_add_finrank_dualAnnihilator_eq C
    simpa using h
  · exact Subspace.dualAnnihilator_dualAnnihilator_eq C

theorem Conjectures.MolsTen.AffinePlaneLineCount : ∀ (P : Type) [Fintype P] [DecidableEq P] (lines : Finset (Finset P)) (n : ℕ), 0 < n → Fintype.card P = n ^ 2 → (∀ l ∈ lines, l.card = n) → (∀ p : P, (lines.filter (fun l => p ∈ l)).card = n + 1) → lines.card = n ^ 2 + n := by
  intro P _ _ lines n hn hpoints hline hdeg
  classical
  have hinc : ∑ l ∈ lines, l.card
      = ∑ p : P, (lines.filter (fun l => p ∈ l)).card := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := lines) (t := (Finset.univ : Finset P))
      (r := fun l p => p ∈ l)
    calc ∑ l ∈ lines, l.card
        = ∑ l ∈ lines, (Finset.bipartiteAbove (fun l p => p ∈ l)
            Finset.univ l).card := by
          apply Finset.sum_congr rfl
          intro l _
          simp [Finset.bipartiteAbove]
      _ = ∑ p : P, (Finset.bipartiteBelow (fun l p => p ∈ l) lines p).card := h
      _ = ∑ p : P, (lines.filter (fun l => p ∈ l)).card := by
          apply Finset.sum_congr rfl
          intro p _
          rfl
  rw [Finset.sum_congr rfl (fun l hl => hline l hl), Finset.sum_const,
    smul_eq_mul] at hinc
  rw [Finset.sum_congr rfl (fun p _ => hdeg p), Finset.sum_const,
    Finset.card_univ, smul_eq_mul, hpoints] at hinc
  have hmul : lines.card * n = (n ^ 2 + n) * n := by
    rw [hinc]
    ring
  exact Nat.eq_of_mul_eq_mul_right hn hmul

