import Mathlib

theorem Conjectures.MolsTen.SidonDifferenceBound : ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (A : Finset G), (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a ≠ b → c ≠ d → a - b = c - d → a = c ∧ b = d) → A.card * (A.card - 1) ≤ Fintype.card G - 1 := by
  intro G _ _ _ A hA
  classical
  set P := (A ×ˢ A).filter (fun p => p.1 ≠ p.2) with hP
  have hPcard : P.card = A.card * (A.card - 1) := by
    have hdiag : ((A ×ˢ A).filter (fun p => p.1 = p.2)).card = A.card := by
      apply Finset.card_bij (fun p _ => p.1)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        exact hp.1.1
      · intro p hp q hq h
        simp only [Finset.mem_filter, Finset.mem_product] at hp hq
        exact Prod.ext h (by rw [← hp.2, ← hq.2, h])
      · intro a ha
        exact ⟨(a, a), by simp [ha], rfl⟩
    have hsplit : ((A ×ˢ A).filter (fun p => p.1 = p.2)).card
        + ((A ×ˢ A).filter (fun p => ¬p.1 = p.2)).card
        = (A ×ˢ A).card :=
      Finset.card_filter_add_card_filter_not _
    have hP' : (A ×ˢ A).filter (fun p => ¬p.1 = p.2) = P := rfl
    rw [hP', hdiag, Finset.card_product] at hsplit
    rcases Nat.eq_zero_or_pos A.card with hm | hm
    · simp [hm] at hsplit ⊢
      omega
    · have hmul : A.card * A.card = A.card * (A.card - 1) + A.card := by
        obtain ⟨m, hm'⟩ : ∃ m, A.card = m + 1 := ⟨A.card - 1, by omega⟩
        rw [hm']
        simp [mul_add, add_mul]
        ring
      omega
  have hinj : Set.InjOn (fun p : G × G => p.1 - p.2) P := by
    intro p hp q hq h
    simp only [hP, Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hp hq
    obtain ⟨⟨hp1, hp2⟩, hpne⟩ := hp
    obtain ⟨⟨hq1, hq2⟩, hqne⟩ := hq
    simp only at h
    obtain ⟨h1, h2⟩ := hA p.1 hp1 p.2 hp2 q.1 hq1 q.2 hq2 hpne hqne h
    exact Prod.ext h1 h2
  have hsub : P.image (fun p : G × G => p.1 - p.2) ⊆ Finset.univ.erase 0 := by
    intro z hz
    simp only [Finset.mem_image] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    simp only [hP, Finset.mem_filter, Finset.mem_product] at hp
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact sub_ne_zero.mpr hp.2
  have h1 : P.card = (P.image (fun p : G × G => p.1 - p.2)).card :=
    (Finset.card_image_of_injOn hinj).symm
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : G)),
    Finset.card_univ] at h2
  omega
