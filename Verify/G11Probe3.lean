import Mathlib

example {S : Type} [Fintype S] [DecidableEq S] {Q : S → Type}
    [∀ s, Fintype (Q s)] (F : ∀ s, Q s → ℚ) :
    (∑ φ : ∀ s, Q s, ∏ s, F s (φ s)) = ∏ s, ∑ q, F s q := by
  rw [Finset.prod_sum]
  apply Finset.sum_bij (fun φ _ s _ => φ s)
  · intro φ _
    simp [Finset.mem_pi]
  · intro φ _ ψ _ h
    funext s
    exact congrFun (congrFun h s) (Finset.mem_univ s)
  · intro p _
    refine ⟨fun s => p s (Finset.mem_univ s), Finset.mem_univ _, ?_⟩
    funext s hs
    rfl
  · intro φ _
    rw [Finset.prod_attach]

example {Y : Type} (r : Y → Y → Prop) (hr : Equivalence r) (y : Y) :
    r (Quotient.out (⟦y⟧ : Quotient ⟨r, hr⟩)) y := by
  have h : (⟦Quotient.out (⟦y⟧ : Quotient ⟨r, hr⟩)⟧ :
      Quotient ⟨r, hr⟩) = ⟦y⟧ := Quotient.out_eq _
  exact Quotient.eq.mp h
