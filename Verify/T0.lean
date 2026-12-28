import Mathlib

theorem verify106_0 : (∃ S : Finset ℕ, S.card = 10 ∧ (∀ x ∈ S, 1 < x) ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime x y) ∧ (∑ x ∈ S, (x : ℚ)⁻¹) - (∏ x ∈ S, (x : ℚ))⁻¹ = 1) := by
  refine ⟨{2, 3, 17, 19, 23, 89, 2017, 642443, 340368140053, 16776224372125130129}, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
