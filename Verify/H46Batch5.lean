import Mathlib


theorem Conjectures.MolsTen.EntropyChainRuleIdentity : ∀ (m n : ℕ) (p : Fin m → Fin n → ℝ), (∀ i j, 0 < p i j) → ∑ i, ∑ j, p i j = 1 → -(∑ i, ∑ j, p i j * Real.log (p i j)) = (-(∑ i, (∑ j, p i j) * Real.log (∑ j, p i j))) + -(∑ i, ∑ j, p i j * Real.log (p i j / ∑ k, p i k)) := by
  intro m n p hp hsum
  have hmarg : ∀ i, 0 < ∑ j, p i j := by
    intro i
    apply Finset.sum_pos
    · intro j _
      exact hp i j
    · by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h] at hsum
      simp at hsum
  have hterm : ∀ i j, p i j * Real.log (p i j / ∑ k, p i k)
      = p i j * Real.log (p i j) - p i j * Real.log (∑ k, p i k) := by
    intro i j
    rw [Real.log_div (hp i j).ne' (hmarg i).ne']
    ring
  have hcond : ∑ i, ∑ j, p i j * Real.log (p i j / ∑ k, p i k)
      = (∑ i, ∑ j, p i j * Real.log (p i j))
        - ∑ i, (∑ j, p i j) * Real.log (∑ j, p i j) := by
    calc ∑ i, ∑ j, p i j * Real.log (p i j / ∑ k, p i k)
        = ∑ i, ∑ j, (p i j * Real.log (p i j)
            - p i j * Real.log (∑ k, p i k)) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          exact hterm i j
      _ = (∑ i, ∑ j, p i j * Real.log (p i j))
          - ∑ i, ∑ j, p i j * Real.log (∑ k, p i k) := by
          simp only [Finset.sum_sub_distrib]
      _ = (∑ i, ∑ j, p i j * Real.log (p i j))
          - ∑ i, (∑ j, p i j) * Real.log (∑ j, p i j) := by
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_mul]
  rw [hcond]
  ring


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
