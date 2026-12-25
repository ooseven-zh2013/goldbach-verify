import Mathlib

theorem Conjectures.PaperProblems.GiugaPrescribedSmallValues :
    ∀ n : ℕ, n ∈ ({2, 3, 5, 7, 11, 13, 17, 41, 59} : Finset ℕ) →
      ∃ (S : Finset ℕ) (v : ℕ), 0 < v ∧
        (∀ x ∈ S, 1 < x) ∧
        (∑ x ∈ S, (x : ℚ)⁻¹) - (∏ x ∈ S, (x : ℚ))⁻¹ = (v : ℚ) ∧
        n ∈ S := by
  have h235 : (∀ x ∈ ({2, 3, 5} : Finset ℕ), 1 < x) ∧
      (∑ x ∈ ({2, 3, 5} : Finset ℕ), (x : ℚ)⁻¹) -
        (∏ x ∈ ({2, 3, 5} : Finset ℕ), (x : ℚ))⁻¹ = 1 := by
    constructor
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.sum_insert, Finset.sum_singleton,
        Finset.prod_insert, Finset.prod_singleton]
  have h23741 : (∀ x ∈ ({2, 3, 7, 41} : Finset ℕ), 1 < x) ∧
      (∑ x ∈ ({2, 3, 7, 41} : Finset ℕ), (x : ℚ)⁻¹) -
        (∏ x ∈ ({2, 3, 7, 41} : Finset ℕ), (x : ℚ))⁻¹ = 1 := by
    constructor
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.sum_insert, Finset.sum_singleton,
        Finset.prod_insert, Finset.prod_singleton]
  have h231113 : (∀ x ∈ ({2, 3, 11, 13} : Finset ℕ), 1 < x) ∧
      (∑ x ∈ ({2, 3, 11, 13} : Finset ℕ), (x : ℚ)⁻¹) -
        (∏ x ∈ ({2, 3, 11, 13} : Finset ℕ), (x : ℚ))⁻¹ = 1 := by
    constructor
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.sum_insert, Finset.sum_singleton,
        Finset.prod_insert, Finset.prod_singleton]
  have h23111759 : (∀ x ∈ ({2, 3, 11, 17, 59} : Finset ℕ), 1 < x) ∧
      (∑ x ∈ ({2, 3, 11, 17, 59} : Finset ℕ), (x : ℚ)⁻¹) -
        (∏ x ∈ ({2, 3, 11, 17, 59} : Finset ℕ), (x : ℚ))⁻¹ = 1 := by
    constructor
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.sum_insert, Finset.sum_singleton,
        Finset.prod_insert, Finset.prod_singleton]
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact ⟨{2, 3, 5}, 1, one_pos, h235.1, by simpa using h235.2, by decide⟩
      | exact ⟨{2, 3, 7, 41}, 1, one_pos, h23741.1, by simpa using h23741.2,
          by decide⟩
      | exact ⟨{2, 3, 11, 13}, 1, one_pos, h231113.1, by simpa using h231113.2,
          by decide⟩
      | exact ⟨{2, 3, 11, 17, 59}, 1, one_pos, h23111759.1,
          by simpa using h23111759.2, by decide⟩
