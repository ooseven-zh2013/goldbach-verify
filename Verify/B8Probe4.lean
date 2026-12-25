import Mathlib

theorem giugaEightAux1 :
    (∑ x ∈ ({2, 3, 11, 23, 31, 47137, 28282147, 3892535183} : Finset ℕ), (x : ℚ)⁻¹) -
      (∏ x ∈ ({2, 3, 11, 23, 31, 47137, 28282147, 3892535183} : Finset ℕ), (x : ℚ))⁻¹ = 1 := by
  norm_num [Finset.sum_insert, Finset.sum_singleton,
    Finset.prod_insert, Finset.prod_singleton]

theorem giugaEightAux2 :
    (∑ x ∈ ({2, 3, 11, 23, 31, 47059, 2259696349, 110725121051} : Finset ℕ), (x : ℚ)⁻¹) -
      (∏ x ∈ ({2, 3, 11, 23, 31, 47059, 2259696349, 110725121051} : Finset ℕ), (x : ℚ))⁻¹ = 1 := by
  norm_num [Finset.sum_insert, Finset.sum_singleton,
    Finset.prod_insert, Finset.prod_singleton]

theorem giugaEightAux3 :
    (∑ x ∈ ({2, 3, 7, 43, 1831, 138683, 2861051, 1456230512169437} : Finset ℕ), (x : ℚ)⁻¹) -
      (∏ x ∈ ({2, 3, 7, 43, 1831, 138683, 2861051, 1456230512169437} : Finset ℕ), (x : ℚ))⁻¹ = 1 := by
  norm_num [Finset.sum_insert, Finset.sum_singleton,
    Finset.prod_insert, Finset.prod_singleton]

theorem giugaEightMain : (∀ n : ℕ, n ∈ ({47137, 28282147, 3892535183, 47059, 2259696349, 110725121051, 1831, 138683, 2861051, 1456230512169437} : Finset ℕ) → ∃ (S : Finset ℕ) (v : ℕ), 0 < v ∧ (∀ x ∈ S, 1 < x) ∧ (∑ x ∈ S, (x : ℚ)⁻¹) - (∏ x ∈ S, (x : ℚ))⁻¹ = (v : ℚ) ∧ n ∈ S) := by
  have h1 : (∀ x ∈ ({2, 3, 11, 23, 31, 47137, 28282147, 3892535183} : Finset ℕ), 1 < x) ∧
      (∑ x ∈ ({2, 3, 11, 23, 31, 47137, 28282147, 3892535183} : Finset ℕ), (x : ℚ)⁻¹) -
        (∏ x ∈ ({2, 3, 11, 23, 31, 47137, 28282147, 3892535183} : Finset ℕ), (x : ℚ))⁻¹ = 1 := by
    constructor
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · exact giugaEightAux1
  have h2 : (∀ x ∈ ({2, 3, 11, 23, 31, 47059, 2259696349, 110725121051} : Finset ℕ), 1 < x) ∧
      (∑ x ∈ ({2, 3, 11, 23, 31, 47059, 2259696349, 110725121051} : Finset ℕ), (x : ℚ)⁻¹) -
        (∏ x ∈ ({2, 3, 11, 23, 31, 47059, 2259696349, 110725121051} : Finset ℕ), (x : ℚ))⁻¹ = 1 := by
    constructor
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · exact giugaEightAux2
  have h3 : (∀ x ∈ ({2, 3, 7, 43, 1831, 138683, 2861051, 1456230512169437} : Finset ℕ), 1 < x) ∧
      (∑ x ∈ ({2, 3, 7, 43, 1831, 138683, 2861051, 1456230512169437} : Finset ℕ), (x : ℚ)⁻¹) -
        (∏ x ∈ ({2, 3, 7, 43, 1831, 138683, 2861051, 1456230512169437} : Finset ℕ), (x : ℚ))⁻¹ = 1 := by
    constructor
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · exact giugaEightAux3
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact ⟨{2, 3, 11, 23, 31, 47137, 28282147, 3892535183}, 1, one_pos, h1.1,
          by simpa only [Nat.cast_one] using h1.2, by decide⟩
      | exact ⟨{2, 3, 11, 23, 31, 47059, 2259696349, 110725121051}, 1, one_pos, h2.1,
          by simpa only [Nat.cast_one] using h2.2, by decide⟩
      | exact ⟨{2, 3, 7, 43, 1831, 138683, 2861051, 1456230512169437}, 1, one_pos, h3.1,
          by simpa only [Nat.cast_one] using h3.2, by decide⟩

instance : DecidableRel (IsConj : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Prop) :=
  fun a b => decidable_of_iff (∃ c, c * a * c⁻¹ = b) isConj_iff.symm

instance : DecidableEq (ConjClasses (Equiv.Perm (Fin 3))) := Quotient.decidableEq

instance : Fintype (ConjClasses (Equiv.Perm (Fin 3))) := Quotient.fintype _

instance (c : ConjClasses (Equiv.Perm (Fin 3))) :
    DecidablePred (· ∈ c.carrier) :=
  fun x => decidable_of_iff (ConjClasses.mk x = c)
    ConjClasses.mem_carrier_iff_mk_eq.symm

theorem s3distinct : (∀ c d : ConjClasses (Equiv.Perm (Fin 3)),
    Nat.card c.carrier = Nat.card d.carrier → c = d) := by
  have hcard : ∀ c : ConjClasses (Equiv.Perm (Fin 3)),
      Nat.card c.carrier =
        (Finset.univ.filter (fun x => ConjClasses.mk x = c)).card := by
    intro c
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply Finset.card_congr
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ConjClasses.mem_carrier_iff_mk_eq.mp hx
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ConjClasses.mem_carrier_iff_mk_eq.mpr hx
    · intro x hx y hy hxy
      exact hxy
  intro c d h
  rw [hcard c, hcard d] at h
  revert c d h
  decide
