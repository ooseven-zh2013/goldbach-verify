import Mathlib

namespace B8Probe3

theorem giugaA :
    (∑ x ∈ ({2, 3, 11, 23, 31, 47137, 28282147, 3892535183} : Finset ℕ), (x : ℚ)⁻¹) -
      (∏ x ∈ ({2, 3, 11, 23, 31, 47137, 28282147, 3892535183} : Finset ℕ), (x : ℚ))⁻¹ = 1 := by
  norm_num [Finset.sum_insert, Finset.sum_singleton,
    Finset.prod_insert, Finset.prod_singleton]

theorem giugaB :
    (∑ x ∈ ({2, 3, 11, 23, 31, 47059, 2259696349, 110725121051} : Finset ℕ), (x : ℚ)⁻¹) -
      (∏ x ∈ ({2, 3, 11, 23, 31, 47059, 2259696349, 110725121051} : Finset ℕ), (x : ℚ))⁻¹ = 1 := by
  norm_num [Finset.sum_insert, Finset.sum_singleton,
    Finset.prod_insert, Finset.prod_singleton]

theorem giugaC :
    (∑ x ∈ ({2, 3, 7, 43, 1831, 138683, 2861051, 1456230512169437} : Finset ℕ), (x : ℚ)⁻¹) -
      (∏ x ∈ ({2, 3, 7, 43, 1831, 138683, 2861051, 1456230512169437} : Finset ℕ), (x : ℚ))⁻¹ = 1 := by
  norm_num [Finset.sum_insert, Finset.sum_singleton,
    Finset.prod_insert, Finset.prod_singleton]

theorem s3distinct : (∀ c d : ConjClasses (Equiv.Perm (Fin 3)),
    Nat.card c.carrier = Nat.card d.carrier → c = d) := by
  haveI : DecidableRel (IsConj : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Prop) :=
    fun a b => decidable_of_iff (∃ c, c * a * c⁻¹ = b) isConj_iff.symm
  haveI : DecidableEq (ConjClasses (Equiv.Perm (Fin 3))) := Quotient.decidableEq
  haveI : Fintype (ConjClasses (Equiv.Perm (Fin 3))) := Quotient.fintype _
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

end B8Probe3
