import Mathlib

instance : DecidableRel ((· ≈ ·) : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Prop) :=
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
    congr 1
    apply Finset.filter_congr
    intro x _
    exact ConjClasses.mem_carrier_iff_mk_eq
  intro c d h
  rw [hcard c, hcard d] at h
  revert c d h
  decide
