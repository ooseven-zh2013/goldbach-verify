import Mathlib

namespace B8S3Probe

example : DecidableEq (ConjClasses (Equiv.Perm (Fin 3))) := inferInstance
example : Fintype (ConjClasses (Equiv.Perm (Fin 3))) := inferInstance

theorem s3distinct : (∀ c d : ConjClasses (Equiv.Perm (Fin 3)),
    Nat.card c.carrier = Nat.card d.carrier → c = d) := by
  intro c d h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  revert c d h
  decide

end B8S3Probe
