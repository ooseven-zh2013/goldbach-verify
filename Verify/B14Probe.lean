import Mathlib

#check @Finset.sum_involution
#check @ZMod.natCast_zmod_eq_zero_iff_dvd
#check @Nat.exists_prime_and_dvd
#check @Nat.Prime.eq_two_or_odd
#check @Subgroup.mem_bot
#check @Subgroup.mem_centralizer_singleton_iff

example {G : Type} [Group G] [Fintype G] (s : Finset G)
    (hmaps : ∀ x ∈ s, x⁻¹ ∈ s) (hfix : ∀ x ∈ s, x ≠ x⁻¹) :
    Even s.card := by
  classical
  have hsum : (∑ _x ∈ s, (1 : ZMod 2)) = 0 := by
    apply Finset.sum_involution (fun x => x⁻¹)
    · intro x _
      decide
    · intro x hx _
      exact fun h => hfix x hx h.symm
    · intro x hx
      exact hmaps x hx
    · intro x _
      simp
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  have hdvd : 2 ∣ s.card := by
    have h := (ZMod.natCast_zmod_eq_zero_iff_dvd s.card 2).mp hsum
    exact h
  exact even_iff_two_dvd.mpr hdvd
