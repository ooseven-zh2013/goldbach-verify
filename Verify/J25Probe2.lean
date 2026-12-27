import Mathlib

theorem probeChoose16 : Nat.choose (3 * 16) 16 = 2254848913647 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
  decide +kernel

theorem probePrime2551 : Nat.Prime 2551 := by norm_num

theorem probePrime13367 : Nat.Prime 13367 := by norm_num

theorem probePrime1232351 : Nat.Prime 1232351 := by norm_num

theorem probePrime14057311 : Nat.Prime 14057311 := by norm_num

theorem probePrime17620076359 : Nat.Prime 17620076359 := by norm_num

theorem probeNotDvd : ¬ (17620076359 ^ 3 ∣ 52860229077) := by norm_num

theorem probeFact : (52860229077 : ℕ) = 3 * 17620076359 := by norm_num

theorem probeLucas17620076359 : Nat.Prime 17620076359 := by
  apply Nat.lucas_primality (a := 6)
  · rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    decide +kernel
  · intro q hq hqdvd
    have hfact : (17620076359 - 1 : ℕ) = 2 * 3 ^ 2 * 59 * 1471 * 11279 := by norm_num
    rw [hfact] at hqdvd
    have hqeq : q = 2 ∨ q = 3 ∨ q = 59 ∨ q = 1471 ∨ q = 11279 := by
      rcases (hq.prime.dvd_mul.mp hqdvd) with h | h
      · rcases (hq.prime.dvd_mul.mp h) with h | h
        · rcases (hq.prime.dvd_mul.mp h) with h | h
          · rcases (hq.prime.dvd_mul.mp h) with h | h
            · rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp h with h1 | hEq
              · omega
              · exact Or.inl hEq
            · have h3 : q ∣ 3 := hq.prime.dvd_of_dvd_pow h
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp h3 with h1 | hEq
              · omega
              · exact Or.inr (Or.inl hEq)
          · rcases (Nat.dvd_prime (by norm_num : Nat.Prime 59)).mp h with h1 | hEq
            · omega
            · exact Or.inr (Or.inr (Or.inl hEq))
        · rcases (Nat.dvd_prime (by norm_num : Nat.Prime 1471)).mp h with h1 | hEq
          · omega
          · exact Or.inr (Or.inr (Or.inr (Or.inl hEq)))
      · rcases (Nat.dvd_prime (by norm_num : Nat.Prime 11279)).mp h with h1 | hEq
        · omega
        · exact Or.inr (Or.inr (Or.inr (Or.inr hEq)))
    rcases hqeq with rfl | rfl | rfl | rfl | rfl <;>
      · rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        decide +kernel
