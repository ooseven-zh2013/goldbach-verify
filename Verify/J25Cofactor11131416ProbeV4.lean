import Mathlib
-- Probe only: exact statement of the proved platform module
-- Conjectures.Oeis.A005809JacobsthalDescent (absent from the
-- goldbach-verify conjectures snapshot), stubbed to precompile
-- the cofactor 11/13/14/16 proof body below.
axiom Conjectures.Oeis.A005809JacobsthalDescent :
    ∀ p m : ℕ, Nat.Prime p → 5 ≤ p →
      Nat.ModEq (p ^ 3) (Nat.choose (3 * (p * m)) (p * m)) (Nat.choose (3 * m) m)

theorem Conjectures.Oeis.A005809Cofactor11131416Probe : (∀ m q : ℕ, (m = 11 ∨ m = 13 ∨ m = 14 ∨ m = 16) → Nat.Prime q → 5 ≤ q → q ≠ m → ¬ Nat.ModEq ((m * q) ^ 3) (Nat.choose (3 * (m * q)) (m * q)) 3) := by
  intro m q hm hq hq5 hqm hcon
  have hdvd3 : q ^ 3 ∣ (m * q) ^ 3 :=
    pow_dvd_pow_of_dvd (dvd_mul_left q m) 3
  have hmod : Nat.ModEq (q ^ 3) (Nat.choose (3 * (m * q)) (m * q)) 3 :=
    hcon.of_dvd hdvd3
  have hdesc := Conjectures.Oeis.A005809JacobsthalDescent q m hq hq5
  rw [mul_comm q m] at hdesc
  have hbase : Nat.ModEq (q ^ 3) (Nat.choose (3 * m) m) 3 :=
    hdesc.symm.trans hmod
  rcases hm with rfl | rfl | rfl | rfl
  · have e : Nat.choose (3 * 11) 11 = 193536720 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
    rw [e] at hbase
    have hdvd : q ^ 3 ∣ 193536717 := by
      have h := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 193536720)).mp hbase.symm
      norm_num at h
      exact h
    have hqdvd : q ∣ 193536717 := dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    rw [show (193536717 : ℕ) = 3 * 11 ^ 3 * 19 * 2551 by norm_num] at hqdvd
    rcases (hq.prime.dvd_mul.mp hqdvd) with h | h
    · rcases (hq.prime.dvd_mul.mp h) with h | h
      · rcases (hq.prime.dvd_mul.mp h) with h | h
        · have hle := Nat.le_of_dvd (by norm_num) h
          omega
        · have h11 : q ∣ 11 := hq.prime.dvd_of_dvd_pow h
          rcases (Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp h11 with h1 | hEq
          · omega
          · exact hqm hEq
      · rcases (Nat.dvd_prime (by norm_num : Nat.Prime 19)).mp h with h1 | hEq
        · omega
        · subst hEq
          exact (by norm_num : ¬ (19 ^ 3 ∣ 193536717)) hdvd
    · rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2551)).mp h with h1 | hEq
      · omega
      · subst hEq
        exact (by norm_num : ¬ (2551 ^ 3 ∣ 193536717)) hdvd
  · have e : Nat.choose (3 * 13) 13 = 8122425444 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
    rw [e] at hbase
    have hdvd : q ^ 3 ∣ 8122425441 := by
      have h := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 8122425444)).mp hbase.symm
      norm_num at h
      exact h
    have hqdvd : q ∣ 8122425441 := dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    rw [show (8122425441 : ℕ) = 3 * 13 ^ 3 * 1232351 by norm_num] at hqdvd
    rcases (hq.prime.dvd_mul.mp hqdvd) with h | h
    · rcases (hq.prime.dvd_mul.mp h) with h | h
      · have hle := Nat.le_of_dvd (by norm_num) h
        omega
      · have h13 : q ∣ 13 := hq.prime.dvd_of_dvd_pow h
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 13)).mp h13 with h1 | hEq
        · omega
        · exact hqm hEq
    · rcases (Nat.dvd_prime (by norm_num : Nat.Prime 1232351)).mp h with h1 | hEq
      · omega
      · subst hEq
        exact (by norm_num : ¬ (1232351 ^ 3 ∣ 8122425441)) hdvd
  · have e : Nat.choose (3 * 14) 14 = 52860229080 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
    rw [e] at hbase
    have hdvd : q ^ 3 ∣ 52860229077 := by
      have h := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 52860229080)).mp hbase.symm
      norm_num at h
      exact h
    have hqdvd : q ∣ 52860229077 := dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    rw [show (52860229077 : ℕ) = 3 * 17620076359 by norm_num] at hqdvd
    have hp14 : Nat.Prime 17620076359 := by
      apply lucas_primality _ (6 : ZMod 17620076359)
      · decide +kernel
      · intro q hq hqdvd
        have hfact : (17620076359 - 1 : ℕ) = 2 * 3 ^ 2 * 59 * 1471 * 11279 := by norm_num
        rw [hfact] at hqdvd
        have hqeq : q = 2 ∨ q = 3 ∨ q = 59 ∨ q = 1471 ∨ q = 11279 := by
          rcases (hq.prime.dvd_mul.mp hqdvd) with h | h
          · rcases (hq.prime.dvd_mul.mp h) with h | h
            · rcases (hq.prime.dvd_mul.mp h) with h | h
              · rcases (hq.prime.dvd_mul.mp h) with h | h
                · rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp h with h1 | hEq
                  · have hq2 := hq.two_le; omega
                  · exact Or.inl hEq
                · have h3 : q ∣ 3 := hq.prime.dvd_of_dvd_pow h
                  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp h3 with h1 | hEq
                  · have hq2 := hq.two_le; omega
                  · exact Or.inr (Or.inl hEq)
              · rcases (Nat.dvd_prime (by norm_num : Nat.Prime 59)).mp h with h1 | hEq
                · have hq2 := hq.two_le; omega
                · exact Or.inr (Or.inr (Or.inl hEq))
            · rcases (Nat.dvd_prime (by norm_num : Nat.Prime 1471)).mp h with h1 | hEq
              · have hq2 := hq.two_le; omega
              · exact Or.inr (Or.inr (Or.inr (Or.inl hEq)))
          · rcases (Nat.dvd_prime (by norm_num : Nat.Prime 11279)).mp h with h1 | hEq
            · have hq2 := hq.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (Or.inr hEq)))
        rcases hqeq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    rcases (hq.prime.dvd_mul.mp hqdvd) with h | h
    · have hle := Nat.le_of_dvd (by norm_num) h
      omega
    · rcases (Nat.dvd_prime hp14).mp h with h1 | hEq
      · omega
      · subst hEq
        exact (by norm_num : ¬ (17620076359 ^ 3 ∣ 52860229077)) hdvd
  · have e : Nat.choose (3 * 16) 16 = 2254848913647 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
    rw [e] at hbase
    have hdvd : q ^ 3 ∣ 2254848913644 := by
      have h := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 2254848913647)).mp hbase.symm
      norm_num at h
      exact h
    have hqdvd : q ∣ 2254848913644 := dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    rw [show (2254848913644 : ℕ) = 2 ^ 2 * 3 * 13367 * 14057311 by norm_num] at hqdvd
    rcases (hq.prime.dvd_mul.mp hqdvd) with h | h
    · rcases (hq.prime.dvd_mul.mp h) with h | h
      · rcases (hq.prime.dvd_mul.mp h) with h | h
        · have h2 : q ∣ 2 := hq.prime.dvd_of_dvd_pow h
          have hle := Nat.le_of_dvd (by norm_num) h2
          omega
        · have hle := Nat.le_of_dvd (by norm_num) h
          omega
      · rcases (Nat.dvd_prime (by norm_num : Nat.Prime 13367)).mp h with h1 | hEq
        · omega
        · subst hEq
          exact (by norm_num : ¬ (13367 ^ 3 ∣ 2254848913644)) hdvd
    · rcases (Nat.dvd_prime (by norm_num : Nat.Prime 14057311)).mp h with h1 | hEq
      · omega
      · subst hEq
        exact (by norm_num : ¬ (14057311 ^ 3 ∣ 2254848913644)) hdvd
