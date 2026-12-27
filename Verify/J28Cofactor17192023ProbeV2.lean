import Mathlib
axiom Conjectures.Oeis.A005809JacobsthalDescent :
    ∀ p m : ℕ, Nat.Prime p → 5 ≤ p →
      Nat.ModEq (p ^ 3) (Nat.choose (3 * (p * m)) (p * m)) (Nat.choose (3 * m) m)

theorem Conjectures.Oeis.A005809Cofactor17192023Probe : (∀ m q : ℕ, (m = 17 ∨ m = 19 ∨ m = 20 ∨ m = 23) → Nat.Prime q → 5 ≤ q → q ≠ m → ¬ Nat.ModEq ((m * q) ^ 3) (Nat.choose (3 * (m * q)) (m * q)) 3) := by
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
  · have e : Nat.choose (3 * 17) 17 = 14771069086725 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
    rw [e] at hbase
    have hdvd : q ^ 3 ∣ 14771069086722 := by
      have h := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 14771069086725)).mp hbase.symm
      norm_num at h
      exact h
    have hqdvd : q ∣ 14771069086722 := dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    rw [show (14771069086722 : ℕ) = 2 * 3 * 13 * 17 ^ 3 * 1279 * 30137 by norm_num] at hqdvd
    have h := hqdvd
    rcases (hq.prime.dvd_mul.mp h) with h | h
    ·
      rcases (hq.prime.dvd_mul.mp h) with h | h
      ·
        rcases (hq.prime.dvd_mul.mp h) with h | h
        ·
          rcases (hq.prime.dvd_mul.mp h) with h | h
          ·
            rcases (hq.prime.dvd_mul.mp h) with h | h
            ·
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp h with h1 | hEq
              · omega
              · omega
            ·
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp h with h1 | hEq
              · omega
              · omega
          ·
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 13)).mp h with h1 | hEq
            · omega
            · subst hEq
              exact (by norm_num : ¬ (13 ^ 3 ∣ 14771069086722)) hdvd
        ·
          have h17 : q ∣ 17 := hq.prime.dvd_of_dvd_pow h
          rcases (Nat.dvd_prime (by norm_num : Nat.Prime 17)).mp h17 with h1 | hEq
          · omega
          · exact hqm hEq
      ·
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 1279)).mp h with h1 | hEq
        · omega
        · subst hEq
          exact (by norm_num : ¬ (1279 ^ 3 ∣ 14771069086722)) hdvd
    ·
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 30137)).mp h with h1 | hEq
      · omega
      · subst hEq
        exact (by norm_num : ¬ (30137 ^ 3 ∣ 14771069086722)) hdvd
  · have e : Nat.choose (3 * 19) 19 = 636983969321700 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
    rw [e] at hbase
    have hdvd : q ^ 3 ∣ 636983969321697 := by
      have h := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 636983969321700)).mp hbase.symm
      norm_num at h
      exact h
    have hqdvd : q ∣ 636983969321697 := dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    rw [show (636983969321697 : ℕ) = 3 * 19 ^ 3 * 30956114561 by norm_num] at hqdvd
    have hp19 : Nat.Prime 30956114561 := by
      apply lucas_primality _ (3 : ZMod 30956114561)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (30956114561 - 1 : ℕ) = 2 ^ 7 * 5 * 7 ^ 2 * 773 * 1277 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 5 ∨ s = 7 ∨ s = 773 ∨ s = 1277 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
          ·
            rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
            ·
              rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
              ·
                rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
                ·
                  have hs2 : s ∣ 2 := hs.prime.dvd_of_dvd_pow hsdvd
                  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hs2 with h1 | hEq
                  · have hs2 := hs.two_le; omega
                  · exact Or.inl hEq
                ·
                  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hsdvd with h1 | hEq
                  · have hs2 := hs.two_le; omega
                  · exact Or.inr (Or.inl hEq)
              ·
                have hs7 : s ∣ 7 := hs.prime.dvd_of_dvd_pow hsdvd
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hs7 with h1 | hEq
                · have hs2 := hs.two_le; omega
                · exact Or.inr (Or.inr (Or.inl hEq))
            ·
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 773)).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inr (Or.inl hEq)))
          ·
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 1277)).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (Or.inr (hEq))))
        rcases hseq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    have h := hqdvd
    rcases (hq.prime.dvd_mul.mp h) with h | h
    ·
      rcases (hq.prime.dvd_mul.mp h) with h | h
      ·
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp h with h1 | hEq
        · omega
        · omega
      ·
        have h19 : q ∣ 19 := hq.prime.dvd_of_dvd_pow h
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 19)).mp h19 with h1 | hEq
        · omega
        · exact hqm hEq
    ·
      rcases (Nat.dvd_prime hp19).mp h with h1 | hEq
      · omega
      · subst hEq
        exact (by norm_num : ¬ (30956114561 ^ 3 ∣ 636983969321697)) hdvd
  · have e : Nat.choose (3 * 20) 20 = 4191844505805495 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
    rw [e] at hbase
    have hdvd : q ^ 3 ∣ 4191844505805492 := by
      have h := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 4191844505805495)).mp hbase.symm
      norm_num at h
      exact h
    have hqdvd : q ∣ 4191844505805492 := dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    rw [show (4191844505805492 : ℕ) = 2 ^ 2 * 3 * 8353 * 41819750447 by norm_num] at hqdvd
    have hp20 : Nat.Prime 41819750447 := by
      apply lucas_primality _ (5 : ZMod 41819750447)
      · decide +kernel
      · intro s hs hsdvd
        have hfact : (41819750447 - 1 : ℕ) = 2 * 139 * 1153 * 130469 := by norm_num
        rw [hfact] at hsdvd
        have hseq : s = 2 ∨ s = 139 ∨ s = 1153 ∨ s = 130469 := by
          rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
          ·
            rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
            ·
              rcases (hs.prime.dvd_mul.mp hsdvd) with hsdvd | hsdvd
              ·
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hsdvd with h1 | hEq
                · have hs2 := hs.two_le; omega
                · exact Or.inl hEq
              ·
                rcases (Nat.dvd_prime (by norm_num : Nat.Prime 139)).mp hsdvd with h1 | hEq
                · have hs2 := hs.two_le; omega
                · exact Or.inr (Or.inl hEq)
            ·
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 1153)).mp hsdvd with h1 | hEq
              · have hs2 := hs.two_le; omega
              · exact Or.inr (Or.inr (Or.inl hEq))
          ·
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 130469)).mp hsdvd with h1 | hEq
            · have hs2 := hs.two_le; omega
            · exact Or.inr (Or.inr (Or.inr (hEq)))
        rcases hseq with rfl | rfl | rfl | rfl <;> decide +kernel
    have h := hqdvd
    rcases (hq.prime.dvd_mul.mp h) with h | h
    ·
      rcases (hq.prime.dvd_mul.mp h) with h | h
      ·
        rcases (hq.prime.dvd_mul.mp h) with h | h
        ·
          have h2 : q ∣ 2 := hq.prime.dvd_of_dvd_pow h
          rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp h2 with h1 | hEq
          · omega
          · omega
        ·
          rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp h with h1 | hEq
          · omega
          · omega
      ·
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 8353)).mp h with h1 | hEq
        · omega
        · subst hEq
          exact (by norm_num : ¬ (8353 ^ 3 ∣ 4191844505805492)) hdvd
    ·
      rcases (Nat.dvd_prime hp20).mp h with h1 | hEq
      · omega
      · subst hEq
        exact (by norm_num : ¬ (41819750447 ^ 3 ∣ 4191844505805492)) hdvd
  · have e : Nat.choose (3 * 23) 23 = 1202936975833188960 := by
      rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
      decide +kernel
    rw [e] at hbase
    have hdvd : q ^ 3 ∣ 1202936975833188957 := by
      have h := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 1202936975833188960)).mp hbase.symm
      norm_num at h
      exact h
    have hqdvd : q ∣ 1202936975833188957 := dvd_trans (dvd_pow_self q (by norm_num)) hdvd
    rw [show (1202936975833188957 : ℕ) = 3 * 19 ^ 2 * 23 ^ 3 * 41 * 6863 * 324439 by norm_num] at hqdvd
    have h := hqdvd
    rcases (hq.prime.dvd_mul.mp h) with h | h
    ·
      rcases (hq.prime.dvd_mul.mp h) with h | h
      ·
        rcases (hq.prime.dvd_mul.mp h) with h | h
        ·
          rcases (hq.prime.dvd_mul.mp h) with h | h
          ·
            rcases (hq.prime.dvd_mul.mp h) with h | h
            ·
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp h with h1 | hEq
              · omega
              · omega
            ·
              have h19 : q ∣ 19 := hq.prime.dvd_of_dvd_pow h
              rcases (Nat.dvd_prime (by norm_num : Nat.Prime 19)).mp h19 with h1 | hEq
              · omega
              · subst hEq
                exact (by norm_num : ¬ (19 ^ 3 ∣ 1202936975833188957)) hdvd
          ·
            have h23 : q ∣ 23 := hq.prime.dvd_of_dvd_pow h
            rcases (Nat.dvd_prime (by norm_num : Nat.Prime 23)).mp h23 with h1 | hEq
            · omega
            · exact hqm hEq
        ·
          rcases (Nat.dvd_prime (by norm_num : Nat.Prime 41)).mp h with h1 | hEq
          · omega
          · subst hEq
            exact (by norm_num : ¬ (41 ^ 3 ∣ 1202936975833188957)) hdvd
      ·
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 6863)).mp h with h1 | hEq
        · omega
        · subst hEq
          exact (by norm_num : ¬ (6863 ^ 3 ∣ 1202936975833188957)) hdvd
    ·
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 324439)).mp h with h1 | hEq
      · omega
      · subst hEq
        exact (by norm_num : ¬ (324439 ^ 3 ∣ 1202936975833188957)) hdvd
