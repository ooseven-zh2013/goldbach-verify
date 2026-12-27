import Mathlib

theorem verify103_0 : (∀ n : ℕ, 2 ≤ n → Squarefree n → (∀ p : ℕ, Nat.Prime p → p ∣ n → p ∣ n / p - 1) → (∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ p < n) → 1 < ∑ p ∈ n.primeFactors, (1 : ℚ) / p) := by
  intro n hn hsq hcond hex
  have hn0 : n ≠ 0 := by omega
  have hprime_dvd : ∀ q ∈ n.primeFactors,
      q ∣ (∑ p ∈ n.primeFactors, n / p) - 1 := by
    intro q hq
    obtain ⟨hqprime, hqdvd, -⟩ := Nat.mem_primeFactors.mp hq
    have hsplit : (∑ p ∈ n.primeFactors, n / p) =
        n / q + ∑ p ∈ n.primeFactors.erase q, n / p :=
      (Finset.add_sum_erase _ _ hq).symm
    have hrest : q ∣ ∑ p ∈ n.primeFactors.erase q, n / p := by
      apply Finset.dvd_sum
      intro p hp
      rw [Finset.mem_erase] at hp
      obtain ⟨hpq, hpmem⟩ := hp
      obtain ⟨hpprime, hpdvd, -⟩ := Nat.mem_primeFactors.mp hpmem
      have hcop : Nat.Coprime p q :=
        (Nat.coprime_primes hpprime hqprime).mpr hpq
      have hpq_dvd : p * q ∣ n :=
        hcop.mul_dvd_of_dvd_of_dvd hpdvd hqdvd
      obtain ⟨k, hk⟩ := hpq_dvd
      have hdiv : n / p = q * k := by
        rw [hk, mul_assoc]
        exact Nat.mul_div_cancel_left _ hpprime.pos
      rw [hdiv]
      exact dvd_mul_right q k
    have hqterm : q ∣ n / q - 1 := hcond q hqprime hqdvd
    have hpos : 1 ≤ n / q :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hqdvd) hqprime.pos
    have heq : (∑ p ∈ n.primeFactors, n / p) - 1 =
        (n / q - 1) + ∑ p ∈ n.primeFactors.erase q, n / p := by
      rw [hsplit]
      omega
    rw [heq]
    exact dvd_add hqterm hrest
  have hprod : ∏ p ∈ n.primeFactors, p ∣
      (∑ p ∈ n.primeFactors, n / p) - 1 :=
    Finset.prod_primes_dvd _
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) hprime_dvd
  rw [Nat.prod_primeFactors_of_squarefree hsq] at hprod
  obtain ⟨p0, hp0prime, hp0dvd, hp0lt⟩ := hex
  have hp0mem : p0 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp0prime, hp0dvd, hn0⟩
  obtain ⟨k0, hk0⟩ := hp0dvd
  have hk0ge : 2 ≤ k0 := by
    rcases k0 with _ | _ | k0
    · simp at hk0
      omega
    · simp at hk0
      omega
    · omega
  have hterm : 2 ≤ n / p0 := by
    rw [hk0, Nat.mul_div_cancel_left _ hp0prime.pos]
    exact hk0ge
  have hSge : n / p0 ≤ ∑ p ∈ n.primeFactors, n / p :=
    Finset.single_le_sum (fun i _ => Nat.zero_le _) hp0mem
  have hSgt : 1 < ∑ p ∈ n.primeFactors, n / p := by omega
  obtain ⟨k, hk⟩ := hprod
  have hkpos : 0 < k := by
    rcases k with _ | k
    · simp at hk
      omega
    · omega
  have hnk : n ≤ n * k := Nat.le_mul_of_pos_right n hkpos
  have hSn : n < ∑ p ∈ n.primeFactors, n / p := by omega
  have hsum : (∑ p ∈ n.primeFactors, (1 : ℚ) / p) =
      ((∑ p ∈ n.primeFactors, n / p : ℕ) : ℚ) / n := by
    rw [Nat.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hpprime, hpdvd, -⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨k, hk⟩ := hpdvd
    have hk0' : k ≠ 0 := by
      rintro rfl
      simp at hk
      exact hn0 hk
    have hdiv : n / p = k := by
      rw [hk, Nat.mul_div_cancel_left _ hpprime.pos]
    rw [hdiv]
    rw [hk]
    push_cast
    field_simp
  rw [hsum]
  have hnQ : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [one_lt_div hnQ]
  exact_mod_cast hSn
