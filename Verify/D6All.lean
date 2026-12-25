import Mathlib


theorem Conjectures.Collatz.SyracuseFourStepResidues : (∀ n : ℕ, Odd n → (n % 32 = 31 → Odd ((3 * n + 1) / 2) ∧ Odd ((3 * ((3 * n + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) ∧ n < (3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) ∧ (n % 32 = 15 → Odd ((3 * n + 1) / 2) ∧ Odd ((3 * ((3 * n + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) ∧ 4 ∣ 3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1)) := by
  intro n _hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 32 * q + 31 := ⟨n / 32, by omega⟩
    subst hq
    have hA : (3 * (32 * q + 31) + 1) / 2 = 48 * q + 47 := by omega
    have hB : (3 * (48 * q + 47) + 1) / 2 = 72 * q + 71 := by omega
    have hC : (3 * (72 * q + 71) + 1) / 2 = 108 * q + 107 := by omega
    have hD : (3 * (108 * q + 107) + 1) / 2 = 162 * q + 161 := by omega
    rw [hA, hB, hC, hD]
    exact ⟨⟨24 * q + 23, by ring⟩, ⟨36 * q + 35, by ring⟩,
      ⟨54 * q + 53, by ring⟩, ⟨81 * q + 80, by ring⟩, by omega⟩
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 32 * q + 15 := ⟨n / 32, by omega⟩
    subst hq
    have hA : (3 * (32 * q + 15) + 1) / 2 = 48 * q + 23 := by omega
    have hB : (3 * (48 * q + 23) + 1) / 2 = 72 * q + 35 := by omega
    have hC : (3 * (72 * q + 35) + 1) / 2 = 108 * q + 53 := by omega
    rw [hA, hB, hC]
    exact ⟨⟨24 * q + 11, by ring⟩, ⟨36 * q + 17, by ring⟩,
      ⟨54 * q + 26, by ring⟩, ⟨81 * q + 40, by ring⟩⟩


theorem Conjectures.OddPerfect.ThreeComponentNoThreeImpossible : (∀ p a q b r c : ℕ, Nat.Prime p → p % 4 = 1 → a % 4 = 1 → Nat.Prime q → 5 ≤ q → 2 ≤ b → b % 2 = 0 → Nat.Prime r → 5 ≤ r → 2 ≤ c → c % 2 = 0 → (∑ i ∈ Finset.range (a + 1), p ^ i) * (∑ i ∈ Finset.range (b + 1), q ^ i) * (∑ i ∈ Finset.range (c + 1), r ^ i) ≠ 2 * p ^ a * q ^ b * r ^ c) := by
  intro p a q b r c hp hp4 _ha4 _hq hq5 _hb2 _hbeven _hr hr5 _hc2 _hceven heq
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    omega
  have key : ∀ x e : ℕ, 5 ≤ x → 4 * (∑ i ∈ Finset.range (e + 1), x ^ i) ≤ 5 * x ^ e := by
    intro x e hx
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Finset.sum_range_succ]
      have h1 : 5 * x ^ e ≤ x ^ (e + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ hx
      nlinarith [ih, h1, pow_pos (show 0 < x by omega) e]
  have hmul1 := Nat.mul_le_mul (key p a hp5) (key q b hq5)
  have hmul := Nat.mul_le_mul hmul1 (key r c hr5)
  have hpos : 0 < p ^ a * q ^ b * r ^ c :=
    Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) a) (pow_pos (by omega) b))
      (pow_pos (by omega) c)
  nlinarith [hmul, heq, hpos]


theorem Conjectures.ArxivProblems.EvenBandNineDvdChoose : (∀ r k : ℕ, r % 6 = 4 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 9 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk2 _hklt hcop
  obtain ⟨m, hm⟩ : ∃ m, r = 6 * m + 4 := ⟨r / 6, by omega⟩
  have hpow : ∀ m : ℕ, ∃ t : ℕ, 64 ^ m = 9 * t + 1 := by
    intro m
    induction m with
    | zero => exact ⟨0, by norm_num⟩
    | succ m ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨64 * t + 7, by rw [pow_succ', ht]; ring⟩
  obtain ⟨t, ht⟩ := hpow m
  have h9n : 9 ∣ 2 ^ r + 2 := by
    refine ⟨16 * t + 2, ?_⟩
    have e : 2 ^ r = 16 * 64 ^ m := by
      rw [hm]
      rw [pow_add, pow_mul]
      norm_num
      ring
    rw [e, ht]
    ring
  have hcop9 : Nat.Coprime k 9 := hcop.coprime_dvd_right h9n
  have hid : k * Nat.choose (2 ^ r + 2) k =
      (2 ^ r + 2) * Nat.choose (2 ^ r + 1) (k - 1) := by
    have h := Nat.choose_mul (n := 2 ^ r + 2) (k := k) (s := 1) (by omega)
    simpa [Nat.choose_one_right, mul_comm] using h
  have h9dvd : 9 ∣ k * Nat.choose (2 ^ r + 2) k := by
    rw [hid]
    exact dvd_mul_of_dvd_left h9n _
  exact hcop9.symm.dvd_of_dvd_mul_left h9dvd
