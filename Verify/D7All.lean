import Mathlib


theorem Conjectures.Collatz.SyracuseSevenClassSplit : (∀ n : ℕ, Odd n → (n % 32 = 7 → Odd ((3 * n + 1) / 2) ∧ Odd ((3 * ((3 * n + 1) / 2) + 1) / 2) ∧ 4 ∣ 3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1 ∧ ¬ 8 ∣ 3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) ∧ (n % 32 = 23 → Odd ((3 * n + 1) / 2) ∧ Odd ((3 * ((3 * n + 1) / 2) + 1) / 2) ∧ 8 ∣ 3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1 ∧ (3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 8 < n)) := by
  intro n _hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 32 * q + 7 := ⟨n / 32, by omega⟩
    subst hq
    have hA : (3 * (32 * q + 7) + 1) / 2 = 48 * q + 11 := by omega
    have hB : (3 * (48 * q + 11) + 1) / 2 = 72 * q + 17 := by omega
    rw [hA, hB]
    refine ⟨⟨24 * q + 5, by ring⟩, ⟨36 * q + 8, by ring⟩,
      ⟨54 * q + 13, by ring⟩, ?_⟩
    intro hdvd
    obtain ⟨s, hs⟩ := hdvd
    omega
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 32 * q + 23 := ⟨n / 32, by omega⟩
    subst hq
    have hA : (3 * (32 * q + 23) + 1) / 2 = 48 * q + 35 := by omega
    have hB : (3 * (48 * q + 35) + 1) / 2 = 72 * q + 53 := by omega
    rw [hA, hB]
    refine ⟨⟨24 * q + 17, by ring⟩, ⟨36 * q + 26, by ring⟩,
      ⟨27 * q + 20, by ring⟩, by omega⟩


theorem Conjectures.Collatz.SyracuseFiveStepSplit : (∀ n : ℕ, Odd n → (n % 128 = 127 → Odd ((3 * n + 1) / 2) ∧ Odd ((3 * ((3 * n + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) ∧ n < (3 * ((3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) ∧ (n % 128 = 31 → Odd ((3 * n + 1) / 2) ∧ Odd ((3 * ((3 * n + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) ∧ 4 ∣ 3 * ((3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) + 1 ∧ ¬ 8 ∣ 3 * ((3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) + 1)) := by
  intro n _hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 128 * q + 127 := ⟨n / 128, by omega⟩
    subst hq
    have hA : (3 * (128 * q + 127) + 1) / 2 = 192 * q + 191 := by
      rw [show 3 * (128 * q + 127) + 1 = 2 * (192 * q + 191) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (192 * q + 191) + 1) / 2 = 288 * q + 287 := by
      rw [show 3 * (192 * q + 191) + 1 = 2 * (288 * q + 287) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (288 * q + 287) + 1) / 2 = 432 * q + 431 := by
      rw [show 3 * (288 * q + 287) + 1 = 2 * (432 * q + 431) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (432 * q + 431) + 1) / 2 = 648 * q + 647 := by
      rw [show 3 * (432 * q + 431) + 1 = 2 * (648 * q + 647) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hE : (3 * (648 * q + 647) + 1) / 2 = 972 * q + 971 := by
      rw [show 3 * (648 * q + 647) + 1 = 2 * (972 * q + 971) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD, hE]
    exact ⟨⟨96 * q + 95, by ring⟩, ⟨144 * q + 143, by ring⟩,
      ⟨216 * q + 215, by ring⟩, ⟨324 * q + 323, by ring⟩,
      ⟨486 * q + 485, by ring⟩, by omega⟩
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 128 * q + 31 := ⟨n / 128, by omega⟩
    subst hq
    have hA : (3 * (128 * q + 31) + 1) / 2 = 192 * q + 47 := by
      rw [show 3 * (128 * q + 31) + 1 = 2 * (192 * q + 47) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (192 * q + 47) + 1) / 2 = 288 * q + 71 := by
      rw [show 3 * (192 * q + 47) + 1 = 2 * (288 * q + 71) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (288 * q + 71) + 1) / 2 = 432 * q + 107 := by
      rw [show 3 * (288 * q + 71) + 1 = 2 * (432 * q + 107) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (432 * q + 107) + 1) / 2 = 648 * q + 161 := by
      rw [show 3 * (432 * q + 107) + 1 = 2 * (648 * q + 161) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD]
    refine ⟨⟨96 * q + 23, by ring⟩, ⟨144 * q + 35, by ring⟩,
      ⟨216 * q + 53, by ring⟩, ⟨324 * q + 80, by ring⟩,
      ⟨486 * q + 121, by ring⟩, ?_⟩
    intro hdvd
    obtain ⟨s, hs⟩ := hdvd
    omega


theorem Conjectures.ArxivProblems.EvenBandTwentySevenDvdChoose : (∀ r k : ℕ, r % 18 = 10 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 27 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk2 _hklt hcop
  obtain ⟨m, hm⟩ : ∃ m, r = 18 * m + 10 := ⟨r / 18, by omega⟩
  have hpow : ∀ m : ℕ, ∃ t : ℕ, 262144 ^ m = 27 * t + 1 := by
    intro m
    induction m with
    | zero => exact ⟨0, by norm_num⟩
    | succ m ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨262144 * t + 9709, by rw [pow_succ', ht]; ring⟩
  obtain ⟨t, ht⟩ := hpow m
  have h27n : 27 ∣ 2 ^ r + 2 := by
    refine ⟨1024 * t + 38, ?_⟩
    have e : 2 ^ r = 1024 * 262144 ^ m := by
      rw [hm]
      rw [pow_add, pow_mul]
      norm_num
      ring
    rw [e, ht]
    ring
  have hcop27 : Nat.Coprime k 27 := hcop.coprime_dvd_right h27n
  have hid : k * Nat.choose (2 ^ r + 2) k =
      (2 ^ r + 2) * Nat.choose (2 ^ r + 1) (k - 1) := by
    have h := Nat.choose_mul (n := 2 ^ r + 2) (k := k) (s := 1) (by omega)
    simpa [Nat.choose_one_right, mul_comm] using h
  have h27dvd : 27 ∣ k * Nat.choose (2 ^ r + 2) k := by
    rw [hid]
    exact dvd_mul_of_dvd_left h27n _
  exact hcop27.symm.dvd_of_dvd_mul_left h27dvd


theorem Conjectures.OddPerfect.ThreeComponentWithThreeLargePrimeImpossible : (∀ p a b q c : ℕ, Nat.Prime p → p % 4 = 1 → a % 4 = 1 → 2 ≤ b → b % 2 = 0 → Nat.Prime q → 17 ≤ q → 2 ≤ c → c % 2 = 0 → (∑ i ∈ Finset.range (a + 1), p ^ i) * (∑ i ∈ Finset.range (b + 1), 3 ^ i) * (∑ i ∈ Finset.range (c + 1), q ^ i) ≠ 2 * p ^ a * 3 ^ b * q ^ c) := by
  intro p a b q c hp hp4 _ha4 _hb2 _hbeven _hq hq17 _hc2 _hceven heq
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    omega
  have key : ∀ x e m : ℕ, m + 1 ≤ x →
      m * (∑ i ∈ Finset.range (e + 1), x ^ i) ≤ (m + 1) * x ^ e := by
    intro x e m hm
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Finset.sum_range_succ]
      have h1 : (m + 1) * x ^ e ≤ x ^ (e + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ hm
      have hpos : 0 < x ^ e := pow_pos (by omega) e
      nlinarith [ih, h1, hpos]
  have h1 := key p a 4 hp5
  have h2 := key 3 b 2 (by norm_num)
  have h3 := key q c 16 hq17
  have hmul1 := Nat.mul_le_mul h1 h2
  have hmul := Nat.mul_le_mul hmul1 h3
  have hpos : 0 < p ^ a * 3 ^ b * q ^ c :=
    Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) a) (pow_pos (by norm_num) b))
      (pow_pos (by omega) c)
  nlinarith [hmul, heq, hpos]
