import Mathlib

theorem Conjectures.Collatz.SyracuseThreeStepResidues : (∀ n : ℕ, Odd n → (n % 16 = 15 → Odd ((3 * n + 1) / 2) ∧ Odd ((3 * ((3 * n + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2)) ∧ (n % 16 = 7 → Odd ((3 * n + 1) / 2) ∧ Odd ((3 * ((3 * n + 1) / 2) + 1) / 2) ∧ 4 ∣ 3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) ∧ (n % 16 = 3 → Odd ((3 * n + 1) / 2) ∧ 8 ∣ 3 * ((3 * n + 1) / 2) + 1 ∧ (3 * ((3 * n + 1) / 2) + 1) / 8 < n)) := by
  intro n _
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 16 * q + 15 := ⟨n / 16, by omega⟩
    subst hq
    have hA : (3 * (16 * q + 15) + 1) / 2 = 24 * q + 23 := by omega
    have hB : (3 * (24 * q + 23) + 1) / 2 = 36 * q + 35 := by omega
    have hC : (3 * (36 * q + 35) + 1) / 2 = 54 * q + 53 := by omega
    rw [hA, hB, hC]
    exact ⟨⟨12 * q + 11, by ring⟩, ⟨18 * q + 17, by ring⟩, ⟨27 * q + 26, by ring⟩⟩
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 16 * q + 7 := ⟨n / 16, by omega⟩
    subst hq
    have hA : (3 * (16 * q + 7) + 1) / 2 = 24 * q + 11 := by omega
    have hB : (3 * (24 * q + 11) + 1) / 2 = 36 * q + 17 := by omega
    rw [hA, hB]
    exact ⟨⟨12 * q + 5, by ring⟩, ⟨18 * q + 8, by ring⟩, ⟨27 * q + 13, by ring⟩⟩
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 16 * q + 3 := ⟨n / 16, by omega⟩
    subst hq
    have hA : (3 * (16 * q + 3) + 1) / 2 = 24 * q + 5 := by omega
    rw [hA]
    refine ⟨⟨12 * q + 2, by ring⟩, ⟨9 * q + 2, by ring⟩, by omega⟩

theorem Conjectures.OddPerfect.NonEulerComponentOddAbundancy : (∀ p a : ℕ, Nat.Prime p → p % 2 = 1 → 2 ≤ a → a % 2 = 0 → Odd (∑ i ∈ Finset.range (a + 1), p ^ i) ∧ 2 * (∑ i ∈ Finset.range (a + 1), p ^ i) ≤ 3 * p ^ a ∧ p ^ a < ∑ i ∈ Finset.range (a + 1), p ^ i) := by
  intro p a hp hp2 ha2 haeven
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hparity : ∀ a : ℕ, (∑ i ∈ Finset.range (a + 1), p ^ i) % 2 = (a + 1) % 2 := by
    intro a
    induction a with
    | zero => simp [hp2]
    | succ a ih =>
      rw [Finset.sum_range_succ, Nat.add_mod, ih]
      have hpow : p ^ (a + 1) % 2 = 1 := by
        rw [Nat.pow_mod, hp2]
        simp
      rw [hpow]
      omega
  have hodd : Odd (∑ i ∈ Finset.range (a + 1), p ^ i) := by
    rw [Nat.odd_iff, hparity a]
    omega
  have key : ∀ a : ℕ, 2 * (∑ i ∈ Finset.range (a + 1), p ^ i) ≤ 3 * p ^ a := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Finset.sum_range_succ]
      have h1 : 3 * p ^ a ≤ p ^ (a + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ hp3
      nlinarith [ih, h1, pow_pos (show 0 < p by omega) a]
  refine ⟨hodd, key a, ?_⟩
  rw [Finset.sum_range_succ]
  have hmem : 0 ∈ Finset.range a := Finset.mem_range.mpr (by omega)
  have hle : p ^ 0 ≤ ∑ i ∈ Finset.range a, p ^ i :=
    Finset.single_le_sum (fun i _ => Nat.zero_le _) hmem
  simp at hle
  omega

theorem Conjectures.ArxivProblems.EvenBandNonsharpSixteenDvd : (∀ r k : ℕ, 4 ≤ r → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → k ≠ 2 ^ (r - 2) + 1 → k ≠ 3 * 2 ^ (r - 2) + 1 → 16 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk2 hklt hcop hk1 hk2ne
  have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega]
    rw [pow_succ']
  have h4r : 2 ^ r = 4 * 2 ^ (r - 2) := by
    conv_lhs => rw [show r = (r - 2) + 2 by omega]
    rw [pow_add]
    norm_num
    ring
  have hcop16 : ∀ t : ℕ, Odd t → Nat.Coprime 16 t := by
    intro t ht
    obtain ⟨x, hx⟩ := ht
    have hmod : t % 16 = 1 ∨ t % 16 = 3 ∨ t % 16 = 5 ∨ t % 16 = 7 ∨
        t % 16 = 9 ∨ t % 16 = 11 ∨ t % 16 = 13 ∨ t % 16 = 15 := by omega
    unfold Nat.Coprime
    rw [Nat.gcd_rec]
    rcases hmod with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  have hkodd : Odd k := by
    apply Nat.not_even_iff_odd.mp
    intro hEven
    obtain ⟨x, hx⟩ := hEven
    have h2k : 2 ∣ k := ⟨x, by omega⟩
    have h2N : 2 ∣ 2 ^ r + 2 := ⟨2 ^ (r - 1) + 1, by omega⟩
    have hdvd := Nat.dvd_gcd h2k h2N
    rw [hcop] at hdvd
    norm_num at hdvd
  have hodd16 : ∀ t : ℕ, Odd t → 0 < t → t < 2 ^ r → 16 ∣ Nat.choose (2 ^ r) t := by
    intro t htodd htpos htlt
    have hid : t * Nat.choose (2 ^ r) t = 2 ^ r * Nat.choose (2 ^ r - 1) (t - 1) := by
      have h := Nat.choose_mul (n := 2 ^ r) (k := t) (s := 1) htpos
      simpa [Nat.choose_one_right, mul_comm] using h
    have h16r : 16 ∣ 2 ^ r := by
      refine ⟨2 ^ (r - 4), ?_⟩
      conv_lhs => rw [show r = 4 + (r - 4) by omega]
      rw [pow_add]
      norm_num
      ring
    have h16dvd : 16 ∣ t * Nat.choose (2 ^ r) t := by
      rw [hid]
      exact dvd_mul_of_dvd_left h16r _
    exact (hcop16 t htodd).dvd_of_dvd_mul_left h16dvd
  obtain ⟨j, hj⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  subst hj
  have hjodd : Odd j := by
    obtain ⟨x, hx⟩ := hkodd
    exact ⟨x - 1, by omega⟩
  have hjpos : 0 < j := by
    obtain ⟨x, hx⟩ := hjodd
    omega
  have hpascal : Nat.choose (2 ^ r + 2) (j + 2) =
      Nat.choose (2 ^ r) j + 2 * Nat.choose (2 ^ r) (j + 1) + Nat.choose (2 ^ r) (j + 2) := by
    have e1 := Nat.choose_succ_succ (2 ^ r + 1) (j + 1)
    have e2 := Nat.choose_succ_succ (2 ^ r) j
    have e3 := Nat.choose_succ_succ (2 ^ r) (j + 1)
    linear_combination e1 + e2 + e3
  have hmid8 : 8 ∣ Nat.choose (2 ^ r) (j + 1) := by
    have hne : j + 1 ≠ 2 ^ (r - 1) := by
      intro hEq
      have hkN : (j + 2) ∣ 2 ^ r + 2 := ⟨2, by omega⟩
      have hdvd := Nat.dvd_gcd (dvd_refl (j + 2)) hkN
      rw [hcop] at hdvd
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have hexcl1 : j + 1 ≠ 2 ^ (r - 2) := by
      intro hEq
      apply hk1
      omega
    have hexcl2 : j + 1 ≠ 3 * 2 ^ (r - 2) := by
      intro hEq
      apply hk2ne
      omega
    obtain ⟨s, u, huodd, hju⟩ := Nat.exists_eq_two_pow_mul_odd (show j + 1 ≠ 0 by omega)
    have hspos : 1 ≤ s := by
      by_contra hs
      have hs0 : s = 0 := by omega
      subst hs0
      simp at hju
      obtain ⟨x, hx⟩ := hjodd
      obtain ⟨y, hy⟩ := huodd
      omega
    have hslt : s < r := by
      by_contra hs
      have hs' : r ≤ s := le_of_not_gt hs
      have hle1 : 2 ^ r ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs'
      have hle2 : 2 ^ s ≤ j + 1 := by
        rw [hju]
        obtain ⟨x, hx⟩ := huodd
        calc 2 ^ s = 2 ^ s * 1 := by ring
          _ ≤ 2 ^ s * u := Nat.mul_le_mul_left _ (by omega)
      omega
    have hsle : s ≤ r - 3 := by
      by_contra hs
      have hscases : s = r - 2 ∨ s = r - 1 := by omega
      rcases hscases with hseq | hseq
      · subst hseq
        rw [hju] at hexcl1 hexcl2
        have hA : 0 < 2 ^ (r - 2) := by positivity
        have hu13 : u = 1 ∨ u = 3 := by
          obtain ⟨y, hy⟩ := huodd
          have hmul : 2 ^ (r - 2) * u < 4 * 2 ^ (r - 2) := by omega
          have hu4 : u < 4 := by
            by_contra hu
            have hu' : 4 ≤ u := le_of_not_gt hu
            have := Nat.mul_le_mul_left (2 ^ (r - 2)) hu'
            omega
          omega
        rcases hu13 with hu | hu
        · apply hexcl1
          rw [hu, mul_one]
        · apply hexcl2
          rw [hu]
          ring
      · subst hseq
        rw [hju] at hne
        apply hne
        obtain ⟨y, hy⟩ := huodd
        have hA : 0 < 2 ^ (r - 1) := by positivity
        have hu1 : u = 1 := by
          by_contra hu
          have hu3 : 3 ≤ u := by omega
          have hmul := Nat.mul_le_mul_left (2 ^ (r - 1)) hu3
          omega
        rw [hu1, mul_one]
    have hid : (j + 1) * Nat.choose (2 ^ r) (j + 1) =
        2 ^ r * Nat.choose (2 ^ r - 1) j := by
      have h := Nat.choose_mul (n := 2 ^ r) (k := j + 1) (s := 1) (by omega)
      simpa [Nat.choose_one_right, mul_comm] using h
    have hpow : 2 ^ r = 2 ^ s * 2 ^ (r - s) := by
      rw [← pow_add]
      congr 1
      omega
    have hid3 : u * Nat.choose (2 ^ r) (j + 1) =
        2 ^ (r - s) * Nat.choose (2 ^ r - 1) j := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : (0 : ℕ) < 2 ^ s)
      calc 2 ^ s * (u * Nat.choose (2 ^ r) (j + 1)) =
            (j + 1) * Nat.choose (2 ^ r) (j + 1) := by
            rw [hju]
            ring
        _ = 2 ^ r * Nat.choose (2 ^ r - 1) j := hid
        _ = 2 ^ s * (2 ^ (r - s) * Nat.choose (2 ^ r - 1) j) := by
            rw [hpow]
            ring
    have h8pow : 8 ∣ 2 ^ (r - s) := by
      refine ⟨2 ^ (r - s - 3), ?_⟩
      conv_lhs => rw [show r - s = 3 + (r - s - 3) by omega]
      rw [pow_add]
      norm_num
      ring
    have h8dvd : 8 ∣ u * Nat.choose (2 ^ r) (j + 1) := by
      rw [hid3]
      exact dvd_mul_of_dvd_left h8pow _
    have hcop8u : Nat.Coprime 8 u := by
      have h := hcop16 u huodd
      exact Nat.Coprime.coprime_dvd_left (by norm_num) h
    exact hcop8u.dvd_of_dvd_mul_left h8dvd
  rw [hpascal]
  apply dvd_add _ (hodd16 (j + 2) (by obtain ⟨x, hx⟩ := hjodd; exact ⟨x + 1, by omega⟩) (by omega) hklt)
  apply dvd_add (hodd16 j hjodd hjpos (by omega))
  obtain ⟨c, hc⟩ := hmid8
  exact ⟨c, by omega⟩

