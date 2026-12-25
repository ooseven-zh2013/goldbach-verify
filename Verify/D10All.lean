import Mathlib

theorem Conjectures.Collatz.SyracuseOneHundredFiveClassSplit : (∀ n : ℕ, Odd n → (n % 256 = 105 → Odd ((3 * n + 1) / 4) ∧ Odd ((3 * ((3 * n + 1) / 4) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) + 1) / 2) ∧ 8 ∣ 3 * ((3 * ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) + 1) / 2) + 1 ∧ ((3 * ((3 * ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 8) < n) ∧ (n % 256 = 233 → Odd ((3 * n + 1) / 4) ∧ Odd ((3 * ((3 * n + 1) / 4) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 4) ∧ n < ((3 * ((3 * ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 4))) := by
  intro n _hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 105 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 105) + 1) / 4 = 192 * q + 79 := by
      rw [show 3 * (256 * q + 105) + 1 = 4 * (192 * q + 79) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (192 * q + 79) + 1) / 2 = 288 * q + 119 := by
      rw [show 3 * (192 * q + 79) + 1 = 2 * (288 * q + 119) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (288 * q + 119) + 1) / 2 = 432 * q + 179 := by
      rw [show 3 * (288 * q + 119) + 1 = 2 * (432 * q + 179) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (432 * q + 179) + 1) / 2 = 648 * q + 269 := by
      rw [show 3 * (432 * q + 179) + 1 = 2 * (648 * q + 269) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD]
    refine ⟨⟨96 * q + 39, by ring⟩, ⟨144 * q + 59, by ring⟩, ⟨216 * q + 89, by ring⟩, ⟨324 * q + 134, by ring⟩, ⟨243 * q + 101, by ring⟩, ?_⟩
    rw [show 3 * (648 * q + 269) + 1 = 8 * (243 * q + 101) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    omega
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 233 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 233) + 1) / 4 = 192 * q + 175 := by
      rw [show 3 * (256 * q + 233) + 1 = 4 * (192 * q + 175) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (192 * q + 175) + 1) / 2 = 288 * q + 263 := by
      rw [show 3 * (192 * q + 175) + 1 = 2 * (288 * q + 263) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (288 * q + 263) + 1) / 2 = 432 * q + 395 := by
      rw [show 3 * (288 * q + 263) + 1 = 2 * (432 * q + 395) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (432 * q + 395) + 1) / 2 = 648 * q + 593 := by
      rw [show 3 * (432 * q + 395) + 1 = 2 * (648 * q + 593) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hE : (3 * (648 * q + 593) + 1) / 4 = 486 * q + 445 := by
      rw [show 3 * (648 * q + 593) + 1 = 4 * (486 * q + 445) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD, hE]
    exact ⟨⟨96 * q + 87, by ring⟩, ⟨144 * q + 131, by ring⟩, ⟨216 * q + 197, by ring⟩, ⟨324 * q + 296, by ring⟩, ⟨243 * q + 222, by ring⟩, by omega⟩

theorem Conjectures.Collatz.SyracuseFifteenClassSplit : (∀ n : ℕ, Odd n → (n % 256 = 15 → Odd ((3 * n + 1) / 2) ∧ Odd ((3 * ((3 * n + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) ∧ 32 ∣ 3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1 ∧ ((3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 32) < n) ∧ (n % 256 = 143 → Odd ((3 * n + 1) / 2) ∧ Odd ((3 * ((3 * n + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 16) ∧ ((3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 16) < n)) := by
  intro n _hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 15 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 15) + 1) / 2 = 384 * q + 23 := by
      rw [show 3 * (256 * q + 15) + 1 = 2 * (384 * q + 23) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (384 * q + 23) + 1) / 2 = 576 * q + 35 := by
      rw [show 3 * (384 * q + 23) + 1 = 2 * (576 * q + 35) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (576 * q + 35) + 1) / 2 = 864 * q + 53 := by
      rw [show 3 * (576 * q + 35) + 1 = 2 * (864 * q + 53) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC]
    refine ⟨⟨192 * q + 11, by ring⟩, ⟨288 * q + 17, by ring⟩, ⟨432 * q + 26, by ring⟩, ⟨81 * q + 5, by ring⟩, ?_⟩
    rw [show 3 * (864 * q + 53) + 1 = 32 * (81 * q + 5) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    omega
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 143 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 143) + 1) / 2 = 384 * q + 215 := by
      rw [show 3 * (256 * q + 143) + 1 = 2 * (384 * q + 215) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (384 * q + 215) + 1) / 2 = 576 * q + 323 := by
      rw [show 3 * (384 * q + 215) + 1 = 2 * (576 * q + 323) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (576 * q + 323) + 1) / 2 = 864 * q + 485 := by
      rw [show 3 * (576 * q + 323) + 1 = 2 * (864 * q + 485) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (864 * q + 485) + 1) / 16 = 162 * q + 91 := by
      rw [show 3 * (864 * q + 485) + 1 = 16 * (162 * q + 91) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD]
    exact ⟨⟨192 * q + 107, by ring⟩, ⟨288 * q + 161, by ring⟩, ⟨432 * q + 242, by ring⟩, ⟨81 * q + 45, by ring⟩, by omega⟩

theorem Conjectures.ArxivProblems.EvenBandSevenHundredTwentyNineDvdChoose : (∀ r k : ℕ, r % 486 = 244 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 729 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk2 _hklt hcop
  obtain ⟨m, hm⟩ : ∃ m, r = 486 * m + 244 := ⟨r / 486, by omega⟩
  have h729n : 729 ∣ 2 ^ r + 2 := by
    have hcast : ((2 ^ r + 2 : ℕ) : ZMod 729) = 0 := by
      push_cast
      rw [hm, pow_add, pow_mul]
      have h1 : (2 : ZMod 729) ^ 486 = 1 := by decide
      have h2 : (2 : ZMod 729) ^ 244 = -2 := by decide
      rw [h1, h2]
      simp
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hcop729 : Nat.Coprime k 729 := hcop.coprime_dvd_right h729n
  have hid : k * Nat.choose (2 ^ r + 2) k =
      (2 ^ r + 2) * Nat.choose (2 ^ r + 1) (k - 1) := by
    have h := Nat.choose_mul (n := 2 ^ r + 2) (k := k) (s := 1) (by omega)
    simpa [Nat.choose_one_right, mul_comm] using h
  have h729dvd : 729 ∣ k * Nat.choose (2 ^ r + 2) k := by
    rw [hid]
    exact dvd_mul_of_dvd_left h729n _
  exact hcop729.symm.dvd_of_dvd_mul_left h729dvd

namespace D10OddAux11

lemma abundancy_key : ∀ x e m : ℕ, m + 1 ≤ x →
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

lemma sigma_three_zmod3 : ∀ e : ℕ,
    (∑ i ∈ Finset.range (e + 1), (3 : ZMod 3) ^ i) = 1 := by
  intro e
  have h3 : (3 : ZMod 3) = 0 := by decide
  rw [h3]
  simp

lemma sigma_eleven_zmod3 : ∀ e : ℕ, e % 2 = 0 →
    (∑ i ∈ Finset.range (e + 1), (11 : ZMod 3) ^ i) = 1 := by
  intro e he
  obtain ⟨k, hk⟩ : ∃ k, e = 2 * k := ⟨e / 2, by omega⟩
  subst hk
  have h := geom_sum_mul (11 : ZMod 3) (2 * k + 1)
  have h11 : (11 : ZMod 3) = 2 := by decide
  rw [h11] at h
  have hpow : (2 : ZMod 3) ^ (2 * k + 1) = 2 := by
    rw [pow_add, pow_mul]
    have h4 : ((2 : ZMod 3) ^ 2) = 1 := by decide
    rw [h4]
    simp
  rw [hpow] at h
  have h2 : (∑ i ∈ Finset.range (2 * k + 1), (2 : ZMod 3) ^ i) * (2 - 1) = 1 := by
    rw [h]
    decide
  rw [h11]
  have h21 : ((2 : ZMod 3) - 1) = 1 := by decide
  rw [h21] at h2
  simpa using h2

end D10OddAux11

theorem Conjectures.OddPerfect.ThreeComponentWithThreeElevenImpossible : (∀ p a b c : ℕ, Nat.Prime p → p % 4 = 1 → a % 4 = 1 → 2 ≤ b → b % 2 = 0 → 2 ≤ c → c % 2 = 0 → (∑ i ∈ Finset.range (a + 1), p ^ i) * (∑ i ∈ Finset.range (b + 1), 3 ^ i) * (∑ i ∈ Finset.range (c + 1), 11 ^ i) ≠ 2 * p ^ a * 3 ^ b * 11 ^ c) := by
  intro p a b c hp hp4 ha4 hb2 hbeven hc2 hceven heq
  by_cases hp13 : 13 ≤ p
  · have h1 := D10OddAux11.abundancy_key p a 12 hp13
    have h2 := D10OddAux11.abundancy_key 3 b 2 (by norm_num)
    have h3 := D10OddAux11.abundancy_key 11 c 10 (by norm_num)
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    have hpos : 0 < p ^ a * 3 ^ b * 11 ^ c :=
      Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) a) (pow_pos (by norm_num) b))
        (pow_pos (by norm_num) c)
    nlinarith [hmul, heq, hpos]
  · have hp5 : p = 5 := by
      have hp2 : 2 ≤ p := hp.two_le
      have hp9 : p ≠ 9 := by
        intro h
        subst h
        norm_num at hp
      omega
    subst hp5
    have h9dvd : 9 ∣ (∑ i ∈ Finset.range (a + 1), 5 ^ i) *
        ((∑ i ∈ Finset.range (b + 1), 3 ^ i) *
          (∑ i ∈ Finset.range (c + 1), 11 ^ i)) := by
      have h9dvd' : 9 ∣ (∑ i ∈ Finset.range (a + 1), 5 ^ i) *
          (∑ i ∈ Finset.range (b + 1), 3 ^ i) *
          (∑ i ∈ Finset.range (c + 1), 11 ^ i) := by
        rw [heq]
        obtain ⟨b', hb'⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
        rw [hb']
        refine ⟨2 * 5 ^ a * 3 ^ b' * 11 ^ c, ?_⟩
        rw [pow_add]
        ring
      rwa [mul_assoc] at h9dvd'
    have hnot3 : ¬ 3 ∣ (∑ i ∈ Finset.range (b + 1), 3 ^ i) *
        (∑ i ∈ Finset.range (c + 1), 11 ^ i) := by
      intro hd
      rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 3)).mp hd with h | h
      · have hcast : (((∑ i ∈ Finset.range (b + 1), 3 ^ i) : ℕ) : ZMod 3) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr h
        push_cast at hcast
        rw [D10OddAux11.sigma_three_zmod3 b] at hcast
        exact one_ne_zero hcast
      · have hcast : (((∑ i ∈ Finset.range (c + 1), 11 ^ i) : ℕ) : ZMod 3) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr h
        push_cast at hcast
        rw [D10OddAux11.sigma_eleven_zmod3 c hceven] at hcast
        exact one_ne_zero hcast
    have hcop : Nat.Coprime 9 ((∑ i ∈ Finset.range (b + 1), 3 ^ i) *
        (∑ i ∈ Finset.range (c + 1), 11 ^ i)) := by
      have h3cop : Nat.Coprime 3 ((∑ i ∈ Finset.range (b + 1), 3 ^ i) *
          (∑ i ∈ Finset.range (c + 1), 11 ^ i)) :=
        (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 3)).mpr hnot3
      have hpow := Nat.Coprime.pow_left 2 h3cop
      simpa using hpow
    have h9sigma5 : 9 ∣ ∑ i ∈ Finset.range (a + 1), 5 ^ i :=
      hcop.dvd_of_dvd_mul_right h9dvd
    have hpow9 : (5 : ZMod 9) ^ (a + 1) = 1 := by
      have hgeom := geom_sum_mul (5 : ZMod 9) (a + 1)
      have hS : (∑ i ∈ Finset.range (a + 1), (5 : ZMod 9) ^ i) = 0 := by
        have hcast : (((∑ i ∈ Finset.range (a + 1), 5 ^ i) : ℕ) : ZMod 9) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr h9sigma5
        push_cast at hcast
        exact hcast
      rw [hS] at hgeom
      simp at hgeom
      exact sub_eq_zero.mp hgeom.symm
    obtain ⟨k, hk⟩ : ∃ k, a = 4 * k + 1 := ⟨a / 4, by omega⟩
    have ht : 3 ∣ 2 * k + 1 := by
      have h7pow : (7 : ZMod 9) ^ (2 * k + 1) = 1 := by
        have h := hpow9
        rw [hk] at h
        have e : 4 * k + 1 + 1 = 2 * (2 * k + 1) := by ring
        rw [e, pow_mul] at h
        have h25 : (5 : ZMod 9) ^ 2 = 7 := by decide
        rw [h25] at h
        exact h
      have hmod : (2 * k + 1) % 3 = 0 := by
        rcases (by omega : (2 * k + 1) % 3 = 0 ∨ (2 * k + 1) % 3 = 1 ∨
            (2 * k + 1) % 3 = 2) with h0 | h1 | h2
        · exact h0
        · obtain ⟨s, hs⟩ : ∃ s, 2 * k + 1 = 3 * s + 1 :=
            ⟨(2 * k + 1) / 3, by omega⟩
          rw [hs, pow_add, pow_mul] at h7pow
          have h73 : (7 : ZMod 9) ^ 3 = 1 := by decide
          rw [h73] at h7pow
          simp at h7pow
          exact absurd h7pow (by decide)
        · obtain ⟨s, hs⟩ : ∃ s, 2 * k + 1 = 3 * s + 2 :=
            ⟨(2 * k + 1) / 3, by omega⟩
          rw [hs, pow_add, pow_mul] at h7pow
          have h73 : (7 : ZMod 9) ^ 3 = 1 := by decide
          rw [h73] at h7pow
          simp at h7pow
          exact absurd h7pow (by decide)
      exact Nat.dvd_of_mod_eq_zero hmod
    obtain ⟨s, hs⟩ := ht
    have hsigma7 : (∑ i ∈ Finset.range (a + 1), (5 : ZMod 7) ^ i) = 0 := by
      have hgeom := geom_sum_mul (5 : ZMod 7) (a + 1)
      have hpow7 : (5 : ZMod 7) ^ (a + 1) = 1 := by
        have e : a + 1 = 6 * s := by omega
        rw [e, pow_mul]
        have h56 : (5 : ZMod 7) ^ 6 = 1 := by decide
        rw [h56]
        simp
      rw [hpow7] at hgeom
      have hS4 : (∑ i ∈ Finset.range (a + 1), (5 : ZMod 7) ^ i) * 4 = 0 := by
        have h := hgeom
        simp at h
        exact h
      have heqS : (∑ i ∈ Finset.range (a + 1), (5 : ZMod 7) ^ i) =
          2 * ((∑ i ∈ Finset.range (a + 1), (5 : ZMod 7) ^ i) * 4) := by
        have h8 : (8 : ZMod 7) = 1 := by decide
        calc (∑ i ∈ Finset.range (a + 1), (5 : ZMod 7) ^ i)
            = (∑ i ∈ Finset.range (a + 1), (5 : ZMod 7) ^ i) * 1 := by ring
          _ = (∑ i ∈ Finset.range (a + 1), (5 : ZMod 7) ^ i) * 8 := by rw [h8]
          _ = 2 * ((∑ i ∈ Finset.range (a + 1), (5 : ZMod 7) ^ i) * 4) := by ring
      rw [heqS, hS4]
      simp
    have hcast7 := congrArg (fun m : ℕ => (m : ZMod 7)) heq
    push_cast at hcast7
    rw [hsigma7] at hcast7
    simp at hcast7
    have hnot7 : ¬ 7 ∣ 2 * 5 ^ a * 3 ^ b * 11 ^ c := by
      intro hd
      rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 7)).mp hd with hd | hd
      · rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 7)).mp hd with hd | hd
        · rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 7)).mp hd with hd | hd
          · norm_num at hd
          · have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 7) hd
            norm_num at this
        · have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 7) hd
          norm_num at this
      · have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 7) hd
        norm_num at this
    apply hnot7
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    exact hcast7.symm

namespace D10OddAux13

lemma abundancy_key : ∀ x e m : ℕ, m + 1 ≤ x →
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

lemma four_pow_zmod5 : ∀ k : ℕ, (4 : ZMod 5) ^ k = 1 ∨ (4 : ZMod 5) ^ k = 4 := by
  intro k
  induction k with
  | zero => exact Or.inl (by simp)
  | succ k ih =>
    rw [pow_succ]
    rcases ih with h | h <;> rw [h]
    · exact Or.inr (by decide)
    · exact Or.inl (by decide)

lemma sigma_zmod5_ne_zero : ∀ x e : ℕ, (x : ZMod 5) ^ (e + 1) ≠ 1 →
    (∑ i ∈ Finset.range (e + 1), (x : ZMod 5) ^ i) ≠ 0 := by
  intro x e hx hS
  have h := geom_sum_mul (x : ZMod 5) (e + 1)
  rw [hS] at h
  simp at h
  exact hx (sub_eq_zero.mp h.symm)

lemma pow_three_even_add_one_ne_one : ∀ e : ℕ, e % 2 = 0 →
    (3 : ZMod 5) ^ (e + 1) ≠ 1 := by
  intro e he
  obtain ⟨k, hk⟩ : ∃ k, e = 2 * k := ⟨e / 2, by omega⟩
  subst hk
  have hexp : 2 * k + 1 = 2 * k + 1 := rfl
  rw [pow_add, pow_mul]
  have h9 : ((3 : ZMod 5) ^ 2) = 4 := by decide
  rw [h9]
  rcases four_pow_zmod5 k with h | h <;> rw [h] <;> decide

lemma pow_seven_even_add_one_ne_one : ∀ e : ℕ, e % 2 = 0 →
    (7 : ZMod 5) ^ (e + 1) ≠ 1 := by
  intro e he
  obtain ⟨k, hk⟩ : ∃ k, e = 2 * k := ⟨e / 2, by omega⟩
  subst hk
  have h7 : (7 : ZMod 5) = 2 := by decide
  rw [h7, pow_add, pow_mul]
  have h4 : ((2 : ZMod 5) ^ 2) = 4 := by decide
  rw [h4]
  rcases four_pow_zmod5 k with h | h <;> rw [h] <;> decide

lemma pow_thirteen_mod_four_ne_one : ∀ e : ℕ, e % 4 = 1 →
    (13 : ZMod 5) ^ (e + 1) ≠ 1 := by
  intro e he
  obtain ⟨k, hk⟩ : ∃ k, e = 4 * k + 1 := ⟨e / 4, by omega⟩
  subst hk
  have h13 : (13 : ZMod 5) = 3 := by decide
  have hexp : 4 * k + 1 + 1 = 4 * k + 2 := by ring
  rw [h13, hexp, pow_add, pow_mul]
  have h81 : ((3 : ZMod 5) ^ 4) = 1 := by decide
  rw [h81]
  simp
  decide

lemma sigma_five_zmod5 : ∀ e : ℕ,
    (∑ i ∈ Finset.range (e + 1), (5 : ZMod 5) ^ i) = 1 := by
  intro e
  have h := geom_sum_mul (5 : ZMod 5) (e + 1)
  have h5 : (5 : ZMod 5) = 0 := by decide
  rw [h5] at h
  have h2 : -(∑ i ∈ Finset.range (e + 1), (0 : ZMod 5) ^ i) = -1 := by
    simpa using h
  rw [h5]
  exact neg_injective h2

end D10OddAux13

theorem Conjectures.OddPerfect.ThreeComponentWithThreeThirteenImpossible : (∀ p a b c : ℕ, Nat.Prime p → p % 4 = 1 → p ≠ 13 → a % 4 = 1 → 2 ≤ b → b % 2 = 0 → 2 ≤ c → c % 2 = 0 → (∑ i ∈ Finset.range (a + 1), p ^ i) * (∑ i ∈ Finset.range (b + 1), 3 ^ i) * (∑ i ∈ Finset.range (c + 1), 13 ^ i) ≠ 2 * p ^ a * 3 ^ b * 13 ^ c) := by
  intro p a b c hp hp4 hpne ha4 hb2 hbeven hc2 hceven heq
  have h5z : (5 : ZMod 5) = 0 := by decide
  by_cases hp17 : 17 ≤ p
  · have h1 := D10OddAux13.abundancy_key p a 16 hp17
    have h2 := D10OddAux13.abundancy_key 3 b 2 (by norm_num)
    have h3 := D10OddAux13.abundancy_key 13 c 12 (by norm_num)
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    have hpos : 0 < p ^ a * 3 ^ b * 13 ^ c :=
      Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) a) (pow_pos (by norm_num) b))
        (pow_pos (by norm_num) c)
    nlinarith [hmul, heq, hpos]
  · have hp5 : p = 5 := by
      have hp2 : 2 ≤ p := hp.two_le
      have hp9 : p ≠ 9 := by
        intro h
        subst h
        norm_num at hp
      omega
    subst hp5
    have h5 := D10OddAux13.sigma_five_zmod5 a
    have h3 := D10OddAux13.sigma_zmod5_ne_zero 3 b
      (D10OddAux13.pow_three_even_add_one_ne_one b hbeven)
    have h13pow : (13 : ZMod 5) ^ (c + 1) ≠ 1 := by
      have h13 : (13 : ZMod 5) = 3 := by decide
      rw [h13]
      exact D10OddAux13.pow_three_even_add_one_ne_one c hceven
    have h13 := D10OddAux13.sigma_zmod5_ne_zero 13 c h13pow
    haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have hcast := congrArg (fun m : ℕ => (m : ZMod 5)) heq
    push_cast at hcast
    have hprod : (∑ i ∈ Finset.range (a + 1), (5 : ZMod 5) ^ i) *
        (∑ i ∈ Finset.range (b + 1), (3 : ZMod 5) ^ i) *
        (∑ i ∈ Finset.range (c + 1), (13 : ZMod 5) ^ i) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by rw [h5]; exact one_ne_zero) h3) h13
    apply hprod
    rw [hcast]
    rw [h5z, zero_pow (by omega : a ≠ 0)]
    simp

namespace D10OddAux5

lemma abundancy_key : ∀ x e m : ℕ, m + 1 ≤ x →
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

end D10OddAux5

theorem Conjectures.OddPerfect.FiveComponentNoThreeImpossible : (∀ p a q b r c s d t e : ℕ, Nat.Prime p → p % 4 = 1 → a % 4 = 1 → Nat.Prime q → 5 ≤ q → q % 2 = 1 → 2 ≤ b → b % 2 = 0 → Nat.Prime r → 5 ≤ r → r % 2 = 1 → 2 ≤ c → c % 2 = 0 → Nat.Prime s → 5 ≤ s → s % 2 = 1 → 2 ≤ d → d % 2 = 0 → Nat.Prime t → 5 ≤ t → t % 2 = 1 → 2 ≤ e → e % 2 = 0 → q < r → r < s → s < t → p ≠ q → p ≠ r → p ≠ s → p ≠ t → (∑ i ∈ Finset.range (a + 1), p ^ i) * (∑ i ∈ Finset.range (b + 1), q ^ i) * (∑ i ∈ Finset.range (c + 1), r ^ i) * (∑ i ∈ Finset.range (d + 1), s ^ i) * (∑ i ∈ Finset.range (e + 1), t ^ i) ≠ 2 * p ^ a * q ^ b * r ^ c * s ^ d * t ^ e) := by
  intro p a q b r c s d t e hp hp4 _ha4 _hq hq5 hqodd _hb2 _hbeven
    hr _hr5 hrodd _hc2 _hceven hs _hs5 hsodd _hd2 _hdeven
    _ht _ht5 htodd _he2 _heeven hqr hrs hst hpq _hpr _hps _hpt heq
  have hp5le : 5 ≤ p := by
    have := hp.two_le
    omega
  have hpos : 0 < p ^ a * q ^ b * r ^ c * s ^ d * t ^ e :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (pow_pos (by omega) a) (pow_pos (by omega) b))
      (pow_pos (by omega) c)) (pow_pos (by omega) d))
      (pow_pos (by omega) e)
  by_cases hp5 : p = 5
  · have hq7 : 7 ≤ q := by omega
    have hr11 : 11 ≤ r := by
      by_contra h
      push_neg at h
      have hr8 : 8 ≤ r := by omega
      have hr10 : r ≤ 10 := by omega
      interval_cases r <;> norm_num at hr
    have hs13 : 13 ≤ s := by omega
    have ht15 : 15 ≤ t := by omega
    have h1 := D10OddAux5.abundancy_key p a 4 (by omega)
    have h2 := D10OddAux5.abundancy_key q b 6 (by omega)
    have h3 := D10OddAux5.abundancy_key r c 10 (by omega)
    have h4 := D10OddAux5.abundancy_key s d 12 (by omega)
    have h5 := D10OddAux5.abundancy_key t e 14 (by omega)
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul h1 h2) h3) h4) h5
    nlinarith [hmul, heq, hpos]
  · have hp13 : 13 ≤ p := by
      by_contra h
      push_neg at h
      have hp9 : p ≠ 9 := by
        intro hh
        subst hh
        norm_num at hp
      omega
    have hr7 : 7 ≤ r := by omega
    have hs11 : 11 ≤ s := by
      by_contra h
      push_neg at h
      have hs9 : 9 ≤ s := by omega
      have hs10 : s ≤ 10 := by omega
      interval_cases s <;> norm_num at hs
    have ht13 : 13 ≤ t := by omega
    have h1 := D10OddAux5.abundancy_key p a 12 (by omega)
    have h2 := D10OddAux5.abundancy_key q b 4 (by omega)
    have h3 := D10OddAux5.abundancy_key r c 6 (by omega)
    have h4 := D10OddAux5.abundancy_key s d 10 (by omega)
    have h5 := D10OddAux5.abundancy_key t e 12 (by omega)
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul h1 h2) h3) h4) h5
    nlinarith [hmul, heq, hpos]

theorem Conjectures.LonelyRunner.FiveRunnerBoundedRatioCase : (∀ v : Fin 5 → ℝ, ∀ i : Fin 5, ∀ m : ℝ, 0 < m → (∀ j : Fin 5, j ≠ i → m ≤ |v j - v i| ∧ |v j - v i| ≤ 3 * m) → ∃ t : ℝ, 0 < t ∧ ∀ j : Fin 5, j ≠ i → 1 / (5 : ℝ) ≤ min (Int.fract ((v j - v i) * t)) (1 - Int.fract ((v j - v i) * t))) := by
  intro v i m hm hbound
  refine ⟨1 / (5 * m), by positivity, ?_⟩
  intro j hj
  obtain ⟨hlo, hhi⟩ := hbound j hj
  set x := (v j - v i) * (1 / (5 * m)) with hxdef
  have hxabs : 1 / 5 ≤ |x| ∧ |x| ≤ 3 / 5 := by
    have e : |x| = |v j - v i| / (5 * m) := by
      rw [hxdef, abs_mul]
      rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (5 * m))]
      ring
    rw [e]
    constructor
    · rw [le_div_iff₀ (by positivity : (0 : ℝ) < 5 * m)]
      linarith
    · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 5 * m)]
      linarith
  have hfrac : 1 / 5 ≤ Int.fract x ∧ Int.fract x ≤ 4 / 5 := by
    rcases le_total 0 x with hx0 | hx0
    · rw [Int.fract_eq_self.mpr ⟨hx0, by linarith [hxabs.2, abs_of_nonneg hx0]⟩]
      constructor <;> linarith [hxabs.1, hxabs.2, abs_of_nonneg hx0]
    · have h1 : Int.fract x = x + 1 := by
        rw [← Int.fract_add_one x]
        apply Int.fract_eq_self.mpr
        constructor <;> linarith [hxabs.1, hxabs.2, abs_of_nonpos hx0]
      rw [h1]
      constructor <;> linarith [hxabs.1, hxabs.2, abs_of_nonpos hx0]
  exact le_min hfrac.1 (by linarith [hfrac.2])
