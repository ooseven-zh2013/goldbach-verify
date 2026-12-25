import Mathlib


theorem Conjectures.Collatz.SyracuseNineClassSplit : (∀ n : ℕ, Odd n → (n % 128 = 9 → Odd ((3 * n + 1) / 4) ∧ Odd ((3 * ((3 * n + 1) / 4) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) + 1) / 4) ∧ n < ((3 * ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) + 1) / 4)) ∧ (n % 128 = 73 → Odd ((3 * n + 1) / 4) ∧ Odd ((3 * ((3 * n + 1) / 4) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) ∧ 8 ∣ 3 * ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) + 1 ∧ (3 * ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) + 1) / 8 < n)) := by
  intro n _hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 128 * q + 9 := ⟨n / 128, by omega⟩
    subst hq
    have hA : (3 * (128 * q + 9) + 1) / 4 = 96 * q + 7 := by
      rw [show 3 * (128 * q + 9) + 1 = 4 * (96 * q + 7) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (96 * q + 7) + 1) / 2 = 144 * q + 11 := by
      rw [show 3 * (96 * q + 7) + 1 = 2 * (144 * q + 11) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (144 * q + 11) + 1) / 2 = 216 * q + 17 := by
      rw [show 3 * (144 * q + 11) + 1 = 2 * (216 * q + 17) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (216 * q + 17) + 1) / 4 = 162 * q + 13 := by
      rw [show 3 * (216 * q + 17) + 1 = 4 * (162 * q + 13) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD]
    exact ⟨⟨48 * q + 3, by ring⟩, ⟨72 * q + 5, by ring⟩,
      ⟨108 * q + 8, by ring⟩, ⟨81 * q + 6, by ring⟩, by omega⟩
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 128 * q + 73 := ⟨n / 128, by omega⟩
    subst hq
    have hA : (3 * (128 * q + 73) + 1) / 4 = 96 * q + 55 := by
      rw [show 3 * (128 * q + 73) + 1 = 4 * (96 * q + 55) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (96 * q + 55) + 1) / 2 = 144 * q + 83 := by
      rw [show 3 * (96 * q + 55) + 1 = 2 * (144 * q + 83) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (144 * q + 83) + 1) / 2 = 216 * q + 125 := by
      rw [show 3 * (144 * q + 83) + 1 = 2 * (216 * q + 125) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC]
    refine ⟨⟨48 * q + 27, by ring⟩, ⟨72 * q + 41, by ring⟩,
      ⟨108 * q + 62, by ring⟩, ⟨81 * q + 47, by ring⟩, ?_⟩
    rw [show 3 * (216 * q + 125) + 1 = 8 * (81 * q + 47) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    omega


theorem Conjectures.Collatz.SyracuseElevenClassSplit : (∀ n : ℕ, Odd n → (n % 128 = 11 → Odd ((3 * n + 1) / 2) ∧ Odd ((3 * ((3 * n + 1) / 2) + 1) / 4) ∧ Odd ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 4) + 1) / 8) ∧ ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 4) + 1) / 8) < n) ∧ (n % 128 = 75 → Odd ((3 * n + 1) / 2) ∧ Odd ((3 * ((3 * n + 1) / 2) + 1) / 4) ∧ 16 ∣ 3 * ((3 * ((3 * n + 1) / 2) + 1) / 4) + 1 ∧ (3 * ((3 * ((3 * n + 1) / 2) + 1) / 4) + 1) / 16 < n)) := by
  intro n _hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 128 * q + 11 := ⟨n / 128, by omega⟩
    subst hq
    have hA : (3 * (128 * q + 11) + 1) / 2 = 192 * q + 17 := by
      rw [show 3 * (128 * q + 11) + 1 = 2 * (192 * q + 17) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (192 * q + 17) + 1) / 4 = 144 * q + 13 := by
      rw [show 3 * (192 * q + 17) + 1 = 4 * (144 * q + 13) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (144 * q + 13) + 1) / 8 = 54 * q + 5 := by
      rw [show 3 * (144 * q + 13) + 1 = 8 * (54 * q + 5) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC]
    exact ⟨⟨96 * q + 8, by ring⟩, ⟨72 * q + 6, by ring⟩,
      ⟨27 * q + 2, by ring⟩, by omega⟩
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 128 * q + 75 := ⟨n / 128, by omega⟩
    subst hq
    have hA : (3 * (128 * q + 75) + 1) / 2 = 192 * q + 113 := by
      rw [show 3 * (128 * q + 75) + 1 = 2 * (192 * q + 113) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (192 * q + 113) + 1) / 4 = 144 * q + 85 := by
      rw [show 3 * (192 * q + 113) + 1 = 4 * (144 * q + 85) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB]
    refine ⟨⟨96 * q + 56, by ring⟩, ⟨72 * q + 42, by ring⟩,
      ⟨27 * q + 16, by ring⟩, ?_⟩
    rw [show 3 * (144 * q + 85) + 1 = 16 * (27 * q + 16) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    omega


theorem Conjectures.ArxivProblems.EvenBandTwoHundredFortyThreeDvdChoose : (∀ r k : ℕ, r % 162 = 82 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 243 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk2 _hklt hcop
  obtain ⟨m, hm⟩ : ∃ m, r = 162 * m + 82 := ⟨r / 162, by omega⟩
  have hpow : ∀ m : ℕ, ∃ t : ℕ, 5846006549323611672814739330865132078623730171904 ^ m = 243 * t + 1 := by
    intro m
    induction m with
    | zero => exact ⟨0, by norm_num⟩
    | succ m ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨5846006549323611672814739330865132078623730171904 * t + 24057640120673299065081231814259802792690247621,
        by rw [pow_succ', ht]; ring⟩
  obtain ⟨t, ht⟩ := hpow m
  have h243n : 243 ∣ 2 ^ r + 2 := by
    refine ⟨4835703278458516698824704 * t + 19900013491598834151542, ?_⟩
    have e : 2 ^ r = 4835703278458516698824704 * 5846006549323611672814739330865132078623730171904 ^ m := by
      rw [hm, pow_add, pow_mul]
      norm_num
      ring
    rw [e, ht]
    ring
  have hcop243 : Nat.Coprime k 243 := hcop.coprime_dvd_right h243n
  have hid : k * Nat.choose (2 ^ r + 2) k =
      (2 ^ r + 2) * Nat.choose (2 ^ r + 1) (k - 1) := by
    have h := Nat.choose_mul (n := 2 ^ r + 2) (k := k) (s := 1) (by omega)
    simpa [Nat.choose_one_right, mul_comm] using h
  have h243dvd : 243 ∣ k * Nat.choose (2 ^ r + 2) k := by
    rw [hid]
    exact dvd_mul_of_dvd_left h243n _
  exact hcop243.symm.dvd_of_dvd_mul_left h243dvd


namespace D9OddAux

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

end D9OddAux

theorem Conjectures.OddPerfect.ThreeComponentWithThreeFiveImpossible : (∀ p a b c : ℕ, Nat.Prime p → p % 4 = 1 → p ≠ 5 → a % 4 = 1 → 2 ≤ b → b % 2 = 0 → 2 ≤ c → c % 2 = 0 → (∑ i ∈ Finset.range (a + 1), p ^ i) * (∑ i ∈ Finset.range (b + 1), 3 ^ i) * (∑ i ∈ Finset.range (c + 1), 5 ^ i) ≠ 2 * p ^ a * 3 ^ b * 5 ^ c) := by
  intro p a b c hp hp4 hpne ha4 hb2 hbeven hc2 hceven heq
  have h5z : (5 : ZMod 5) = 0 := by decide
  by_cases hp17 : 17 ≤ p
  · have h1 := D9OddAux.abundancy_key p a 16 hp17
    have h2 := D9OddAux.abundancy_key 3 b 2 (by norm_num)
    have h3 := D9OddAux.abundancy_key 5 c 4 (by norm_num)
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    have hpos : 0 < p ^ a * 3 ^ b * 5 ^ c :=
      Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) a) (pow_pos (by norm_num) b))
        (pow_pos (by norm_num) c)
    nlinarith [hmul, heq, hpos]
  · have hp13 : p = 13 := by
      have hp2 : 2 ≤ p := hp.two_le
      have hp9 : p ≠ 9 := by
        intro h
        subst h
        norm_num at hp
      omega
    subst hp13
    have h13 := D9OddAux.sigma_zmod5_ne_zero 13 a
      (D9OddAux.pow_thirteen_mod_four_ne_one a ha4)
    have h3 := D9OddAux.sigma_zmod5_ne_zero 3 b
      (D9OddAux.pow_three_even_add_one_ne_one b hbeven)
    have h5 := D9OddAux.sigma_five_zmod5 c
    haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have hcast := congrArg (fun m : ℕ => (m : ZMod 5)) heq
    push_cast at hcast
    have hprod : (∑ i ∈ Finset.range (a + 1), (13 : ZMod 5) ^ i) *
        (∑ i ∈ Finset.range (b + 1), (3 : ZMod 5) ^ i) *
        (∑ i ∈ Finset.range (c + 1), (5 : ZMod 5) ^ i) ≠ 0 :=
      mul_ne_zero (mul_ne_zero h13 h3) (by rw [h5]; exact one_ne_zero)
    apply hprod
    rw [hcast]
    rw [h5z, zero_pow (by omega : c ≠ 0)]
    simp


theorem Conjectures.OddPerfect.ThreeComponentWithThreeSevenImpossible : (∀ p a b c : ℕ, Nat.Prime p → p % 4 = 1 → a % 4 = 1 → 2 ≤ b → b % 2 = 0 → 2 ≤ c → c % 2 = 0 → (∑ i ∈ Finset.range (a + 1), p ^ i) * (∑ i ∈ Finset.range (b + 1), 3 ^ i) * (∑ i ∈ Finset.range (c + 1), 7 ^ i) ≠ 2 * p ^ a * 3 ^ b * 7 ^ c) := by
  intro p a b c hp hp4 ha4 hb2 hbeven hc2 hceven heq
  have h5z : (5 : ZMod 5) = 0 := by decide
  by_cases hp13 : 13 ≤ p
  · have h1 := D9OddAux.abundancy_key p a 12 hp13
    have h2 := D9OddAux.abundancy_key 3 b 2 (by norm_num)
    have h3 := D9OddAux.abundancy_key 7 c 6 (by norm_num)
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    have hpos : 0 < p ^ a * 3 ^ b * 7 ^ c :=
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
    have h5 := D9OddAux.sigma_five_zmod5 a
    have h3 := D9OddAux.sigma_zmod5_ne_zero 3 b
      (D9OddAux.pow_three_even_add_one_ne_one b hbeven)
    have h7 := D9OddAux.sigma_zmod5_ne_zero 7 c
      (D9OddAux.pow_seven_even_add_one_ne_one c hceven)
    haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have hcast := congrArg (fun m : ℕ => (m : ZMod 5)) heq
    push_cast at hcast
    have hprod : (∑ i ∈ Finset.range (a + 1), (5 : ZMod 5) ^ i) *
        (∑ i ∈ Finset.range (b + 1), (3 : ZMod 5) ^ i) *
        (∑ i ∈ Finset.range (c + 1), (7 : ZMod 5) ^ i) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by rw [h5]; exact one_ne_zero) h3) h7
    apply hprod
    rw [hcast]
    rw [h5z, zero_pow (by omega : a ≠ 0)]
    simp


theorem Conjectures.OddPerfect.FourComponentNoThreeImpossible : (∀ p a q b r c s d : ℕ, Nat.Prime p → p % 4 = 1 → a % 4 = 1 → Nat.Prime q → 5 ≤ q → q % 2 = 1 → 2 ≤ b → b % 2 = 0 → Nat.Prime r → 5 ≤ r → r % 2 = 1 → 2 ≤ c → c % 2 = 0 → Nat.Prime s → 5 ≤ s → s % 2 = 1 → 2 ≤ d → d % 2 = 0 → p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s → (∑ i ∈ Finset.range (a + 1), p ^ i) * (∑ i ∈ Finset.range (b + 1), q ^ i) * (∑ i ∈ Finset.range (c + 1), r ^ i) * (∑ i ∈ Finset.range (d + 1), s ^ i) ≠ 2 * p ^ a * q ^ b * r ^ c * s ^ d) := by
  intro p a q b r c s d hp hp4 _ha4 _hq hq5 hqodd _hb2 _hbeven
    _hr hr5 hrodd _hc2 _hceven _hs hs5 hsodd _hd2 _hdeven
    hpq hpr hps hqr hqs hrs heq
  have hp5le : 5 ≤ p := by
    have := hp.two_le
    omega
  have hpodd : p % 2 = 1 := by omega
  have hpos : 0 < p ^ a * q ^ b * r ^ c * s ^ d :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) a)
      (pow_pos (by omega) b)) (pow_pos (by omega) c)) (pow_pos (by omega) d)
  by_cases hp5 : p = 5
  · have hq5 : q ≠ 5 := fun h => hpq (hp5.trans h.symm)
    have hr5' : r ≠ 5 := fun h => hpr (hp5.trans h.symm)
    have hs5' : s ≠ 5 := fun h => hps (hp5.trans h.symm)
    have h1 := D9OddAux.abundancy_key p a 4 (by omega)
    have h2 := D9OddAux.abundancy_key q b 6 (by omega)
    have h3 := D9OddAux.abundancy_key r c 6 (by omega)
    have h4 := D9OddAux.abundancy_key s d 6 (by omega)
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
    nlinarith [hmul, heq, hpos]
  · by_cases hq5 : q = 5
    · have hr5' : r ≠ 5 := fun h => hqr (hq5.trans h.symm)
      have hs5' : s ≠ 5 := fun h => hqs (hq5.trans h.symm)
      have h1 := D9OddAux.abundancy_key p a 6 (by omega)
      have h2 := D9OddAux.abundancy_key q b 4 (by omega)
      have h3 := D9OddAux.abundancy_key r c 6 (by omega)
      have h4 := D9OddAux.abundancy_key s d 6 (by omega)
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
      nlinarith [hmul, heq, hpos]
    · by_cases hr5' : r = 5
      · have hs5' : s ≠ 5 := fun h => hrs (hr5'.trans h.symm)
        have h1 := D9OddAux.abundancy_key p a 6 (by omega)
        have h2 := D9OddAux.abundancy_key q b 6 (by omega)
        have h3 := D9OddAux.abundancy_key r c 4 (by omega)
        have h4 := D9OddAux.abundancy_key s d 6 (by omega)
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
        nlinarith [hmul, heq, hpos]
      · by_cases hs5' : s = 5
        ·
          have h1 := D9OddAux.abundancy_key p a 6 (by omega)
          have h2 := D9OddAux.abundancy_key q b 6 (by omega)
          have h3 := D9OddAux.abundancy_key r c 6 (by omega)
          have h4 := D9OddAux.abundancy_key s d 4 (by omega)
          have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
          nlinarith [hmul, heq, hpos]
        ·
          have h1 := D9OddAux.abundancy_key p a 6 (by omega)
          have h2 := D9OddAux.abundancy_key q b 6 (by omega)
          have h3 := D9OddAux.abundancy_key r c 6 (by omega)
          have h4 := D9OddAux.abundancy_key s d 6 (by omega)
          have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
          nlinarith [hmul, heq, hpos]


theorem Conjectures.LonelyRunner.FourRunnerBoundedRatioCase : (∀ v : Fin 4 → ℝ, ∀ i : Fin 4, ∀ m : ℝ, 0 < m → (∀ j : Fin 4, j ≠ i → m ≤ |v j - v i| ∧ |v j - v i| ≤ 3 * m) → ∃ t : ℝ, 0 < t ∧ ∀ j : Fin 4, j ≠ i → 1 / (4 : ℝ) ≤ min (Int.fract ((v j - v i) * t)) (1 - Int.fract ((v j - v i) * t))) := by
  intro v i m hm hbound
  refine ⟨1 / (4 * m), by positivity, ?_⟩
  intro j hj
  obtain ⟨hlo, hhi⟩ := hbound j hj
  set x := (v j - v i) * (1 / (4 * m)) with hxdef
  have hxabs : 1 / 4 ≤ |x| ∧ |x| ≤ 3 / 4 := by
    have e : |x| = |v j - v i| / (4 * m) := by
      rw [hxdef, abs_mul]
      rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * m))]
      ring
    rw [e]
    constructor
    · rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * m)]
      linarith
    · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * m)]
      linarith
  have hfrac : 1 / 4 ≤ Int.fract x ∧ Int.fract x ≤ 3 / 4 := by
    rcases le_total 0 x with hx0 | hx0
    · have hxeq : x = |x| := (abs_of_nonneg hx0).symm
      rw [Int.fract_eq_self.mpr ⟨hx0, by linarith [hxabs.2, abs_of_nonneg hx0]⟩]
      constructor <;> linarith [hxabs.1, hxabs.2, abs_of_nonneg hx0]
    · have hxlt : x ≤ 0 := hx0
      have h1 : Int.fract x = x + 1 := by
        rw [← Int.fract_add_one x]
        apply Int.fract_eq_self.mpr
        constructor <;> linarith [hxabs.1, hxabs.2, abs_of_nonpos hxlt]
      rw [h1]
      constructor <;> linarith [hxabs.1, hxabs.2, abs_of_nonpos hxlt]
  exact le_min hfrac.1 (by linarith [hfrac.2])
