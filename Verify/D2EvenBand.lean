import Mathlib

theorem Conjectures.ArxivProblems.EvenBandQuadrupleDvdChoose : (∀ r k : ℕ, 3 ≤ r → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 4 * (2 ^ r + 2) ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk2 hklt hcop
  have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega]
    rw [pow_succ']
  have hcop8 : ∀ t : ℕ, Odd t → Nat.Coprime 8 t := by
    intro t ht
    obtain ⟨x, hx⟩ := ht
    have hmod : t % 8 = 1 ∨ t % 8 = 3 ∨ t % 8 = 5 ∨ t % 8 = 7 := by omega
    unfold Nat.Coprime
    rw [Nat.gcd_rec]
    rcases hmod with h | h | h | h <;> rw [h] <;> decide
  have hkodd : Odd k := by
    apply Nat.not_even_iff_odd.mp
    intro hEven
    obtain ⟨x, hx⟩ := hEven
    have h2k : 2 ∣ k := ⟨x, by omega⟩
    have h2N : 2 ∣ 2 ^ r + 2 := ⟨2 ^ (r - 1) + 1, by omega⟩
    have hdvd := Nat.dvd_gcd h2k h2N
    rw [hcop] at hdvd
    norm_num at hdvd
  have hNdvd : (2 ^ r + 2) ∣ Nat.choose (2 ^ r + 2) k := by
    have hid : k * Nat.choose (2 ^ r + 2) k = (2 ^ r + 2) * Nat.choose (2 ^ r + 2 - 1) (k - 1) := by
      have h := Nat.choose_mul (n := 2 ^ r + 2) (k := k) (s := 1) (by omega)
      simpa [Nat.choose_one_right, mul_comm] using h
    exact hcop.symm.dvd_of_dvd_mul_left ⟨Nat.choose (2 ^ r + 2 - 1) (k - 1), hid⟩
  have hmdvd : (2 ^ (r - 1) + 1) ∣ Nat.choose (2 ^ r + 2) k :=
    dvd_trans ⟨2, by omega⟩ hNdvd
  have hodd8 : ∀ t : ℕ, Odd t → 0 < t → t < 2 ^ r → 8 ∣ Nat.choose (2 ^ r) t := by
    intro t htodd htpos htlt
    have hid : t * Nat.choose (2 ^ r) t = 2 ^ r * Nat.choose (2 ^ r - 1) (t - 1) := by
      have h := Nat.choose_mul (n := 2 ^ r) (k := t) (s := 1) htpos
      simpa [Nat.choose_one_right, mul_comm] using h
    have h8r : 8 ∣ 2 ^ r := by
      refine ⟨2 ^ (r - 3), ?_⟩
      conv_lhs => rw [show r = 3 + (r - 3) by omega]
      rw [pow_add]
      ring
    have h8dvd : 8 ∣ t * Nat.choose (2 ^ r) t := by
      rw [hid]
      exact dvd_mul_of_dvd_left h8r _
    exact (hcop8 t htodd).dvd_of_dvd_mul_left h8dvd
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
  have hmid4 : 4 ∣ Nat.choose (2 ^ r) (j + 1) := by
    have hne : j + 1 ≠ 2 ^ (r - 1) := by
      intro hEq
      have hkN : (j + 2) ∣ 2 ^ r + 2 := ⟨2, by omega⟩
      have hdvd := Nat.dvd_gcd (dvd_refl (j + 2)) hkN
      rw [hcop] at hdvd
      have hle := Nat.le_of_dvd (by norm_num) hdvd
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
    have hsle : s ≤ r - 2 := by
      by_contra hs
      have hseq : s = r - 1 := by omega
      subst hseq
      rw [hju] at hne
      apply hne
      obtain ⟨x, hx⟩ := huodd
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
    have h4pow : 4 ∣ 2 ^ (r - s) := by
      refine ⟨2 ^ (r - s - 2), ?_⟩
      conv_lhs => rw [show r - s = 2 + (r - s - 2) by omega]
      rw [pow_add]
      ring
    have h4dvd : 4 ∣ u * Nat.choose (2 ^ r) (j + 1) := by
      rw [hid3]
      exact dvd_mul_of_dvd_left h4pow _
    have hcop4u : Nat.Coprime 4 u := by
      have h := hcop8 u huodd
      exact Nat.Coprime.coprime_dvd_left (by norm_num) h
    exact hcop4u.dvd_of_dvd_mul_left h4dvd
  have h8 : 8 ∣ Nat.choose (2 ^ r + 2) (j + 2) := by
    rw [hpascal]
    apply dvd_add _ (hodd8 (j + 2) (by obtain ⟨x, hx⟩ := hjodd; exact ⟨x + 1, by omega⟩) (by omega) hklt)
    apply dvd_add (hodd8 j hjodd hjpos (by omega))
    obtain ⟨c, hc⟩ := hmid4
    exact ⟨c, by omega⟩
  have hmodd : Odd (2 ^ (r - 1) + 1) := by
    have hEven : Even (2 ^ (r - 1)) := by
      refine ⟨2 ^ (r - 2), ?_⟩
      conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega]
      rw [pow_succ']
      ring
    obtain ⟨x, hx⟩ := hEven
    exact ⟨x, by omega⟩
  have hcomb : 8 * (2 ^ (r - 1) + 1) ∣ Nat.choose (2 ^ r + 2) (j + 2) :=
    (hcop8 _ hmodd).mul_dvd_of_dvd_of_dvd h8 hmdvd
  have hEq : 4 * (2 ^ r + 2) = 8 * (2 ^ (r - 1) + 1) := by omega
  rw [hEq]
  exact hcomb
