import Mathlib

namespace A005809J17Aux

def prodShift (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (prodShift p k * (2 * p + 1 + k)) % p ^ 4

def prodFact (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (prodFact p k * (k + 1)) % p ^ 4

def checkAll : ℕ → Bool
  | 0 => true
  | n + 1 => checkAll n && (decide (n + 1 < 101) ||
      decide (prodShift (n + 1) n ≠ prodFact (n + 1) n) ||
      decide (prodFact (n + 1) n % (n + 1) = 0))

theorem prodShift_modEq (p k : ℕ) :
    Nat.ModEq (p ^ 4) (prodShift p k)
      (∏ i ∈ Finset.range k, (2 * p + 1 + i)) := by
  induction k with
  | zero =>
    simp only [prodShift, Finset.range_zero, Finset.prod_empty]
    exact Nat.ModEq.refl 1
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have hstep : prodShift p (k + 1) =
        (prodShift p k * (2 * p + 1 + k)) % p ^ 4 := by
      simp [prodShift]
    rw [hstep]
    exact (Nat.mod_modEq _ _).trans (ih.mul (Nat.ModEq.refl _))

theorem prodFact_modEq (p k : ℕ) :
    Nat.ModEq (p ^ 4) (prodFact p k) k.factorial := by
  induction k with
  | zero =>
    simp only [prodFact, Nat.factorial_zero]
    exact Nat.ModEq.refl 1
  | succ k ih =>
    have hstep : prodFact p (k + 1) =
        (prodFact p k * (k + 1)) % p ^ 4 := by
      simp [prodFact]
    rw [hstep, Nat.factorial_succ, mul_comm (k + 1) k.factorial]
    exact (Nat.mod_modEq _ _).trans (ih.mul (Nat.ModEq.refl _))

theorem prodShift_lt (p k : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    prodShift p k < p ^ 4 := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hstep : prodShift p (k + 1) =
      (prodShift p k * (2 * p + 1 + k)) % p ^ 4 := by
    simp [prodShift]
  rw [hstep]
  exact Nat.mod_lt _ (pow_pos (by omega) 4)

theorem prodFact_lt (p k : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    prodFact p k < p ^ 4 := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hstep : prodFact p (k + 1) =
      (prodFact p k * (k + 1)) % p ^ 4 := by
    simp [prodFact]
  rw [hstep]
  exact Nat.mod_lt _ (pow_pos (by omega) 4)

theorem checkAll_spec : ∀ N p : ℕ, checkAll N = true → 101 ≤ p → p ≤ N →
    prodShift p (p - 1) ≠ prodFact p (p - 1) ∨
      prodFact p (p - 1) % p = 0 := by
  intro N
  induction N with
  | zero =>
    intro p _ h101 hpN
    omega
  | succ n ih =>
    intro p hcheck h101 hpN
    by_cases hpn : p ≤ n
    · apply ih p _ h101 hpn
      simp only [checkAll, Bool.and_eq_true] at hcheck
      exact hcheck.1
    · have hpeq : p = n + 1 := by omega
      subst hpeq
      simp only [checkAll, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq] at hcheck
      refine Or.elim hcheck.2 (fun h => ?_) (fun h => Or.inr ?_)
      · refine Or.elim h (fun h => by omega) (fun h => Or.inl ?_)
        have e : n + 1 - 1 = n := by omega
        rw [e]
        exact h
      · have e : n + 1 - 1 = n := by omega
        rw [e]
        exact h

theorem choose_three_mul (p : ℕ) (hp : 1 ≤ p) :
    Nat.choose (3 * p) p = 3 * Nat.choose (3 * p - 1) (p - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, p = t + 1 := ⟨p - 1, by omega⟩
  have h := Nat.add_one_mul_choose_eq (3 * t + 2) t
  rw [show 3 * t + 2 + 1 = 3 * (t + 1) by ring] at h
  have h3 : Nat.choose (3 * (t + 1)) (t + 1) * (t + 1) =
      (3 * Nat.choose (3 * t + 2) t) * (t + 1) := by
    rw [← h]
    ring
  have hcancel := mul_right_cancel₀ (by omega : t + 1 ≠ 0) h3
  rwa [show 3 * (t + 1) - 1 = 3 * t + 2 by omega,
    show t + 1 - 1 = t by omega]

theorem prod_shift_eq (p : ℕ) (hp : 1 ≤ p) :
    (∏ i ∈ Finset.range (p - 1), (2 * p + 1 + i)) =
      (p - 1).factorial * Nat.choose (3 * p - 1) (p - 1) := by
  have hasc := Nat.ascFactorial_eq_factorial_mul_choose (2 * p) (p - 1)
  rw [show 2 * p + (p - 1) = 3 * p - 1 by omega,
    Nat.ascFactorial_eq_prod_range] at hasc
  exact hasc

end A005809J17Aux

theorem J17Probe (hred0 : ∀ p a : ℕ, Nat.Prime p → 5 ≤ p → 2 ≤ a → Nat.ModEq (p ^ 6) (Nat.choose (3 * p ^ a) (p ^ a)) (Nat.choose (3 * p) p)) : (∀ p a : ℕ, Nat.Prime p → 101 ≤ p → p ≤ 503 → 2 ≤ a → ¬ Nat.ModEq ((p ^ a) ^ 3) (Nat.choose (3 * p ^ a) (p ^ a)) 3) := by
  intro p a hp h101 h503 ha hcon
  have hred := hred0 p a hp (by omega) ha
  have hdvd : p ^ 4 ∣ (p ^ a) ^ 3 := by
    rw [← pow_mul]
    exact pow_dvd_pow p (by omega)
  have h4 : Nat.ModEq (p ^ 4) (Nat.choose (3 * p ^ a) (p ^ a)) 3 :=
    hcon.of_dvd hdvd
  have hred4 : Nat.ModEq (p ^ 4) (Nat.choose (3 * p ^ a) (p ^ a))
      (Nat.choose (3 * p) p) :=
    hred.of_dvd (pow_dvd_pow p (by norm_num))
  have hFp : Nat.ModEq (p ^ 4) (Nat.choose (3 * p) p) 3 :=
    hred4.symm.trans h4
  rw [A005809J17Aux.choose_three_mul p (by omega)] at hFp
  have hCpos : 1 ≤ Nat.choose (3 * p - 1) (p - 1) :=
    Nat.choose_pos (by omega)
  have hdvd3 : p ^ 4 ∣ 3 * Nat.choose (3 * p - 1) (p - 1) - 3 :=
    (Nat.modEq_iff_dvd' (by have := hCpos; omega)).mp hFp.symm
  have hdvd4 : p ^ 4 ∣ 3 * (Nat.choose (3 * p - 1) (p - 1) - 1) := by
    have e : 3 * (Nat.choose (3 * p - 1) (p - 1) - 1) =
        3 * Nat.choose (3 * p - 1) (p - 1) - 3 := by
      rw [Nat.mul_sub, Nat.mul_one]
    rw [e]
    exact hdvd3
  have hcop : Nat.Coprime (p ^ 4) 3 :=
    Nat.Coprime.pow_left 4
      ((Nat.coprime_primes hp (by norm_num)).mpr (by omega))
  have hdvd5 : p ^ 4 ∣ Nat.choose (3 * p - 1) (p - 1) - 1 :=
    hcop.dvd_of_dvd_mul_left hdvd4
  have hC1 : Nat.ModEq (p ^ 4) (Nat.choose (3 * p - 1) (p - 1)) 1 :=
    ((Nat.modEq_iff_dvd' hCpos).mpr hdvd5).symm
  have hPQ : Nat.ModEq (p ^ 4)
      (∏ i ∈ Finset.range (p - 1), (2 * p + 1 + i)) (p - 1).factorial := by
    rw [A005809J17Aux.prod_shift_eq p (by omega)]
    have h := (Nat.ModEq.refl (p - 1).factorial).mul hC1
    rwa [mul_one] at h
  have hshift_eq : A005809J17Aux.prodShift p (p - 1) =
      (∏ i ∈ Finset.range (p - 1), (2 * p + 1 + i)) % p ^ 4 := by
    have h := A005809J17Aux.prodShift_modEq p (p - 1)
    unfold Nat.ModEq at h
    rwa [Nat.mod_eq_of_lt
      (A005809J17Aux.prodShift_lt p (p - 1) (by omega) (by omega))] at h
  have hfact_eq : A005809J17Aux.prodFact p (p - 1) =
      (p - 1).factorial % p ^ 4 := by
    have h := A005809J17Aux.prodFact_modEq p (p - 1)
    unfold Nat.ModEq at h
    rwa [Nat.mod_eq_of_lt
      (A005809J17Aux.prodFact_lt p (p - 1) (by omega) (by omega))] at h
  have heq : A005809J17Aux.prodShift p (p - 1) =
      A005809J17Aux.prodFact p (p - 1) := by
    rw [hshift_eq, hfact_eq]
    exact hPQ
  have hcert := A005809J17Aux.checkAll_spec 503 p (by decide +kernel) h101 h503
  rcases hcert with hne | hmod
  · exact hne heq
  · rw [hfact_eq] at hmod
    have hmodp : (p - 1).factorial % p = 0 := by
      have h := Nat.mod_mod_of_dvd (p - 1).factorial
        (dvd_pow_self p (by norm_num : (4 : ℕ) ≠ 0))
      rw [hmod] at h
      exact h.symm
    have hdvdFact : p ∣ (p - 1).factorial :=
      Nat.dvd_of_mod_eq_zero hmodp
    rw [Nat.Prime.dvd_factorial hp] at hdvdFact
    omega
