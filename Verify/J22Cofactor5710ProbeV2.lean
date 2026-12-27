import Mathlib
-- Probe only: exact statement of the proved platform module
-- Conjectures.Oeis.A005809JacobsthalDescent (absent from the
-- goldbach-verify conjectures snapshot), stubbed to precompile
-- the cofactor 5/7/10 proof body below.
axiom Conjectures.Oeis.A005809JacobsthalDescent :
    ∀ p m : ℕ, Nat.Prime p → 5 ≤ p →
      Nat.ModEq (p ^ 3) (Nat.choose (3 * (p * m)) (p * m)) (Nat.choose (3 * m) m)

theorem Conjectures.Oeis.A005809Cofactor5710 : (∀ m q : ℕ, (m = 5 ∨ m = 7 ∨ m = 10) → Nat.Prime q → 5 ≤ q → q ≠ m → ¬ Nat.ModEq ((m * q) ^ 3) (Nat.choose (3 * (m * q)) (m * q)) 3) := by
  intro m q hm hq hq5 hqm hcon
  have hdvd3 : q ^ 3 ∣ (m * q) ^ 3 :=
    pow_dvd_pow_of_dvd (dvd_mul_left q m) 3
  have hmod : Nat.ModEq (q ^ 3) (Nat.choose (3 * (m * q)) (m * q)) 3 :=
    hcon.of_dvd hdvd3
  have hdesc := Conjectures.Oeis.A005809JacobsthalDescent q m hq hq5
  rw [mul_comm q m] at hdesc
  have hbase : Nat.ModEq (q ^ 3) (Nat.choose (3 * m) m) 3 :=
    hdesc.symm.trans hmod
  rcases hm with rfl | rfl | rfl
  · have e : Nat.choose (3 * 5) 5 = 3003 := by decide
    rw [e] at hbase
    have hdvd : q ^ 3 ∣ 3000 := by
      have h := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 3003)).mp hbase.symm
      norm_num at h
      exact h
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have hq14 : q ≤ 14 := by
      by_contra h
      have h15le : 15 ≤ q := by omega
      have h15 : 15 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left h15le 3
      norm_num at h15
      omega
    have hcert : ∀ t : ℕ, t < 15 → Nat.Prime t → 5 ≤ t → t ≠ 5 → ¬ t ^ 3 ∣ 3000 := by decide +kernel
    exact hcert q (by omega) hq hq5 hqm hdvd
  · have e : Nat.choose (3 * 7) 7 = 116280 := by decide
    rw [e] at hbase
    have hdvd : q ^ 3 ∣ 116277 := by
      have h := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 116280)).mp hbase.symm
      norm_num at h
      exact h
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have hq48 : q ≤ 48 := by
      by_contra h
      have h49le : 49 ≤ q := by omega
      have h49 : 49 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left h49le 3
      norm_num at h49
      omega
    have hcert : ∀ t : ℕ, t < 49 → Nat.Prime t → 5 ≤ t → t ≠ 7 → ¬ t ^ 3 ∣ 116277 := by decide +kernel
    exact hcert q (by omega) hq hq5 hqm hdvd
  · have e : Nat.choose (3 * 10) 10 = 30045015 := by decide
    rw [e] at hbase
    have hdvd : q ^ 3 ∣ 30045012 := by
      have h := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 30045015)).mp hbase.symm
      norm_num at h
      exact h
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have hq310 : q ≤ 310 := by
      by_contra h
      have h311le : 311 ≤ q := by omega
      have h311 : 311 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left h311le 3
      norm_num at h311
      omega
    have hcert : ∀ t : ℕ, t < 311 → Nat.Prime t → 5 ≤ t → t ≠ 10 → ¬ t ^ 3 ∣ 30045012 := by decide +kernel
    exact hcert q (by omega) hq hq5 hqm hdvd
