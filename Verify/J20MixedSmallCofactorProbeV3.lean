import Mathlib

-- Probe only: exact statement of the proved platform module
-- Conjectures.Oeis.A005809JacobsthalDescent (absent from the
-- goldbach-verify conjectures snapshot), stubbed to precompile
-- the mixed small-cofactor proof body below.
axiom Conjectures.Oeis.A005809JacobsthalDescent :
    ∀ p m : ℕ, Nat.Prime p → 5 ≤ p →
      Nat.ModEq (p ^ 3) (Nat.choose (3 * (p * m)) (p * m)) (Nat.choose (3 * m) m)

theorem Conjectures.Oeis.A005809MixedSmallCofactor : (∀ a q : ℕ, (a = 1 ∨ a = 2 ∨ a = 3) → Nat.Prime q → 5 ≤ q → ¬ Nat.ModEq ((2 ^ a * q) ^ 3) (Nat.choose (3 * (2 ^ a * q)) (2 ^ a * q)) 3) := by
  intro a q ha hq hq5 hcon
  have hdvd3 : q ^ 3 ∣ (2 ^ a * q) ^ 3 :=
    pow_dvd_pow_of_dvd (dvd_mul_left q (2 ^ a)) 3
  have hmod : Nat.ModEq (q ^ 3) (Nat.choose (3 * (2 ^ a * q)) (2 ^ a * q)) 3 :=
    hcon.of_dvd hdvd3
  have hdesc := Conjectures.Oeis.A005809JacobsthalDescent q (2 ^ a) hq hq5
  rw [mul_comm q (2 ^ a)] at hdesc
  have hm : Nat.ModEq (q ^ 3) (Nat.choose (3 * 2 ^ a) (2 ^ a)) 3 :=
    hdesc.symm.trans hmod
  have h125 : 125 ≤ q ^ 3 := by
    calc 125 = 5 ^ 3 := by norm_num
    _ ≤ q ^ 3 := Nat.pow_le_pow_left hq5 3
  rcases ha with rfl | rfl | rfl
  · have e : Nat.choose (3 * 2 ^ 1) (2 ^ 1) = 15 := by decide
    rw [e] at hm
    have hdvd : q ^ 3 ∣ 12 := by
      have h := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 15)).mp hm.symm
      norm_num at h
      exact h
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    omega
  · have e : Nat.choose (3 * 2 ^ 2) (2 ^ 2) = 495 := by decide
    rw [e] at hm
    have hdvd : q ^ 3 ∣ 492 := by
      have h := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 495)).mp hm.symm
      norm_num at h
      exact h
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have hq7 : q ≤ 7 := by
      by_contra h
      have h8le : 8 ≤ q := by omega
      have h8 : 8 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left h8le 3
      norm_num at h8
      omega
    have hcert : ∀ t : ℕ, t < 8 → 5 ≤ t → ¬ t ^ 3 ∣ 492 := by decide +kernel
    exact hcert q (by omega) hq5 hdvd
  · have e : Nat.choose (3 * 2 ^ 3) (2 ^ 3) = 735471 := by decide
    rw [e] at hm
    have hdvd : q ^ 3 ∣ 735468 := by
      have h := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 735471)).mp hm.symm
      norm_num at h
      exact h
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have hq90 : q ≤ 90 := by
      by_contra h
      have h91le : 91 ≤ q := by omega
      have h91 : 91 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left h91le 3
      norm_num at h91
      omega
    have hcert : ∀ t : ℕ, t < 91 → 5 ≤ t → ¬ t ^ 3 ∣ 735468 := by decide +kernel
    exact hcert q (by omega) hq5 hdvd
