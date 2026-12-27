import Mathlib

theorem J14Probe (hred : ∀ p a : ℕ, Nat.Prime p → 5 ≤ p → 2 ≤ a → Nat.ModEq (p ^ 6) (Nat.choose (3 * p ^ a) (p ^ a)) (Nat.choose (3 * p) p)) : (∀ p a : ℕ, Nat.Prime p → 5 ≤ p → p ≤ 31 → 2 ≤ a → ¬ Nat.ModEq ((p ^ a) ^ 3) (Nat.choose (3 * p ^ a) (p ^ a)) 3) := by
  intro p a hp h5 h31 ha hcon
  have hr := hred p a hp h5 ha
  have hdvd : p ^ 4 ∣ (p ^ a) ^ 3 := by
    rw [← pow_mul]
    exact pow_dvd_pow p (by omega)
  have h4 : Nat.ModEq (p ^ 4) (Nat.choose (3 * p ^ a) (p ^ a)) 3 :=
    hcon.of_dvd hdvd
  have hred4 : Nat.ModEq (p ^ 4) (Nat.choose (3 * p ^ a) (p ^ a))
      (Nat.choose (3 * p) p) :=
    hr.of_dvd (pow_dvd_pow p (by norm_num))
  have hFp : Nat.ModEq (p ^ 4) (Nat.choose (3 * p) p) 3 :=
    hred4.symm.trans h4
  interval_cases p <;>
    norm_num [Nat.ModEq, Nat.choose_eq_factorial_div_factorial] at hFp
