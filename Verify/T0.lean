import Mathlib

theorem verify104_0 : (∀ n p : ℕ, Nat.Prime p → p ∣ n → p ∣ n / p - 1 → p - 1 ∣ n - 1 → p * (p - 1) ∣ n / p - 1) := by
  intro n p hp hpdvd hgiuga hcarm
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  obtain ⟨q, hq⟩ := hpdvd
  have hqpos : 0 < q := by
    rcases q with _ | q
    · simp at hq
      exact absurd hq.symm hn0
    · omega
  have hdiv : n / p = q := by
    rw [hq, Nat.mul_div_cancel_left _ hp.pos]
  have hpred : p - 1 ∣ q - 1 := by
    have hexp : (p - 1) * q = n - q := by
      rw [hq, Nat.sub_mul, one_mul]
    have hle : (p - 1) * q ≤ n - 1 := by
      rw [hexp]
      have hqn : q ≤ n := by
        rw [hq]
        exact Nat.le_mul_of_pos_left q hp.pos
      omega
    have hsub : p - 1 ∣ (n - 1) - (p - 1) * q :=
      Nat.dvd_sub hle hcarm (dvd_mul_right (p - 1) q)
    have heq : (n - 1) - (p - 1) * q = q - 1 := by
      rw [hexp]
      have hqn : q ≤ n := by
        rw [hq]
        exact Nat.le_mul_of_pos_left q hp.pos
      omega
    rw [heq] at hsub
    exact hsub
  have hcop : Nat.Coprime p (p - 1) := by
    have h := Nat.coprime_self_succ (p - 1)
    rw [Nat.sub_add_cancel hp.two_le] at h
    exact h.symm
  rw [hdiv] at hgiuga ⊢
  exact hcop.mul_dvd_of_dvd_of_dvd hgiuga hpred
