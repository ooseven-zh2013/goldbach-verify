import Mathlib

/- Mod nine characterization for the A005809 central binomial value.
   The proof uses one Lucas step modulo three at each stage. -/

namespace A005809ModNineAux

private theorem lucas3 (n k : ℕ) :
    Nat.ModEq 3 (Nat.choose n k)
      (Nat.choose (n % 3) (k % 3) * Nat.choose (n / 3) (k / 3)) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat

private theorem three_dvd_choose_three_mul : ∀ q : ℕ, 1 ≤ q →
    3 ∣ Nat.choose (3 * q) q := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq
    have hcases : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hcases with h | h | h
    · obtain ⟨r, rfl⟩ : ∃ r, q = 3 * r := ⟨q / 3, by omega⟩
      have hr : 1 ≤ r := by omega
      have hdvd := ih r (by omega) hr
      have h1 := lucas3 (9 * r) (3 * r)
      rw [show (9 * r) % 3 = 0 by omega, show (3 * r) % 3 = 0 by omega,
        show (9 * r) / 3 = 3 * r by omega, show (3 * r) / 3 = r by omega,
        show Nat.choose 0 0 = 1 by decide] at h1
      have h2 : Nat.choose (9 * r) (3 * r) % 3 =
          (1 * Nat.choose (3 * r) r) % 3 := h1
      have e : 3 * (3 * r) = 9 * r := by ring
      rw [e]
      omega
    · obtain ⟨r, rfl⟩ : ∃ r, q = 3 * r + 1 := ⟨q / 3, by omega⟩
      have h1 := lucas3 (9 * r + 3) (3 * r + 1)
      rw [show (9 * r + 3) % 3 = 0 by omega, show (3 * r + 1) % 3 = 1 by omega,
        show (9 * r + 3) / 3 = 3 * r + 1 by omega,
        show (3 * r + 1) / 3 = r by omega,
        show Nat.choose 0 1 = 0 by decide] at h1
      have h2 : Nat.choose (9 * r + 3) (3 * r + 1) % 3 =
          (0 * Nat.choose (3 * r + 1) r) % 3 := h1
      have e : 3 * (3 * r + 1) = 9 * r + 3 := by ring
      rw [e]
      omega
    · obtain ⟨r, rfl⟩ : ∃ r, q = 3 * r + 2 := ⟨q / 3, by omega⟩
      have h1 := lucas3 (9 * r + 6) (3 * r + 2)
      rw [show (9 * r + 6) % 3 = 0 by omega, show (3 * r + 2) % 3 = 2 by omega,
        show (9 * r + 6) / 3 = 3 * r + 2 by omega,
        show (3 * r + 2) / 3 = r by omega,
        show Nat.choose 0 2 = 0 by decide] at h1
      have h2 : Nat.choose (9 * r + 6) (3 * r + 2) % 3 =
          (0 * Nat.choose (3 * r + 2) r) % 3 := h1
      have e : 3 * (3 * r + 2) = 9 * r + 6 := by ring
      rw [e]
      omega

private theorem choose_three_mul_add_one_mod_three_ne_two : ∀ q : ℕ,
    Nat.choose (3 * q + 1) q % 3 ≠ 2 := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    have hcases : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hcases with h | h | h
    · obtain ⟨r, rfl⟩ : ∃ r, q = 3 * r := ⟨q / 3, by omega⟩
      have h1 := lucas3 (9 * r + 1) (3 * r)
      rw [show (9 * r + 1) % 3 = 1 by omega, show (3 * r) % 3 = 0 by omega,
        show (9 * r + 1) / 3 = 3 * r by omega, show (3 * r) / 3 = r by omega,
        show Nat.choose 1 0 = 1 by decide] at h1
      have h2 : Nat.choose (9 * r + 1) (3 * r) % 3 =
          (1 * Nat.choose (3 * r) r) % 3 := h1
      have e : 3 * (3 * r) + 1 = 9 * r + 1 := by ring
      rw [e]
      rcases Nat.eq_zero_or_pos r with hr | hr
      · subst hr
        decide
      · have hdvd := three_dvd_choose_three_mul r hr
        omega
    · obtain ⟨r, rfl⟩ : ∃ r, q = 3 * r + 1 := ⟨q / 3, by omega⟩
      have hih := ih r (by omega)
      have h1 := lucas3 (9 * r + 4) (3 * r + 1)
      rw [show (9 * r + 4) % 3 = 1 by omega, show (3 * r + 1) % 3 = 1 by omega,
        show (9 * r + 4) / 3 = 3 * r + 1 by omega,
        show (3 * r + 1) / 3 = r by omega,
        show Nat.choose 1 1 = 1 by decide] at h1
      have h2 : Nat.choose (9 * r + 4) (3 * r + 1) % 3 =
          (1 * Nat.choose (3 * r + 1) r) % 3 := h1
      have e : 3 * (3 * r + 1) + 1 = 9 * r + 4 := by ring
      rw [e]
      omega
    · obtain ⟨r, rfl⟩ : ∃ r, q = 3 * r + 2 := ⟨q / 3, by omega⟩
      have h1 := lucas3 (9 * r + 7) (3 * r + 2)
      rw [show (9 * r + 7) % 3 = 1 by omega, show (3 * r + 2) % 3 = 2 by omega,
        show (9 * r + 7) / 3 = 3 * r + 2 by omega,
        show (3 * r + 2) / 3 = r by omega,
        show Nat.choose 1 2 = 0 by decide] at h1
      have h2 : Nat.choose (9 * r + 7) (3 * r + 2) % 3 =
          (0 * Nat.choose (3 * r + 2) r) % 3 := h1
      have e : 3 * (3 * r + 2) + 1 = 9 * r + 7 := by ring
      rw [e]
      omega

private theorem choose_pred_mod_three_eq_one_iff : ∀ n : ℕ, 1 ≤ n →
    (Nat.choose (3 * n - 1) (n - 1) % 3 = 1 ↔ ∃ b : ℕ, n = 3 ^ b) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hcases with h | h | h
    · obtain ⟨q, rfl⟩ : ∃ q, n = 3 * q := ⟨n / 3, by omega⟩
      have hq : 1 ≤ q := by omega
      have hih := ih q (by omega) hq
      have h1 := lucas3 (9 * q - 1) (3 * q - 1)
      rw [show (9 * q - 1) % 3 = 2 by omega, show (3 * q - 1) % 3 = 2 by omega,
        show (9 * q - 1) / 3 = 3 * q - 1 by omega,
        show (3 * q - 1) / 3 = q - 1 by omega,
        show Nat.choose 2 2 = 1 by decide] at h1
      have h2 : Nat.choose (9 * q - 1) (3 * q - 1) % 3 =
          (1 * Nat.choose (3 * q - 1) (q - 1)) % 3 := h1
      have e : 3 * (3 * q) - 1 = 9 * q - 1 := by omega
      rw [e]
      constructor
      · intro hmod
        have hqmod : Nat.choose (3 * q - 1) (q - 1) % 3 = 1 := by omega
        obtain ⟨b, hb⟩ := hih.mp hqmod
        exact ⟨b + 1, by rw [hb, pow_succ']⟩
      · rintro ⟨b, hb⟩
        cases b with
        | zero => omega
        | succ b =>
          rw [pow_succ'] at hb
          have hqeq : q = 3 ^ b := by omega
          have hqmod := hih.mpr ⟨b, hqeq⟩
          omega
    · obtain ⟨q, rfl⟩ : ∃ q, n = 3 * q + 1 := ⟨n / 3, by omega⟩
      have h1 := lucas3 (9 * q + 2) (3 * q)
      rw [show (9 * q + 2) % 3 = 2 by omega, show (3 * q) % 3 = 0 by omega,
        show (9 * q + 2) / 3 = 3 * q by omega,
        show (3 * q) / 3 = q by omega,
        show Nat.choose 2 0 = 1 by decide] at h1
      have h2 : Nat.choose (9 * q + 2) (3 * q) % 3 =
          (1 * Nat.choose (3 * q) q) % 3 := h1
      have e : 3 * (3 * q + 1) - 1 = 9 * q + 2 := by omega
      have e2 : 3 * q + 1 - 1 = 3 * q := by omega
      rw [e, e2]
      rcases Nat.eq_zero_or_pos q with hq | hq
      · subst hq
        constructor
        · intro _
          exact ⟨0, rfl⟩
        · intro _
          decide
      · have hdvd := three_dvd_choose_three_mul q hq
        constructor
        · intro hmod
          omega
        · rintro ⟨b, hb⟩
          cases b with
          | zero => omega
          | succ b =>
            have hdvd2 : 3 ∣ 3 ^ (b + 1) := dvd_pow_self 3 (by omega)
            omega
    · obtain ⟨q, rfl⟩ : ∃ q, n = 3 * q + 2 := ⟨n / 3, by omega⟩
      have hne := choose_three_mul_add_one_mod_three_ne_two q
      have h1 := lucas3 (9 * q + 5) (3 * q + 1)
      rw [show (9 * q + 5) % 3 = 2 by omega, show (3 * q + 1) % 3 = 1 by omega,
        show (9 * q + 5) / 3 = 3 * q + 1 by omega,
        show (3 * q + 1) / 3 = q by omega,
        show Nat.choose 2 1 = 2 by decide] at h1
      have h2 : Nat.choose (9 * q + 5) (3 * q + 1) % 3 =
          (2 * Nat.choose (3 * q + 1) q) % 3 := h1
      have e : 3 * (3 * q + 2) - 1 = 9 * q + 5 := by omega
      have e2 : 3 * q + 2 - 1 = 3 * q + 1 := by omega
      rw [e, e2]
      constructor
      · intro hmod
        omega
      · rintro ⟨b, hb⟩
        cases b with
        | zero => omega
        | succ b =>
          have hdvd2 : 3 ∣ 3 ^ (b + 1) := dvd_pow_self 3 (by omega)
          omega

private theorem choose_three_mul_succ (t : ℕ) :
    Nat.choose (3 * (t + 1)) (t + 1) = 3 * Nat.choose (3 * t + 2) t := by
  have h := Nat.add_one_mul_choose_eq (3 * t + 2) t
  rw [show 3 * t + 2 + 1 = 3 * (t + 1) by ring] at h
  have h3 : Nat.choose (3 * (t + 1)) (t + 1) * (t + 1) =
      (3 * Nat.choose (3 * t + 2) t) * (t + 1) := by
    rw [← h]
    ring
  exact mul_right_cancel₀ (by omega : t + 1 ≠ 0) h3

end A005809ModNineAux

theorem Conjectures.Oeis.A005809ModNineCharacterization :
    (∀ n : ℕ, 1 ≤ n → (Nat.ModEq 9 (Nat.choose (3 * n) n) 3 ↔
      ∃ b : ℕ, n = 3 ^ b)) := by
  intro n hn
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  have hid := A005809ModNineAux.choose_three_mul_succ t
  have hG := A005809ModNineAux.choose_pred_mod_three_eq_one_iff (t + 1) (by omega)
  rw [show 3 * (t + 1) - 1 = 3 * t + 2 by omega,
    show t + 1 - 1 = t by omega] at hG
  rw [hid]
  constructor
  · intro h
    apply hG.mp
    unfold Nat.ModEq at h
    omega
  · intro h
    have hC := hG.mpr h
    unfold Nat.ModEq
    omega
