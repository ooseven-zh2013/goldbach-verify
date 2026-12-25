import Mathlib

theorem Conjectures.Collatz.SyracuseDescentResidues : (∀ n : ℕ, Odd n → 1 < n → (n % 16 = 1 → 4 ∣ 3 * n + 1 ∧ Odd ((3 * n + 1) / 4) ∧ 4 ∣ 3 * ((3 * n + 1) / 4) + 1 ∧ (3 * ((3 * n + 1) / 4) + 1) / 4 < n) ∧ (n % 16 = 9 → 4 ∣ 3 * n + 1 ∧ Odd ((3 * n + 1) / 4) ∧ Odd ((3 * ((3 * n + 1) / 4) + 1) / 2))) := by
  intro n _ hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 16 * q + 1 := ⟨n / 16, by omega⟩
    subst hq
    have hA : (3 * (16 * q + 1) + 1) / 4 = 12 * q + 1 := by omega
    rw [hA]
    refine ⟨⟨12 * q + 1, by ring⟩, ⟨6 * q, by ring⟩, ⟨9 * q + 1, by ring⟩, by omega⟩
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 16 * q + 9 := ⟨n / 16, by omega⟩
    subst hq
    have hA : (3 * (16 * q + 9) + 1) / 4 = 12 * q + 7 := by omega
    have hB : (3 * (12 * q + 7) + 1) / 2 = 18 * q + 11 := by omega
    rw [hA, hB]
    exact ⟨⟨12 * q + 7, by ring⟩, ⟨6 * q + 3, by ring⟩, ⟨9 * q + 5, by ring⟩⟩

theorem Conjectures.OddPerfect.TwoComponentImpossible : (∀ p a q b : ℕ, Nat.Prime p → p % 4 = 1 → a % 4 = 1 → Nat.Prime q → q % 2 = 1 → 2 ≤ b → b % 2 = 0 → (∑ i ∈ Finset.range (a + 1), p ^ i) * (∑ i ∈ Finset.range (b + 1), q ^ i) ≠ 2 * p ^ a * q ^ b) := by
  intro p a q b hp hp4 _ha4 hq hq2 _hb2 _hbeven heq
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    omega
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have key1 : ∀ a : ℕ, 4 * (∑ i ∈ Finset.range (a + 1), p ^ i) ≤ 5 * p ^ a := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Finset.sum_range_succ]
      have h1 : 5 * p ^ a ≤ p ^ (a + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ hp5
      nlinarith [ih, h1, pow_pos (show 0 < p by omega) a]
  have key2 : ∀ b : ℕ, 2 * (∑ i ∈ Finset.range (b + 1), q ^ i) ≤ 3 * q ^ b := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Finset.sum_range_succ]
      have h1 : 3 * q ^ b ≤ q ^ (b + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ hq3
      nlinarith [ih, h1, pow_pos (show 0 < q by omega) b]
  have hmul := Nat.mul_le_mul (key1 a) (key2 b)
  have hpos : 0 < p ^ a * q ^ b :=
    Nat.mul_pos (pow_pos (by omega) a) (pow_pos (by omega) b)
  nlinarith [hmul, heq, hpos]

