import Mathlib
#check @Int.fract_add_intCast
#check @Int.fract_intCast_add
#check @Int.fract_add_natCast
#check @Int.floor_add_intCast
#check @Int.fract_eq_zero_iff
#check @Int.fract_eq_self
#check @Int.fract_nonneg
#check @Int.fract_lt_one
#check @Int.fract_neg
#check @Int.fract_add_one
#check @IsCompact.exists_isMaxOn
#check @IsCompact.inter_right
#check @isCompact_Icc
#check @isClosed_le
#check @padicValNat.mul
#check @padicValNat.eq_zero_of_not_dvd
#check @padicValNat.prime_pow
#check @padicValNat.pow
#check @padicValNat.self
#check @Nat.choose_mul
#check @Nat.Prime.two_le
#check @exists_between
#check @exists_pos_lt
#check @Nat.odd_choose_iff
#check @Nat.choose_odd_iff
#check @padicValNat.choose
#check @Nat.factorization_choose
#check @Nat.Prime.factorization_choose
#check @Nat.choose_modEq_choose_mul_choose
#check @Nat.add_choose
#check @Nat.choose_symm
#check @Finset.sum_range_succ
#check @Finset.single_le_sum

theorem D3Collatz : ∀ n : ℕ, Odd n →
    (n % 8 = 3 → Odd ((3 * n + 1) / 2) ∧ 4 ∣ 3 * ((3 * n + 1) / 2) + 1) ∧
    (n % 8 = 7 → Odd ((3 * n + 1) / 2) ∧ Odd ((3 * ((3 * n + 1) / 2) + 1) / 2)) := by
  intro n _
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 8 * q + 3 := ⟨n / 8, by omega⟩
    subst hq
    have hm : (3 * (8 * q + 3) + 1) / 2 = 12 * q + 5 := by omega
    rw [hm]
    exact ⟨⟨6 * q + 2, by ring⟩, ⟨9 * q + 4, by ring⟩⟩
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 8 * q + 7 := ⟨n / 8, by omega⟩
    subst hq
    have hm : (3 * (8 * q + 7) + 1) / 2 = 12 * q + 11 := by omega
    rw [hm]
    refine ⟨⟨6 * q + 5, by ring⟩, ⟨9 * q + 8, by omega⟩⟩

theorem D3OddPerfect : ∀ p a : ℕ, Nat.Prime p → p % 4 = 1 → a % 4 = 1 →
    4 * (∑ i ∈ Finset.range (a + 1), p ^ i) ≤ 5 * p ^ a ∧
    p ^ a < ∑ i ∈ Finset.range (a + 1), p ^ i := by
  intro p a hp hp4 ha4
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    omega
  have key : ∀ a : ℕ, 4 * (∑ i ∈ Finset.range (a + 1), p ^ i) ≤ 5 * p ^ a := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Finset.sum_range_succ]
      have h1 : 5 * p ^ a ≤ p ^ (a + 1) := by
        rw [pow_succ]
        exact Nat.mul_le_mul_right _ hp5
      have h2 : p ^ (a + 1) = p ^ a * p := pow_succ p a
      nlinarith [ih, h1, pow_pos (show 0 < p by omega) a]
  refine ⟨key a, ?_⟩
  have ha1 : 1 ≤ a := by omega
  rw [Finset.sum_range_succ]
  have hmem : 0 ∈ Finset.range a := Finset.mem_range.mpr ha1
  have hle : p ^ 0 ≤ ∑ i ∈ Finset.range a, p ^ i :=
    Finset.single_le_sum (fun i _ => Nat.zero_le _) hmem
  simp at hle
  omega
