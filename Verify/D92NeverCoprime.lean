import Mathlib

theorem Conjectures.ArxivProblems.EvenBandThreeAdicNeverCoprime : (∀ t : ℕ, Nat.Coprime (3 ^ 13 + 2) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (3 ^ 15 + 2) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (2 * 3 ^ 16 + 1) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (2 * 3 ^ 17 + 1) (2 ^ (6 * t) + 2)) := by
  -- If (-2)^e = -1 in ZMod A with A odd, then A is coprime to 2^(6t)+2:
  -- in ZMod d (d = gcd), (-2)^(6t) = -2, raising to e gives 1 = -1, so d | 2.
  have key : ∀ A e : ℕ, Odd A → (-2 : ZMod A) ^ e = -1 →
      ∀ t : ℕ, Nat.Coprime A (2 ^ (6 * t) + 2) := by
    intro A e hodd h t
    set d := Nat.gcd A (2 ^ (6 * t) + 2) with hd
    have hdA : d ∣ A := Nat.gcd_dvd_left _ _
    have hdM : d ∣ 2 ^ (6 * t) + 2 := Nat.gcd_dvd_right _ _
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdM (by positivity)
    haveI : NeZero d := ⟨by omega⟩
    have h' : (-2 : ZMod d) ^ e = -1 := by
      have h2 := congrArg (ZMod.castHom hdA (ZMod d)) h
      simpa using h2
    have hM : (-2 : ZMod d) ^ (6 * t) = -2 := by
      have h0 : ((2 ^ (6 * t) + 2 : ℕ) : ZMod d) = 0 :=
        (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hdM
      push_cast at h0
      have h1 : (2 : ZMod d) ^ (6 * t) = -2 := eq_neg_of_add_eq_zero_left h0
      rw [neg_pow, Even.neg_one_pow ⟨3 * t, by ring⟩, one_mul]
      exact h1
    have hcontra : (1 : ZMod d) = -1 := by
      calc (1 : ZMod d) = (-1 : ZMod d) ^ (6 * t) := by
            rw [Even.neg_one_pow ⟨3 * t, by ring⟩]
        _ = ((-2 : ZMod d) ^ e) ^ (6 * t) := by rw [h']
        _ = ((-2 : ZMod d) ^ (6 * t)) ^ e := by
            rw [← pow_mul, ← pow_mul, mul_comm e (6 * t)]
        _ = (-2 : ZMod d) ^ e := by rw [hM]
        _ = -1 := h'
    have h2d : d ∣ 2 := by
      have h2 : (2 : ZMod d) = 0 := by linear_combination hcontra
      have h3 : ((2 : ℕ) : ZMod d) = 0 := by exact_mod_cast h2
      exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp h3
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp h2d with h1 | h2
    · show Nat.gcd A (2 ^ (6 * t) + 2) = 1
      rw [← hd]; exact h1
    · exfalso
      rw [h2] at hdA
      obtain ⟨j, hj⟩ := hodd
      obtain ⟨k, hk⟩ := hdA
      omega
  -- If (-2)^e = c in ZMod A with c^3 = 1 and gcd(A, c-1) = 1, then A is
  -- coprime to 2^(6t)+2: in ZMod d, c = c^(6t) = (c^3)^(2t) = 1, so d | c-1.
  have key3 : ∀ A e c : ℕ, Nat.Coprime A (c - 1) → 1 ≤ c →
      (-2 : ZMod A) ^ e = (c : ZMod A) → ((c : ℕ) : ZMod A) ^ 3 = 1 →
      ∀ t : ℕ, Nat.Coprime A (2 ^ (6 * t) + 2) := by
    intro A e c hcop hc1 h hc3 t
    set d := Nat.gcd A (2 ^ (6 * t) + 2) with hd
    have hdA : d ∣ A := Nat.gcd_dvd_left _ _
    have hdM : d ∣ 2 ^ (6 * t) + 2 := Nat.gcd_dvd_right _ _
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdM (by positivity)
    haveI : NeZero d := ⟨by omega⟩
    have h' : (-2 : ZMod d) ^ e = (c : ZMod d) := by
      have h2 := congrArg (ZMod.castHom hdA (ZMod d)) h
      simpa using h2
    have hc3' : ((c : ℕ) : ZMod d) ^ 3 = 1 := by
      have h2 := congrArg (ZMod.castHom hdA (ZMod d)) hc3
      simpa using h2
    have hM : (-2 : ZMod d) ^ (6 * t) = -2 := by
      have h0 : ((2 ^ (6 * t) + 2 : ℕ) : ZMod d) = 0 :=
        (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hdM
      push_cast at h0
      have h1 : (2 : ZMod d) ^ (6 * t) = -2 := eq_neg_of_add_eq_zero_left h0
      rw [neg_pow, Even.neg_one_pow ⟨3 * t, by ring⟩, one_mul]
      exact h1
    have hc1' : ((c : ℕ) : ZMod d) = 1 := by
      calc ((c : ℕ) : ZMod d) = (-2 : ZMod d) ^ e := h'.symm
        _ = ((-2 : ZMod d) ^ (6 * t)) ^ e := by rw [hM]
        _ = ((-2 : ZMod d) ^ e) ^ (6 * t) := by
            rw [← pow_mul, ← pow_mul, mul_comm (6 * t) e]
        _ = ((c : ℕ) : ZMod d) ^ (6 * t) := by rw [h']
        _ = (((c : ℕ) : ZMod d) ^ 3) ^ (2 * t) := by
            rw [show 6 * t = 3 * (2 * t) by ring, pow_mul]
        _ = 1 := by rw [hc3']; simp
    have hmod : c ≡ 1 [MOD d] :=
      (ZMod.natCast_eq_natCast_iff c 1 d).mp (by simpa using hc1')
    have hdvd : d ∣ c - 1 := (Nat.modEq_iff_dvd' hc1).mp hmod
    have hdg : d ∣ Nat.gcd A (c - 1) := Nat.dvd_gcd hdA hdvd
    have hcop' : Nat.gcd A (c - 1) = 1 := hcop
    rw [hcop'] at hdg
    show Nat.gcd A (2 ^ (6 * t) + 2) = 1
    rw [← hd]; exact Nat.dvd_one.mp hdg
  -- A13 = 3^13+2 = 1594325: (-2)^159430 = -1
  have hpow13 : (-2 : ZMod 1594325) ^ 159430 = -1 := by
    have s0 : (-2 : ZMod 1594325) ^ (2 ^ 0) = 1594323 := by decide
    have s1 : (-2 : ZMod 1594325) ^ (2 ^ 1) = 4 := by
      rw [show (2 : ℕ) ^ 1 = 2 ^ 0 * 2 by norm_num, pow_mul, s0]; decide
    have s2 : (-2 : ZMod 1594325) ^ (2 ^ 2) = 16 := by
      rw [show (2 : ℕ) ^ 2 = 2 ^ 1 * 2 by norm_num, pow_mul, s1]; decide
    have s3 : (-2 : ZMod 1594325) ^ (2 ^ 3) = 256 := by
      rw [show (2 : ℕ) ^ 3 = 2 ^ 2 * 2 by norm_num, pow_mul, s2]; decide
    have s4 : (-2 : ZMod 1594325) ^ (2 ^ 4) = 65536 := by
      rw [show (2 : ℕ) ^ 4 = 2 ^ 3 * 2 by norm_num, pow_mul, s3]; decide
    have s5 : (-2 : ZMod 1594325) ^ (2 ^ 5) = 1450071 := by
      rw [show (2 : ℕ) ^ 5 = 2 ^ 4 * 2 by norm_num, pow_mul, s4]; decide
    have s6 : (-2 : ZMod 1594325) ^ (2 ^ 6) = 86616 := by
      rw [show (2 : ℕ) ^ 6 = 2 ^ 5 * 2 by norm_num, pow_mul, s5]; decide
    have s7 : (-2 : ZMod 1594325) ^ (2 ^ 7) = 1032331 := by
      rw [show (2 : ℕ) ^ 7 = 2 ^ 6 * 2 by norm_num, pow_mul, s6]; decide
    have s8 : (-2 : ZMod 1594325) ^ (2 ^ 8) = 1473536 := by
      rw [show (2 : ℕ) ^ 8 = 2 ^ 7 * 2 by norm_num, pow_mul, s7]; decide
    have s9 : (-2 : ZMod 1594325) ^ (2 ^ 9) = 314446 := by
      rw [show (2 : ℕ) ^ 9 = 2 ^ 8 * 2 by norm_num, pow_mul, s8]; decide
    have s10 : (-2 : ZMod 1594325) ^ (2 ^ 10) = 1033391 := by
      rw [show (2 : ℕ) ^ 10 = 2 ^ 9 * 2 by norm_num, pow_mul, s9]; decide
    have s11 : (-2 : ZMod 1594325) ^ (2 ^ 11) = 536306 := by
      rw [show (2 : ℕ) ^ 11 = 2 ^ 10 * 2 by norm_num, pow_mul, s10]; decide
    have s12 : (-2 : ZMod 1594325) ^ (2 ^ 12) = 1518336 := by
      rw [show (2 : ℕ) ^ 12 = 2 ^ 11 * 2 by norm_num, pow_mul, s11]; decide
    have s13 : (-2 : ZMod 1594325) ^ (2 ^ 13) = 1277296 := by
      rw [show (2 : ℕ) ^ 13 = 2 ^ 12 * 2 by norm_num, pow_mul, s12]; decide
    have s14 : (-2 : ZMod 1594325) ^ (2 ^ 14) = 1138841 := by
      rw [show (2 : ℕ) ^ 14 = 2 ^ 13 * 2 by norm_num, pow_mul, s13]; decide
    have s15 : (-2 : ZMod 1594325) ^ (2 ^ 15) = 944981 := by
      rw [show (2 : ℕ) ^ 15 = 2 ^ 14 * 2 by norm_num, pow_mul, s14]; decide
    have s16 : (-2 : ZMod 1594325) ^ (2 ^ 16) = 1280561 := by
      rw [show (2 : ℕ) ^ 16 = 2 ^ 15 * 2 by norm_num, pow_mul, s15]; decide
    have s17 : (-2 : ZMod 1594325) ^ (2 ^ 17) = 1467596 := by
      rw [show (2 : ℕ) ^ 17 = 2 ^ 16 * 2 by norm_num, pow_mul, s16]; decide
    rw [show 159430 = 2 ^ 1 + 2 ^ 2 + 2 ^ 6 + 2 ^ 7 + 2 ^ 9 + 2 ^ 10 + 2 ^ 11 + 2 ^ 13 + 2 ^ 14 + 2 ^ 17 by norm_num, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, s1, s2, s6, s7, s9, s10, s11, s13, s14, s17]; decide
  -- A15 = 3^15+2 = 14348909: (-2)^7174454 = -1
  have hpow15 : (-2 : ZMod 14348909) ^ 7174454 = -1 := by
    have s0 : (-2 : ZMod 14348909) ^ (2 ^ 0) = 14348907 := by decide
    have s1 : (-2 : ZMod 14348909) ^ (2 ^ 1) = 4 := by
      rw [show (2 : ℕ) ^ 1 = 2 ^ 0 * 2 by norm_num, pow_mul, s0]; decide
    have s2 : (-2 : ZMod 14348909) ^ (2 ^ 2) = 16 := by
      rw [show (2 : ℕ) ^ 2 = 2 ^ 1 * 2 by norm_num, pow_mul, s1]; decide
    have s3 : (-2 : ZMod 14348909) ^ (2 ^ 3) = 256 := by
      rw [show (2 : ℕ) ^ 3 = 2 ^ 2 * 2 by norm_num, pow_mul, s2]; decide
    have s4 : (-2 : ZMod 14348909) ^ (2 ^ 4) = 65536 := by
      rw [show (2 : ℕ) ^ 4 = 2 ^ 3 * 2 by norm_num, pow_mul, s3]; decide
    have s5 : (-2 : ZMod 14348909) ^ (2 ^ 5) = 4643505 := by
      rw [show (2 : ℕ) ^ 5 = 2 ^ 4 * 2 by norm_num, pow_mul, s4]; decide
    have s6 : (-2 : ZMod 14348909) ^ (2 ^ 6) = 4432907 := by
      rw [show (2 : ℕ) ^ 6 = 2 ^ 5 * 2 by norm_num, pow_mul, s5]; decide
    have s7 : (-2 : ZMod 14348909) ^ (2 ^ 7) = 5782057 := by
      rw [show (2 : ℕ) ^ 7 = 2 ^ 6 * 2 by norm_num, pow_mul, s6]; decide
    have s8 : (-2 : ZMod 14348909) ^ (2 ^ 8) = 22335 := by
      rw [show (2 : ℕ) ^ 8 = 2 ^ 7 * 2 by norm_num, pow_mul, s7]; decide
    have s9 : (-2 : ZMod 14348909) ^ (2 ^ 9) = 10989319 := by
      rw [show (2 : ℕ) ^ 9 = 2 ^ 8 * 2 by norm_num, pow_mul, s8]; decide
    have s10 : (-2 : ZMod 14348909) ^ (2 ^ 10) = 7497609 := by
      rw [show (2 : ℕ) ^ 10 = 2 ^ 9 * 2 by norm_num, pow_mul, s9]; decide
    have s11 : (-2 : ZMod 14348909) ^ (2 ^ 11) = 8232850 := by
      rw [show (2 : ℕ) ^ 11 = 2 ^ 10 * 2 by norm_num, pow_mul, s10]; decide
    have s12 : (-2 : ZMod 14348909) ^ (2 ^ 12) = 6819381 := by
      rw [show (2 : ℕ) ^ 12 = 2 ^ 11 * 2 by norm_num, pow_mul, s11]; decide
    have s13 : (-2 : ZMod 14348909) ^ (2 ^ 13) = 4088701 := by
      rw [show (2 : ℕ) ^ 13 = 2 ^ 12 * 2 by norm_num, pow_mul, s12]; decide
    have s14 : (-2 : ZMod 14348909) ^ (2 ^ 14) = 6807680 := by
      rw [show (2 : ℕ) ^ 14 = 2 ^ 13 * 2 by norm_num, pow_mul, s13]; decide
    have s15 : (-2 : ZMod 14348909) ^ (2 ^ 15) = 13273657 := by
      rw [show (2 : ℕ) ^ 15 = 2 ^ 14 * 2 by norm_num, pow_mul, s14]; decide
    have s16 : (-2 : ZMod 14348909) ^ (2 ^ 16) = 3520829 := by
      rw [show (2 : ℕ) ^ 16 = 2 ^ 15 * 2 by norm_num, pow_mul, s15]; decide
    have s17 : (-2 : ZMod 14348909) ^ (2 ^ 17) = 13477415 := by
      rw [show (2 : ℕ) ^ 17 = 2 ^ 16 * 2 by norm_num, pow_mul, s16]; decide
    have s18 : (-2 : ZMod 14348909) ^ (2 ^ 18) = 14038666 := by
      rw [show (2 : ℕ) ^ 18 = 2 ^ 17 * 2 by norm_num, pow_mul, s17]; decide
    have s19 : (-2 : ZMod 14348909) ^ (2 ^ 19) = 12586386 := by
      rw [show (2 : ℕ) ^ 19 = 2 ^ 18 * 2 by norm_num, pow_mul, s18]; decide
    have s20 : (-2 : ZMod 14348909) ^ (2 ^ 20) = 5922665 := by
      rw [show (2 : ℕ) ^ 20 = 2 ^ 19 * 2 by norm_num, pow_mul, s19]; decide
    have s21 : (-2 : ZMod 14348909) ^ (2 ^ 21) = 757738 := by
      rw [show (2 : ℕ) ^ 21 = 2 ^ 20 * 2 by norm_num, pow_mul, s20]; decide
    have s22 : (-2 : ZMod 14348909) ^ (2 ^ 22) = 9631918 := by
      rw [show (2 : ℕ) ^ 22 = 2 ^ 21 * 2 by norm_num, pow_mul, s21]; decide
    rw [show 7174454 = 2 ^ 1 + 2 ^ 2 + 2 ^ 4 + 2 ^ 5 + 2 ^ 8 + 2 ^ 11 + 2 ^ 12 + 2 ^ 13 + 2 ^ 14 + 2 ^ 16 + 2 ^ 18 + 2 ^ 19 + 2 ^ 21 + 2 ^ 22 by norm_num, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, s1, s2, s4, s5, s8, s11, s12, s13, s14, s16, s18, s19, s21, s22]; decide
  -- B16 = 2*3^16+1 = 86093443: (-2)^28697814 = 29680860, a cube root of 1
  have hpow16 : (-2 : ZMod 86093443) ^ 28697814 = 29680860 := by
    have s0 : (-2 : ZMod 86093443) ^ (2 ^ 0) = 86093441 := by decide
    have s1 : (-2 : ZMod 86093443) ^ (2 ^ 1) = 4 := by
      rw [show (2 : ℕ) ^ 1 = 2 ^ 0 * 2 by norm_num, pow_mul, s0]; decide
    have s2 : (-2 : ZMod 86093443) ^ (2 ^ 2) = 16 := by
      rw [show (2 : ℕ) ^ 2 = 2 ^ 1 * 2 by norm_num, pow_mul, s1]; decide
    have s3 : (-2 : ZMod 86093443) ^ (2 ^ 3) = 256 := by
      rw [show (2 : ℕ) ^ 3 = 2 ^ 2 * 2 by norm_num, pow_mul, s2]; decide
    have s4 : (-2 : ZMod 86093443) ^ (2 ^ 4) = 65536 := by
      rw [show (2 : ℕ) ^ 4 = 2 ^ 3 * 2 by norm_num, pow_mul, s3]; decide
    have s5 : (-2 : ZMod 86093443) ^ (2 ^ 5) = 76388589 := by
      rw [show (2 : ℕ) ^ 5 = 2 ^ 4 * 2 by norm_num, pow_mul, s4]; decide
    have s6 : (-2 : ZMod 86093443) ^ (2 ^ 6) = 30761948 := by
      rw [show (2 : ℕ) ^ 6 = 2 ^ 5 * 2 by norm_num, pow_mul, s5]; decide
    have s7 : (-2 : ZMod 86093443) ^ (2 ^ 7) = 74618559 := by
      rw [show (2 : ℕ) ^ 7 = 2 ^ 6 * 2 by norm_num, pow_mul, s6]; decide
    have s8 : (-2 : ZMod 86093443) ^ (2 ^ 8) = 15313839 := by
      rw [show (2 : ℕ) ^ 8 = 2 ^ 7 * 2 by norm_num, pow_mul, s7]; decide
    have s9 : (-2 : ZMod 86093443) ^ (2 ^ 9) = 33512172 := by
      rw [show (2 : ℕ) ^ 9 = 2 ^ 8 * 2 by norm_num, pow_mul, s8]; decide
    have s10 : (-2 : ZMod 86093443) ^ (2 ^ 10) = 39545637 := by
      rw [show (2 : ℕ) ^ 10 = 2 ^ 9 * 2 by norm_num, pow_mul, s9]; decide
    have s11 : (-2 : ZMod 86093443) ^ (2 ^ 11) = 60252376 := by
      rw [show (2 : ℕ) ^ 11 = 2 ^ 10 * 2 by norm_num, pow_mul, s10]; decide
    have s12 : (-2 : ZMod 86093443) ^ (2 ^ 12) = 26111713 := by
      rw [show (2 : ℕ) ^ 12 = 2 ^ 11 * 2 by norm_num, pow_mul, s11]; decide
    have s13 : (-2 : ZMod 86093443) ^ (2 ^ 13) = 57096833 := by
      rw [show (2 : ℕ) ^ 13 = 2 ^ 12 * 2 by norm_num, pow_mul, s12]; decide
    have s14 : (-2 : ZMod 86093443) ^ (2 ^ 14) = 19081904 := by
      rw [show (2 : ℕ) ^ 14 = 2 ^ 13 * 2 by norm_num, pow_mul, s13]; decide
    have s15 : (-2 : ZMod 86093443) ^ (2 ^ 15) = 15393495 := by
      rw [show (2 : ℕ) ^ 15 = 2 ^ 14 * 2 by norm_num, pow_mul, s14]; decide
    have s16 : (-2 : ZMod 86093443) ^ (2 ^ 16) = 56100203 := by
      rw [show (2 : ℕ) ^ 16 = 2 ^ 15 * 2 by norm_num, pow_mul, s15]; decide
    have s17 : (-2 : ZMod 86093443) ^ (2 ^ 17) = 13398779 := by
      rw [show (2 : ℕ) ^ 17 = 2 ^ 16 * 2 by norm_num, pow_mul, s16]; decide
    have s18 : (-2 : ZMod 86093443) ^ (2 ^ 18) = 65740661 := by
      rw [show (2 : ℕ) ^ 18 = 2 ^ 17 * 2 by norm_num, pow_mul, s17]; decide
    have s19 : (-2 : ZMod 86093443) ^ (2 ^ 19) = 61322086 := by
      rw [show (2 : ℕ) ^ 19 = 2 ^ 18 * 2 by norm_num, pow_mul, s18]; decide
    have s20 : (-2 : ZMod 86093443) ^ (2 ^ 20) = 46506210 := by
      rw [show (2 : ℕ) ^ 20 = 2 ^ 19 * 2 by norm_num, pow_mul, s19]; decide
    have s21 : (-2 : ZMod 86093443) ^ (2 ^ 21) = 60506677 := by
      rw [show (2 : ℕ) ^ 21 = 2 ^ 20 * 2 by norm_num, pow_mul, s20]; decide
    have s22 : (-2 : ZMod 86093443) ^ (2 ^ 22) = 73397781 := by
      rw [show (2 : ℕ) ^ 22 = 2 ^ 21 * 2 by norm_num, pow_mul, s21]; decide
    have s23 : (-2 : ZMod 86093443) ^ (2 ^ 23) = 80399237 := by
      rw [show (2 : ℕ) ^ 23 = 2 ^ 22 * 2 by norm_num, pow_mul, s22]; decide
    have s24 : (-2 : ZMod 86093443) ^ (2 ^ 24) = 72121877 := by
      rw [show (2 : ℕ) ^ 24 = 2 ^ 23 * 2 by norm_num, pow_mul, s23]; decide
    rw [show 28697814 = 2 ^ 1 + 2 ^ 2 + 2 ^ 4 + 2 ^ 6 + 2 ^ 7 + 2 ^ 10 + 2 ^ 13 + 2 ^ 14 + 2 ^ 15 + 2 ^ 16 + 2 ^ 18 + 2 ^ 20 + 2 ^ 21 + 2 ^ 23 + 2 ^ 24 by norm_num, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, s1, s2, s4, s6, s7, s10, s13, s14, s15, s16, s18, s20, s21, s23, s24]; decide
  have hc16 : ((29680860 : ℕ) : ZMod 86093443) ^ 3 = 1 := by decide
  -- B17 = 2*3^17+1 = 258280327: (-2)^129140163 = -1
  have hpow17 : (-2 : ZMod 258280327) ^ 129140163 = -1 := by
    have s0 : (-2 : ZMod 258280327) ^ (2 ^ 0) = 258280325 := by decide
    have s1 : (-2 : ZMod 258280327) ^ (2 ^ 1) = 4 := by
      rw [show (2 : ℕ) ^ 1 = 2 ^ 0 * 2 by norm_num, pow_mul, s0]; decide
    have s2 : (-2 : ZMod 258280327) ^ (2 ^ 2) = 16 := by
      rw [show (2 : ℕ) ^ 2 = 2 ^ 1 * 2 by norm_num, pow_mul, s1]; decide
    have s3 : (-2 : ZMod 258280327) ^ (2 ^ 3) = 256 := by
      rw [show (2 : ℕ) ^ 3 = 2 ^ 2 * 2 by norm_num, pow_mul, s2]; decide
    have s4 : (-2 : ZMod 258280327) ^ (2 ^ 4) = 65536 := by
      rw [show (2 : ℕ) ^ 4 = 2 ^ 3 * 2 by norm_num, pow_mul, s3]; decide
    have s5 : (-2 : ZMod 258280327) ^ (2 ^ 5) = 162482064 := by
      rw [show (2 : ℕ) ^ 5 = 2 ^ 4 * 2 by norm_num, pow_mul, s4]; decide
    have s6 : (-2 : ZMod 258280327) ^ (2 ^ 6) = 216738719 := by
      rw [show (2 : ℕ) ^ 6 = 2 ^ 5 * 2 by norm_num, pow_mul, s5]; decide
    have s7 : (-2 : ZMod 258280327) ^ (2 ^ 7) = 24768624 := by
      rw [show (2 : ℕ) ^ 7 = 2 ^ 6 * 2 by norm_num, pow_mul, s6]; decide
    have s8 : (-2 : ZMod 258280327) ^ (2 ^ 8) = 255661394 := by
      rw [show (2 : ℕ) ^ 8 = 2 ^ 7 * 2 by norm_num, pow_mul, s7]; decide
    have s9 : (-2 : ZMod 258280327) ^ (2 ^ 9) = 175975004 := by
      rw [show (2 : ℕ) ^ 9 = 2 ^ 8 * 2 by norm_num, pow_mul, s8]; decide
    have s10 : (-2 : ZMod 258280327) ^ (2 ^ 10) = 108791409 := by
      rw [show (2 : ℕ) ^ 10 = 2 ^ 9 * 2 by norm_num, pow_mul, s9]; decide
    have s11 : (-2 : ZMod 258280327) ^ (2 ^ 11) = 211669203 := by
      rw [show (2 : ℕ) ^ 11 = 2 ^ 10 * 2 by norm_num, pow_mul, s10]; decide
    have s12 : (-2 : ZMod 258280327) ^ (2 ^ 12) = 108051970 := by
      rw [show (2 : ℕ) ^ 12 = 2 ^ 11 * 2 by norm_num, pow_mul, s11]; decide
    have s13 : (-2 : ZMod 258280327) ^ (2 ^ 13) = 253589038 := by
      rw [show (2 : ℕ) ^ 13 = 2 ^ 12 * 2 by norm_num, pow_mul, s12]; decide
    have s14 : (-2 : ZMod 258280327) ^ (2 ^ 14) = 125817851 := by
      rw [show (2 : ℕ) ^ 14 = 2 ^ 13 * 2 by norm_num, pow_mul, s13]; decide
    have s15 : (-2 : ZMod 258280327) ^ (2 ^ 15) = 215143393 := by
      rw [show (2 : ℕ) ^ 15 = 2 ^ 14 * 2 by norm_num, pow_mul, s14]; decide
    have s16 : (-2 : ZMod 258280327) ^ (2 ^ 16) = 253630871 := by
      rw [show (2 : ℕ) ^ 16 = 2 ^ 15 * 2 by norm_num, pow_mul, s15]; decide
    have s17 : (-2 : ZMod 258280327) ^ (2 ^ 17) = 152567017 := by
      rw [show (2 : ℕ) ^ 17 = 2 ^ 16 * 2 by norm_num, pow_mul, s16]; decide
    have s18 : (-2 : ZMod 258280327) ^ (2 ^ 18) = 245441514 := by
      rw [show (2 : ℕ) ^ 18 = 2 ^ 17 * 2 by norm_num, pow_mul, s17]; decide
    have s19 : (-2 : ZMod 258280327) ^ (2 ^ 19) = 97996915 := by
      rw [show (2 : ℕ) ^ 19 = 2 ^ 18 * 2 by norm_num, pow_mul, s18]; decide
    have s20 : (-2 : ZMod 258280327) ^ (2 ^ 20) = 217622951 := by
      rw [show (2 : ℕ) ^ 20 = 2 ^ 19 * 2 by norm_num, pow_mul, s19]; decide
    have s21 : (-2 : ZMod 258280327) ^ (2 ^ 21) = 236130060 := by
      rw [show (2 : ℕ) ^ 21 = 2 ^ 20 * 2 by norm_num, pow_mul, s20]; decide
    have s22 : (-2 : ZMod 258280327) ^ (2 ^ 22) = 111675876 := by
      rw [show (2 : ℕ) ^ 22 = 2 ^ 21 * 2 by norm_num, pow_mul, s21]; decide
    have s23 : (-2 : ZMod 258280327) ^ (2 ^ 23) = 230541054 := by
      rw [show (2 : ℕ) ^ 23 = 2 ^ 22 * 2 by norm_num, pow_mul, s22]; decide
    have s24 : (-2 : ZMod 258280327) ^ (2 ^ 24) = 66052091 := by
      rw [show (2 : ℕ) ^ 24 = 2 ^ 23 * 2 by norm_num, pow_mul, s23]; decide
    have s25 : (-2 : ZMod 258280327) ^ (2 ^ 25) = 209939125 := by
      rw [show (2 : ℕ) ^ 25 = 2 ^ 24 * 2 by norm_num, pow_mul, s24]; decide
    have s26 : (-2 : ZMod 258280327) ^ (2 ^ 26) = 227090607 := by
      rw [show (2 : ℕ) ^ 26 = 2 ^ 25 * 2 by norm_num, pow_mul, s25]; decide
    rw [show 129140163 = 2 ^ 0 + 2 ^ 1 + 2 ^ 6 + 2 ^ 7 + 2 ^ 8 + 2 ^ 10 + 2 ^ 15 + 2 ^ 17 + 2 ^ 20 + 2 ^ 21 + 2 ^ 23 + 2 ^ 24 + 2 ^ 25 + 2 ^ 26 by norm_num, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, s0, s1, s6, s7, s8, s10, s15, s17, s20, s21, s23, s24, s25, s26]; decide
  intro t
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (3 : ℕ) ^ 13 + 2 = 1594325 by norm_num]
    exact key 1594325 159430 ⟨797162, by norm_num⟩ hpow13 t
  · rw [show (3 : ℕ) ^ 15 + 2 = 14348909 by norm_num]
    exact key 14348909 7174454 ⟨7174454, by norm_num⟩ hpow15 t
  · rw [show 2 * (3 : ℕ) ^ 16 + 1 = 86093443 by norm_num]
    exact key3 86093443 28697814 29680860 (by decide) (by norm_num)
      (by exact_mod_cast hpow16) hc16 t
  · rw [show 2 * (3 : ℕ) ^ 17 + 1 = 258280327 by norm_num]
    exact key 258280327 129140163 ⟨129140163, by norm_num⟩ hpow17 t
