import Mathlib

theorem Conjectures.ArxivProblems.EvenBandThreeAdicNeverCoprime : (∀ t : ℕ, Nat.Coprime (3 ^ 13 + 2) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (3 ^ 15 + 2) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (3 ^ 21 + 2) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (3 ^ 31 + 2) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (2 * 3 ^ 16 + 1) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (2 * 3 ^ 17 + 1) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (2 * 3 ^ 30 + 1) (2 ^ (6 * t) + 2)) := by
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
      simp only [map_pow, map_neg, map_ofNat, map_one] at h2
      exact h2
    have hM : (-2 : ZMod d) ^ (6 * t) = -2 := by
      have h0 : ((2 ^ (6 * t) + 2 : ℕ) : ZMod d) = 0 := by
        have hmod : 2 ^ (6 * t) + 2 ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr hdM
        simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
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
      have hmod : 2 ≡ 0 [MOD d] :=
        (ZMod.natCast_eq_natCast_iff 2 0 d).mp (by simpa using h3)
      exact Nat.modEq_zero_iff_dvd.mp hmod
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
      simp only [map_pow, map_neg, map_ofNat, map_natCast] at h2
      exact h2
    have hc3' : ((c : ℕ) : ZMod d) ^ 3 = 1 := by
      have h2 := congrArg (ZMod.castHom hdA (ZMod d)) hc3
      simp only [map_pow, map_natCast, map_one] at h2
      exact h2
    have hM : (-2 : ZMod d) ^ (6 * t) = -2 := by
      have h0 : ((2 ^ (6 * t) + 2 : ℕ) : ZMod d) = 0 := by
        have hmod : 2 ^ (6 * t) + 2 ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr hdM
        simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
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
    have hdvd : d ∣ c - 1 := (Nat.modEq_iff_dvd' hc1).mp hmod.symm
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
  -- A21 = 3^21+2 = 10460353205: (-2)^612074 = -1
  have hpow21 : (-2 : ZMod 10460353205) ^ 612074 = -1 := by
    have s0 : (-2 : ZMod 10460353205) ^ (2 ^ 0) = 10460353203 := by decide
    have s1 : (-2 : ZMod 10460353205) ^ (2 ^ 1) = 4 := by
      rw [show (2 : ℕ) ^ 1 = 2 ^ 0 * 2 by norm_num, pow_mul, s0]; decide
    have s2 : (-2 : ZMod 10460353205) ^ (2 ^ 2) = 16 := by
      rw [show (2 : ℕ) ^ 2 = 2 ^ 1 * 2 by norm_num, pow_mul, s1]; decide
    have s3 : (-2 : ZMod 10460353205) ^ (2 ^ 3) = 256 := by
      rw [show (2 : ℕ) ^ 3 = 2 ^ 2 * 2 by norm_num, pow_mul, s2]; decide
    have s4 : (-2 : ZMod 10460353205) ^ (2 ^ 4) = 65536 := by
      rw [show (2 : ℕ) ^ 4 = 2 ^ 3 * 2 by norm_num, pow_mul, s3]; decide
    have s5 : (-2 : ZMod 10460353205) ^ (2 ^ 5) = 4294967296 := by
      rw [show (2 : ℕ) ^ 5 = 2 ^ 4 * 2 by norm_num, pow_mul, s4]; decide
    have s6 : (-2 : ZMod 10460353205) ^ (2 ^ 6) = 5090762066 := by
      rw [show (2 : ℕ) ^ 6 = 2 ^ 5 * 2 by norm_num, pow_mul, s5]; decide
    have s7 : (-2 : ZMod 10460353205) ^ (2 ^ 7) = 7161504621 := by
      rw [show (2 : ℕ) ^ 7 = 2 ^ 6 * 2 by norm_num, pow_mul, s6]; decide
    have s8 : (-2 : ZMod 10460353205) ^ (2 ^ 8) = 8951370116 := by
      rw [show (2 : ℕ) ^ 8 = 2 ^ 7 * 2 by norm_num, pow_mul, s7]; decide
    have s9 : (-2 : ZMod 10460353205) ^ (2 ^ 9) = 5059070631 := by
      rw [show (2 : ℕ) ^ 9 = 2 ^ 8 * 2 by norm_num, pow_mul, s8]; decide
    have s10 : (-2 : ZMod 10460353205) ^ (2 ^ 10) = 8870519726 := by
      rw [show (2 : ℕ) ^ 10 = 2 ^ 9 * 2 by norm_num, pow_mul, s9]; decide
    have s11 : (-2 : ZMod 10460353205) ^ (2 ^ 11) = 491613746 := by
      rw [show (2 : ℕ) ^ 11 = 2 ^ 10 * 2 by norm_num, pow_mul, s10]; decide
    have s12 : (-2 : ZMod 10460353205) ^ (2 ^ 12) = 9875511461 := by
      rw [show (2 : ℕ) ^ 12 = 2 ^ 11 * 2 by norm_num, pow_mul, s11]; decide
    have s13 : (-2 : ZMod 10460353205) ^ (2 ^ 13) = 8323806881 := by
      rw [show (2 : ℕ) ^ 13 = 2 ^ 12 * 2 by norm_num, pow_mul, s12]; decide
    have s14 : (-2 : ZMod 10460353205) ^ (2 ^ 14) = 6390332656 := by
      rw [show (2 : ℕ) ^ 14 = 2 ^ 13 * 2 by norm_num, pow_mul, s13]; decide
    have s15 : (-2 : ZMod 10460353205) ^ (2 ^ 15) = 8650951781 := by
      rw [show (2 : ℕ) ^ 15 = 2 ^ 14 * 2 by norm_num, pow_mul, s14]; decide
    have s16 : (-2 : ZMod 10460353205) ^ (2 ^ 16) = 1290894441 := by
      rw [show (2 : ℕ) ^ 16 = 2 ^ 15 * 2 by norm_num, pow_mul, s15]; decide
    have s17 : (-2 : ZMod 10460353205) ^ (2 ^ 17) = 7423272621 := by
      rw [show (2 : ℕ) ^ 17 = 2 ^ 16 * 2 by norm_num, pow_mul, s16]; decide
    have s18 : (-2 : ZMod 10460353205) ^ (2 ^ 18) = 1595294166 := by
      rw [show (2 : ℕ) ^ 18 = 2 ^ 17 * 2 by norm_num, pow_mul, s17]; decide
    have s19 : (-2 : ZMod 10460353205) ^ (2 ^ 19) = 1943332496 := by
      rw [show (2 : ℕ) ^ 19 = 2 ^ 18 * 2 by norm_num, pow_mul, s18]; decide
    rw [show 612074 = 2 ^ 1 + 2 ^ 3 + 2 ^ 5 + 2 ^ 6 + 2 ^ 7 + 2 ^ 9 + 2 ^ 10 + 2 ^ 12 + 2 ^ 14 + 2 ^ 16 + 2 ^ 19 by norm_num, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, s1, s3, s5, s6, s7, s9, s10, s12, s14, s16, s19]; decide
  -- A31 = 3^31+2 = 617673396283949: (-2)^74546789206582 = -1
  have hpow31 : (-2 : ZMod 617673396283949) ^ 74546789206582 = -1 := by
    have s0 : (-2 : ZMod 617673396283949) ^ (2 ^ 0) = 617673396283947 := by decide
    have s1 : (-2 : ZMod 617673396283949) ^ (2 ^ 1) = 4 := by
      rw [show (2 : ℕ) ^ 1 = 2 ^ 0 * 2 by norm_num, pow_mul, s0]; decide
    have s2 : (-2 : ZMod 617673396283949) ^ (2 ^ 2) = 16 := by
      rw [show (2 : ℕ) ^ 2 = 2 ^ 1 * 2 by norm_num, pow_mul, s1]; decide
    have s3 : (-2 : ZMod 617673396283949) ^ (2 ^ 3) = 256 := by
      rw [show (2 : ℕ) ^ 3 = 2 ^ 2 * 2 by norm_num, pow_mul, s2]; decide
    have s4 : (-2 : ZMod 617673396283949) ^ (2 ^ 4) = 65536 := by
      rw [show (2 : ℕ) ^ 4 = 2 ^ 3 * 2 by norm_num, pow_mul, s3]; decide
    have s5 : (-2 : ZMod 617673396283949) ^ (2 ^ 5) = 4294967296 := by
      rw [show (2 : ℕ) ^ 5 = 2 ^ 4 * 2 by norm_num, pow_mul, s4]; decide
    have s6 : (-2 : ZMod 617673396283949) ^ (2 ^ 6) = 545767085698680 := by
      rw [show (2 : ℕ) ^ 6 = 2 ^ 5 * 2 by norm_num, pow_mul, s5]; decide
    have s7 : (-2 : ZMod 617673396283949) ^ (2 ^ 7) = 143105214704518 := by
      rw [show (2 : ℕ) ^ 7 = 2 ^ 6 * 2 by norm_num, pow_mul, s6]; decide
    have s8 : (-2 : ZMod 617673396283949) ^ (2 ^ 8) = 342876577189899 := by
      rw [show (2 : ℕ) ^ 8 = 2 ^ 7 * 2 by norm_num, pow_mul, s7]; decide
    have s9 : (-2 : ZMod 617673396283949) ^ (2 ^ 9) = 430349335774489 := by
      rw [show (2 : ℕ) ^ 9 = 2 ^ 8 * 2 by norm_num, pow_mul, s8]; decide
    have s10 : (-2 : ZMod 617673396283949) ^ (2 ^ 10) = 324415699338127 := by
      rw [show (2 : ℕ) ^ 10 = 2 ^ 9 * 2 by norm_num, pow_mul, s9]; decide
    have s11 : (-2 : ZMod 617673396283949) ^ (2 ^ 11) = 339300790841268 := by
      rw [show (2 : ℕ) ^ 11 = 2 ^ 10 * 2 by norm_num, pow_mul, s10]; decide
    have s12 : (-2 : ZMod 617673396283949) ^ (2 ^ 12) = 384485247127936 := by
      rw [show (2 : ℕ) ^ 12 = 2 ^ 11 * 2 by norm_num, pow_mul, s11]; decide
    have s13 : (-2 : ZMod 617673396283949) ^ (2 ^ 13) = 49380494073296 := by
      rw [show (2 : ℕ) ^ 13 = 2 ^ 12 * 2 by norm_num, pow_mul, s12]; decide
    have s14 : (-2 : ZMod 617673396283949) ^ (2 ^ 14) = 195526342224725 := by
      rw [show (2 : ℕ) ^ 14 = 2 ^ 13 * 2 by norm_num, pow_mul, s13]; decide
    have s15 : (-2 : ZMod 617673396283949) ^ (2 ^ 15) = 246010687401731 := by
      rw [show (2 : ℕ) ^ 15 = 2 ^ 14 * 2 by norm_num, pow_mul, s14]; decide
    have s16 : (-2 : ZMod 617673396283949) ^ (2 ^ 16) = 115913068815053 := by
      rw [show (2 : ℕ) ^ 16 = 2 ^ 15 * 2 by norm_num, pow_mul, s15]; decide
    have s17 : (-2 : ZMod 617673396283949) ^ (2 ^ 17) = 2838758736223 := by
      rw [show (2 : ℕ) ^ 17 = 2 ^ 16 * 2 by norm_num, pow_mul, s16]; decide
    have s18 : (-2 : ZMod 617673396283949) ^ (2 ^ 18) = 451579667002622 := by
      rw [show (2 : ℕ) ^ 18 = 2 ^ 17 * 2 by norm_num, pow_mul, s17]; decide
    have s19 : (-2 : ZMod 617673396283949) ^ (2 ^ 19) = 461725396116073 := by
      rw [show (2 : ℕ) ^ 19 = 2 ^ 18 * 2 by norm_num, pow_mul, s18]; decide
    have s20 : (-2 : ZMod 617673396283949) ^ (2 ^ 20) = 435308294525287 := by
      rw [show (2 : ℕ) ^ 20 = 2 ^ 19 * 2 by norm_num, pow_mul, s19]; decide
    have s21 : (-2 : ZMod 617673396283949) ^ (2 ^ 21) = 290170316817150 := by
      rw [show (2 : ℕ) ^ 21 = 2 ^ 20 * 2 by norm_num, pow_mul, s20]; decide
    have s22 : (-2 : ZMod 617673396283949) ^ (2 ^ 22) = 388946585537843 := by
      rw [show (2 : ℕ) ^ 22 = 2 ^ 21 * 2 by norm_num, pow_mul, s21]; decide
    have s23 : (-2 : ZMod 617673396283949) ^ (2 ^ 23) = 367762015762355 := by
      rw [show (2 : ℕ) ^ 23 = 2 ^ 22 * 2 by norm_num, pow_mul, s22]; decide
    have s24 : (-2 : ZMod 617673396283949) ^ (2 ^ 24) = 158667331567987 := by
      rw [show (2 : ℕ) ^ 24 = 2 ^ 23 * 2 by norm_num, pow_mul, s23]; decide
    have s25 : (-2 : ZMod 617673396283949) ^ (2 ^ 25) = 426562815052518 := by
      rw [show (2 : ℕ) ^ 25 = 2 ^ 24 * 2 by norm_num, pow_mul, s24]; decide
    have s26 : (-2 : ZMod 617673396283949) ^ (2 ^ 26) = 578899681046206 := by
      rw [show (2 : ℕ) ^ 26 = 2 ^ 25 * 2 by norm_num, pow_mul, s25]; decide
    have s27 : (-2 : ZMod 617673396283949) ^ (2 ^ 27) = 369355929997433 := by
      rw [show (2 : ℕ) ^ 27 = 2 ^ 26 * 2 by norm_num, pow_mul, s26]; decide
    have s28 : (-2 : ZMod 617673396283949) ^ (2 ^ 28) = 175395161305482 := by
      rw [show (2 : ℕ) ^ 28 = 2 ^ 27 * 2 by norm_num, pow_mul, s27]; decide
    have s29 : (-2 : ZMod 617673396283949) ^ (2 ^ 29) = 38843657306521 := by
      rw [show (2 : ℕ) ^ 29 = 2 ^ 28 * 2 by norm_num, pow_mul, s28]; decide
    have s30 : (-2 : ZMod 617673396283949) ^ (2 ^ 30) = 353292887602656 := by
      rw [show (2 : ℕ) ^ 30 = 2 ^ 29 * 2 by norm_num, pow_mul, s29]; decide
    have s31 : (-2 : ZMod 617673396283949) ^ (2 ^ 31) = 152884599301743 := by
      rw [show (2 : ℕ) ^ 31 = 2 ^ 30 * 2 by norm_num, pow_mul, s30]; decide
    have s32 : (-2 : ZMod 617673396283949) ^ (2 ^ 32) = 161031431002039 := by
      rw [show (2 : ℕ) ^ 32 = 2 ^ 31 * 2 by norm_num, pow_mul, s31]; decide
    have s33 : (-2 : ZMod 617673396283949) ^ (2 ^ 33) = 616667564007428 := by
      rw [show (2 : ℕ) ^ 33 = 2 ^ 32 * 2 by norm_num, pow_mul, s32]; decide
    have s34 : (-2 : ZMod 617673396283949) ^ (2 ^ 34) = 29684400237506 := by
      rw [show (2 : ℕ) ^ 34 = 2 ^ 33 * 2 by norm_num, pow_mul, s33]; decide
    have s35 : (-2 : ZMod 617673396283949) ^ (2 ^ 35) = 21853230177455 := by
      rw [show (2 : ℕ) ^ 35 = 2 ^ 34 * 2 by norm_num, pow_mul, s34]; decide
    have s36 : (-2 : ZMod 617673396283949) ^ (2 ^ 36) = 77376639600259 := by
      rw [show (2 : ℕ) ^ 36 = 2 ^ 35 * 2 by norm_num, pow_mul, s35]; decide
    have s37 : (-2 : ZMod 617673396283949) ^ (2 ^ 37) = 308831687086231 := by
      rw [show (2 : ℕ) ^ 37 = 2 ^ 36 * 2 by norm_num, pow_mul, s36]; decide
    have s38 : (-2 : ZMod 617673396283949) ^ (2 ^ 38) = 248666983888108 := by
      rw [show (2 : ℕ) ^ 38 = 2 ^ 37 * 2 by norm_num, pow_mul, s37]; decide
    have s39 : (-2 : ZMod 617673396283949) ^ (2 ^ 39) = 517548310913673 := by
      rw [show (2 : ℕ) ^ 39 = 2 ^ 38 * 2 by norm_num, pow_mul, s38]; decide
    have s40 : (-2 : ZMod 617673396283949) ^ (2 ^ 40) = 615410550432303 := by
      rw [show (2 : ℕ) ^ 40 = 2 ^ 39 * 2 by norm_num, pow_mul, s39]; decide
    have s41 : (-2 : ZMod 617673396283949) ^ (2 ^ 41) = 517443320283164 := by
      rw [show (2 : ℕ) ^ 41 = 2 ^ 40 * 2 by norm_num, pow_mul, s40]; decide
    have s42 : (-2 : ZMod 617673396283949) ^ (2 ^ 42) = 265773568202170 := by
      rw [show (2 : ℕ) ^ 42 = 2 ^ 41 * 2 by norm_num, pow_mul, s41]; decide
    have s43 : (-2 : ZMod 617673396283949) ^ (2 ^ 43) = 191198209152154 := by
      rw [show (2 : ℕ) ^ 43 = 2 ^ 42 * 2 by norm_num, pow_mul, s42]; decide
    have s44 : (-2 : ZMod 617673396283949) ^ (2 ^ 44) = 238387191523343 := by
      rw [show (2 : ℕ) ^ 44 = 2 ^ 43 * 2 by norm_num, pow_mul, s43]; decide
    have s45 : (-2 : ZMod 617673396283949) ^ (2 ^ 45) = 364624269141126 := by
      rw [show (2 : ℕ) ^ 45 = 2 ^ 44 * 2 by norm_num, pow_mul, s44]; decide
    have s46 : (-2 : ZMod 617673396283949) ^ (2 ^ 46) = 551689617566490 := by
      rw [show (2 : ℕ) ^ 46 = 2 ^ 45 * 2 by norm_num, pow_mul, s45]; decide
    rw [show 74546789206582 = 2 ^ 1 + 2 ^ 2 + 2 ^ 4 + 2 ^ 5 + 2 ^ 9 + 2 ^ 11 + 2 ^ 14 + 2 ^ 15 + 2 ^ 16 + 2 ^ 17 + 2 ^ 21 + 2 ^ 22 + 2 ^ 23 + 2 ^ 25 + 2 ^ 26 + 2 ^ 30 + 2 ^ 31 + 2 ^ 34 + 2 ^ 35 + 2 ^ 38 + 2 ^ 39 + 2 ^ 40 + 2 ^ 41 + 2 ^ 46 by norm_num, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, s1, s2, s4, s5, s9, s11, s14, s15, s16, s17, s21, s22, s23, s25, s26, s30, s31, s34, s35, s38, s39, s40, s41, s46]; decide
  -- B30 = 2*3^30+1 = 411782264189299: (-2)^22876792454961 = 59464289033323
  have hpow30 : (-2 : ZMod 411782264189299) ^ 22876792454961 = 59464289033323 := by
    have s0 : (-2 : ZMod 411782264189299) ^ (2 ^ 0) = 411782264189297 := by decide
    have s1 : (-2 : ZMod 411782264189299) ^ (2 ^ 1) = 4 := by
      rw [show (2 : ℕ) ^ 1 = 2 ^ 0 * 2 by norm_num, pow_mul, s0]; decide
    have s2 : (-2 : ZMod 411782264189299) ^ (2 ^ 2) = 16 := by
      rw [show (2 : ℕ) ^ 2 = 2 ^ 1 * 2 by norm_num, pow_mul, s1]; decide
    have s3 : (-2 : ZMod 411782264189299) ^ (2 ^ 3) = 256 := by
      rw [show (2 : ℕ) ^ 3 = 2 ^ 2 * 2 by norm_num, pow_mul, s2]; decide
    have s4 : (-2 : ZMod 411782264189299) ^ (2 ^ 4) = 65536 := by
      rw [show (2 : ℕ) ^ 4 = 2 ^ 3 * 2 by norm_num, pow_mul, s3]; decide
    have s5 : (-2 : ZMod 411782264189299) ^ (2 ^ 5) = 4294967296 := by
      rw [show (2 : ℕ) ^ 5 = 2 ^ 4 * 2 by norm_num, pow_mul, s4]; decide
    have s6 : (-2 : ZMod 411782264189299) ^ (2 ^ 6) = 133984821524313 := by
      rw [show (2 : ℕ) ^ 6 = 2 ^ 5 * 2 by norm_num, pow_mul, s5]; decide
    have s7 : (-2 : ZMod 411782264189299) ^ (2 ^ 7) = 6887468322253 := by
      rw [show (2 : ℕ) ^ 7 = 2 ^ 6 * 2 by norm_num, pow_mul, s6]; decide
    have s8 : (-2 : ZMod 411782264189299) ^ (2 ^ 8) = 94421149091682 := by
      rw [show (2 : ℕ) ^ 8 = 2 ^ 7 * 2 by norm_num, pow_mul, s7]; decide
    have s9 : (-2 : ZMod 411782264189299) ^ (2 ^ 9) = 399371254053281 := by
      rw [show (2 : ℕ) ^ 9 = 2 ^ 8 * 2 by norm_num, pow_mul, s8]; decide
    have s10 : (-2 : ZMod 411782264189299) ^ (2 ^ 10) = 78583485471129 := by
      rw [show (2 : ℕ) ^ 10 = 2 ^ 9 * 2 by norm_num, pow_mul, s9]; decide
    have s11 : (-2 : ZMod 411782264189299) ^ (2 ^ 11) = 351211253361268 := by
      rw [show (2 : ℕ) ^ 11 = 2 ^ 10 * 2 by norm_num, pow_mul, s10]; decide
    have s12 : (-2 : ZMod 411782264189299) ^ (2 ^ 12) = 27926775078744 := by
      rw [show (2 : ℕ) ^ 12 = 2 ^ 11 * 2 by norm_num, pow_mul, s11]; decide
    have s13 : (-2 : ZMod 411782264189299) ^ (2 ^ 13) = 116654685814803 := by
      rw [show (2 : ℕ) ^ 13 = 2 ^ 12 * 2 by norm_num, pow_mul, s12]; decide
    have s14 : (-2 : ZMod 411782264189299) ^ (2 ^ 14) = 268020866595186 := by
      rw [show (2 : ℕ) ^ 14 = 2 ^ 13 * 2 by norm_num, pow_mul, s13]; decide
    have s15 : (-2 : ZMod 411782264189299) ^ (2 ^ 15) = 105574735186950 := by
      rw [show (2 : ℕ) ^ 15 = 2 ^ 14 * 2 by norm_num, pow_mul, s14]; decide
    have s16 : (-2 : ZMod 411782264189299) ^ (2 ^ 16) = 111772801019668 := by
      rw [show (2 : ℕ) ^ 16 = 2 ^ 15 * 2 by norm_num, pow_mul, s15]; decide
    have s17 : (-2 : ZMod 411782264189299) ^ (2 ^ 17) = 3170143369448 := by
      rw [show (2 : ℕ) ^ 17 = 2 ^ 16 * 2 by norm_num, pow_mul, s16]; decide
    have s18 : (-2 : ZMod 411782264189299) ^ (2 ^ 18) = 343770534466366 := by
      rw [show (2 : ℕ) ^ 18 = 2 ^ 17 * 2 by norm_num, pow_mul, s17]; decide
    have s19 : (-2 : ZMod 411782264189299) ^ (2 ^ 19) = 365785305740655 := by
      rw [show (2 : ℕ) ^ 19 = 2 ^ 18 * 2 by norm_num, pow_mul, s18]; decide
    have s20 : (-2 : ZMod 411782264189299) ^ (2 ^ 20) = 362859239328600 := by
      rw [show (2 : ℕ) ^ 20 = 2 ^ 19 * 2 by norm_num, pow_mul, s19]; decide
    have s21 : (-2 : ZMod 411782264189299) ^ (2 ^ 21) = 87038208965719 := by
      rw [show (2 : ℕ) ^ 21 = 2 ^ 20 * 2 by norm_num, pow_mul, s20]; decide
    have s22 : (-2 : ZMod 411782264189299) ^ (2 ^ 22) = 28064106400840 := by
      rw [show (2 : ℕ) ^ 22 = 2 ^ 21 * 2 by norm_num, pow_mul, s21]; decide
    have s23 : (-2 : ZMod 411782264189299) ^ (2 ^ 23) = 35143320270217 := by
      rw [show (2 : ℕ) ^ 23 = 2 ^ 22 * 2 by norm_num, pow_mul, s22]; decide
    have s24 : (-2 : ZMod 411782264189299) ^ (2 ^ 24) = 180650995472302 := by
      rw [show (2 : ℕ) ^ 24 = 2 ^ 23 * 2 by norm_num, pow_mul, s23]; decide
    have s25 : (-2 : ZMod 411782264189299) ^ (2 ^ 25) = 287034120169634 := by
      rw [show (2 : ℕ) ^ 25 = 2 ^ 24 * 2 by norm_num, pow_mul, s24]; decide
    have s26 : (-2 : ZMod 411782264189299) ^ (2 ^ 26) = 186954499375593 := by
      rw [show (2 : ℕ) ^ 26 = 2 ^ 25 * 2 by norm_num, pow_mul, s25]; decide
    have s27 : (-2 : ZMod 411782264189299) ^ (2 ^ 27) = 399806585317991 := by
      rw [show (2 : ℕ) ^ 27 = 2 ^ 26 * 2 by norm_num, pow_mul, s26]; decide
    have s28 : (-2 : ZMod 411782264189299) ^ (2 ^ 28) = 138606513905404 := by
      rw [show (2 : ℕ) ^ 28 = 2 ^ 27 * 2 by norm_num, pow_mul, s27]; decide
    have s29 : (-2 : ZMod 411782264189299) ^ (2 ^ 29) = 385412447012467 := by
      rw [show (2 : ℕ) ^ 29 = 2 ^ 28 * 2 by norm_num, pow_mul, s28]; decide
    have s30 : (-2 : ZMod 411782264189299) ^ (2 ^ 30) = 206480018573324 := by
      rw [show (2 : ℕ) ^ 30 = 2 ^ 29 * 2 by norm_num, pow_mul, s29]; decide
    have s31 : (-2 : ZMod 411782264189299) ^ (2 ^ 31) = 286507606532055 := by
      rw [show (2 : ℕ) ^ 31 = 2 ^ 30 * 2 by norm_num, pow_mul, s30]; decide
    have s32 : (-2 : ZMod 411782264189299) ^ (2 ^ 32) = 66749516905945 := by
      rw [show (2 : ℕ) ^ 32 = 2 ^ 31 * 2 by norm_num, pow_mul, s31]; decide
    have s33 : (-2 : ZMod 411782264189299) ^ (2 ^ 33) = 348649695673931 := by
      rw [show (2 : ℕ) ^ 33 = 2 ^ 32 * 2 by norm_num, pow_mul, s32]; decide
    have s34 : (-2 : ZMod 411782264189299) ^ (2 ^ 34) = 150351726978414 := by
      rw [show (2 : ℕ) ^ 34 = 2 ^ 33 * 2 by norm_num, pow_mul, s33]; decide
    have s35 : (-2 : ZMod 411782264189299) ^ (2 ^ 35) = 119160018578638 := by
      rw [show (2 : ℕ) ^ 35 = 2 ^ 34 * 2 by norm_num, pow_mul, s34]; decide
    have s36 : (-2 : ZMod 411782264189299) ^ (2 ^ 36) = 394435002419403 := by
      rw [show (2 : ℕ) ^ 36 = 2 ^ 35 * 2 by norm_num, pow_mul, s35]; decide
    have s37 : (-2 : ZMod 411782264189299) ^ (2 ^ 37) = 388185887115445 := by
      rw [show (2 : ℕ) ^ 37 = 2 ^ 36 * 2 by norm_num, pow_mul, s36]; decide
    have s38 : (-2 : ZMod 411782264189299) ^ (2 ^ 38) = 142153446321204 := by
      rw [show (2 : ℕ) ^ 38 = 2 ^ 37 * 2 by norm_num, pow_mul, s37]; decide
    have s39 : (-2 : ZMod 411782264189299) ^ (2 ^ 39) = 166625445968908 := by
      rw [show (2 : ℕ) ^ 39 = 2 ^ 38 * 2 by norm_num, pow_mul, s38]; decide
    have s40 : (-2 : ZMod 411782264189299) ^ (2 ^ 40) = 289548235976985 := by
      rw [show (2 : ℕ) ^ 40 = 2 ^ 39 * 2 by norm_num, pow_mul, s39]; decide
    have s41 : (-2 : ZMod 411782264189299) ^ (2 ^ 41) = 325669296703190 := by
      rw [show (2 : ℕ) ^ 41 = 2 ^ 40 * 2 by norm_num, pow_mul, s40]; decide
    have s42 : (-2 : ZMod 411782264189299) ^ (2 ^ 42) = 329117283405612 := by
      rw [show (2 : ℕ) ^ 42 = 2 ^ 41 * 2 by norm_num, pow_mul, s41]; decide
    have s43 : (-2 : ZMod 411782264189299) ^ (2 ^ 43) = 195713999084798 := by
      rw [show (2 : ℕ) ^ 43 = 2 ^ 42 * 2 by norm_num, pow_mul, s42]; decide
    have s44 : (-2 : ZMod 411782264189299) ^ (2 ^ 44) = 268845060582496 := by
      rw [show (2 : ℕ) ^ 44 = 2 ^ 43 * 2 by norm_num, pow_mul, s43]; decide
    rw [show 22876792454961 = 2 ^ 0 + 2 ^ 4 + 2 ^ 5 + 2 ^ 8 + 2 ^ 9 + 2 ^ 10 + 2 ^ 11 + 2 ^ 12 + 2 ^ 13 + 2 ^ 14 + 2 ^ 17 + 2 ^ 18 + 2 ^ 20 + 2 ^ 24 + 2 ^ 25 + 2 ^ 27 + 2 ^ 29 + 2 ^ 30 + 2 ^ 33 + 2 ^ 34 + 2 ^ 35 + 2 ^ 38 + 2 ^ 39 + 2 ^ 42 + 2 ^ 44 by norm_num, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, s0, s4, s5, s8, s9, s10, s11, s12, s13, s14, s17, s18, s20, s24, s25, s27, s29, s30, s33, s34, s35, s38, s39, s42, s44]; decide
  have hc30 : ((59464289033323 : ℕ) : ZMod 411782264189299) ^ 3 = 1 := by decide
  intro t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (3 : ℕ) ^ 13 + 2 = 1594325 by norm_num]
    exact key 1594325 159430 ⟨797162, by norm_num⟩ hpow13 t
  · rw [show (3 : ℕ) ^ 15 + 2 = 14348909 by norm_num]
    exact key 14348909 7174454 ⟨7174454, by norm_num⟩ hpow15 t
  · rw [show (3 : ℕ) ^ 21 + 2 = 10460353205 by norm_num]
    exact key 10460353205 612074 ⟨5230176602, by norm_num⟩ hpow21 t
  · rw [show (3 : ℕ) ^ 31 + 2 = 617673396283949 by norm_num]
    exact key 617673396283949 74546789206582 ⟨308836698141974, by norm_num⟩ hpow31 t
  · rw [show 2 * (3 : ℕ) ^ 16 + 1 = 86093443 by norm_num]
    exact key3 86093443 28697814 29680860 (by decide) (by norm_num)
      (by simp only [Nat.cast_ofNat]; exact hpow16) hc16 t
  · rw [show 2 * (3 : ℕ) ^ 17 + 1 = 258280327 by norm_num]
    exact key 258280327 129140163 ⟨129140163, by norm_num⟩ hpow17 t
  · rw [show 2 * (3 : ℕ) ^ 30 + 1 = 411782264189299 by norm_num]
    exact key3 411782264189299 22876792454961 59464289033323 (by decide) (by norm_num)
      (by simp only [Nat.cast_ofNat]; exact hpow30) hc30 t
