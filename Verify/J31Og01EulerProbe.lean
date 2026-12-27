import Mathlib

#check @legendreSym.eq_pow
#check @legendreSym.eq_one_or_neg_one
#check @legendreSym.eq_one_iff
#check @ZMod.natCast_eq_zero_iff
#check @ZMod.natCast_eq_natCast_iff
#check @ZMod.val_lt
#check @ZMod.natCast_val

theorem nonres_iff_pow {q p : ℕ} (hq : Nat.Prime q) (hq2 : q ≠ 2)
    (hp : p < q) (hp0 : p ≠ 0) :
    (¬ ∃ x : ℕ, x < q ∧ (x * x) % q = p % q) ↔ (p : ZMod q) ^ (q / 2) = -1 := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hq0 : q ≠ 0 := hq.ne_zero
  haveI : NeZero q := ⟨hq0⟩
  have hne : ((p : ℤ) : ZMod q) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    exact hp0 (Nat.eq_zero_of_dvd_of_lt hdvd hp)
  have hleg := legendreSym.eq_one_or_neg_one (p := q) hne
  have hpow : ((legendreSym q (p : ℤ) : ℤ) : ZMod q) = (p : ZMod q) ^ (q / 2) := by
    have h := legendreSym.eq_pow (p := q) (a := (p : ℤ))
    simpa using h
  have hone : legendreSym q (p : ℤ) = 1 ↔ IsSquare (p : ZMod q) := by
    have h := legendreSym.eq_one_iff (p := q) hne
    simpa using h
  have hsq : IsSquare (p : ZMod q) ↔ ∃ x : ℕ, x < q ∧ (x * x) % q = p % q := by
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨r.val, ZMod.val_lt r, ?_⟩
      have hcast : ((r.val * r.val : ℕ) : ZMod q) = (p : ZMod q) := by
        push_cast
        rw [ZMod.natCast_val]
        rw [← hr]
        ring
      have hmod := (ZMod.natCast_eq_natCast_iff (r.val * r.val) p q).mp hcast
      exact hmod
    · rintro ⟨x, -, hx⟩
      refine ⟨(x : ZMod q), ?_⟩
      have hmod : (x * x) ≡ p [MOD q] := hx
      have hcast := (ZMod.natCast_eq_natCast_iff (x * x) p q).mpr hmod
      push_cast at hcast
      rw [← hcast]
      ring
  rw [← hsq, ← hone]
  constructor
  · intro hnot
    rcases hleg with h1 | h1
    · exact absurd h1 hnot
    · rw [h1] at hpow
      simpa using hpow.symm
  · intro hpow1 h1
    rw [h1] at hpow
    rw [← hpow1] at hpow
    have h2 : (2 : ZMod q) = 0 := by
      have hcast : ((1 : ℤ) : ZMod q) = -1 := by simpa using hpow
      have : ((2 : ℕ) : ZMod q) = 0 := by
        push_cast
        linear_combination hcast
      simpa using this
    have hdvd : q ∣ 2 := by
      have hcast : ((2 : ℕ) : ZMod q) = 0 := by simpa using h2
      exact (ZMod.natCast_eq_zero_iff 2 q).mp hcast
    have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hge : 2 ≤ q := hq.two_le
    interval_cases q
    exact hq2 rfl
