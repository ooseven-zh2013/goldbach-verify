import Mathlib


theorem Conjectures.Collatz.SyracuseTwentySevenClassSplit : (∀ n : ℕ, Odd n → (n % 64 = 27 → Odd ((3 * n + 1) / 2) ∧ Odd ((3 * ((3 * n + 1) / 2) + 1) / 4) ∧ Odd ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 4) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 4) + 1) / 2) + 1) / 2) ∧ n < (3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 4) + 1) / 2) + 1) / 2) ∧ (n % 64 = 59 → Odd ((3 * n + 1) / 2) ∧ Odd ((3 * ((3 * n + 1) / 2) + 1) / 4) ∧ Odd ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 4) + 1) / 2) ∧ 4 ∣ 3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 4) + 1) / 2) + 1 ∧ n < (3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 4) + 1) / 2) + 1) / 4)) := by
  intro n _hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 64 * q + 27 := ⟨n / 64, by omega⟩
    subst hq
    have hA : (3 * (64 * q + 27) + 1) / 2 = 96 * q + 41 := by
      rw [show 3 * (64 * q + 27) + 1 = 2 * (96 * q + 41) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (96 * q + 41) + 1) / 4 = 72 * q + 31 := by
      rw [show 3 * (96 * q + 41) + 1 = 4 * (72 * q + 31) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (72 * q + 31) + 1) / 2 = 108 * q + 47 := by
      rw [show 3 * (72 * q + 31) + 1 = 2 * (108 * q + 47) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (108 * q + 47) + 1) / 2 = 162 * q + 71 := by
      rw [show 3 * (108 * q + 47) + 1 = 2 * (162 * q + 71) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD]
    exact ⟨⟨48 * q + 20, by ring⟩, ⟨36 * q + 15, by ring⟩,
      ⟨54 * q + 23, by ring⟩, ⟨81 * q + 35, by ring⟩, by omega⟩
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 64 * q + 59 := ⟨n / 64, by omega⟩
    subst hq
    have hA : (3 * (64 * q + 59) + 1) / 2 = 96 * q + 89 := by
      rw [show 3 * (64 * q + 59) + 1 = 2 * (96 * q + 89) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (96 * q + 89) + 1) / 4 = 72 * q + 67 := by
      rw [show 3 * (96 * q + 89) + 1 = 4 * (72 * q + 67) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (72 * q + 67) + 1) / 2 = 108 * q + 101 := by
      rw [show 3 * (72 * q + 67) + 1 = 2 * (108 * q + 101) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC]
    refine ⟨⟨48 * q + 44, by ring⟩, ⟨36 * q + 33, by ring⟩,
      ⟨54 * q + 50, by ring⟩, ⟨81 * q + 76, by ring⟩, ?_⟩
    rw [show 3 * (108 * q + 101) + 1 = 4 * (81 * q + 76) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    omega


theorem Conjectures.ArxivProblems.EvenBandEightyOneDvdChoose : (∀ r k : ℕ, r % 54 = 28 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 81 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk2 _hklt hcop
  obtain ⟨m, hm⟩ : ∃ m, r = 54 * m + 28 := ⟨r / 54, by omega⟩
  have hpow : ∀ m : ℕ, ∃ t : ℕ, 18014398509481984 ^ m = 81 * t + 1 := by
    intro m
    induction m with
    | zero => exact ⟨0, by norm_num⟩
    | succ m ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨18014398509481984 * t + 222399981598543,
        by rw [pow_succ', ht]; ring⟩
  obtain ⟨t, ht⟩ := hpow m
  have h81n : 81 ∣ 2 ^ r + 2 := by
    refine ⟨268435456 * t + 3314018, ?_⟩
    have e : 2 ^ r = 268435456 * 18014398509481984 ^ m := by
      rw [hm, pow_add, pow_mul]
      norm_num
      ring
    rw [e, ht]
    ring
  have hcop81 : Nat.Coprime k 81 := hcop.coprime_dvd_right h81n
  have hid : k * Nat.choose (2 ^ r + 2) k =
      (2 ^ r + 2) * Nat.choose (2 ^ r + 1) (k - 1) := by
    have h := Nat.choose_mul (n := 2 ^ r + 2) (k := k) (s := 1) (by omega)
    simpa [Nat.choose_one_right, mul_comm] using h
  have h81dvd : 81 ∣ k * Nat.choose (2 ^ r + 2) k := by
    rw [hid]
    exact dvd_mul_of_dvd_left h81n _
  exact hcop81.symm.dvd_of_dvd_mul_left h81dvd


theorem Conjectures.OddPerfect.ThreeComponentWithThreeFiveLargeEuler : (∀ p a b c : ℕ, Nat.Prime p → p % 4 = 1 → a % 4 = 1 → 17 ≤ p → 2 ≤ b → b % 2 = 0 → 2 ≤ c → c % 2 = 0 → (∑ i ∈ Finset.range (a + 1), p ^ i) * (∑ i ∈ Finset.range (b + 1), 3 ^ i) * (∑ i ∈ Finset.range (c + 1), 5 ^ i) ≠ 2 * p ^ a * 3 ^ b * 5 ^ c) := by
  intro p a b c hp _hp4 _ha4 hp17 _hb2 _hbeven _hc2 _hceven heq
  have key : ∀ x e m : ℕ, m + 1 ≤ x →
      m * (∑ i ∈ Finset.range (e + 1), x ^ i) ≤ (m + 1) * x ^ e := by
    intro x e m hm
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Finset.sum_range_succ]
      have h1 : (m + 1) * x ^ e ≤ x ^ (e + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ hm
      have hpos : 0 < x ^ e := pow_pos (by omega) e
      nlinarith [ih, h1, hpos]
  have h1 := key p a 16 hp17
  have h2 := key 3 b 2 (by norm_num)
  have h3 := key 5 c 4 (by norm_num)
  have hmul1 := Nat.mul_le_mul h1 h2
  have hmul := Nat.mul_le_mul hmul1 h3
  have hpos : 0 < p ^ a * 3 ^ b * 5 ^ c :=
    Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) a) (pow_pos (by norm_num) b))
      (pow_pos (by norm_num) c)
  nlinarith [hmul, heq, hpos]


namespace D8LonelyAux

private lemma hDmem : ∀ x : ℝ, 1 / 3 ≤ x → x ≤ 2 / 3 →
    1 / (3 : ℝ) ≤ min (Int.fract x) (1 - Int.fract x) := by
  intro x h1 h2
  rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  exact le_min h1 (by linarith)

private lemma hDneg : ∀ x : ℝ, 1 / (3 : ℝ) ≤ min (Int.fract x) (1 - Int.fract x) →
    1 / (3 : ℝ) ≤ min (Int.fract (-x)) (1 - Int.fract (-x)) := by
  intro x hx
  by_cases h0 : Int.fract x = 0
  · rw [h0] at hx
    norm_num at hx
  · have hneg : Int.fract (-x) = 1 - Int.fract x := by
      simp [Int.fract_neg, h0]
    rw [hneg, show (1 : ℝ) - (1 - Int.fract x) = Int.fract x by ring, min_comm]
    exact hx

private lemma hDaddnat : ∀ (x : ℝ) (m : ℕ),
    1 / (3 : ℝ) ≤ min (Int.fract x) (1 - Int.fract x) →
    1 / (3 : ℝ) ≤ min (Int.fract (x + m)) (1 - Int.fract (x + m)) := by
  intro x m hx
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    have hcast : x + ((m + 1 : ℕ) : ℝ) = (x + (m : ℝ)) + 1 := by
      push_cast
      ring
    rw [hcast, Int.fract_add_one]
    exact ih

private lemma hratio_big : ∀ r : ℝ, 1 ≤ |r| → ∃ s : ℝ, 0 < s ∧
    1 / (3 : ℝ) ≤ min (Int.fract s) (1 - Int.fract s) ∧
    1 / (3 : ℝ) ≤ min (Int.fract (r * s)) (1 - Int.fract (r * s)) := by
  intro r hr
  have hrpos : 0 < |r| := by linarith
  have hr0 : r ≠ 0 := by
    intro h
    rw [h] at hr
    norm_num at hr
  rcases le_total |r| (3 / 2) with hr1 | hr1
  · refine ⟨1 / (2 * |r|), div_pos (by norm_num) (by positivity), ?_, ?_⟩
    · apply hDmem
      · rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * |r|)]
        linarith
      · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * |r|)]
        linarith
    · rcases lt_or_gt_of_ne hr0 with hneg | hpos
      · rw [show r * (1 / (2 * |r|)) = -1 / 2 by
          rw [abs_of_neg hneg]
          field_simp]
        norm_num [Int.fract]
      · rw [show r * (1 / (2 * |r|)) = 1 / 2 by
          rw [abs_of_pos hpos]
          field_simp]
        norm_num [Int.fract]
  · rcases le_total |r| 2 with hr2 | hr2
    · refine ⟨1 / 3, by norm_num, by norm_num [Int.fract], ?_⟩
      rcases lt_or_gt_of_ne hr0 with hneg | hpos
      · rw [show r * (1 / 3 : ℝ) = -(|r| / 3) by
          rw [abs_of_neg hneg]
          ring]
        apply hDneg
        apply hDmem <;> linarith
      · rw [show r * (1 / 3 : ℝ) = |r| / 3 by
          rw [abs_of_pos hpos]
          ring]
        apply hDmem <;> linarith
    · set m := ⌊|r| / 2⌋₊ with hmdef
      have hmle : (m : ℝ) ≤ |r| / 2 := Nat.floor_le (by linarith)
      have hmlt : |r| / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hm1 : (1 : ℝ) ≤ m := by
        by_contra h
        have h : (m : ℝ) < 1 := lt_of_not_ge h
        have hm0 : m = 0 := by
          by_contra hm0
          have : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
          have : (1 : ℝ) ≤ m := by exact_mod_cast this
          linarith
        rw [hm0] at hmlt
        simp at hmlt
        linarith
      refine ⟨((m : ℝ) + 1 / 3) / |r|,
        div_pos (by positivity) hrpos, ?_, ?_⟩
      · apply hDmem
        · rw [le_div_iff₀ hrpos]
          linarith
        · rw [div_le_iff₀ hrpos]
          linarith
      · rcases lt_or_gt_of_ne hr0 with hneg | hpos
        · rw [show r * (((m : ℝ) + 1 / 3) / |r|) = -((1 / 3 : ℝ) + m) by
            rw [abs_of_neg hneg]
            field_simp
            ring]
          apply hDneg
          apply hDaddnat
          norm_num [Int.fract]
        · rw [show r * (((m : ℝ) + 1 / 3) / |r|) = (1 / 3 : ℝ) + m by
            rw [abs_of_pos hpos]
            field_simp
            ring]
          apply hDaddnat
          norm_num [Int.fract]

private lemma hratio : ∀ r : ℝ, r ≠ 0 → ∃ s : ℝ, 0 < s ∧
    1 / (3 : ℝ) ≤ min (Int.fract s) (1 - Int.fract s) ∧
    1 / (3 : ℝ) ≤ min (Int.fract (r * s)) (1 - Int.fract (r * s)) := by
  intro r hr0
  rcases le_total 1 |r| with hr | hr
  · exact hratio_big r hr
  · obtain ⟨u, hu0, huD, huDr⟩ := hratio_big (1 / r) (by
      rw [abs_div, abs_one, le_div_iff₀ (abs_pos.mpr hr0)]
      simp
      linarith)
    refine ⟨u / |r|, div_pos hu0 (abs_pos.mpr hr0), ?_, ?_⟩
    · rcases lt_or_gt_of_ne hr0 with hneg | hpos
      · rw [show u / |r| = -((1 / r) * u) by
          rw [abs_of_neg hneg]
          field_simp]
        exact hDneg _ huDr
      · rw [show u / |r| = (1 / r) * u by
          rw [abs_of_pos hpos]
          field_simp]
        exact huDr
    · rcases lt_or_gt_of_ne hr0 with hneg | hpos
      · rw [show r * (u / |r|) = -u by
          rw [abs_of_neg hneg]
          field_simp]
        exact hDneg _ huD
      · rw [show r * (u / |r|) = u by
          rw [abs_of_pos hpos]
          field_simp]
        exact huD

lemma hkey : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → ∃ t : ℝ, 0 < t ∧
    1 / (3 : ℝ) ≤ min (Int.fract (a * t)) (1 - Int.fract (a * t)) ∧
    1 / (3 : ℝ) ≤ min (Int.fract (b * t)) (1 - Int.fract (b * t)) := by
  intro a b ha hb
  obtain ⟨s, hs0, hsD, hsDr⟩ := hratio (b / |a|)
    (div_ne_zero hb (abs_ne_zero.mpr ha))
  refine ⟨s / |a|, div_pos hs0 (abs_pos.mpr ha), ?_, ?_⟩
  · rcases lt_or_gt_of_ne ha with hneg | hpos
    · rw [show a * (s / |a|) = -s by
        rw [abs_of_neg hneg]
        field_simp]
      exact hDneg _ hsD
    · rw [show a * (s / |a|) = s by
        rw [abs_of_pos hpos]
        field_simp]
      exact hsD
  · rw [show b * (s / |a|) = (b / |a|) * s by ring]
    exact hsDr


end D8LonelyAux

theorem Conjectures.LonelyRunner.ThreeRunnerRealCase : (∀ v : Fin 3 → ℝ, Function.Injective v → ∀ i : Fin 3, ∃ t : ℝ, 0 < t ∧ ∀ j : Fin 3, j ≠ i → 1 / (3 : ℝ) ≤ min (Int.fract ((v j - v i) * t)) (1 - Int.fract ((v j - v i) * t))) := by
  intro v hv i
  have hne : ∀ {x y : Fin 3}, x ≠ y → v x - v y ≠ 0 := by
    intro x y hxy
    exact sub_ne_zero.mpr (fun h => hxy (hv h))
  fin_cases i
  · obtain ⟨t, ht0, h1, h2⟩ := D8LonelyAux.hkey (v 1 - v 0) (v 2 - v 0)
      (hne (by decide)) (hne (by decide))
    refine ⟨t, ht0, ?_⟩
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · exact h1
    · exact h2
  · obtain ⟨t, ht0, h0, h2⟩ := D8LonelyAux.hkey (v 0 - v 1) (v 2 - v 1)
      (hne (by decide)) (hne (by decide))
    refine ⟨t, ht0, ?_⟩
    intro j hj
    fin_cases j
    · exact h0
    · exact absurd rfl hj
    · exact h2
  · obtain ⟨t, ht0, h0, h1⟩ := D8LonelyAux.hkey (v 0 - v 2) (v 1 - v 2)
      (hne (by decide)) (hne (by decide))
    refine ⟨t, ht0, ?_⟩
    intro j hj
    fin_cases j
    · exact h0
    · exact h1
    · exact absurd rfl hj
