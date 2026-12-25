import Mathlib

namespace D8LonelyAux

lemma hDneg_eq : ∀ x : ℝ, min (Int.fract (-x)) (1 - Int.fract (-x)) =
    min (Int.fract x) (1 - Int.fract x) := by
  intro x
  by_cases h0 : Int.fract x = 0
  · have hneg : Int.fract (-x) = 0 := by
      apply Int.fract_eq_zero_iff.mpr
      refine ⟨-⌊x⌋, ?_⟩
      have h1 : x = ⌊x⌋ + Int.fract x := (Int.floor_add_fract x).symm
      rw [h0] at h1
      push_cast
      linarith
    rw [h0, hneg]
  · have hneg : Int.fract (-x) = 1 - Int.fract x := Int.fract_neg h0
    rw [hneg, show (1 : ℝ) - (1 - Int.fract x) = Int.fract x by ring, min_comm]

private lemma hfract_int_add : ∀ (x : ℝ) (n : ℤ), Int.fract (x + n) = Int.fract x := by
  intro x n
  exact Int.fract_add_intCast x n

private lemma hDint : ∀ (x : ℝ) (n : ℤ), min (Int.fract (x + n)) (1 - Int.fract (x + n)) =
    min (Int.fract x) (1 - Int.fract x) := by
  intro x n
  rw [hfract_int_add]

private lemma hfract_shift_int_delta : ∀ (x : ℝ) (n : ℤ) (δ : ℝ),
    Int.fract (x + n + δ) = Int.fract (Int.fract x + δ) := by
  intro x n δ
  have e : x + n + δ = (Int.fract x + δ) + (((⌊x⌋ + n : ℤ)) : ℝ) := by
    have hx : x = ⌊x⌋ + Int.fract x := (Int.floor_add_fract x).symm
    conv_lhs => rw [hx]
    push_cast
    ring
  rw [e, hfract_int_add]

private lemma hfract_nat_mul : ∀ (m : ℕ) (x : ℝ),
    Int.fract ((m : ℝ) * x) = Int.fract ((m : ℝ) * Int.fract x) := by
  intro m x
  have e : (m : ℝ) * x = (m : ℝ) * Int.fract x + ((((m : ℤ) * ⌊x⌋ : ℤ)) : ℝ) := by
    have hx : x = ⌊x⌋ + Int.fract x := (Int.floor_add_fract x).symm
    conv_lhs => rw [hx]
    push_cast
    ring
  rw [e, hfract_int_add]

private lemma hDperiod_nat : ∀ (m : ℕ) (t : ℝ),
    min (Int.fract ((m : ℝ) * t)) (1 - Int.fract ((m : ℝ) * t)) =
    min (Int.fract ((m : ℝ) * Int.fract t)) (1 - Int.fract ((m : ℝ) * Int.fract t)) := by
  intro m t
  rw [hfract_nat_mul]

private lemma hsafe_iff : ∀ x : ℝ, 1 / (4 : ℝ) ≤ min (Int.fract x) (1 - Int.fract x) ↔
    1 / 4 ≤ Int.fract x ∧ Int.fract x ≤ 3 / 4 := by
  intro x
  constructor
  · intro h
    constructor <;> linarith [min_le_left (Int.fract x) (1 - Int.fract x),
      min_le_right (Int.fract x) (1 - Int.fract x)]
  · intro h
    exact le_min h.1 (by linarith)

private lemma hfract_small_shift : ∀ (x δ : ℝ), 0 ≤ δ → Int.fract x + δ < 1 →
    Int.fract (x + δ) = Int.fract x + δ := by
  intro x δ hδ hlt
  have e : x + δ = (Int.fract x + δ) + ⌊x⌋ := by
    have hx : x = ⌊x⌋ + Int.fract x := (Int.floor_add_fract x).symm
    conv_lhs => rw [hx]
    push_cast
    ring
  rw [e, hfract_int_add,
    Int.fract_eq_self.mpr ⟨by linarith [Int.fract_nonneg x], hlt⟩]

private lemma hDle_int : ∀ (x : ℝ) (n : ℤ),
    min (Int.fract x) (1 - Int.fract x) ≤ |x - n| := by
  intro x n
  by_cases h : 0 ≤ x - n
  · rw [abs_of_nonneg h]
    have hf : Int.fract (x - n) = Int.fract x := by
      have e : x - n = x + ((-n : ℤ) : ℝ) := by rw [Int.cast_neg, sub_eq_add_neg]
      rw [e, hfract_int_add]
    have hge : Int.fract (x - n) ≤ x - n := by
      conv_rhs => rw [← Int.floor_add_fract (x - n)]
      have hfloor : (0 : ℝ) ≤ ⌊x - n⌋ := by
        exact_mod_cast Int.floor_nonneg.mpr h
      linarith
    exact le_trans (min_le_left _ _) (by rwa [hf] at hge)
  · have hlt : x - n < 0 := lt_of_not_ge h
    rw [abs_of_neg hlt]
    have hf : Int.fract (x - n) = Int.fract x := by
      have e : x - n = x + ((-n : ℤ) : ℝ) := by rw [Int.cast_neg, sub_eq_add_neg]
      rw [e, hfract_int_add]
    have hge : 1 - Int.fract (x - n) ≤ -(x - n) := by
      conv_rhs => rw [← Int.floor_add_fract (x - n)]
      have hfloor : ⌊x - n⌋ ≤ -1 := by
        have hlt0 : ⌊x - n⌋ < (0 : ℤ) :=
          Int.floor_lt.mpr (by exact_mod_cast hlt)
        omega
      have hfloor' : (⌊x - n⌋ : ℝ) ≤ -1 := by exact_mod_cast hfloor
      linarith
    exact le_trans (min_le_right _ _) (by rwa [hf] at hge)

private lemma hDlip : ∀ x y : ℝ, min (Int.fract x) (1 - Int.fract x) ≤
    min (Int.fract y) (1 - Int.fract y) + |x - y| := by
  intro x y
  by_cases hy : Int.fract y ≤ 1 / 2
  · have hDy : min (Int.fract y) (1 - Int.fract y) = |y - ⌊y⌋| := by
      have hy_eq : y - ⌊y⌋ = Int.fract y := by
        have h1 : y = ⌊y⌋ + Int.fract y := (Int.floor_add_fract y).symm
        linarith
      rw [hy_eq, abs_of_nonneg (Int.fract_nonneg y), min_eq_left (by linarith)]
    calc min (Int.fract x) (1 - Int.fract x) ≤ |x - ⌊y⌋| := hDle_int x ⌊y⌋
      _ ≤ |x - y| + |y - ⌊y⌋| := by
          have h := abs_add_le (x - y) (y - ⌊y⌋)
          have e : x - y + (y - ⌊y⌋) = x - ⌊y⌋ := by push_cast; ring
          rw [e] at h
          exact h
      _ = min (Int.fract y) (1 - Int.fract y) + |x - y| := by rw [hDy]; ring
  · have hy' : 1 / 2 < Int.fract y := lt_of_not_ge hy
    have hDy : min (Int.fract y) (1 - Int.fract y) = |y - (((⌊y⌋ + 1 : ℤ)) : ℝ)| := by
      have hy_eq : y - ((⌊y⌋ + 1 : ℤ) : ℝ) = Int.fract y - 1 := by
        have h1 : y = ⌊y⌋ + Int.fract y := (Int.floor_add_fract y).symm
        have hcast : ((⌊y⌋ + 1 : ℤ) : ℝ) = ⌊y⌋ + 1 := by simp
        linarith
      rw [hy_eq, abs_of_nonpos (by linarith [Int.fract_lt_one y]),
        min_eq_right (by linarith)]
      ring
    calc min (Int.fract x) (1 - Int.fract x) ≤ |x - (((⌊y⌋ + 1 : ℤ)) : ℝ)| := hDle_int x (⌊y⌋ + 1)
      _ ≤ |x - y| + |y - (((⌊y⌋ + 1 : ℤ)) : ℝ)| := by
          have h := abs_add_le (x - y) (y - (((⌊y⌋ + 1 : ℤ)) : ℝ))
          have e : x - y + (y - ((⌊y⌋ + 1 : ℤ) : ℝ)) = x - ((⌊y⌋ + 1 : ℤ) : ℝ) := by
            push_cast
            ring
          rw [e] at h
          exact h
      _ = min (Int.fract y) (1 - Int.fract y) + |x - y| := by rw [hDy]; ring

private lemma hDcont : Continuous fun x : ℝ => min (Int.fract x) (1 - Int.fract x) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have h1 := hDlip y x
  have h2 := hDlip x y
  rw [abs_sub_comm x y] at h2
  have hle : |min (Int.fract y) (1 - Int.fract y) -
      min (Int.fract x) (1 - Int.fract x)| ≤ |y - x| :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

private lemma hDpos : ∀ x : ℝ, (∀ n : ℤ, x ≠ n) →
    0 < min (Int.fract x) (1 - Int.fract x) := by
  intro x hx
  have hnn : 0 ≤ min (Int.fract x) (1 - Int.fract x) :=
    le_min (Int.fract_nonneg x) (by linarith [Int.fract_lt_one x])
  refine lt_of_le_of_ne hnn (fun h => ?_)
  have hf0 : Int.fract x = 0 := by
    by_cases hf : Int.fract x ≤ 1 - Int.fract x
    · rw [min_eq_left hf] at h
      exact h.symm
    · rw [min_eq_right (le_of_not_ge hf)] at h
      have : Int.fract x = 1 := by linarith
      linarith [Int.fract_lt_one x]
  apply hx ⌊x⌋
  have h1 : x = ⌊x⌋ + Int.fract x := (Int.floor_add_fract x).symm
  rw [hf0] at h1
  simpa using h1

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

private lemma hkey : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → ∃ t : ℝ, 0 < t ∧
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

private lemma hquarter : ∀ m : ℕ, ¬ 4 ∣ m →
    1 / (4 : ℝ) ≤ min (Int.fract ((m : ℝ) * (1 / 4))) (1 - Int.fract ((m : ℝ) * (1 / 4))) := by
  intro m hm
  have hr : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by
    have hlt : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hne : m % 4 ≠ 0 := by
      intro h
      exact hm (Nat.dvd_of_mod_eq_zero h)
    omega
  have hdecomp : (m : ℝ) * (1 / 4) = ((m % 4 : ℕ) : ℝ) / 4 + ((m / 4 : ℕ) : ℝ) := by
    have h : m = 4 * (m / 4) + m % 4 := (Nat.div_add_mod m 4).symm
    conv_lhs => rw [h]
    push_cast
    ring
  rw [hdecomp, Int.fract_add_natCast]
  rcases hr with h | h | h <;> rw [h] <;>
    norm_num [Int.fract_eq_self.mpr (show (0:ℝ) ≤ 1/4 ∧ (1:ℝ)/4 < 1 by norm_num),
      Int.fract_eq_self.mpr (show (0:ℝ) ≤ 2/4 ∧ (2:ℝ)/4 < 1 by norm_num),
      Int.fract_eq_self.mpr (show (0:ℝ) ≤ 3/4 ∧ (3:ℝ)/4 < 1 by norm_num)]

private lemma perturb (a : ℕ) (d : ℝ) (ha : 0 < a) (hdlt : d < 1 / 4) : ∀ (b' c' : ℕ) (t0 : ℝ), 0 < b' → 0 < c' →
    Int.fract ((a : ℝ) * t0) = d →
    1 / 4 ≤ Int.fract ((b' : ℝ) * t0) → Int.fract ((b' : ℝ) * t0) < 3 / 4 →
    1 / 4 ≤ Int.fract ((c' : ℝ) * t0) → Int.fract ((c' : ℝ) * t0) < 3 / 4 →
    (∀ t : ℝ, 1 / (4 : ℝ) ≤ min (Int.fract ((b' : ℝ) * t)) (1 - Int.fract ((b' : ℝ) * t)) →
      1 / (4 : ℝ) ≤ min (Int.fract ((c' : ℝ) * t)) (1 - Int.fract ((c' : ℝ) * t)) →
      min (Int.fract ((a : ℝ) * t)) (1 - Int.fract ((a : ℝ) * t)) ≤ d) → False := by
  intro b' c' t0 hb' hc' hfa hfb1 hfb2 hfc1 hfc2 hmax'
  have hap : (0 : ℝ) < a := by exact_mod_cast ha
  have hbp : (0 : ℝ) < b' := by exact_mod_cast hb'
  have hcp : (0 : ℝ) < c' := by exact_mod_cast hc'
  obtain ⟨ε, hε0, hεlt⟩ := exists_between (show (0 : ℝ) <
      min ((3 / 4 - Int.fract ((b' : ℝ) * t0)) / (b' : ℝ))
        (min ((3 / 4 - Int.fract ((c' : ℝ) * t0)) / (c' : ℝ))
          ((1 / 4 - d) / (a : ℝ))) from
    lt_min (div_pos (by linarith) hbp)
      (lt_min (div_pos (by linarith) hcp) (div_pos (by linarith) hap)))
  have hεb : (b' : ℝ) * ε < 3 / 4 - Int.fract ((b' : ℝ) * t0) := by
    have h1 : ε < (3 / 4 - Int.fract ((b' : ℝ) * t0)) / (b' : ℝ) :=
      lt_of_lt_of_le hεlt (min_le_left _ _)
    rw [lt_div_iff₀ hbp] at h1
    linarith [h1]
  have hεc : (c' : ℝ) * ε < 3 / 4 - Int.fract ((c' : ℝ) * t0) := by
    have h1 : ε < (3 / 4 - Int.fract ((c' : ℝ) * t0)) / (c' : ℝ) :=
      lt_of_lt_of_le hεlt (le_trans (min_le_right _ _) (min_le_left _ _))
    rw [lt_div_iff₀ hcp] at h1
    linarith [h1]
  have hεa : (a : ℝ) * ε < 1 / 4 - d := by
    have h1 : ε < (1 / 4 - d) / (a : ℝ) :=
      lt_of_lt_of_le hεlt (le_trans (min_le_right _ _) (min_le_right _ _))
    rw [lt_div_iff₀ hap] at h1
    linarith [h1]
  have hfb' : Int.fract ((b' : ℝ) * (t0 + ε)) =
      Int.fract ((b' : ℝ) * t0) + (b' : ℝ) * ε := by
    have e : (b' : ℝ) * (t0 + ε) = (b' : ℝ) * t0 + (b' : ℝ) * ε := by ring
    rw [e, hfract_small_shift _ _ (by positivity) (by linarith)]
  have hfc' : Int.fract ((c' : ℝ) * (t0 + ε)) =
      Int.fract ((c' : ℝ) * t0) + (c' : ℝ) * ε := by
    have e : (c' : ℝ) * (t0 + ε) = (c' : ℝ) * t0 + (c' : ℝ) * ε := by ring
    rw [e, hfract_small_shift _ _ (by positivity) (by linarith)]
  have hfa' : Int.fract ((a : ℝ) * (t0 + ε)) = d + (a : ℝ) * ε := by
    have e : (a : ℝ) * (t0 + ε) = (a : ℝ) * t0 + (a : ℝ) * ε := by ring
    rw [e, hfract_small_shift _ _ (by positivity) (by rw [hfa]; linarith), hfa]
  have hsafeb : 1 / (4 : ℝ) ≤
      min (Int.fract ((b' : ℝ) * (t0 + ε))) (1 - Int.fract ((b' : ℝ) * (t0 + ε))) :=
    (hsafe_iff _).mpr ⟨by rw [hfb']; have := mul_pos hbp hε0; linarith, by rw [hfb']; linarith⟩
  have hsafec : 1 / (4 : ℝ) ≤
      min (Int.fract ((c' : ℝ) * (t0 + ε))) (1 - Int.fract ((c' : ℝ) * (t0 + ε))) :=
    (hsafe_iff _).mpr ⟨by rw [hfc']; have := mul_pos hcp hε0; linarith, by rw [hfc']; linarith⟩
  have hle := hmax' (t0 + ε) hsafeb hsafec
  rw [hfa', min_eq_left (by linarith [mul_pos hap hε0])] at hle
  have : (0 : ℝ) < (a : ℝ) * ε := mul_pos hap hε0
  linarith

private lemma contra2 (a ka : ℕ) (d : ℝ) (ha : 0 < a) (hka : a = 4 * ka) (hdpos : 0 < d) (hdlt : d < 1 / 4) : ∀ (b' c' : ℕ) (t0 : ℝ), 0 < b' → 0 < c' →
    ¬ (Even b' ∧ Even c') →
    Int.fract ((a : ℝ) * t0) = d →
    Int.fract ((b' : ℝ) * t0) = 3 / 4 →
    1 / 4 ≤ Int.fract ((c' : ℝ) * t0) → Int.fract ((c' : ℝ) * t0) ≤ 3 / 4 →
    (∀ t : ℝ, 1 / (4 : ℝ) ≤ min (Int.fract ((b' : ℝ) * t)) (1 - Int.fract ((b' : ℝ) * t)) →
      1 / (4 : ℝ) ≤ min (Int.fract ((c' : ℝ) * t)) (1 - Int.fract ((c' : ℝ) * t)) →
      min (Int.fract ((a : ℝ) * t)) (1 - Int.fract ((a : ℝ) * t)) ≤ d) → False := by
  intro b' c' t0 hb' hc' hnoteven hfa hfb hfc1 hfc2 hmax'
  have hfract_half : Int.fract (1 / 2 : ℝ) = 1 / 2 :=
    Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  have hfract_32 : Int.fract (3 / 2 : ℝ) = 1 / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + ((1 : ℤ) : ℝ) by norm_num,
      hfract_int_add, hfract_half]
  have hfract_94 : Int.fract (9 / 4 : ℝ) = 1 / 4 := by
    rw [show (9 / 4 : ℝ) = 1 / 4 + ((2 : ℤ) : ℝ) by norm_num,
      hfract_int_add, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]
  have hfract_54 : Int.fract (5 / 4 : ℝ) = 1 / 4 := by
    rw [show (5 / 4 : ℝ) = 1 / 4 + ((1 : ℤ) : ℝ) by norm_num,
      hfract_int_add, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]
  by_cases hceven : Even c'
  · have hbodd : Odd b' := by
      apply Nat.not_even_iff_odd.mp
      intro hbeven
      exact hnoteven ⟨hbeven, hceven⟩
    by_cases hcf : Int.fract ((c' : ℝ) * t0) = 3 / 4
    · -- t' = 2 t0
      have hfb2 : Int.fract ((b' : ℝ) * (2 * t0)) = 1 / 2 := by
        have e : (b' : ℝ) * (2 * t0) = ((2 : ℕ) : ℝ) * ((b' : ℝ) * t0) := by
          push_cast
          ring
        rw [e, hfract_nat_mul, hfb,
          show ((2 : ℕ) : ℝ) * (3 / 4) = 3 / 2 by norm_num, hfract_32]
      have hfc2' : Int.fract ((c' : ℝ) * (2 * t0)) = 1 / 2 := by
        have e : (c' : ℝ) * (2 * t0) = ((2 : ℕ) : ℝ) * ((c' : ℝ) * t0) := by
          push_cast
          ring
        rw [e, hfract_nat_mul, hcf,
          show ((2 : ℕ) : ℝ) * (3 / 4) = 3 / 2 by norm_num, hfract_32]
      have hfa2 : Int.fract ((a : ℝ) * (2 * t0)) = 2 * d := by
        have e : (a : ℝ) * (2 * t0) = ((2 : ℕ) : ℝ) * ((a : ℝ) * t0) := by
          push_cast
          ring
        rw [e, hfract_nat_mul, hfa]
        push_cast
        exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      have hsafeb : 1 / (4 : ℝ) ≤
          min (Int.fract ((b' : ℝ) * (2 * t0))) (1 - Int.fract ((b' : ℝ) * (2 * t0))) :=
        (hsafe_iff _).mpr ⟨by rw [hfb2]; norm_num, by rw [hfb2]; norm_num⟩
      have hsafec : 1 / (4 : ℝ) ≤
          min (Int.fract ((c' : ℝ) * (2 * t0))) (1 - Int.fract ((c' : ℝ) * (2 * t0))) :=
        (hsafe_iff _).mpr ⟨by rw [hfc2']; norm_num, by rw [hfc2']; norm_num⟩
      have hle := hmax' (2 * t0) hsafeb hsafec
      rw [hfa2, min_eq_left (by linarith)] at hle
      linarith
    · -- tbase = t0 + 1/2, then perturb
      obtain ⟨kb, hkb⟩ := hbodd
      obtain ⟨kc, hkc⟩ := hceven
      have hfa_base : Int.fract ((a : ℝ) * (t0 + 1 / 2)) = d := by
        have e : (a : ℝ) * (t0 + 1 / 2) = (a : ℝ) * t0 + ((2 * ka : ℕ) : ℤ) := by
          rw [hka]
          push_cast
          ring
        rw [e, hfract_int_add, hfa]
      have hfb_base : Int.fract ((b' : ℝ) * (t0 + 1 / 2)) = 1 / 4 := by
        have e : (b' : ℝ) * (t0 + 1 / 2) =
            (b' : ℝ) * t0 + (kb : ℤ) + 1 / 2 := by
          rw [hkb]
          push_cast
          ring
        rw [e, hfract_shift_int_delta, hfb,
          show (3 / 4 : ℝ) + 1 / 2 = 5 / 4 by norm_num, hfract_54]
      have hfc_base : Int.fract ((c' : ℝ) * (t0 + 1 / 2)) =
          Int.fract ((c' : ℝ) * t0) := by
        have e : (c' : ℝ) * (t0 + 1 / 2) = (c' : ℝ) * t0 + (kc : ℤ) := by
          rw [hkc]
          push_cast
          ring
        rw [e, hfract_int_add]
      exact perturb a d ha hdlt b' c' (t0 + 1 / 2) hb' hc' hfa_base
        (by rw [hfb_base]) (by rw [hfb_base]; norm_num)
        (by rw [hfc_base]; exact hfc1)
        (by rw [hfc_base]; exact lt_of_le_of_ne hfc2 (fun h => hcf h))
        hmax'
  · have hcodd : Odd c' := Nat.not_even_iff_odd.mp hceven
    obtain ⟨kc, hkc⟩ := hcodd
    have hfa1 : Int.fract ((a : ℝ) * (3 * t0)) = 3 * d := by
      have e : (a : ℝ) * (3 * t0) = ((3 : ℕ) : ℝ) * ((a : ℝ) * t0) := by
        push_cast
        ring
      rw [e, hfract_nat_mul, hfa]
      push_cast
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    have hDa1 : d < min (Int.fract ((a : ℝ) * (3 * t0)))
        (1 - Int.fract ((a : ℝ) * (3 * t0))) := by
      rw [hfa1]
      exact lt_min (by linarith) (by linarith)
    have hDa2 : d < min (Int.fract ((a : ℝ) * (3 * t0 + 1 / 2)))
        (1 - Int.fract ((a : ℝ) * (3 * t0 + 1 / 2))) := by
      have e : (a : ℝ) * (3 * t0 + 1 / 2) =
          (a : ℝ) * (3 * t0) + ((2 * ka : ℕ) : ℤ) := by
        rw [hka]
        push_cast
        ring
      rw [e, hDint]
      exact hDa1
    have hfb1 : Int.fract ((b' : ℝ) * (3 * t0)) = 1 / 4 := by
      have e : (b' : ℝ) * (3 * t0) = ((3 : ℕ) : ℝ) * ((b' : ℝ) * t0) := by
        push_cast
        ring
      rw [e, hfract_nat_mul, hfb,
        show ((3 : ℕ) : ℝ) * (3 / 4) = 9 / 4 by norm_num, hfract_94]
    have hfb2safe : 1 / 4 ≤ Int.fract ((b' : ℝ) * (3 * t0 + 1 / 2)) ∧
        Int.fract ((b' : ℝ) * (3 * t0 + 1 / 2)) ≤ 3 / 4 := by
      by_cases hbeven : Even b'
      · obtain ⟨kb, hkb⟩ := hbeven
        have e : (b' : ℝ) * (3 * t0 + 1 / 2) =
            (b' : ℝ) * (3 * t0) + (kb : ℤ) := by
          rw [hkb]
          push_cast
          ring
        rw [e, hfract_int_add, hfb1]
        norm_num
      · obtain ⟨kb, hkb⟩ := Nat.not_even_iff_odd.mp hbeven
        have e : (b' : ℝ) * (3 * t0 + 1 / 2) =
            (b' : ℝ) * (3 * t0) + (kb : ℤ) + 1 / 2 := by
          rw [hkb]
          push_cast
          ring
        rw [e, hfract_shift_int_delta, hfb1]
        norm_num [Int.fract_eq_self.mpr
          (show (0 : ℝ) ≤ 1 / 4 + 1 / 2 ∧ (1 : ℝ) / 4 + 1 / 2 < 1 by norm_num)]
    have hfc2 : Int.fract ((c' : ℝ) * (3 * t0 + 1 / 2)) =
        Int.fract (Int.fract ((c' : ℝ) * (3 * t0)) + 1 / 2) := by
      have e : (c' : ℝ) * (3 * t0 + 1 / 2) =
          (c' : ℝ) * (3 * t0) + (kc : ℤ) + 1 / 2 := by
        rw [hkc]
        push_cast
        ring
      rw [e, hfract_shift_int_delta]
    set f : ℝ := Int.fract ((c' : ℝ) * (3 * t0)) with hfdef
    have hf0 : 0 ≤ f := Int.fract_nonneg _
    have hf1 : f < 1 := Int.fract_lt_one _
    by_cases hfmid : 1 / 4 ≤ f ∧ f ≤ 3 / 4
    · have hsafeb : 1 / (4 : ℝ) ≤
          min (Int.fract ((b' : ℝ) * (3 * t0))) (1 - Int.fract ((b' : ℝ) * (3 * t0))) :=
        (hsafe_iff _).mpr ⟨by rw [hfb1], by rw [hfb1]; norm_num⟩
      have hsafec : 1 / (4 : ℝ) ≤
          min (Int.fract ((c' : ℝ) * (3 * t0))) (1 - Int.fract ((c' : ℝ) * (3 * t0))) :=
        (hsafe_iff _).mpr hfmid
      have hle := hmax' (3 * t0) hsafeb hsafec
      linarith
    · have hfc2safe : 1 / 4 ≤ Int.fract ((c' : ℝ) * (3 * t0 + 1 / 2)) ∧
          Int.fract ((c' : ℝ) * (3 * t0 + 1 / 2)) ≤ 3 / 4 := by
        rw [hfc2]
        by_cases hflow : f < 1 / 4
        · rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
          constructor <;> linarith
        · have hfhigh : 3 / 4 < f := by
            by_contra h
            exact hfmid ⟨by linarith [le_of_not_gt hflow], le_of_not_gt h⟩
          have e : f + 1 / 2 = (f - 1 / 2) + ((1 : ℤ) : ℝ) := by
            push_cast
            ring
          rw [e, hfract_int_add,
            Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
          constructor <;> linarith
      have hsafeb : 1 / (4 : ℝ) ≤
          min (Int.fract ((b' : ℝ) * (3 * t0 + 1 / 2)))
            (1 - Int.fract ((b' : ℝ) * (3 * t0 + 1 / 2))) :=
        (hsafe_iff _).mpr hfb2safe
      have hsafec : 1 / (4 : ℝ) ≤
          min (Int.fract ((c' : ℝ) * (3 * t0 + 1 / 2)))
            (1 - Int.fract ((c' : ℝ) * (3 * t0 + 1 / 2))) :=
        (hsafe_iff _).mpr hfc2safe
      have hle := hmax' (3 * t0 + 1 / 2) hsafeb hsafec
      linarith

private lemma contra (a ka b c : ℕ) (d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hka : a = 4 * ka) (hdpos : 0 < d) (hdlt : d < 1 / 4) (heven : ¬ (Even b ∧ Even c)) : ∀ t0 : ℝ, Int.fract ((a : ℝ) * t0) = d →
    1 / 4 ≤ Int.fract ((b : ℝ) * t0) → Int.fract ((b : ℝ) * t0) ≤ 3 / 4 →
    1 / 4 ≤ Int.fract ((c : ℝ) * t0) → Int.fract ((c : ℝ) * t0) ≤ 3 / 4 →
    (∀ t : ℝ, 1 / (4 : ℝ) ≤ min (Int.fract ((b : ℝ) * t)) (1 - Int.fract ((b : ℝ) * t)) →
      1 / (4 : ℝ) ≤ min (Int.fract ((c : ℝ) * t)) (1 - Int.fract ((c : ℝ) * t)) →
      min (Int.fract ((a : ℝ) * t)) (1 - Int.fract ((a : ℝ) * t)) ≤ d) → False := by
  intro t0 hfa hfb1 hfb2 hfc1 hfc2 hmax'
  by_cases hb3 : Int.fract ((b : ℝ) * t0) = 3 / 4
  · exact contra2 a ka d ha hka hdpos hdlt b c t0 hb hc heven hfa hb3 hfc1 hfc2 hmax'
  · by_cases hc3 : Int.fract ((c : ℝ) * t0) = 3 / 4
    · exact contra2 a ka d ha hka hdpos hdlt c b t0 hc hb
        (fun h => heven ⟨h.2, h.1⟩) hfa hc3 hfb1 hfb2
        (fun t hct hbt => hmax' t hbt hct)
    · exact perturb a d ha hdlt b c t0 hb hc hfa hfb1
        (lt_of_le_of_ne hfb2 (fun h => hb3 h)) hfc1
        (lt_of_le_of_ne hfc2 (fun h => hc3 h)) hmax'

private lemma distinguished : ∀ (s : ℕ),
    (∀ m : ℕ, m < s → ∀ a b c : ℕ, m = a + b + c → 0 < a → 0 < b → 0 < c →
      ∃ t : ℝ, 0 < t ∧ 1 / (4 : ℝ) ≤ min (Int.fract ((a : ℝ) * t)) (1 - Int.fract ((a : ℝ) * t)) ∧
        1 / (4 : ℝ) ≤ min (Int.fract ((b : ℝ) * t)) (1 - Int.fract ((b : ℝ) * t)) ∧
        1 / (4 : ℝ) ≤ min (Int.fract ((c : ℝ) * t)) (1 - Int.fract ((c : ℝ) * t))) →
    ∀ a b c : ℕ, 4 ∣ a → 0 < a → 0 < b → 0 < c → a + b + c = s →
      ∃ t : ℝ, 0 < t ∧ 1 / (4 : ℝ) ≤ min (Int.fract ((a : ℝ) * t)) (1 - Int.fract ((a : ℝ) * t)) ∧
        1 / (4 : ℝ) ≤ min (Int.fract ((b : ℝ) * t)) (1 - Int.fract ((b : ℝ) * t)) ∧
        1 / (4 : ℝ) ≤ min (Int.fract ((c : ℝ) * t)) (1 - Int.fract ((c : ℝ) * t)) := by
  intro s ih a b c h4a ha hb hc hsabc
  obtain ⟨ka, hka⟩ := h4a
  by_cases heven : Even b ∧ Even c
  · obtain ⟨b', hb'⟩ := heven.1
    obtain ⟨c', hc'⟩ := heven.2
    have ha' : a = 2 * (2 * ka) := by omega
    obtain ⟨t, ht0, hta, htb, htc⟩ := ih (2 * ka + b' + c') (by omega)
      (2 * ka) b' c' rfl (by omega) (by omega) (by omega)
    refine ⟨t / 2, by linarith, ?_, ?_, ?_⟩
    · have e : (a : ℝ) * (t / 2) = ((2 * ka : ℕ) : ℝ) * t := by
        rw [hka]
        push_cast
        ring
      rw [e]
      exact hta
    · have e : (b : ℝ) * (t / 2) = (b' : ℝ) * t := by
        rw [hb']
        push_cast
        ring
      rw [e]
      exact htb
    · have e : (c : ℝ) * (t / 2) = (c' : ℝ) * t := by
        rw [hc']
        push_cast
        ring
      rw [e]
      exact htc
  · -- Maximizer argument (Renault): maximize distance of runner a over
    -- times where b and c are safe.
    obtain ⟨s0, hs0, hb3, hc3⟩ := hkey (b : ℝ) (c : ℝ)
      (by exact_mod_cast hb.ne') (by exact_mod_cast hc.ne')
    set S : Set ℝ := {t : ℝ | t ∈ Set.Icc 0 1 ∧
      1 / (4 : ℝ) ≤ min (Int.fract ((b : ℝ) * t)) (1 - Int.fract ((b : ℝ) * t)) ∧
      1 / (4 : ℝ) ≤ min (Int.fract ((c : ℝ) * t)) (1 - Int.fract ((c : ℝ) * t))} with hSdef
    have hScompact : IsCompact S := by
      have hSeq : S = Set.Icc 0 1 ∩
          {t : ℝ | 1 / (4 : ℝ) ≤ min (Int.fract ((b : ℝ) * t)) (1 - Int.fract ((b : ℝ) * t))} ∩
          {t : ℝ | 1 / (4 : ℝ) ≤ min (Int.fract ((c : ℝ) * t)) (1 - Int.fract ((c : ℝ) * t))} := by
        ext t
        simp [hSdef, and_assoc]
      rw [hSeq]
      exact (isCompact_Icc.inter_right
        (isClosed_le continuous_const
          (hDcont.comp (continuous_const.mul continuous_id)))).inter_right
        (isClosed_le continuous_const
          (hDcont.comp (continuous_const.mul continuous_id)))
    have hSnonempty : S.Nonempty := by
      refine ⟨Int.fract s0, ⟨⟨Int.fract_nonneg s0, (Int.fract_lt_one s0).le⟩, ?_, ?_⟩⟩
      · rw [← hDperiod_nat b s0]
        linarith
      · rw [← hDperiod_nat c s0]
        linarith
    obtain ⟨t0, ht0S, ht0max⟩ := hScompact.exists_isMaxOn
      (f := fun t : ℝ => min (Int.fract ((a : ℝ) * t)) (1 - Int.fract ((a : ℝ) * t)))
      hSnonempty ((hDcont.comp (continuous_const.mul continuous_id)).continuousOn)
    set d : ℝ := min (Int.fract ((a : ℝ) * t0)) (1 - Int.fract ((a : ℝ) * t0)) with hddef
    have hmax : ∀ t : ℝ,
        1 / (4 : ℝ) ≤ min (Int.fract ((b : ℝ) * t)) (1 - Int.fract ((b : ℝ) * t)) →
        1 / (4 : ℝ) ≤ min (Int.fract ((c : ℝ) * t)) (1 - Int.fract ((c : ℝ) * t)) →
        min (Int.fract ((a : ℝ) * t)) (1 - Int.fract ((a : ℝ) * t)) ≤ d := by
      intro t hbt hct
      have hmem : Int.fract t ∈ S := by
        refine ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_, ?_⟩
        · rwa [← hDperiod_nat b t]
        · rwa [← hDperiod_nat c t]
      have hle := ht0max hmem
      rw [hDperiod_nat a t]
      exact hle
    have hdpos : 0 < d := by
      have hap : (0 : ℝ) < a := by exact_mod_cast ha
      have hbp : (0 : ℝ) < b := by exact_mod_cast hb
      have hcp : (0 : ℝ) < c := by exact_mod_cast hc
      obtain ⟨u, hu0, hult⟩ := exists_between (show (0 : ℝ) <
          min (1 / (12 * (b : ℝ))) (min (1 / (12 * (c : ℝ))) (1 / (4 * (a : ℝ)))) from
        lt_min (by positivity) (lt_min (by positivity) (by positivity)))
      have hub : (b : ℝ) * u < 1 / 12 := by
        have h1 : u < 1 / (12 * (b : ℝ)) := lt_of_lt_of_le hult (min_le_left _ _)
        have h2 := mul_lt_mul_of_pos_left h1 hbp
        have e : (b : ℝ) * (1 / (12 * (b : ℝ))) = 1 / 12 := by
          field_simp
        rwa [e] at h2
      have huc : (c : ℝ) * u < 1 / 12 := by
        have h1 : u < 1 / (12 * (c : ℝ)) :=
          lt_of_lt_of_le hult (le_trans (min_le_right _ _) (min_le_left _ _))
        have h2 := mul_lt_mul_of_pos_left h1 hcp
        have e : (c : ℝ) * (1 / (12 * (c : ℝ))) = 1 / 12 := by
          field_simp
        rwa [e] at h2
      have hua : (a : ℝ) * u < 1 / 4 := by
        have h1 : u < 1 / (4 * (a : ℝ)) :=
          lt_of_lt_of_le hult (le_trans (min_le_right _ _) (min_le_right _ _))
        have h2 := mul_lt_mul_of_pos_left h1 hap
        have e : (a : ℝ) * (1 / (4 * (a : ℝ))) = 1 / 4 := by
          field_simp
        rwa [e] at h2
      have hsafe_cand : ∀ w : ℝ, 0 < w → w ≤ u →
          1 / (4 : ℝ) ≤ min (Int.fract ((b : ℝ) * (s0 + w))) (1 - Int.fract ((b : ℝ) * (s0 + w))) ∧
          1 / (4 : ℝ) ≤ min (Int.fract ((c : ℝ) * (s0 + w))) (1 - Int.fract ((c : ℝ) * (s0 + w))) := by
        intro w hw0 hwu
        constructor
        · have h := hDlip ((b : ℝ) * s0) ((b : ℝ) * (s0 + w))
          have habs : |(b : ℝ) * s0 - (b : ℝ) * (s0 + w)| = (b : ℝ) * w := by
            have e : (b : ℝ) * s0 - (b : ℝ) * (s0 + w) = -((b : ℝ) * w) := by ring
            rw [e, abs_neg, abs_of_pos (by positivity)]
          rw [habs] at h
          have hle : (b : ℝ) * w ≤ (b : ℝ) * u :=
            mul_le_mul_of_nonneg_left hwu hbp.le
          linarith
        · have h := hDlip ((c : ℝ) * s0) ((c : ℝ) * (s0 + w))
          have habs : |(c : ℝ) * s0 - (c : ℝ) * (s0 + w)| = (c : ℝ) * w := by
            have e : (c : ℝ) * s0 - (c : ℝ) * (s0 + w) = -((c : ℝ) * w) := by ring
            rw [e, abs_neg, abs_of_pos (by positivity)]
          rw [habs] at h
          have hle : (c : ℝ) * w ≤ (c : ℝ) * u :=
            mul_le_mul_of_nonneg_left hwu hcp.le
          linarith
      by_cases hInt1 : ∃ n : ℤ, (a : ℝ) * (s0 + u) = n
      · by_cases hInt2 : ∃ n : ℤ, (a : ℝ) * (s0 + u / 2) = n
        · obtain ⟨n1, hn1⟩ := hInt1
          obtain ⟨n2, hn2⟩ := hInt2
          have hdiff : (a : ℝ) * (u / 2) = ((n1 - n2 : ℤ) : ℝ) := by
            have h : (a : ℝ) * (s0 + u) - (a : ℝ) * (s0 + u / 2) =
                ((n1 : ℤ) : ℝ) - ((n2 : ℤ) : ℝ) := by rw [hn1, hn2]
            push_cast at h ⊢
            linarith [h]
          have hpos : (0 : ℝ) < ((n1 - n2 : ℤ) : ℝ) := by
            rw [← hdiff]
            positivity
          have hlt1 : ((n1 - n2 : ℤ) : ℝ) < 1 := by
            rw [← hdiff]
            linarith
          have h1 : 0 < n1 - n2 := by exact_mod_cast hpos
          have h2 : n1 - n2 < 1 := by exact_mod_cast hlt1
          omega
        · have hsafe := hsafe_cand (u / 2) (by linarith) (by linarith)
          have hpos := hDpos ((a : ℝ) * (s0 + u / 2)) (fun n hn => hInt2 ⟨n, hn⟩)
          have hle := hmax (s0 + u / 2) hsafe.1 hsafe.2
          linarith
      · have hsafe := hsafe_cand u hu0 le_rfl
        have hpos := hDpos ((a : ℝ) * (s0 + u)) (fun n hn => hInt1 ⟨n, hn⟩)
        have hle := hmax (s0 + u) hsafe.1 hsafe.2
        linarith
    by_cases hdge : 1 / (4 : ℝ) ≤ d
    · have ht0pos : 0 < t0 := by
        rcases ht0S.1 with ⟨h0, _⟩
        rcases eq_or_lt_of_le h0 with h | h
        · exfalso
          rw [hddef, ← h] at hdpos
          simp at hdpos
        · exact h
      exact ⟨t0, ht0pos, hdge, ht0S.2.1, ht0S.2.2⟩
    · exfalso
      have hdlt : d < 1 / 4 := lt_of_not_ge hdge
      have hperturb := perturb a d ha hdlt
      have hcontra2 := contra2 a ka d ha hka hdpos hdlt
      have hcontra := contra a ka b c d ha hb hc hka hdpos hdlt heven
      -- Normalize sign so fract (a * t0) = d, then boundary argument.
      have hfb_range := (hsafe_iff _).mp ht0S.2.1
      have hfc_range := (hsafe_iff _).mp ht0S.2.2
      have hfa_cases : Int.fract ((a : ℝ) * t0) = d ∨
          Int.fract ((a : ℝ) * t0) = 1 - d := by
        by_cases hle : Int.fract ((a : ℝ) * t0) ≤ 1 - Int.fract ((a : ℝ) * t0)
        · left
          rw [hddef, min_eq_left hle]
        · right
          have h : d = 1 - Int.fract ((a : ℝ) * t0) := by
            rw [hddef, min_eq_right (le_of_not_ge hle)]
          linarith
      rcases hfa_cases with hfa | hfa
      · exact hcontra t0 hfa hfb_range.1 hfb_range.2 hfc_range.1 hfc_range.2 hmax
      · -- Use -t0: distances unchanged, fract (a * -t0) = d.
        have hfa_neg : Int.fract ((a : ℝ) * (-t0)) = d := by
          have e : (a : ℝ) * (-t0) = -((a : ℝ) * t0) := by ring
          rw [e]
          have hne : Int.fract ((a : ℝ) * t0) ≠ 0 := by
            rw [hfa]
            linarith
          rw [Int.fract_neg hne, hfa]; ring
        have hfb_neg : 1 / 4 ≤ Int.fract ((b : ℝ) * (-t0)) ∧
            Int.fract ((b : ℝ) * (-t0)) ≤ 3 / 4 := by
          apply (hsafe_iff _).mp
          have e : (b : ℝ) * (-t0) = -((b : ℝ) * t0) := by ring
          rw [e, hDneg_eq]
          exact ht0S.2.1
        have hfc_neg : 1 / 4 ≤ Int.fract ((c : ℝ) * (-t0)) ∧
            Int.fract ((c : ℝ) * (-t0)) ≤ 3 / 4 := by
          apply (hsafe_iff _).mp
          have e : (c : ℝ) * (-t0) = -((c : ℝ) * t0) := by ring
          rw [e, hDneg_eq]
          exact ht0S.2.2
        exact hcontra (-t0) hfa_neg hfb_neg.1 hfb_neg.2 hfc_neg.1 hfc_neg.2 hmax

private lemma core : ∀ s a b c : ℕ, s = a + b + c → 0 < a → 0 < b → 0 < c →
    ∃ t : ℝ, 0 < t ∧ 1 / (4 : ℝ) ≤ min (Int.fract ((a : ℝ) * t)) (1 - Int.fract ((a : ℝ) * t)) ∧
      1 / (4 : ℝ) ≤ min (Int.fract ((b : ℝ) * t)) (1 - Int.fract ((b : ℝ) * t)) ∧
      1 / (4 : ℝ) ≤ min (Int.fract ((c : ℝ) * t)) (1 - Int.fract ((c : ℝ) * t)) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a b c hs ha hb hc
    have hdistinguished : ∀ a b c : ℕ, 4 ∣ a → 0 < a → 0 < b → 0 < c →
        a + b + c = s →
        ∃ t : ℝ, 0 < t ∧ 1 / (4 : ℝ) ≤ min (Int.fract ((a : ℝ) * t)) (1 - Int.fract ((a : ℝ) * t)) ∧
          1 / (4 : ℝ) ≤ min (Int.fract ((b : ℝ) * t)) (1 - Int.fract ((b : ℝ) * t)) ∧
          1 / (4 : ℝ) ≤ min (Int.fract ((c : ℝ) * t)) (1 - Int.fract ((c : ℝ) * t)) :=
      fun a b c h4a ha hb hc hsabc => distinguished s ih a b c h4a ha hb hc hsabc
    by_cases hnone : ¬ 4 ∣ a ∧ ¬ 4 ∣ b ∧ ¬ 4 ∣ c
    · exact ⟨1 / 4, by norm_num, hquarter a hnone.1, hquarter b hnone.2.1,
        hquarter c hnone.2.2⟩
    · by_cases h4a : 4 ∣ a
      · exact hdistinguished a b c h4a ha hb hc (by omega)
      · by_cases h4b : 4 ∣ b
        · obtain ⟨t, ht0, htb, hta, htc⟩ := hdistinguished b a c h4b hb ha hc (by omega)
          exact ⟨t, ht0, hta, htb, htc⟩
        · have h4c : 4 ∣ c := by
            by_contra h
            exact hnone ⟨h4a, h4b, h⟩
          obtain ⟨t, ht0, htc, hta, htb⟩ := hdistinguished c a b h4c hc ha hb (by omega)
          exact ⟨t, ht0, hta, htb, htc⟩

end D8LonelyAux

private theorem fourRunnerIntegerCase : (∀ v : Fin 4 → ℤ, Function.Injective v → ∀ i : Fin 4, ∃ t : ℝ, 0 < t ∧ ∀ j : Fin 4, j ≠ i → 1 / (4 : ℝ) ≤ min (Int.fract (((v j - v i : ℤ) : ℝ) * t)) (1 - Int.fract (((v j - v i : ℤ) : ℝ) * t))) := by
  have hfin : ∀ x y z : ℤ, x ≠ 0 → y ≠ 0 → z ≠ 0 →
      ∃ t : ℝ, 0 < t ∧
        1 / (4 : ℝ) ≤ min (Int.fract ((x : ℝ) * t)) (1 - Int.fract ((x : ℝ) * t)) ∧
        1 / (4 : ℝ) ≤ min (Int.fract ((y : ℝ) * t)) (1 - Int.fract ((y : ℝ) * t)) ∧
        1 / (4 : ℝ) ≤ min (Int.fract ((z : ℝ) * t)) (1 - Int.fract ((z : ℝ) * t)) := by
    intro x y z hx hy hz
    obtain ⟨t, ht0, htx, hty, htz⟩ := D6LonelyAux.core (x.natAbs + y.natAbs + z.natAbs)
      x.natAbs y.natAbs z.natAbs rfl
      (Int.natAbs_pos.mpr hx) (Int.natAbs_pos.mpr hy) (Int.natAbs_pos.mpr hz)
    have hconv : ∀ w : ℤ, min (Int.fract (((w.natAbs : ℕ) : ℝ) * t))
        (1 - Int.fract (((w.natAbs : ℕ) : ℝ) * t)) =
        min (Int.fract ((w : ℝ) * t)) (1 - Int.fract ((w : ℝ) * t)) := by
      intro w
      have hcast : ((w.natAbs : ℕ) : ℝ) = |(w : ℝ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      rw [hcast]
      rcases le_total 0 (w : ℝ) with hw | hw
      · rw [abs_of_nonneg hw]
      · rw [abs_of_nonpos hw]
        have e : -(w : ℝ) * t = -((w : ℝ) * t) := by ring
        rw [e, D6LonelyAux.hDneg_eq]
    exact ⟨t, ht0, by rwa [hconv x] at htx, by rwa [hconv y] at hty,
      by rwa [hconv z] at htz⟩
  intro v hv i
  have hne : ∀ {x y : Fin 4}, x ≠ y → v x - v y ≠ 0 := by
    intro x y hxy
    exact sub_ne_zero.mpr (fun h => hxy (hv h))
  fin_cases i
  · obtain ⟨t, ht0, h1, h2, h3⟩ := hfin (v 1 - v 0) (v 2 - v 0) (v 3 - v 0)
      (hne (by decide)) (hne (by decide)) (hne (by decide))
    refine ⟨t, ht0, ?_⟩
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · exact h1
    · exact h2
    · exact h3
  · obtain ⟨t, ht0, h0, h2, h3⟩ := hfin (v 0 - v 1) (v 2 - v 1) (v 3 - v 1)
      (hne (by decide)) (hne (by decide)) (hne (by decide))
    refine ⟨t, ht0, ?_⟩
    intro j hj
    fin_cases j
    · exact h0
    · exact absurd rfl hj
    · exact h2
    · exact h3
  · obtain ⟨t, ht0, h0, h1, h3⟩ := hfin (v 0 - v 2) (v 1 - v 2) (v 3 - v 2)
      (hne (by decide)) (hne (by decide)) (hne (by decide))
    refine ⟨t, ht0, ?_⟩
    intro j hj
    fin_cases j
    · exact h0
    · exact h1
    · exact absurd rfl hj
    · exact h3
  · obtain ⟨t, ht0, h0, h1, h2⟩ := hfin (v 0 - v 3) (v 1 - v 3) (v 2 - v 3)
      (hne (by decide)) (hne (by decide)) (hne (by decide))
    refine ⟨t, ht0, ?_⟩
    intro j hj
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact absurd rfl hj

private theorem fourRunnerRationalCaseAux : (∀ v : Fin 4 → ℚ, Function.Injective v → ∀ i : Fin 4, ∃ t : ℝ, 0 < t ∧ ∀ j : Fin 4, j ≠ i → 1 / (4 : ℝ) ≤ min (Int.fract (((v j - v i : ℚ) : ℝ) * t)) (1 - Int.fract (((v j - v i : ℚ) : ℝ) * t))) := by
  intro v hv i
  set D := ∏ j, (v j).den with hDdef
  have hDpos : 0 < D := Finset.prod_pos (fun j _ => (v j).den_pos)
  have hex : ∀ j : Fin 4, ∃ w : ℤ, (D : ℚ) * v j = (w : ℚ) := by
    intro j
    have hdvd : (v j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    obtain ⟨e, he⟩ := hdvd
    refine ⟨(e : ℤ) * (v j).num, ?_⟩
    have hnum : ((v j).den : ℚ) * v j = ((v j).num : ℚ) := by
      nth_rewrite 2 [← Rat.num_div_den (v j)]
      field_simp
    rw [he]
    push_cast
    calc ((v j).den : ℚ) * e * v j = e * (((v j).den : ℚ) * v j) := by ring
    _ = e * ((v j).num : ℚ) := by rw [hnum]
  choose w hw using hex
  have hw_inj : Function.Injective w := by
    intro a b hab
    apply hv
    have h : (D : ℚ) * v a = (D : ℚ) * v b := by rw [hw a, hw b, hab]
    exact mul_left_cancel₀ (by exact_mod_cast hDpos.ne') h
  obtain ⟨t, ht0, ht⟩ := fourRunnerIntegerCase w hw_inj i
  refine ⟨t * (D : ℝ), mul_pos ht0 (by exact_mod_cast hDpos), ?_⟩
  intro j hj
  have hcast : ∀ x : Fin 4, (D : ℝ) * ((v x : ℚ) : ℝ) = ((w x : ℤ) : ℝ) := by
    intro x
    have h := hw x
    have h' : (((D : ℚ) * v x : ℚ) : ℝ) = (((w x : ℤ) : ℚ) : ℝ) := by rw [h]
    push_cast at h'
    exact h'
  have e : (((v j - v i : ℚ) : ℝ)) * (t * (D : ℝ)) =
      (((w j - w i : ℤ) : ℝ)) * t := by
    push_cast
    have hj' := hcast j
    have hi' := hcast i
    linear_combination t * hj' - t * hi'
  rw [e]
  exact ht j hj

theorem Conjectures.LonelyRunner.FourRunnerScaledRationalCase : (∀ α : ℝ, α ≠ 0 → ∀ v : Fin 4 → ℚ, Function.Injective v → ∀ i : Fin 4, ∃ t : ℝ, 0 < t ∧ ∀ j : Fin 4, j ≠ i → 1 / (4 : ℝ) ≤ min (Int.fract ((α * (((v j - v i : ℚ) : ℝ))) * t)) (1 - Int.fract ((α * (((v j - v i : ℚ) : ℝ))) * t))) := by
  intro α hα v hv i
  obtain ⟨t0, ht0, ht⟩ := fourRunnerRationalCaseAux v hv i
  refine ⟨t0 / |α|, div_pos ht0 (abs_pos.mpr hα), ?_⟩
  intro j hj
  have h := ht j hj
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · have e : (α * (((v j - v i : ℚ) : ℝ))) * (t0 / |α|) =
        -((((v j - v i : ℚ) : ℝ)) * t0) := by
      rw [abs_of_neg hneg]
      field_simp
      ring
    rw [e, D8LonelyAux.hDneg_eq]
    exact h
  · have e : (α * (((v j - v i : ℚ) : ℝ))) * (t0 / |α|) =
        (((v j - v i : ℚ) : ℝ)) * t0 := by
      rw [abs_of_pos hpos]
      field_simp
      ring
    rw [e]
    exact h
