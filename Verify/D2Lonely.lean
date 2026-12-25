import Mathlib

theorem Conjectures.LonelyRunner.ThreeRunnerCase : (∀ v : Fin 3 → ℝ, Function.Injective v → ∀ i : Fin 3, ∃ t : ℝ, 0 < t ∧ ∀ j : Fin 3, j ≠ i → 1 / (3 : ℝ) ≤ min (Int.fract ((v j - v i) * t)) (1 - Int.fract ((v j - v i) * t))) := by
  have hDmem : ∀ x : ℝ, 1 / 3 ≤ x → x ≤ 2 / 3 →
      1 / (3 : ℝ) ≤ min (Int.fract x) (1 - Int.fract x) := by
    intro x h1 h2
    rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    exact le_min h1 (by linarith)
  have hDneg : ∀ x : ℝ, 1 / (3 : ℝ) ≤ min (Int.fract x) (1 - Int.fract x) →
      1 / (3 : ℝ) ≤ min (Int.fract (-x)) (1 - Int.fract (-x)) := by
    intro x hx
    by_cases h0 : Int.fract x = 0
    · rw [h0] at hx
      norm_num at hx
    · have hneg : Int.fract (-x) = 1 - Int.fract x := by
        simp [Int.fract_neg, h0]
      rw [hneg, show (1 : ℝ) - (1 - Int.fract x) = Int.fract x by ring, min_comm]
      exact hx
  have hDaddnat : ∀ (x : ℝ) (m : ℕ),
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
  have hratio_big : ∀ r : ℝ, 1 ≤ |r| → ∃ s : ℝ, 0 < s ∧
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
  have hratio : ∀ r : ℝ, r ≠ 0 → ∃ s : ℝ, 0 < s ∧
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
  have hkey : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → ∃ t : ℝ, 0 < t ∧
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
  intro v hv i
  have hne : ∀ {x y : Fin 3}, x ≠ y → v x - v y ≠ 0 := by
    intro x y hxy
    apply sub_ne_zero.mpr
    intro h
    exact hxy (hv h)
  fin_cases i
  · obtain ⟨t, ht0, ht1, ht2⟩ := hkey (v 1 - v 0) (v 2 - v 0)
      (hne (by decide)) (hne (by decide))
    refine ⟨t, ht0, ?_⟩
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · exact ht1
    · exact ht2
  · obtain ⟨t, ht0, ht1, ht2⟩ := hkey (v 0 - v 1) (v 2 - v 1)
      (hne (by decide)) (hne (by decide))
    refine ⟨t, ht0, ?_⟩
    intro j hj
    fin_cases j
    · exact ht1
    · exact absurd rfl hj
    · exact ht2
  · obtain ⟨t, ht0, ht1, ht2⟩ := hkey (v 0 - v 2) (v 1 - v 2)
      (hne (by decide)) (hne (by decide))
    refine ⟨t, ht0, ?_⟩
    intro j hj
    fin_cases j
    · exact ht1
    · exact ht2
    · exact absurd rfl hj
