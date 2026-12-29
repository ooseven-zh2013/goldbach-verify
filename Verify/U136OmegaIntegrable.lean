import Mathlib

open MeasureTheory Metric Set

namespace U136

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure]

theorem integrable_indicator_ball_norm_sub_rpow (c : E) {p r : ℝ}
    (hd : 1 ≤ Module.finrank ℝ E) (hp : p < Module.finrank ℝ E) :
    Integrable ((Metric.ball c r).indicator fun x : E => ‖x - c‖ ^ (-p)) := by
  have h0 : IntegrableOn (fun x : E => ‖x‖ ^ (-p)) (Metric.ball 0 r) := by
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) (α := p) hd hp
      (Filter.Eventually.of_forall fun x => ?_) ?_
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]
    · exact (measurable_norm.pow_const _).aestronglyMeasurable
  have hm := measurePreserving_sub_right (volume : Measure E) c
  have he : MeasurableEmbedding (fun x : E => x - c) :=
    (MeasurableEquiv.subRight c).measurableEmbedding
  have h1 := (hm.integrableOn_comp_preimage he).2 h0
  have hs : (fun x : E => x - c) ⁻¹' Metric.ball 0 r = Metric.ball c r := by
    ext x
    simp [Metric.mem_ball, dist_eq_norm]
  rw [hs] at h1
  exact h1.integrable_indicator measurableSet_ball

theorem rpow_neg_le_mul_rpow_neg_of_mul_le {α K u w : ℝ} (hα : 0 ≤ α)
    (hK : 0 < K) (hw : 0 < w) (h : K * w ≤ u) :
    u ^ (-α) ≤ K ^ (-α) * w ^ (-α) := by
  have h1 := Real.rpow_le_rpow_of_nonpos (mul_pos hK hw) h (by linarith : -α ≤ 0)
  rw [Real.mul_rpow hK.le hw.le] at h1
  exact h1

theorem rpow_neg_le_mul_rpow_neg_of_pow_le {α K u t : ℝ} (hα : 0 ≤ α)
    (hK : 0 < K) (hu : 0 < u) (ht : 0 < t) (h : t ^ 3 ≤ K * u) :
    u ^ (-α) ≤ K ^ α * t ^ (-(3 * α)) := by
  have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < t ^ 3) h
    (by linarith : -α ≤ 0)
  rw [Real.mul_rpow hK.le hu.le] at h1
  have h2 : (t ^ 3 : ℝ) ^ (-α) = t ^ (-(3 * α)) := by
    rw [← Real.rpow_natCast t 3, ← Real.rpow_mul ht.le]
    congr 1
    push_cast
    ring
  rw [h2] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hK.le α)
  have h4 : K ^ α * (K ^ (-α) * u ^ (-α)) = u ^ (-α) := by
    rw [← mul_assoc, ← Real.rpow_add hK]
    simp
  rw [h4] at h3
  exact h3

theorem one_add_norm_le_mul_norm_sub {x a : E} {δ : ℝ} (hδ : 0 < δ)
    (h : δ ≤ ‖x - a‖) :
    1 + ‖x‖ ≤ (1 + (1 + ‖a‖) / δ) * ‖x - a‖ := by
  have h1 : (1 + ‖a‖) ≤ ((1 + ‖a‖) / δ) * ‖x - a‖ := by
    have h2 := mul_le_mul_of_nonneg_left h
      (show (0 : ℝ) ≤ (1 + ‖a‖) / δ by positivity)
    rwa [div_mul_cancel₀ _ hδ.ne'] at h2
  have h3 : ‖x‖ ≤ ‖x - a‖ + ‖a‖ := by
    calc ‖x‖ = ‖(x - a) + a‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - a‖ + ‖a‖ := norm_add_le _ _
  have h4 : (1 + (1 + ‖a‖) / δ) * ‖x - a‖
      = ‖x - a‖ + ((1 + ‖a‖) / δ) * ‖x - a‖ := by ring
  rw [h4]
  linarith

theorem integrable_prod_norm_sub_rpow_neg {a b c : E} {α : ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hα : 0 < α)
    (hd : 1 ≤ Module.finrank ℝ E) (hαd : α < Module.finrank ℝ E)
    (hdα : (Module.finrank ℝ E : ℝ) < 3 * α) :
    Integrable (fun x : E => (‖x - a‖ * ‖x - b‖ * ‖x - c‖) ^ (-α)) := by
  set dab := dist a b with hdab_def
  set dac := dist a c with hdac_def
  set dbc := dist b c with hdbc_def
  have hdab : 0 < dab := dist_pos.mpr hab
  have hdac : 0 < dac := dist_pos.mpr hac
  have hdbc : 0 < dbc := dist_pos.mpr hbc
  set δ := min dab (min dac dbc) / 2 with hδ_def
  have hδ : 0 < δ := by
    rw [hδ_def]
    positivity
  have hδab : δ ≤ dab / 2 := by
    rw [hδ_def]
    have h := min_le_left dab (min dac dbc)
    linarith
  have hδac : δ ≤ dac / 2 := by
    rw [hδ_def]
    have h1 := min_le_right dab (min dac dbc)
    have h2 := min_le_left dac dbc
    linarith
  have hδbc : δ ≤ dbc / 2 := by
    rw [hδ_def]
    have h1 := min_le_right dab (min dac dbc)
    have h2 := min_le_right dac dbc
    linarith
  set Ca := (dab / 2 * (dac / 2)) ^ (-α) with hCa_def
  set Cb := (dab / 2 * (dbc / 2)) ^ (-α) with hCb_def
  set Cc := (dac / 2 * (dbc / 2)) ^ (-α) with hCc_def
  set Ka := 1 + (1 + ‖a‖) / δ with hKa_def
  set Kb := 1 + (1 + ‖b‖) / δ with hKb_def
  set Kc := 1 + (1 + ‖c‖) / δ with hKc_def
  have hKa : 0 < Ka := by
    rw [hKa_def]
    positivity
  have hKb : 0 < Kb := by
    rw [hKb_def]
    positivity
  have hKc : 0 < Kc := by
    rw [hKc_def]
    positivity
  set ga : E → ℝ := (Metric.ball a δ).indicator fun x : E => ‖x - a‖ ^ (-α) with hga_def
  set gb : E → ℝ := (Metric.ball b δ).indicator fun x : E => ‖x - b‖ ^ (-α) with hgb_def
  set gc : E → ℝ := (Metric.ball c δ).indicator fun x : E => ‖x - c‖ ^ (-α) with hgc_def
  have hIa : Integrable (fun x : E => Ca * ga x) :=
    (integrable_indicator_ball_norm_sub_rpow a hd hαd).const_mul Ca
  have hIb : Integrable (fun x : E => Cb * gb x) :=
    (integrable_indicator_ball_norm_sub_rpow b hd hαd).const_mul Cb
  have hIc : Integrable (fun x : E => Cc * gc x) :=
    (integrable_indicator_ball_norm_sub_rpow c hd hαd).const_mul Cc
  have hIfar : Integrable (fun x : E => (Ka * Kb * Kc) ^ α * (1 + ‖x‖) ^ (-(3 * α))) :=
    (integrable_one_add_norm (μ := volume) (r := 3 * α) hdα).const_mul _
  have hmeas : AEStronglyMeasurable
      (fun x : E => (‖x - a‖ * ‖x - b‖ * ‖x - c‖) ^ (-α)) volume :=
    (((measurable_norm.comp (measurable_id.sub_const a)).mul
      (measurable_norm.comp (measurable_id.sub_const b))).mul
      (measurable_norm.comp (measurable_id.sub_const c))).pow_const
      _ |>.aestronglyMeasurable
  refine (((hIa.add hIb).add hIc).add hIfar).mono' hmeas
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply]
  have hna : 0 ≤ Ca * ga x :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Set.indicator_nonneg (fun y _ => Real.rpow_nonneg (norm_nonneg _) _) x)
  have hnb : 0 ≤ Cb * gb x :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Set.indicator_nonneg (fun y _ => Real.rpow_nonneg (norm_nonneg _) _) x)
  have hnc : 0 ≤ Cc * gc x :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Set.indicator_nonneg (fun y _ => Real.rpow_nonneg (norm_nonneg _) _) x)
  have hnfar : 0 ≤ (Ka * Kb * Kc) ^ α * (1 + ‖x‖) ^ (-(3 * α)) := by
    positivity
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  by_cases hzero : ‖x - a‖ = 0 ∨ ‖x - b‖ = 0 ∨ ‖x - c‖ = 0
  · have hprod : ‖x - a‖ * ‖x - b‖ * ‖x - c‖ = 0 := by
      rcases hzero with h | h | h <;> simp [h]
    rw [hprod, Real.zero_rpow (neg_ne_zero.mpr hα.ne')]
    linarith
  push_neg at hzero
  have ha0 : 0 < ‖x - a‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero.1)
  have hb0 : 0 < ‖x - b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero.2.1)
  have hc0 : 0 < ‖x - c‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero.2.2)
  have hprod0 : 0 < ‖x - a‖ * ‖x - b‖ * ‖x - c‖ := by positivity
  by_cases hxa : x ∈ Metric.ball a δ
  · have hga : ga x = ‖x - a‖ ^ (-α) := Set.indicator_of_mem hxa _
    have hdist : ‖x - a‖ < δ := by rw [← dist_eq_norm]; exact hxa
    have hxb : dab / 2 ≤ ‖x - b‖ := by
      have h1 : dab ≤ dist a x + dist x b := dist_triangle a x b
      rw [dist_comm a x, dist_eq_norm, dist_eq_norm] at h1
      linarith
    have hxc : dac / 2 ≤ ‖x - c‖ := by
      have h1 : dac ≤ dist a x + dist x c := dist_triangle a x c
      rw [dist_comm a x, dist_eq_norm, dist_eq_norm] at h1
      linarith
    have hle : dab / 2 * (dac / 2) * ‖x - a‖ ≤ ‖x - a‖ * ‖x - b‖ * ‖x - c‖ := by
      calc dab / 2 * (dac / 2) * ‖x - a‖
          = ‖x - a‖ * (dab / 2 * (dac / 2)) := by ring
      _ ≤ ‖x - a‖ * (‖x - b‖ * ‖x - c‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hxb hxc (by linarith) (by linarith [norm_nonneg (x - b)]))
            (norm_nonneg _)
      _ = ‖x - a‖ * ‖x - b‖ * ‖x - c‖ := by ring
    have hbound := rpow_neg_le_mul_rpow_neg_of_mul_le hα.le
      (by positivity : (0 : ℝ) < dab / 2 * (dac / 2)) ha0 hle
    rw [hga]
    linarith
  by_cases hxb_mem : x ∈ Metric.ball b δ
  · have hgb : gb x = ‖x - b‖ ^ (-α) := Set.indicator_of_mem hxb_mem _
    have hdist : ‖x - b‖ < δ := by rw [← dist_eq_norm]; exact hxb_mem
    have hxa2 : dab / 2 ≤ ‖x - a‖ := by
      have h1 : dist b a ≤ dist b x + dist x a := dist_triangle b x a
      rw [dist_comm b a, ← hdab_def, dist_comm b x, dist_eq_norm, dist_eq_norm] at h1
      linarith
    have hxc : dbc / 2 ≤ ‖x - c‖ := by
      have h1 : dbc ≤ dist b x + dist x c := dist_triangle b x c
      rw [dist_comm b x, dist_eq_norm, dist_eq_norm] at h1
      linarith
    have hle : dab / 2 * (dbc / 2) * ‖x - b‖ ≤ ‖x - a‖ * ‖x - b‖ * ‖x - c‖ := by
      calc dab / 2 * (dbc / 2) * ‖x - b‖
          = ‖x - b‖ * (dab / 2 * (dbc / 2)) := by ring
      _ ≤ ‖x - b‖ * (‖x - a‖ * ‖x - c‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hxa2 hxc (by linarith) (by linarith [norm_nonneg (x - a)]))
            (norm_nonneg _)
      _ = ‖x - a‖ * ‖x - b‖ * ‖x - c‖ := by ring
    have hbound := rpow_neg_le_mul_rpow_neg_of_mul_le hα.le
      (by positivity : (0 : ℝ) < dab / 2 * (dbc / 2)) hb0 hle
    rw [hgb]
    linarith
  by_cases hxc_mem : x ∈ Metric.ball c δ
  · have hgc : gc x = ‖x - c‖ ^ (-α) := Set.indicator_of_mem hxc_mem _
    have hdist : ‖x - c‖ < δ := by rw [← dist_eq_norm]; exact hxc_mem
    have hxa2 : dac / 2 ≤ ‖x - a‖ := by
      have h1 : dist c a ≤ dist c x + dist x a := dist_triangle c x a
      rw [dist_comm c a, ← hdac_def, dist_comm c x, dist_eq_norm, dist_eq_norm] at h1
      linarith
    have hxb2 : dbc / 2 ≤ ‖x - b‖ := by
      have h1 : dist c b ≤ dist c x + dist x b := dist_triangle c x b
      rw [dist_comm c b, ← hdbc_def, dist_comm c x, dist_eq_norm, dist_eq_norm] at h1
      linarith
    have hle : dac / 2 * (dbc / 2) * ‖x - c‖ ≤ ‖x - a‖ * ‖x - b‖ * ‖x - c‖ := by
      calc dac / 2 * (dbc / 2) * ‖x - c‖
          = ‖x - c‖ * (dac / 2 * (dbc / 2)) := by ring
      _ ≤ ‖x - c‖ * (‖x - a‖ * ‖x - b‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hxa2 hxb2 (by linarith) (by linarith [norm_nonneg (x - a)]))
            (norm_nonneg _)
      _ = ‖x - a‖ * ‖x - b‖ * ‖x - c‖ := by ring
    have hbound := rpow_neg_le_mul_rpow_neg_of_mul_le hα.le
      (by positivity : (0 : ℝ) < dac / 2 * (dbc / 2)) hc0 hle
    rw [hgc]
    linarith
  have hδa : δ ≤ ‖x - a‖ := by
    have h : ¬ dist x a < δ := hxa
    rw [not_lt, dist_eq_norm] at h
    exact h
  have hδb : δ ≤ ‖x - b‖ := by
    have h : ¬ dist x b < δ := hxb_mem
    rw [not_lt, dist_eq_norm] at h
    exact h
  have hδc : δ ≤ ‖x - c‖ := by
    have h : ¬ dist x c < δ := hxc_mem
    rw [not_lt, dist_eq_norm] at h
    exact h
  have hfa : 1 + ‖x‖ ≤ Ka * ‖x - a‖ := one_add_norm_le_mul_norm_sub hδ hδa
  have hfb : 1 + ‖x‖ ≤ Kb * ‖x - b‖ := one_add_norm_le_mul_norm_sub hδ hδb
  have hfc : 1 + ‖x‖ ≤ Kc * ‖x - c‖ := one_add_norm_le_mul_norm_sub hδ hδc
  have hpow : (1 + ‖x‖) ^ 3 ≤ (Ka * Kb * Kc) * (‖x - a‖ * ‖x - b‖ * ‖x - c‖) := by
    have h1 : (1 + ‖x‖) * (1 + ‖x‖) ≤ (Ka * ‖x - a‖) * (Kb * ‖x - b‖) :=
      mul_le_mul hfa hfb (by positivity) (by positivity)
    have h2 : (1 + ‖x‖) * (1 + ‖x‖) * (1 + ‖x‖)
        ≤ (Ka * ‖x - a‖) * (Kb * ‖x - b‖) * (Kc * ‖x - c‖) :=
      mul_le_mul h1 hfc (by positivity) (by positivity)
    have e1 : (1 + ‖x‖) ^ 3 = (1 + ‖x‖) * (1 + ‖x‖) * (1 + ‖x‖) := by ring
    have e2 : (Ka * ‖x - a‖) * (Kb * ‖x - b‖) * (Kc * ‖x - c‖)
        = (Ka * Kb * Kc) * (‖x - a‖ * ‖x - b‖ * ‖x - c‖) := by ring
    rw [e1, ← e2]
    exact h2
  have hbound := rpow_neg_le_mul_rpow_neg_of_pow_le hα.le
    (by positivity : (0 : ℝ) < Ka * Kb * Kc) hprod0 (by positivity) hpow
  linarith

theorem integrable_complex_norm_prod_sub {a b c : ℂ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Integrable (fun z : ℂ => ‖(z - a) * (z - b) * (z - c)‖⁻¹) := by
  have h := integrable_prod_norm_sub_rpow_neg (E := ℂ) (α := 1) hab hac hbc
    one_pos (by rw [Complex.finrank_real_complex]; norm_num)
    (by rw [Complex.finrank_real_complex]; norm_num)
    (by rw [Complex.finrank_real_complex]; norm_num)
  refine h.congr (Filter.Eventually.of_forall fun z => ?_)
  simp [norm_mul, Real.rpow_neg_one]

theorem integrable_complex_norm_const_mul_prod_sub {k a b c : ℂ} (hk : k ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Integrable (fun z : ℂ => ‖k * ((z - a) * (z - b) * (z - c))‖⁻¹) := by
  have h := (integrable_complex_norm_prod_sub hab hac hbc).const_mul ‖k‖⁻¹
  refine h.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [norm_mul, mul_inv]

theorem integrable_real_prod_abs_rpow_neg {a b c : ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Integrable (fun x : ℝ => (|x - a| * |x - b| * |x - c|) ^ (-(1 / 2 : ℝ))) := by
  have h := integrable_prod_norm_sub_rpow_neg (E := ℝ) (α := 1 / 2) hab hac hbc
    (by norm_num) (by rw [Module.finrank_self])
    (by rw [Module.finrank_self]; norm_num)
    (by rw [Module.finrank_self]; norm_num)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp [Real.norm_eq_abs]

theorem sqrt_inv_le_rpow_neg_half {y : ℝ} :
    (√y)⁻¹ ≤ (|y|) ^ (-(1 / 2 : ℝ)) := by
  by_cases hy : y ≤ 0
  · rw [Real.sqrt_eq_zero_of_nonpos hy, inv_zero]
    exact Real.rpow_nonneg (abs_nonneg _) _
  push_neg at hy
  rw [abs_of_pos hy, Real.sqrt_eq_rpow, ← Real.rpow_neg hy.le]

theorem integrable_real_sqrt_prod_sub {a b c : ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Integrable (fun x : ℝ => (√((x - a) * (x - b) * (x - c)))⁻¹) := by
  refine (integrable_real_prod_abs_rpow_neg hab hac hbc).mono' ?_
    (Filter.Eventually.of_forall fun x => ?_)
  · exact ((Real.continuous_sqrt.comp (by fun_prop)).measurable.inv).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have h := sqrt_inv_le_rpow_neg_half (y := (x - a) * (x - b) * (x - c))
    rwa [abs_mul, abs_mul] at h

theorem integrable_real_sqrt_const_mul {k : ℝ} (hk : 0 < k) {f : ℝ → ℝ}
    (hf : Integrable (fun x : ℝ => (√(f x))⁻¹)) :
    Integrable (fun x : ℝ => (√(k * f x))⁻¹) := by
  have h := hf.const_mul (√k)⁻¹
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  show (√k)⁻¹ * (√(f x))⁻¹ = (√(k * f x))⁻¹
  by_cases hy : f x ≤ 0
  · have h1 : k * f x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk.le hy
    rw [Real.sqrt_eq_zero_of_nonpos h1, Real.sqrt_eq_zero_of_nonpos hy]
    simp
  push_neg at hy
  rw [Real.sqrt_mul hk.le, mul_inv]

theorem integrable_real_linear_quadratic_rpow_neg {a u v : ℝ} (hv : v ≠ 0) :
    Integrable (fun x : ℝ => (|x - a| * ((x - u) ^ 2 + v ^ 2)) ^ (-(1 / 2 : ℝ))) := by
  have hv2 : 0 < v ^ 2 := by positivity
  set cq := min 1 (v ^ 2) / (4 * (1 + u ^ 2)) with hcq_def
  have hcq : 0 < cq := by
    rw [hcq_def]
    positivity
  set Ka := 1 + (1 + ‖a‖) / 1 with hKa_def
  have hKa : 0 < Ka := by
    rw [hKa_def]
    positivity
  set ga : ℝ → ℝ := (Metric.ball a 1).indicator
    fun x : ℝ => ‖x - a‖ ^ (-(1 / 2 : ℝ)) with hga_def
  have hIa : Integrable (fun x : ℝ => (v ^ 2) ^ (-(1 / 2 : ℝ)) * ga x) :=
    (integrable_indicator_ball_norm_sub_rpow (E := ℝ) a
      (by rw [Module.finrank_self])
      (by rw [Module.finrank_self]; norm_num)).const_mul _
  have hIfar : Integrable
      (fun x : ℝ => (Ka / cq) ^ (1 / 2 : ℝ) * (1 + ‖x‖) ^ (-(3 / 2 : ℝ))) :=
    (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2)
      (by rw [Module.finrank_self]; norm_num)).const_mul _
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ => (|x - a| * ((x - u) ^ 2 + v ^ 2)) ^ (-(1 / 2 : ℝ))) volume :=
    (((measurable_id.sub_const a).abs).mul
      (((measurable_id.sub_const u).pow_const 2).add measurable_const)).pow_const
      _ |>.aestronglyMeasurable
  refine (hIa.add hIfar).mono' hmeas (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply]
  have hna : 0 ≤ (v ^ 2) ^ (-(1 / 2 : ℝ)) * ga x :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Set.indicator_nonneg (fun y _ => Real.rpow_nonneg (norm_nonneg _) _) x)
  have hnfar : 0 ≤ (Ka / cq) ^ (1 / 2 : ℝ) * (1 + ‖x‖) ^ (-(3 / 2 : ℝ)) := by
    positivity
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  by_cases hzero : |x - a| = 0
  · rw [hzero, zero_mul, Real.zero_rpow (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)]
    linarith
  have ha0 : 0 < |x - a| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hzero)
  have hquad0 : 0 < (x - u) ^ 2 + v ^ 2 := by positivity
  have hprod0 : 0 < |x - a| * ((x - u) ^ 2 + v ^ 2) := by positivity
  by_cases hxa : x ∈ Metric.ball a 1
  · have hga : ga x = ‖x - a‖ ^ (-(1 / 2 : ℝ)) := Set.indicator_of_mem hxa _
    rw [hga, Real.norm_eq_abs]
    have hle : v ^ 2 * |x - a| ≤ |x - a| * ((x - u) ^ 2 + v ^ 2) := by
      have h1 : v ^ 2 ≤ (x - u) ^ 2 + v ^ 2 := by
        have := sq_nonneg (x - u)
        linarith
      calc v ^ 2 * |x - a| = |x - a| * v ^ 2 := by ring
      _ ≤ |x - a| * ((x - u) ^ 2 + v ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have hbound := rpow_neg_le_mul_rpow_neg_of_mul_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      hv2 ha0 hle
    linarith
  have hδa : (1 : ℝ) ≤ ‖x - a‖ := by
    have h : ¬ dist x a < 1 := hxa
    rw [not_lt, dist_eq_norm] at h
    exact h
  have hfa : 1 + ‖x‖ ≤ Ka * ‖x - a‖ :=
    one_add_norm_le_mul_norm_sub (E := ℝ) one_pos hδa
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hfa
  have hquad : cq * (1 + |x|) ^ 2 ≤ (x - u) ^ 2 + v ^ 2 := by
    have hm1 : min 1 (v ^ 2) ≤ 1 := min_le_left _ _
    have hm2 : min 1 (v ^ 2) ≤ v ^ 2 := min_le_right _ _
    have hm0 : 0 < min 1 (v ^ 2) := lt_min one_pos hv2
    have hq1 : min 1 (v ^ 2) * (1 + (x - u) ^ 2) ≤ (x - u) ^ 2 + v ^ 2 := by
      have h1 : min 1 (v ^ 2) * (x - u) ^ 2 ≤ (x - u) ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) hm1
      nlinarith
    have hq2 : (1 + |x|) ^ 2 ≤ 4 * (1 + u ^ 2) * (1 + (x - u) ^ 2) := by
      have hs : |x| ≤ |u| + |x - u| := by
        calc |x| = |u + (x - u)| := by congr 1; ring
        _ ≤ |u| + |x - u| := abs_add_le _ _
      have ht : (0 : ℝ) ≤ |u| := abs_nonneg _
      have hw : (0 : ℝ) ≤ |x - u| := abs_nonneg _
      have e1 : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      have e2 : (x - u) ^ 2 = |x - u| ^ 2 := (sq_abs (x - u)).symm
      rw [e1, e2]
      have hsq : (1 + |x|) ^ 2 ≤ (1 + |u| + |x - u|) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      nlinarith [sq_nonneg (|u| - 1), sq_nonneg (|x - u| - 1),
        sq_nonneg (|u| - |x - u|), mul_nonneg ht hw,
        sq_nonneg (|u| * |x - u| - 1), hsq]
    have h3 : cq * (1 + |x|) ^ 2
        ≤ cq * (4 * (1 + u ^ 2) * (1 + (x - u) ^ 2)) :=
      mul_le_mul_of_nonneg_left hq2 hcq.le
    have e3 : cq * (4 * (1 + u ^ 2) * (1 + (x - u) ^ 2))
        = min 1 (v ^ 2) * (1 + (x - u) ^ 2) := by
      rw [hcq_def]
      field_simp
    linarith
  have hpow : (1 + |x|) ^ 3
      ≤ (Ka / cq) * (|x - a| * ((x - u) ^ 2 + v ^ 2)) := by
    have h1 : (1 + |x|) ^ 3 = (1 + |x|) * (1 + |x|) ^ 2 := by ring
    have h2 : (1 + |x|) * (cq * (1 + |x|) ^ 2)
        ≤ (Ka * |x - a|) * ((x - u) ^ 2 + v ^ 2) :=
      mul_le_mul hfa hquad (by positivity) (by positivity)
    have h3 : cq * (1 + |x|) ^ 3
        ≤ (Ka * |x - a|) * ((x - u) ^ 2 + v ^ 2) := by
      have e : cq * (1 + |x|) ^ 3 = (1 + |x|) * (cq * (1 + |x|) ^ 2) := by ring
      rw [e]
      exact h2
    rw [div_mul_eq_mul_div, le_div_iff₀ hcq]
    calc (1 + |x|) ^ 3 * cq = cq * (1 + |x|) ^ 3 := by ring
    _ ≤ (Ka * |x - a|) * ((x - u) ^ 2 + v ^ 2) := h3
    _ = Ka * (|x - a| * ((x - u) ^ 2 + v ^ 2)) := by ring
  have hbound := rpow_neg_le_mul_rpow_neg_of_pow_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by positivity : (0 : ℝ) < Ka / cq) hprod0 (by positivity : (0 : ℝ) < 1 + |x|) hpow
  have e4 : (1 + |x|) ^ (-(3 * (1 / 2 : ℝ))) = (1 + ‖x‖) ^ (-(3 / 2 : ℝ)) := by
    rw [Real.norm_eq_abs]
    congr 2
    norm_num
  rw [e4] at hbound
  linarith

theorem integrable_real_sqrt_linear_quadratic {a u v : ℝ} (hv : v ≠ 0) :
    Integrable (fun x : ℝ => (√((x - a) * ((x - u) ^ 2 + v ^ 2)))⁻¹) := by
  refine (integrable_real_linear_quadratic_rpow_neg (a := a) (u := u) hv).mono' ?_
    (Filter.Eventually.of_forall fun x => ?_)
  · exact ((Real.continuous_sqrt.comp (by fun_prop)).measurable.inv).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have h := sqrt_inv_le_rpow_neg_half (y := (x - a) * ((x - u) ^ 2 + v ^ 2))
    have hquad : |(x - u) ^ 2 + v ^ 2| = (x - u) ^ 2 + v ^ 2 :=
      abs_of_nonneg (by positivity)
    rwa [abs_mul, hquad] at h

end U136

namespace U137

open Polynomial MeasureTheory

theorem eval_psi2sq {F : Type*} [Field F] (W : WeierstrassCurve.Affine F) (x : F) :
    W.Ψ₂Sq.eval x = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by
  simp [WeierstrassCurve.Ψ₂Sq]

theorem delta_eq {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)
    (h4 : (4 : F) ≠ 0) :
    W.Δ = (W.b₂ ^ 2 * W.b₄ ^ 2 - 32 * W.b₄ ^ 3 - W.b₂ ^ 3 * W.b₆
      - 108 * W.b₆ ^ 2 + 36 * W.b₂ * W.b₄ * W.b₆) / 4 := by
  have hb := W.b_relation
  have hΔ : W.Δ = -W.b₂ ^ 2 * W.b₈ - 8 * W.b₄ ^ 3 - 27 * W.b₆ ^ 2
      + 9 * W.b₂ * W.b₄ * W.b₆ := by
    simp [WeierstrassCurve.Δ]
  have h4Δ : 4 * W.Δ = W.b₂ ^ 2 * W.b₄ ^ 2 - 32 * W.b₄ ^ 3 - W.b₂ ^ 3 * W.b₆
      - 108 * W.b₆ ^ 2 + 36 * W.b₂ * W.b₄ * W.b₆ := by
    rw [hΔ]
    linear_combination (-W.b₂ ^ 2) * hb
  rw [eq_div_iff h4]
  linear_combination h4Δ

theorem distinct_of_factor {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)
    (h4 : (4 : F) ≠ 0) (hΔ : W.Δ ≠ 0) {r s t : F}
    (hB : W.b₂ = -4 * (r + s + t))
    (hC : 2 * W.b₄ = 4 * (r * s + r * t + s * t))
    (hD : W.b₆ = -4 * r * s * t) :
    r ≠ s ∧ r ≠ t ∧ s ≠ t := by
  have h2 : (2 : F) ≠ 0 := by
    intro h
    apply h4
    calc (4 : F) = 2 * 2 := by norm_num
    _ = 0 := by rw [h]; ring
  have hb4 : W.b₄ = 2 * (r * s + r * t + s * t) := by
    have h := congrArg (· / 2) hC
    rw [mul_div_cancel_left₀ _ h2] at h
    rw [h]
    field_simp
    ring
  have hdisc : W.Δ = 16 * (r - s) ^ 2 * (r - t) ^ 2 * (s - t) ^ 2 := by
    rw [delta_eq W h4, hB, hb4, hD]
    field_simp
    ring
  refine ⟨fun h => hΔ ?_, fun h => hΔ ?_, fun h => hΔ ?_⟩ <;> rw [hdisc, h] <;> simp

theorem cubic_poly_natDegree {F : Type*} [Field F] (h4 : (4 : F) ≠ 0)
    (B e D : F) :
    (C 4 * X ^ 3 + C B * X ^ 2 + C e * X + C D : F[X]).natDegree = 3 := by
  compute_degree!

theorem cubic_poly_leadingCoeff {F : Type*} [Field F] (h4 : (4 : F) ≠ 0)
    (B e D : F) :
    (C 4 * X ^ 3 + C B * X ^ 2 + C e * X + C D : F[X]).leadingCoeff = 4 := by
  rw [leadingCoeff, cubic_poly_natDegree h4]
  simp

theorem cubic_poly_coeff_two {F : Type*} [Field F] (B e D : F) :
    (C 4 * X ^ 3 + C B * X ^ 2 + C e * X + C D : F[X]).coeff 2 = B := by
  simp

theorem cubic_poly_coeff_one {F : Type*} [Field F] (B e D : F) :
    (C 4 * X ^ 3 + C B * X ^ 2 + C e * X + C D : F[X]).coeff 1 = e := by
  simp

theorem cubic_poly_coeff_zero {F : Type*} [Field F] (B e D : F) :
    (C 4 * X ^ 3 + C B * X ^ 2 + C e * X + C D : F[X]).coeff 0 = D := by
  simp

theorem cubic_poly_eval {F : Type*} [Field F] (B e D x : F) :
    (C 4 * X ^ 3 + C B * X ^ 2 + C e * X + C D : F[X]).eval x
      = 4 * x ^ 3 + B * x ^ 2 + e * x + D := by
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]

theorem coeff_one_quad (a b : ℂ) :
    (C 4 * (X - C a) * (X - C b)).coeff 1 = -4 * (a + b) := by
  have h : C 4 * (X - C a) * (X - C b) = (C 4 * (X - C a)) * (X - C b) := by
    ring
  rw [h]
  show ((C 4 * (X - C a)) * (X - C b)).coeff (0 + 1) = -4 * (a + b)
  rw [coeff_mul_X_sub_C]
  have e0 : (C 4 * (X - C a)).coeff 0 = -4 * a := by
    simp [coeff_zero_eq_eval_zero]
  have e1 : (C 4 * (X - C a)).coeff 1 = 4 := by
    rw [coeff_C_mul]
    simp
  rw [e0, e1]
  ring

theorem coeff_two_quad (a b : ℂ) :
    (C 4 * (X - C a) * (X - C b)).coeff 2 = 4 := by
  have h : C 4 * (X - C a) * (X - C b) = (C 4 * (X - C a)) * (X - C b) := by
    ring
  rw [h]
  show ((C 4 * (X - C a)) * (X - C b)).coeff (1 + 1) = 4
  rw [coeff_mul_X_sub_C]
  have e1 : (C 4 * (X - C a)).coeff 1 = 4 := by
    rw [coeff_C_mul]
    simp
  have e2 : (C 4 * (X - C a)).coeff 2 = 0 := by
    rw [coeff_C_mul]
    simp [coeff_sub, coeff_X, coeff_C]
  rw [e1, e2]
  ring

theorem coeff_zero_quad (a b : ℂ) :
    (C 4 * (X - C a) * (X - C b)).coeff 0 = 4 * a * b := by
  simp [coeff_zero_eq_eval_zero]

theorem coeff_two_factor (a b c : ℂ) :
    (C 4 * ((X - C a) * ((X - C b) * (X - C c)))).coeff 2
      = -4 * (a + b + c) := by
  have h : C 4 * ((X - C a) * ((X - C b) * (X - C c)))
      = (C 4 * (X - C a) * (X - C b)) * (X - C c) := by
    ring
  rw [h]
  show ((C 4 * (X - C a) * (X - C b)) * (X - C c)).coeff (1 + 1)
    = -4 * (a + b + c)
  rw [coeff_mul_X_sub_C, coeff_one_quad, coeff_two_quad]
  ring

theorem coeff_one_factor (a b c : ℂ) :
    (C 4 * ((X - C a) * ((X - C b) * (X - C c)))).coeff 1
      = 4 * (a * b + a * c + b * c) := by
  have h : C 4 * ((X - C a) * ((X - C b) * (X - C c)))
      = (C 4 * (X - C a) * (X - C b)) * (X - C c) := by
    ring
  rw [h]
  show ((C 4 * (X - C a) * (X - C b)) * (X - C c)).coeff (0 + 1)
    = 4 * (a * b + a * c + b * c)
  rw [coeff_mul_X_sub_C, coeff_zero_quad, coeff_one_quad]
  ring

theorem exists_factor_complex (B e D : ℂ) :
    ∃ a b c : ℂ, (∀ z : ℂ, 4 * z ^ 3 + B * z ^ 2 + e * z + D
        = 4 * ((z - a) * (z - b) * (z - c)))
      ∧ B = -4 * (a + b + c) ∧ e = 4 * (a * b + a * c + b * c)
      ∧ D = -4 * a * b * c := by
  set P : ℂ[X] := C 4 * X ^ 3 + C B * X ^ 2 + C e * X + C D with hP
  have hdeg : P.natDegree = 3 := cubic_poly_natDegree (by norm_num) B e D
  have hlead : P.leadingCoeff = 4 := cubic_poly_leadingCoeff (by norm_num) B e D
  have hcard : P.roots.card = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hcard3 : P.roots.card = 3 := by rw [hcard, hdeg]
  obtain ⟨a, b, c, hroots⟩ := Multiset.card_eq_three.mp hcard3
  have hfactor : P = C P.leadingCoeff
      * (P.roots.map fun a => X - C a).prod :=
    (C_leadingCoeff_mul_prod_multiset_X_sub_C hcard).symm
  rw [hlead, hroots] at hfactor
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton] at hfactor
  refine ⟨a, b, c, fun z => ?_, ?_, ?_, ?_⟩
  · have h := congrArg (eval z) hfactor
    rw [hP, cubic_poly_eval] at h
    simp only [eval_mul, eval_sub, eval_C, eval_X, mul_one] at h
    linear_combination h
  · have h := congrArg (fun q : Polynomial ℂ => q.coeff 2) hfactor
    rw [hP, cubic_poly_coeff_two] at h
    rw [h, coeff_two_factor]
  · have h := congrArg (fun q : Polynomial ℂ => q.coeff 1) hfactor
    rw [hP, cubic_poly_coeff_one] at h
    rw [h, coeff_one_factor]
  · have h := congrArg (fun q : Polynomial ℂ => q.coeff 0) hfactor
    rw [hP, cubic_poly_coeff_zero] at h
    rw [h]
    simp
    ring

theorem integrable_complex_psi2sq (W : WeierstrassCurve.Affine ℂ)
    (hΔ : W.Δ ≠ 0) :
    Integrable (fun z : ℂ => ‖W.Ψ₂Sq.eval z‖⁻¹) := by
  obtain ⟨a, b, c, hfactor, hB, hC, hD⟩ :=
    exists_factor_complex W.b₂ (2 * W.b₄) W.b₆
  have hdist := distinct_of_factor W (by norm_num) hΔ hB hC hD
  have h := U136.integrable_complex_norm_const_mul_prod_sub
    (k := (4 : ℂ)) (by norm_num) hdist.1 hdist.2.1 hdist.2.2
  refine h.congr (Filter.Eventually.of_forall fun z => ?_)
  show ‖(4 : ℂ) * ((z - a) * (z - b) * (z - c))‖⁻¹ = ‖W.Ψ₂Sq.eval z‖⁻¹
  rw [eval_psi2sq, hfactor z]

theorem exists_real_root_cubic (B e D : ℝ) :
    ∃ r : ℝ, 4 * r ^ 3 + B * r ^ 2 + e * r + D = 0 := by
  set S := |B| + |e| + |D| with hSdef
  set M := S + 1 with hMdef
  have hS : 0 ≤ S := by positivity
  have hM : 1 ≤ M := by rw [hMdef]; linarith
  have hMpos : 0 < M := by linarith
  have hbound : |B| * M ^ 2 + |e| * M + |D| ≤ S * M ^ 2 := by
    have h1 : |e| * M ≤ |e| * M ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg e)
      nlinarith
    have h2 : |D| ≤ |D| * M ^ 2 := by
      have h : (1 : ℝ) ≤ M ^ 2 := by nlinarith
      calc |D| = |D| * 1 := by ring
      _ ≤ |D| * M ^ 2 := mul_le_mul_of_nonneg_left h (abs_nonneg D)
    rw [hSdef]
    nlinarith
  have hlt : S * M ^ 2 < 4 * M ^ 3 := by
    have h1 : S < 4 * M := by rw [hMdef]; linarith
    have h2 : (0 : ℝ) < M ^ 2 := by positivity
    calc S * M ^ 2 < (4 * M) * M ^ 2 := mul_lt_mul_of_pos_right h1 h2
    _ = 4 * M ^ 3 := by ring
  have hpos : 0 < 4 * M ^ 3 + B * M ^ 2 + e * M + D := by
    have h1 : -(|B| * M ^ 2) ≤ B * M ^ 2 := by
      have h := mul_le_mul_of_nonneg_right (neg_abs_le B) (sq_nonneg M)
      nlinarith
    have h2 : -(|e| * M) ≤ e * M := by
      have h := mul_le_mul_of_nonneg_right (neg_abs_le e) hMpos.le
      nlinarith
    have h3 : -|D| ≤ D := neg_abs_le D
    linarith
  have hneg : 4 * (-M) ^ 3 + B * (-M) ^ 2 + e * (-M) + D < 0 := by
    have h1 : B * M ^ 2 ≤ |B| * M ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self B) (sq_nonneg M)
    have h2 : -(e * M) ≤ |e| * M := by
      have h := mul_le_mul_of_nonneg_right (neg_abs_le e) hMpos.le
      nlinarith
    have h3 : D ≤ |D| := le_abs_self D
    nlinarith
  have hcont : Continuous fun x : ℝ => 4 * x ^ 3 + B * x ^ 2 + e * x + D := by
    fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (4 * (-M) ^ 3 + B * (-M) ^ 2 + e * (-M) + D)
      (4 * M ^ 3 + B * M ^ 2 + e * M + D) := ⟨hneg.le, hpos.le⟩
  have hsub := intermediate_value_Icc (show -M ≤ M by linarith)
    hcont.continuousOn
  obtain ⟨r, _, hr⟩ := hsub hmem
  exact ⟨r, hr⟩

theorem integrable_real_psi2sq (W : WeierstrassCurve.Affine ℝ)
    (hΔ : W.Δ ≠ 0) :
    Integrable (fun x : ℝ => (√(W.Ψ₂Sq.eval x))⁻¹) := by
  set B := W.b₂ with hBdef
  set e := 2 * W.b₄ with hedef
  set D := W.b₆ with hDdef
  obtain ⟨r, hr⟩ := exists_real_root_cubic B e D
  set P : ℝ[X] := C 4 * X ^ 3 + C B * X ^ 2 + C e * X + C D with hP
  have hdeg : P.natDegree = 3 := cubic_poly_natDegree (by norm_num) B e D
  have hlead : P.leadingCoeff = 4 := cubic_poly_leadingCoeff (by norm_num) B e D
  have hPne : P ≠ 0 := by
    intro h
    rw [h] at hdeg
    simp at hdeg
  have hroot : P.IsRoot r := by
    rw [IsRoot, hP, cubic_poly_eval]
    exact hr
  obtain ⟨Q, hQ⟩ := (dvd_iff_isRoot.mpr hroot)
  have hQne : Q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hQ
    exact hPne hQ
  have hQdeg : Q.natDegree = 2 := by
    have h := congrArg natDegree hQ
    rw [natDegree_mul (monic_X_sub_C r).ne_zero hQne,
      natDegree_X_sub_C r, hdeg] at h
    omega
  have hQlead : Q.leadingCoeff = 4 := by
    have h := congrArg leadingCoeff hQ
    rw [leadingCoeff_mul, (monic_X_sub_C r).leadingCoeff, one_mul, hlead] at h
    exact h.symm
  have hQcoeff2 : Q.coeff 2 = 4 := by
    rw [← hQlead, leadingCoeff, hQdeg]
  set p1 := Q.coeff 1 with hp1
  set q1 := Q.coeff 0 with hq1
  have hQeval : ∀ x : ℝ, Q.eval x = 4 * x ^ 2 + p1 * x + q1 := by
    intro x
    rw [eval_eq_sum_range' (show Q.natDegree < 3 by rw [hQdeg]; norm_num)]
    simp [Finset.sum_range_succ, hQcoeff2, hp1, hq1]
    ring
  have hfactor : ∀ x : ℝ, 4 * x ^ 3 + B * x ^ 2 + e * x + D
      = (x - r) * (4 * x ^ 2 + p1 * x + q1) := by
    intro x
    have h := congrArg (eval x) hQ
    rw [hP, cubic_poly_eval] at h
    rw [h]
    simp [hQeval x]
  have hQ' : P = Q * (X - C r) := by rw [hQ, mul_comm]
  have hBrel : B = p1 - 4 * r := by
    have h := congrArg (fun q : Polynomial ℝ => q.coeff 2) hQ'
    rw [hP, cubic_poly_coeff_two] at h
    rw [h]
    show (Q * (X - C r)).coeff (1 + 1) = p1 - 4 * r
    rw [coeff_mul_X_sub_C, hQcoeff2, ← hp1]
  have herel : e = q1 - p1 * r := by
    have h := congrArg (fun q : Polynomial ℝ => q.coeff 1) hQ'
    rw [hP, cubic_poly_coeff_one] at h
    rw [h]
    show (Q * (X - C r)).coeff (0 + 1) = q1 - p1 * r
    rw [coeff_mul_X_sub_C, ← hp1, ← hq1]
  have hDrel : D = -q1 * r := by
    have h := congrArg (fun q : Polynomial ℝ => q.coeff 0) hQ
    rw [hP, cubic_poly_coeff_zero] at h
    rw [h]
    simp [hq1]
    ring
  by_cases hdisc : p1 ^ 2 - 16 * q1 < 0
  · set u := -p1 / 8 with hu
    set v := √(16 * q1 - p1 ^ 2) / 8 with hvdef
    have hvpos : 0 < 16 * q1 - p1 ^ 2 := by linarith
    have hv : v ≠ 0 := by
      rw [hvdef]
      positivity
    have hquad : ∀ x : ℝ, 4 * x ^ 2 + p1 * x + q1
        = 4 * ((x - u) ^ 2 + v ^ 2) := by
      intro x
      rw [hu, hvdef, div_pow, Real.sq_sqrt hvpos.le]
      ring
    have h := U136.integrable_real_sqrt_const_mul (k := (4 : ℝ)) (by norm_num)
      (U136.integrable_real_sqrt_linear_quadratic (a := r) (u := u) hv)
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    show (√(4 * ((x - r) * ((x - u) ^ 2 + v ^ 2))))⁻¹
      = (√(W.Ψ₂Sq.eval x))⁻¹
    rw [eval_psi2sq]
    congr 2
    rw [hfactor x, hquad x]
    ring
  · push_neg at hdisc
    set d := √(p1 ^ 2 - 16 * q1) with hd
    have hd2 : d ^ 2 = p1 ^ 2 - 16 * q1 := Real.sq_sqrt hdisc
    set s := (-p1 + d) / 8 with hs
    set t := (-p1 - d) / 8 with ht
    have hquad : ∀ x : ℝ, 4 * x ^ 2 + p1 * x + q1
        = 4 * ((x - s) * (x - t)) := by
      intro x
      rw [hs, ht]
      have h : (4 : ℝ) * ((x - (-p1 + d) / 8) * (x - (-p1 - d) / 8))
          = 4 * x ^ 2 + p1 * x + (p1 ^ 2 - d ^ 2) / 16 := by ring
      rw [h, hd2]
      ring
    have hst_sum : s + t = -p1 / 4 := by
      rw [hs, ht]
      ring
    have hst_prod : s * t = q1 / 4 := by
      rw [hs, ht]
      have h : ((-p1 + d) / 8) * ((-p1 - d) / 8) = (p1 ^ 2 - d ^ 2) / 64 := by
        ring
      rw [h, hd2]
      ring
    have hB' : W.b₂ = -4 * (r + s + t) := by
      rw [← hBdef, hBrel]
      linear_combination 4 * hst_sum
    have hC' : 2 * W.b₄ = 4 * (r * s + r * t + s * t) := by
      rw [← hedef, herel]
      linear_combination (-4 * r) * hst_sum + (-4) * hst_prod
    have hD' : W.b₆ = -4 * r * s * t := by
      rw [← hDdef, hDrel]
      linear_combination (4 * r) * hst_prod
    have hdist := distinct_of_factor W (by norm_num) hΔ hB' hC' hD'
    have h := U136.integrable_real_sqrt_const_mul (k := (4 : ℝ)) (by norm_num)
      (U136.integrable_real_sqrt_prod_sub hdist.1 hdist.2.1 hdist.2.2)
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    show (√(4 * ((x - r) * (x - s) * (x - t))))⁻¹
      = (√(W.Ψ₂Sq.eval x))⁻¹
    rw [eval_psi2sq]
    congr 2
    rw [hfactor x, hquad x]
    ring

theorem delta_map_ne_zero {K F : Type*} [Field K] [Field F]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (φ : K →+* F) :
    (E.map φ).Δ ≠ 0 := by
  have hunit : IsUnit E.Δ := (WeierstrassCurve.isElliptic_iff E).mp inferInstance
  have hne : E.Δ ≠ 0 := hunit.ne_zero
  have hmap : (E.map φ).Δ = φ E.Δ := by simp
  rw [hmap]
  exact fun h => hne ((RingHom.injective φ) (by rw [h, map_zero]))

end U137

namespace Conjectures

namespace Bsd

theorem OmegaIntegrableApi :
    ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K]
      (E : WeierstrassCurve.Affine K) [E.IsElliptic],
      letI : ∀ v : NumberField.InfinitePlace K, Decidable v.IsReal :=
        fun v => Classical.propDecidable _;
      ∀ v : NumberField.InfinitePlace K,
        if hv : v.IsReal then
          MeasureTheory.Integrable
            (fun x : ℝ =>
              (Real.sqrt ((E.map
                (NumberField.InfinitePlace.embedding_of_isReal hv)).Ψ₂Sq.eval x))⁻¹)
        else
          MeasureTheory.Integrable
            (fun x : ℂ => ‖(E.map v.embedding).Ψ₂Sq.eval x‖⁻¹) := by
  intro K _ _ _ E _ v
  by_cases hv : v.IsReal
  · rw [dif_pos hv]
    exact U137.integrable_real_psi2sq _
      (U137.delta_map_ne_zero E _)
  · rw [dif_neg hv]
    exact U137.integrable_complex_psi2sq _
      (U137.delta_map_ne_zero E _)

end Bsd

end Conjectures
