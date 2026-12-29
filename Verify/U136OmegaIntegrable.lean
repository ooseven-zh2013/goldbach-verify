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

open Polynomial in
example (W : WeierstrassCurve.Affine ℝ) (x : ℝ) :
    W.Ψ₂Sq.eval x = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by
  simp [WeierstrassCurve.Ψ₂Sq]
  ring

example (W : WeierstrassCurve.Affine ℝ) :
    W.Δ = -W.b₂ ^ 2 * W.b₈ - 8 * W.b₄ ^ 3 - 27 * W.b₆ ^ 2
      + 9 * W.b₂ * W.b₄ * W.b₆ := by
  simp [WeierstrassCurve.Δ]

example (W : WeierstrassCurve.Affine ℝ) :
    4 * W.b₈ = W.b₂ * W.b₆ - W.b₄ ^ 2 := W.b_relation

example {K : Type*} [Field K] (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (φ : K →+* ℝ) : (E.map φ).Δ = φ E.Δ := by
  simp

example {K : Type*} [Field K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] :
    IsUnit E.Δ := by
  exact?

example {K : Type*} [Field K] (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (φ : K →+* ℝ) : (E.map φ).IsElliptic := by
  infer_instance

#check @Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
#check @IsAlgClosed.card_roots_eq_natDegree

open Polynomial in
example (B C D : ℂ) :
    (C 4 * X ^ 3 + C B * X ^ 2 + C C * X + C D : ℂ[X]).natDegree = 3 := by
  compute_degree!
