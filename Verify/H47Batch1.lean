import Mathlib


theorem Conjectures.MolsTen.LovaszThetaCertificateBound : ∀ (n d : ℕ) (u : Fin n → Fin d → ℝ) (c : Fin d → ℝ) (S : Finset (Fin n)) (t : ℝ), (∀ i ∈ S, ∑ j, c j * u i j = t) → (∀ i ∈ S, ∀ k ∈ S, ∑ j, u i j * u k j = if i = k then 1 else 0) → (S.card : ℝ) * t ^ 2 ≤ ∑ j, (c j) ^ 2 := by
  intro n d u c S t hc horth
  have hmid : ∑ j, c j * (∑ i ∈ S, u i j) = (S.card : ℝ) * t := by
    calc ∑ j, c j * (∑ i ∈ S, u i j)
        = ∑ j, ∑ i ∈ S, c j * u i j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
      _ = ∑ i ∈ S, ∑ j, c j * u i j := Finset.sum_comm
      _ = ∑ i ∈ S, t := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hc i hi
      _ = (S.card : ℝ) * t := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hlast : ∑ j, (∑ i ∈ S, u i j) ^ 2 = (S.card : ℝ) := by
    calc ∑ j, (∑ i ∈ S, u i j) ^ 2
        = ∑ j, ∑ i ∈ S, ∑ k ∈ S, u i j * u k j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [sq, Finset.sum_mul_sum]
      _ = ∑ i ∈ S, ∑ j, ∑ k ∈ S, u i j * u k j := Finset.sum_comm
      _ = ∑ i ∈ S, ∑ k ∈ S, ∑ j, u i j * u k j := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
      _ = ∑ i ∈ S, ∑ k ∈ S, (if i = k then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro k hk
          exact horth i hi k hk
      _ = ∑ i ∈ S, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_ite_eq S i (fun _ => (1 : ℝ))]
          simp [hi]
      _ = (S.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hexp : ∑ j, (c j - t * ∑ i ∈ S, u i j) ^ 2
      = (∑ j, (c j) ^ 2) - (S.card : ℝ) * t ^ 2 := by
    calc ∑ j, (c j - t * ∑ i ∈ S, u i j) ^ 2
        = ∑ j, ((c j) ^ 2 - 2 * t * (c j * ∑ i ∈ S, u i j)
            + t ^ 2 * (∑ i ∈ S, u i j) ^ 2) := by
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = (∑ j, (c j) ^ 2) - 2 * t * (∑ j, c j * ∑ i ∈ S, u i j)
            + t ^ 2 * (∑ j, (∑ i ∈ S, u i j) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (∑ j, (c j) ^ 2) - (S.card : ℝ) * t ^ 2 := by
          rw [hmid, hlast]
          ring
  have hnonneg : 0 ≤ ∑ j, (c j - t * ∑ i ∈ S, u i j) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [hexp] at hnonneg
  linarith


theorem Conjectures.MolsTen.SteinerMoatPackingCertificate : ∀ (n m : ℕ) (S : Fin m → Finset (Fin n)) (y : Fin m → ℝ) (E : Finset (Fin n × Fin n)) (c : Fin n × Fin n → ℝ), (∀ i, 0 ≤ y i) → (∀ i, ∃ e ∈ E, (e.1 ∈ S i ∧ e.2 ∉ S i) ∨ (e.1 ∉ S i ∧ e.2 ∈ S i)) → (∀ e ∈ E, ∑ i ∈ Finset.univ.filter (fun i => (e.1 ∈ S i ∧ e.2 ∉ S i) ∨ (e.1 ∉ S i ∧ e.2 ∈ S i)), y i ≤ c e) → ∑ i, y i ≤ ∑ e ∈ E, c e := by
  intro n m S y E c hy hcross hdual
  have hswap : ∑ i, ∑ e ∈ E.filter (fun e => (e.1 ∈ S i ∧ e.2 ∉ S i) ∨ (e.1 ∉ S i ∧ e.2 ∈ S i)), y i
      = ∑ e ∈ E, ∑ i ∈ Finset.univ.filter (fun i => (e.1 ∈ S i ∧ e.2 ∉ S i) ∨ (e.1 ∉ S i ∧ e.2 ∈ S i)), y i := by
    calc ∑ i, ∑ e ∈ E.filter (fun e => (e.1 ∈ S i ∧ e.2 ∉ S i) ∨ (e.1 ∉ S i ∧ e.2 ∈ S i)), y i
        = ∑ i, ∑ e ∈ E, (if (e.1 ∈ S i ∧ e.2 ∉ S i) ∨ (e.1 ∉ S i ∧ e.2 ∈ S i) then y i else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_filter]
      _ = ∑ e ∈ E, ∑ i, (if (e.1 ∈ S i ∧ e.2 ∉ S i) ∨ (e.1 ∉ S i ∧ e.2 ∈ S i) then y i else 0) :=
          Finset.sum_comm
      _ = ∑ e ∈ E, ∑ i ∈ Finset.univ.filter (fun i => (e.1 ∈ S i ∧ e.2 ∉ S i) ∨ (e.1 ∉ S i ∧ e.2 ∈ S i)), y i := by
          apply Finset.sum_congr rfl
          intro e _
          rw [Finset.sum_filter]
  calc ∑ i, y i
      ≤ ∑ i, ∑ e ∈ E.filter (fun e => (e.1 ∈ S i ∧ e.2 ∉ S i) ∨ (e.1 ∉ S i ∧ e.2 ∈ S i)), y i := by
        apply Finset.sum_le_sum
        intro i _
        obtain ⟨e, heE, hecross⟩ := hcross i
        exact Finset.single_le_sum (fun e _ => hy i)
          (Finset.mem_filter.mpr ⟨heE, hecross⟩)
    _ = ∑ e ∈ E, ∑ i ∈ Finset.univ.filter (fun i => (e.1 ∈ S i ∧ e.2 ∉ S i) ∨ (e.1 ∉ S i ∧ e.2 ∈ S i)), y i :=
        hswap
    _ ≤ ∑ e ∈ E, c e := by
        apply Finset.sum_le_sum
        intro e he
        exact hdual e he


theorem Conjectures.MolsTen.BlahutArimotoRateDistortionCertificate : ∀ (m n : ℕ) (p : Fin m → ℝ) (W : Fin m → Fin n → ℝ) (q : Fin n → ℝ), (∀ i, 0 < p i) → (∑ i, p i = 1) → (∀ i j, 0 < W i j) → (∀ i, ∑ j, W i j = 1) → (∀ j, 0 < q j) → (∑ j, q j = 1) → ∑ i, p i * (∑ j, W i j * Real.log (W i j / ∑ k, p k * W k j)) ≤ ∑ i, p i * (∑ j, W i j * Real.log (W i j / q j)) := by
  intro m n p W q hp hpsum hW hWsum hq hqsum
  set r : Fin n → ℝ := fun j => ∑ k, p k * W k j with hr
  have hr_nonneg : ∀ j, 0 ≤ r j := by
    intro j
    apply Finset.sum_nonneg
    intro k _
    exact mul_nonneg (hp k).le (hW k j).le
  have hr_sum : ∑ j, r j = 1 := by
    calc ∑ j, r j = ∑ j, ∑ k, p k * W k j := rfl
      _ = ∑ k, ∑ j, p k * W k j := Finset.sum_comm
      _ = ∑ k, p k := by
          apply Finset.sum_congr rfl
          intro k _
          rw [← Finset.mul_sum, hWsum k, mul_one]
      _ = 1 := hpsum
  have hgibbs : ∀ j, r j - q j ≤ r j * Real.log (r j / q j) := by
    intro j
    by_cases hrj : r j = 0
    · rw [hrj]
      simp
      exact (hq j).le
    · have hrpos : 0 < r j := lt_of_le_of_ne (hr_nonneg j) (Ne.symm hrj)
      have hlog := Real.log_le_sub_one_of_pos (show (0:ℝ) < q j / r j from div_pos (hq j) hrpos)
      have heq : Real.log (r j / q j) = -Real.log (q j / r j) := by
        rw [Real.log_div hrpos.ne' (hq j).ne', Real.log_div (hq j).ne' hrpos.ne']
        ring
      have hmul : r j * Real.log (q j / r j) ≤ q j - r j := by
        have h := mul_le_mul_of_nonneg_left hlog hrpos.le
        have hfield : r j * (q j / r j - 1) = q j - r j := by
          field_simp
        rwa [hfield] at h
      rw [heq]
      linarith
  have hdiff : (∑ i, p i * (∑ j, W i j * Real.log (W i j / q j)))
      - ∑ i, p i * (∑ j, W i j * Real.log (W i j / r j))
      = ∑ j, r j * Real.log (r j / q j) := by
    have hterm : ∀ i j, p i * (W i j * Real.log (W i j / q j))
        - p i * (W i j * Real.log (W i j / r j))
        = (p i * W i j) * Real.log (r j / q j) := by
      intro i j
      by_cases hrj : r j = 0
      · have hcontra : 0 < r j := by
          apply Finset.sum_pos
          · intro k _
            exact mul_pos (hp k) (hW k j)
          · exact ⟨i, Finset.mem_univ i⟩
        exact absurd hrj (ne_of_gt hcontra)
      · have hrpos : 0 < r j := lt_of_le_of_ne (hr_nonneg j) (Ne.symm hrj)
        have hlog : Real.log (W i j / q j) - Real.log (W i j / r j)
            = Real.log (r j / q j) := by
          rw [Real.log_div (hW i j).ne' (hq j).ne',
            Real.log_div (hW i j).ne' hrpos.ne',
            Real.log_div hrpos.ne' (hq j).ne']
          ring
        have h := congrArg (fun z => p i * W i j * z) hlog
        simp only [mul_sub] at h
        linarith [h]
    calc (∑ i, p i * (∑ j, W i j * Real.log (W i j / q j)))
          - ∑ i, p i * (∑ j, W i j * Real.log (W i j / r j))
        = ∑ i, ∑ j, ((p i * W i j) * Real.log (r j / q j)) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          have h := hterm i j
          linarith [h]
      _ = ∑ j, ∑ i, (p i * W i j) * Real.log (r j / q j) := Finset.sum_comm
      _ = ∑ j, r j * Real.log (r j / q j) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [← Finset.sum_mul]
  have hge : (0:ℝ) ≤ ∑ j, r j * Real.log (r j / q j) := by
    have h : ∑ j, (r j - q j) ≤ ∑ j, r j * Real.log (r j / q j) :=
      Finset.sum_le_sum fun j _ => hgibbs j
    rw [Finset.sum_sub_distrib, hr_sum, hqsum] at h
    linarith
  linarith [hdiff, hge]


theorem Conjectures.MolsTen.GanDiscriminatorOptimalityCertificate : ∀ (n : ℕ) (p q d : Fin n → ℝ), (∀ i, 0 < p i) → (∀ i, 0 < q i) → (∀ i, 0 < d i) → (∀ i, d i < 1) → ∑ i, (p i * Real.log (d i) + q i * Real.log (1 - d i)) ≤ ∑ i, (p i * Real.log (p i / (p i + q i)) + q i * Real.log (q i / (p i + q i))) := by
  intro n p q d hp hq hd hd1
  have hterm : ∀ i, p i * Real.log (d i) + q i * Real.log (1 - d i)
      ≤ p i * Real.log (p i / (p i + q i)) + q i * Real.log (q i / (p i + q i)) := by
    intro i
    have hsum_pos : 0 < p i + q i := add_pos (hp i) (hq i)
    have h1 : p i * Real.log (d i)
        ≤ p i * Real.log (p i / (p i + q i)) + (d i * (p i + q i) - p i) := by
      have hlog := Real.log_le_sub_one_of_pos
        (show (0:ℝ) < d i * (p i + q i) / p i from
          div_pos (mul_pos (hd i) hsum_pos) (hp i))
      have heq : Real.log (d i * (p i + q i) / p i)
          = Real.log (d i) - Real.log (p i / (p i + q i)) := by
        rw [Real.log_div (mul_pos (hd i) hsum_pos).ne' (hp i).ne',
          Real.log_mul (hd i).ne' hsum_pos.ne',
          Real.log_div (hp i).ne' hsum_pos.ne']
        ring
      have hmul := mul_le_mul_of_nonneg_left hlog (hp i).le
      have hfield : p i * (d i * (p i + q i) / p i - 1)
          = d i * (p i + q i) - p i := by
        field_simp [(hp i).ne']
        ring
      rw [heq, hfield] at hmul
      have hexpand : p i * (Real.log (d i) - Real.log (p i / (p i + q i)))
          = p i * Real.log (d i) - p i * Real.log (p i / (p i + q i)) := by ring
      rw [hexpand] at hmul
      linarith
    have h2 : q i * Real.log (1 - d i)
        ≤ q i * Real.log (q i / (p i + q i)) + ((1 - d i) * (p i + q i) - q i) := by
      have h1d : 0 < 1 - d i := by linarith [hd1 i]
      have hlog := Real.log_le_sub_one_of_pos
        (show (0:ℝ) < (1 - d i) * (p i + q i) / q i from
          div_pos (mul_pos h1d hsum_pos) (hq i))
      have heq : Real.log ((1 - d i) * (p i + q i) / q i)
          = Real.log (1 - d i) - Real.log (q i / (p i + q i)) := by
        rw [Real.log_div (mul_pos h1d hsum_pos).ne' (hq i).ne',
          Real.log_mul h1d.ne' hsum_pos.ne',
          Real.log_div (hq i).ne' hsum_pos.ne']
        ring
      have hmul := mul_le_mul_of_nonneg_left hlog (hq i).le
      have hfield : q i * ((1 - d i) * (p i + q i) / q i - 1)
          = (1 - d i) * (p i + q i) - q i := by
        field_simp [(hq i).ne']
        ring
      rw [heq, hfield] at hmul
      have hexpand : q i * (Real.log (1 - d i) - Real.log (q i / (p i + q i)))
          = q i * Real.log (1 - d i) - q i * Real.log (q i / (p i + q i)) := by ring
      rw [hexpand] at hmul
      linarith
    have hcancel : (d i * (p i + q i) - p i) + ((1 - d i) * (p i + q i) - q i) = 0 := by ring
    linarith
  exact Finset.sum_le_sum fun i _ => hterm i


theorem Conjectures.MolsTen.CompressedSensingNullspaceRecovery : ∀ (n m : ℕ) (A : Fin m → Fin n → ℝ) (x xh : Fin n → ℝ) (S : Finset (Fin n)) (rho : ℝ), 0 ≤ rho → rho < 1 → (∀ i ∉ S, x i = 0) → (∀ k, ∑ i, A k i * xh i = ∑ i, A k i * x i) → (∀ h : Fin n → ℝ, (∀ k, ∑ i, A k i * h i = 0) → ∑ i ∈ S, |h i| ≤ rho * ∑ i ∈ Sᶜ, |h i|) → ∑ i, |xh i| ≤ ∑ i, |x i| → xh = x := by
  intro n m A x xh S rho hrho hrho1 hxsupp hmeas hnsp hmin
  set h : Fin n → ℝ := fun i => xh i - x i with hh
  have hkernel : ∀ k, ∑ i, A k i * h i = 0 := by
    intro k
    have hexp : ∑ i, A k i * h i
        = (∑ i, A k i * xh i) - ∑ i, A k i * x i := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hexp, hmeas k, sub_self]
  have hnsp_h := hnsp h hkernel
  have hsplit_xh : ∑ i, |xh i|
      = (∑ i ∈ S, |xh i|) + ∑ i ∈ Sᶜ, |h i| := by
    rw [← Finset.sum_add_sum_compl S (fun i => |xh i|)]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hiS : i ∉ S := Finset.mem_compl.mp hi
    have : h i = xh i := by simp [hh, hxsupp i hiS]
    rw [this]
  have hsplit_x : ∑ i, |x i| = ∑ i ∈ S, |x i| := by
    rw [← Finset.sum_add_sum_compl S (fun i => |x i|)]
    have hzero : ∑ i ∈ Sᶜ, |x i| = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hiS : i ∉ S := Finset.mem_compl.mp hi
      rw [hxsupp i hiS]
      simp
    rw [hzero, add_zero]
  have htri : ∑ i ∈ S, |x i|
      ≤ (∑ i ∈ S, |xh i|) + ∑ i ∈ S, |h i| := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have heq : x i = xh i - h i := by simp [hh]
    calc |x i| = |xh i - h i| := by rw [heq]
      _ ≤ |xh i| + |h i| := abs_sub _ _
  have hb_nonneg : 0 ≤ ∑ i ∈ Sᶜ, |h i| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hd_nonneg : 0 ≤ ∑ i ∈ S, |h i| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  rw [hsplit_xh, hsplit_x] at hmin
  have hb_zero : ∑ i ∈ Sᶜ, |h i| = 0 := by
    nlinarith [hmin, htri, hnsp_h, hb_nonneg, hd_nonneg, hrho, hrho1]
  have hd_zero : ∑ i ∈ S, |h i| = 0 := by
    rw [hb_zero, mul_zero] at hnsp_h
    linarith
  funext i
  have hi_zero : h i = 0 := by
    by_cases hiS : i ∈ S
    · have hle : |h i| ≤ ∑ j ∈ S, |h j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg (h j)) hiS
      rw [hd_zero] at hle
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
    · have hiC : i ∈ Sᶜ := Finset.mem_compl.mpr hiS
      have hle : |h i| ≤ ∑ j ∈ Sᶜ, |h j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg (h j)) hiC
      rw [hb_zero] at hle
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  have : xh i - x i = 0 := hi_zero
  linarith
