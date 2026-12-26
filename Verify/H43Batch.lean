import Mathlib

theorem VickreyTruthfulness : ∀ (v m b : ℝ), (if b > m then v - m else 0) ≤ (if v > m then v - m else 0) := by
  intro v m b
  by_cases hv : v > m <;> by_cases hb : b > m <;> simp [hv, hb] <;> linarith

theorem LpWeakDuality : ∀ (m n : ℕ) (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ), (∀ i, 0 ≤ x i) → (∀ j, 0 ≤ y j) → (∀ j, ∑ i, A j i * x i ≤ b j) → (∀ i, c i ≤ ∑ j, A j i * y j) → ∑ i, c i * x i ≤ ∑ j, b j * y j := by
  intro m n A b c x y hx hy hprimal hdual
  calc ∑ i, c i * x i ≤ ∑ i, (∑ j, A j i * y j) * x i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hdual i) (hx i)
    _ = ∑ j, (∑ i, A j i * x i) * y j := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ j, b j * y j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hprimal j) (hy j)

theorem BregmanThreePoint : ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → Fin n → ℝ) (D : (Fin n → ℝ) → (Fin n → ℝ) → ℝ), (∀ x y, D x y = f x - f y - ∑ i, g y i * (x i - y i)) → ∀ x y z, D x z = D x y + D y z + ∑ i, (g y i - g z i) * (x i - y i) := by
  intro n f g D hD x y z
  rw [hD x z, hD x y, hD y z]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

theorem HungarianDualCertificate : ∀ (n : ℕ) (c : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) (sigma tau : Equiv.Perm (Fin n)), (∀ i j, u i + v j ≤ c i j) → (∀ i, u i + v (sigma i) = c i (sigma i)) → ∑ i, c i (sigma i) ≤ ∑ i, c i (tau i) := by
  intro n c u v sigma tau hdual htight
  have hsum : ∀ rho : Equiv.Perm (Fin n), ∑ i, (u i + v (rho i)) = (∑ i, u i) + ∑ i, v i := by
    intro rho
    rw [Finset.sum_add_distrib, Equiv.sum_comp rho v]
  calc ∑ i, c i (sigma i) = ∑ i, (u i + v (sigma i)) :=
        Finset.sum_congr rfl fun i _ => (htight i).symm
    _ = ∑ i, (u i + v (tau i)) := by rw [hsum sigma, hsum tau]
    _ ≤ ∑ i, c i (tau i) :=
        Finset.sum_le_sum fun i _ => hdual i (tau i)

theorem AbelSummation : ∀ (a b : ℕ → ℝ) (n : ℕ), ∑ i ∈ Finset.range n, a i * b i = (∑ i ∈ Finset.range n, a i) * b n - ∑ i ∈ Finset.range n, (∑ j ∈ Finset.range (i + 1), a j) * (b (i + 1) - b i) := by
  intro a b n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun i => a i * b i) n,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range (i + 1), a j) * (b (i + 1) - b i)) n,
      Finset.sum_range_succ a n, ih]
    ring

theorem ElboIdentity : ∀ (n : ℕ) (q w : Fin n → ℝ), (∀ i, 0 < q i) → (∀ i, 0 < w i) → ∑ i, q i = 1 → Real.log (∑ i, w i) = (∑ i, q i * Real.log (w i / q i)) + ∑ i, q i * Real.log ((∑ j, w j) * q i / w i) := by
  intro n q w hq hw hqsum
  obtain ⟨i0, _, hi0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := q) (by rw [hqsum]; norm_num)
  have hZ : 0 < ∑ i, w i :=
    lt_of_lt_of_le (hw i0) (Finset.single_le_sum (fun j _ => (hw j).le) (Finset.mem_univ i0))
  calc Real.log (∑ i, w i) = ∑ i, q i * Real.log (∑ j, w j) := by
        rw [← Finset.sum_mul, hqsum, one_mul]
    _ = ∑ i, (q i * Real.log (w i / q i) + q i * Real.log ((∑ j, w j) * q i / w i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.log_div (hw i).ne' (hq i).ne',
          Real.log_div (mul_ne_zero hZ.ne' (hq i).ne') (hw i).ne',
          Real.log_mul hZ.ne' (hq i).ne']
        ring
    _ = (∑ i, q i * Real.log (w i / q i)) + ∑ i, q i * Real.log ((∑ j, w j) * q i / w i) :=
        Finset.sum_add_distrib

theorem CramerRaoBound : ∀ (n : ℕ) (s t : Fin n → ℝ) (theta : ℝ), ∑ i, s i * (t i - theta) = 1 → 1 ≤ (∑ i, s i ^ 2) * (∑ i, (t i - theta) ^ 2) := by
  intro n s t theta h
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ s (fun i => t i - theta)
  rw [h] at hcs
  simpa using hcs

theorem PriceEquation : ∀ (n : ℕ) (w z z' : Fin n → ℝ), ∑ i, w i ≠ 0 → (∑ i, w i) * ((∑ i, w i * z' i) / (∑ i, w i) - (∑ i, z i) / n) = ((∑ i, w i * z i) - (∑ i, w i) * ((∑ i, z i) / n)) + ∑ i, w i * (z' i - z i) := by
  intro n w z z' hw
  have hsum : ∑ i, w i * (z' i - z i) = (∑ i, w i * z' i) - ∑ i, w i * z i := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hsum]
  field_simp
  ring

theorem ChebyshevInequality : ∀ (n : ℕ) (x : Fin n → ℝ) (t : ℝ), 0 < t → ((Finset.univ.filter fun i => t ≤ |x i|).card : ℝ) * t ^ 2 ≤ ∑ i, x i ^ 2 := by
  intro n x t ht
  calc ((Finset.univ.filter fun i => t ≤ |x i|).card : ℝ) * t ^ 2
      = ∑ _i ∈ Finset.univ.filter (fun i => t ≤ |x i|), t ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i => t ≤ |x i|), x i ^ 2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hle := (Finset.mem_filter.mp hi).2
        nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show (0 : ℝ) ≤ |x i| + t by positivity),
          sq_abs (x i)]
    _ ≤ ∑ i, x i ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun i _ _ => sq_nonneg _

theorem PopoviciuVarianceBound : ∀ (n : ℕ) (x : Fin n → ℝ) (m M : ℝ), 0 < n → (∀ i, m ≤ x i) → (∀ i, x i ≤ M) → (∑ i, (x i - (∑ j, x j) / n) ^ 2) / n ≤ (M - m) ^ 2 / 4 := by
  intro n x m M hn hm hM
  set mu : ℝ := (∑ j, x j) / n with hmu_def
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmu : (n : ℝ) * mu = ∑ j, x j := by
    rw [hmu_def]; field_simp
  have hexp : ∑ i, (x i - mu) ^ 2 = (∑ i, x i ^ 2) - 2 * mu * (∑ i, x i) + (n : ℝ) * mu ^ 2 := by
    have hterm : ∀ i : Fin n, (x i - mu) ^ 2 = x i ^ 2 + (-(2 * mu)) * x i + mu ^ 2 :=
      fun i => by ring
    calc ∑ i, (x i - mu) ^ 2 = ∑ i, (x i ^ 2 + (-(2 * mu)) * x i + mu ^ 2) :=
          Finset.sum_congr rfl fun i _ => hterm i
      _ = (∑ i, x i ^ 2) - 2 * mu * (∑ i, x i) + (n : ℝ) * mu ^ 2 := by
          simp [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          ring
  have hsum_le : (∑ i, x i ^ 2) ≤ (m + M) * (∑ i, x i) - (n : ℝ) * (m * M) := by
    have hpoint : ∀ i : Fin n, x i ^ 2 ≤ (m + M) * x i - m * M := by
      intro i
      nlinarith [mul_nonneg (sub_nonneg.mpr (hm i)) (sub_nonneg.mpr (hM i))]
    calc (∑ i, x i ^ 2) ≤ ∑ i, ((m + M) * x i - m * M) :=
          Finset.sum_le_sum fun i _ => hpoint i
      _ = (m + M) * (∑ i, x i) - (n : ℝ) * (m * M) := by
          simp [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
  have h2 : (m + M) * (∑ i, x i) = (m + M) * ((n : ℝ) * mu) := by rw [hmu]
  have h3 : mu * (∑ i, x i) = (n : ℝ) * mu ^ 2 := by rw [← hmu]; ring
  rw [div_le_iff₀ hn']
  nlinarith [hexp, hsum_le, h2, h3, sq_nonneg (mu - (m + M) / 2), hn',
    mul_nonneg hn'.le (sq_nonneg (mu - (m + M) / 2))]

theorem DiscreteGronwall : ∀ (u : ℕ → ℝ) (a b : ℝ), 0 ≤ a → (∀ k, u (k + 1) ≤ (1 + a) * u k + b) → ∀ n, u n ≤ (1 + a) ^ n * u 0 + b * ∑ k ∈ Finset.range n, (1 + a) ^ k := by
  intro u a b ha hstep n
  induction n with
  | zero => simp
  | succ n ih =>
    have hgeom : b * ∑ k ∈ Finset.range (n + 1), (1 + a) ^ k
        = (1 + a) * (b * ∑ k ∈ Finset.range n, (1 + a) ^ k) + b := by
      rw [Finset.sum_range_succ' (fun k => (1 + a) ^ k) n]
      have hshift : ∑ k ∈ Finset.range n, (1 + a) ^ (k + 1)
          = (1 + a) * ∑ k ∈ Finset.range n, (1 + a) ^ k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [pow_succ']
      rw [hshift]
      ring
    have key := mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ 1 + a by linarith)
    have heq : (1 + a) * ((1 + a) ^ n * u 0 + b * ∑ k ∈ Finset.range n, (1 + a) ^ k) + b
        = (1 + a) ^ (n + 1) * u 0 + b * ∑ k ∈ Finset.range (n + 1), (1 + a) ^ k := by
      rw [hgeom, pow_succ']
      ring
    have hs := hstep n
    linarith

theorem GradientDescentLemma : ∀ (f g : ℝ → ℝ) (L : ℝ), 0 < L → (∀ x y, f y ≤ f x + g x * (y - x) + L / 2 * (y - x) ^ 2) → ∀ x, f (x - g x / L) ≤ f x - (g x) ^ 2 / (2 * L) := by
  intro f g L hL hsmooth x
  have h := hsmooth x (x - g x / L)
  have heq : g x * ((x - g x / L) - x) + L / 2 * ((x - g x / L) - x) ^ 2
      = -((g x) ^ 2 / (2 * L)) := by
    field_simp
    ring
  linarith

theorem ContractionFixedPoint : ∀ (f : ℝ → ℝ) (k a b : ℝ), 0 ≤ k → k < 1 → (∀ x y, |f x - f y| ≤ k * |x - y|) → f a = a → f b = b → a = b := by
  intro f k a b hk0 hk1 hcontr ha hb
  have h := hcontr a b
  rw [ha, hb] at h
  have habs : |a - b| = 0 := by
    nlinarith [abs_nonneg (a - b), h, hk1,
      mul_nonneg (sub_nonneg.mpr hk1.le) (abs_nonneg (a - b))]
  have : a - b = 0 := abs_eq_zero.mp habs
  linarith
