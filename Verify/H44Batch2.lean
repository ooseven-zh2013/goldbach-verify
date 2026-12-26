import Mathlib


theorem Conjectures.MolsTen.QuorumIntersectionPrinciple : ∀ (n : ℕ) (A B : Finset (Fin n)), n < A.card + B.card → ∃ x, x ∈ A ∧ x ∈ B := by
  intro n A B h
  by_contra hcon
  push_neg at hcon
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact hcon x hxA hxB
  have hcard : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
  have hle : (A ∪ B).card ≤ n := by
    calc (A ∪ B).card ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  omega


theorem Conjectures.MolsTen.CouplingTotalVariationBound : ∀ (n : ℕ) (π : Fin n → Fin n → ℝ) (p q : Fin n → ℝ), (∀ x y, 0 ≤ π x y) → (∀ x, ∑ y, π x y = p x) → (∀ y, ∑ x, π x y = q y) → ∑ x, |p x - q x| ≤ 2 * ∑ x, ∑ y, (if x = y then 0 else π x y) := by
  intro n π p q hπ hp hq
  have hpoint : ∀ x, |p x - q x|
      ≤ ∑ y, ((if x = y then 0 else π x y) + (if y = x then 0 else π y x)) := by
    intro x
    have heq : p x - q x = ∑ y, (π x y - π y x) := by
      rw [← hp x, ← hq x, Finset.sum_sub_distrib]
    rw [heq]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun y _ => ?_)
    by_cases hxy : x = y
    · subst hxy; simp
    · have hyx : ¬ y = x := fun h => hxy h.symm
      rw [if_neg hxy, if_neg hyx]
      exact abs_sub_le_iff.mpr ⟨by linarith [hπ x y, hπ y x],
        by linarith [hπ x y, hπ y x]⟩
  calc ∑ x, |p x - q x|
      ≤ ∑ x, ∑ y, ((if x = y then 0 else π x y) + (if y = x then 0 else π y x)) :=
        Finset.sum_le_sum fun x _ => hpoint x
    _ = 2 * ∑ x, ∑ y, (if x = y then 0 else π x y) := by
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun x y => (if x = y then 0 else π x y) + (if y = x then 0 else π y x))]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hxy : y = x <;> simp [hxy, eq_comm] <;> ring


theorem Conjectures.MolsTen.ContinuedFractionDeterminantIdentity : ∀ (a : ℕ → ℤ) (p q : ℕ → ℤ), p 1 * q 0 - p 0 * q 1 = 1 → (∀ n, p (n + 2) = a (n + 2) * p (n + 1) + p n) → (∀ n, q (n + 2) = a (n + 2) * q (n + 1) + q n) → ∀ n, p (n + 1) * q n - p n * q (n + 1) = (-1) ^ n := by
  intro a p q h0 hp hq n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [hp n, hq n, pow_succ]
    have : (a (n + 2) * p (n + 1) + p n) * q (n + 1)
        - p (n + 1) * (a (n + 2) * q (n + 1) + q n)
        = -(p (n + 1) * q n - p n * q (n + 1)) := by ring
    rw [this, ih]
    ring


theorem Conjectures.MolsTen.GibbsInequality : ∀ (n : ℕ) (p q : Fin n → ℝ), (∀ i, 0 < p i) → (∀ i, 0 < q i) → ∑ i, p i = 1 → ∑ i, q i = 1 → 0 ≤ ∑ i, p i * Real.log (p i / q i) := by
  intro n p q hp hq hpsum hqsum
  have hpoint : ∀ i, p i * Real.log (q i / p i) ≤ q i - p i := by
    intro i
    have hlog : Real.log (q i / p i) ≤ q i / p i - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (hq i) (hp i))
    have h := mul_le_mul_of_nonneg_left hlog (hp i).le
    have heq : p i * (q i / p i - 1) = q i - p i := by rw [mul_sub, mul_div_cancel₀ _ (hp i).ne', mul_one]
    rwa [heq] at h
  have hsum : ∑ i, p i * Real.log (q i / p i) ≤ 0 := by
    calc ∑ i, p i * Real.log (q i / p i) ≤ ∑ i, (q i - p i) :=
          Finset.sum_le_sum fun i _ => hpoint i
      _ = 0 := by rw [Finset.sum_sub_distrib, hpsum, hqsum]; norm_num
  have heq : ∑ i, p i * Real.log (p i / q i)
      = -∑ i, p i * Real.log (q i / p i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.log_div (hp i).ne' (hq i).ne', Real.log_div (hq i).ne' (hp i).ne']
    ring
  rw [heq]
  linarith


theorem Conjectures.MolsTen.ShortestPathCertificate : ∀ (n k l : ℕ) (w : Fin n → Fin n → ℝ) (d : Fin n → ℝ) (s t : Fin n) (x y : ℕ → Fin n), d s = 0 → (∀ i j, d j ≤ d i + w i j) → x 0 = s → x k = t → (∀ i < k, d (x (i + 1)) = d (x i) + w (x i) (x (i + 1))) → y 0 = s → y l = t → d t = ∑ i ∈ Finset.range k, w (x i) (x (i + 1)) ∧ d t ≤ ∑ i ∈ Finset.range l, w (y i) (y (i + 1)) := by
  intro n k l w d s t x y hds hfeas hx0 hxk htight hy0 hyl
  constructor
  · have hterm : ∀ i ∈ Finset.range k, w (x i) (x (i + 1))
        = d (x (i + 1)) - d (x i) := by
      intro i hi
      rw [Finset.mem_range] at hi
      linarith [htight i hi]
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun i => d (x i)) k,
      hxk, hx0, hds, sub_zero]
  · have hle : ∑ i ∈ Finset.range l, (d (y (i + 1)) - d (y i))
        ≤ ∑ i ∈ Finset.range l, w (y i) (y (i + 1)) := by
      apply Finset.sum_le_sum
      intro i _
      have h := hfeas (y i) (y (i + 1))
      linarith
    rw [Finset.sum_range_sub (fun i => d (y i)) l, hyl, hy0, hds, sub_zero] at hle
    exact hle


theorem Conjectures.MolsTen.CantelliInequality : ∀ (n : ℕ) (x : Fin n → ℝ) (μ t : ℝ), 0 < t → ∑ i, (x i - μ) = 0 → ((Finset.univ.filter (fun i => t ≤ x i - μ)).card : ℝ) * ((∑ i, (x i - μ) ^ 2) + n * t ^ 2) ≤ n * ∑ i, (x i - μ) ^ 2 := by
  intro n x μ t ht hmean
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  set S := ∑ i, (x i - μ) ^ 2 with hSdef
  set E := Finset.univ.filter (fun i => t ≤ x i - μ) with hEdef
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set lam := S / ((n : ℝ) * t) with hlamdef
  have hlam : 0 ≤ lam := div_nonneg hS (mul_nonneg hnR.le ht.le)
  have hcard : (E.card : ℝ) * (t + lam) ^ 2 ≤ S + n * lam ^ 2 := by
    calc (E.card : ℝ) * (t + lam) ^ 2
        = ∑ _i ∈ E, (t + lam) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ E, (x i - μ + lam) ^ 2 := by
          apply Finset.sum_le_sum
          intro i hi
          have hiE : t ≤ x i - μ := (Finset.mem_filter.mp hi).2
          apply pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ t + lam)
          linarith
      _ ≤ ∑ i, (x i - μ + lam) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun i _ _ => sq_nonneg _
      _ = S + n * lam ^ 2 := by
          have hexp : ∀ i, (x i - μ + lam) ^ 2
              = (x i - μ) ^ 2 + 2 * lam * (x i - μ) + lam ^ 2 := fun i => by ring
          rw [Finset.sum_congr rfl (fun i _ => hexp i), Finset.sum_add_distrib,
            Finset.sum_add_distrib, ← Finset.mul_sum, hmean, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hpos : (0 : ℝ) < S + n * t ^ 2 := by positivity
  have hkey : (E.card : ℝ) * (S + n * t ^ 2) ^ 2
      ≤ n * S * (S + n * t ^ 2) := by
    have e1 : t + lam = (S + n * t ^ 2) / ((n : ℝ) * t) := by
      rw [hlamdef]; field_simp; ring
    have e2 : S + n * lam ^ 2 = S * (S + n * t ^ 2) / ((n : ℝ) * t ^ 2) := by
      rw [hlamdef]; field_simp; ring
    rw [e1, e2] at hcard
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnR
    have ht0 : t ≠ 0 := ne_of_gt ht
    have h2 := mul_le_mul_of_nonneg_left hcard
      (by positivity : (0 : ℝ) ≤ ((n : ℝ) * t) ^ 2)
    have eL : ((n : ℝ) * t) ^ 2 * ((E.card : ℝ) * ((S + n * t ^ 2) / ((n : ℝ) * t)) ^ 2)
        = (E.card : ℝ) * (S + n * t ^ 2) ^ 2 := by field_simp [hn0, ht0]
    have eR : ((n : ℝ) * t) ^ 2 * (S * (S + n * t ^ 2) / ((n : ℝ) * t ^ 2))
        = n * S * (S + n * t ^ 2) := by field_simp [hn0, ht0]
    rw [eL, eR] at h2
    exact h2
  have hfinal : (E.card : ℝ) * (S + n * t ^ 2) ≤ n * S := by
    apply le_of_mul_le_mul_right _ hpos
    calc (E.card : ℝ) * (S + n * t ^ 2) * (S + n * t ^ 2)
        = (E.card : ℝ) * (S + n * t ^ 2) ^ 2 := by ring
      _ ≤ n * S * (S + n * t ^ 2) := hkey
  exact hfinal
