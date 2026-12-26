import Mathlib


theorem Conjectures.MolsTen.InfluenceSpreadSubmodularity : ∀ (n m : ℕ) (w : Fin m → ℝ) (A : Fin m → Finset (Fin n)) (S T : Finset (Fin n)), (∀ ω, 0 ≤ w ω) → (∑ ω, w ω * (if ∃ i, i ∈ S ∧ i ∈ A ω then 1 else 0)) + (∑ ω, w ω * (if ∃ i, i ∈ T ∧ i ∈ A ω then 1 else 0)) ≥ (∑ ω, w ω * (if ∃ i, i ∈ S ∪ T ∧ i ∈ A ω then 1 else 0)) + (∑ ω, w ω * (if ∃ i, i ∈ S ∩ T ∧ i ∈ A ω then 1 else 0)) := by
  intro n m w A S T hw
  have hterm : ∀ ω, w ω * (if ∃ i, i ∈ S ∪ T ∧ i ∈ A ω then (1 : ℝ) else 0)
        + w ω * (if ∃ i, i ∈ S ∩ T ∧ i ∈ A ω then (1 : ℝ) else 0)
      ≤ w ω * (if ∃ i, i ∈ S ∧ i ∈ A ω then (1 : ℝ) else 0)
        + w ω * (if ∃ i, i ∈ T ∧ i ∈ A ω then (1 : ℝ) else 0) := by
    intro ω
    have hind : (if ∃ i, i ∈ S ∪ T ∧ i ∈ A ω then (1 : ℝ) else 0)
          + (if ∃ i, i ∈ S ∩ T ∧ i ∈ A ω then (1 : ℝ) else 0)
        ≤ (if ∃ i, i ∈ S ∧ i ∈ A ω then (1 : ℝ) else 0)
          + (if ∃ i, i ∈ T ∧ i ∈ A ω then (1 : ℝ) else 0) := by
      by_cases hS : ∃ i, i ∈ S ∧ i ∈ A ω
      · by_cases hT : ∃ i, i ∈ T ∧ i ∈ A ω
        · rw [if_pos hS, if_pos hT]
          have h1 : (if ∃ i, i ∈ S ∪ T ∧ i ∈ A ω then (1 : ℝ) else 0) ≤ 1 := by
            split_ifs <;> norm_num
          have h2 : (if ∃ i, i ∈ S ∩ T ∧ i ∈ A ω then (1 : ℝ) else 0) ≤ 1 := by
            split_ifs <;> norm_num
          linarith
        · have hunion : ∃ i, i ∈ S ∪ T ∧ i ∈ A ω := by
            obtain ⟨i, hiS, hiA⟩ := hS
            exact ⟨i, Finset.mem_union_left T hiS, hiA⟩
          have hinter : ¬ ∃ i, i ∈ S ∩ T ∧ i ∈ A ω := by
            rintro ⟨i, hi, hiA⟩
            exact hT ⟨i, (Finset.mem_inter.mp hi).2, hiA⟩
          rw [if_pos hS, if_neg hT, if_pos hunion, if_neg hinter]
      · by_cases hT : ∃ i, i ∈ T ∧ i ∈ A ω
        · have hunion : ∃ i, i ∈ S ∪ T ∧ i ∈ A ω := by
            obtain ⟨i, hiT, hiA⟩ := hT
            exact ⟨i, Finset.mem_union_right S hiT, hiA⟩
          have hinter : ¬ ∃ i, i ∈ S ∩ T ∧ i ∈ A ω := by
            rintro ⟨i, hi, hiA⟩
            exact hS ⟨i, (Finset.mem_inter.mp hi).1, hiA⟩
          rw [if_neg hS, if_pos hT, if_pos hunion, if_neg hinter]
          norm_num
        · have hunion : ¬ ∃ i, i ∈ S ∪ T ∧ i ∈ A ω := by
            rintro ⟨i, hi, hiA⟩
            rcases Finset.mem_union.mp hi with hiS | hiT
            · exact hS ⟨i, hiS, hiA⟩
            · exact hT ⟨i, hiT, hiA⟩
          have hinter : ¬ ∃ i, i ∈ S ∩ T ∧ i ∈ A ω := by
            rintro ⟨i, hi, hiA⟩
            exact hS ⟨i, (Finset.mem_inter.mp hi).1, hiA⟩
          rw [if_neg hS, if_neg hT, if_neg hunion, if_neg hinter]
    have h := mul_le_mul_of_nonneg_left hind (hw ω)
    have hexpand : w ω * ((if ∃ i, i ∈ S ∪ T ∧ i ∈ A ω then (1 : ℝ) else 0)
          + (if ∃ i, i ∈ S ∩ T ∧ i ∈ A ω then (1 : ℝ) else 0))
        = w ω * (if ∃ i, i ∈ S ∪ T ∧ i ∈ A ω then (1 : ℝ) else 0)
          + w ω * (if ∃ i, i ∈ S ∩ T ∧ i ∈ A ω then (1 : ℝ) else 0) := by ring
    have hexpand2 : w ω * ((if ∃ i, i ∈ S ∧ i ∈ A ω then (1 : ℝ) else 0)
          + (if ∃ i, i ∈ T ∧ i ∈ A ω then (1 : ℝ) else 0))
        = w ω * (if ∃ i, i ∈ S ∧ i ∈ A ω then (1 : ℝ) else 0)
          + w ω * (if ∃ i, i ∈ T ∧ i ∈ A ω then (1 : ℝ) else 0) := by ring
    rw [hexpand, hexpand2] at h
    exact h
  have hsum : (∑ ω, (w ω * (if ∃ i, i ∈ S ∪ T ∧ i ∈ A ω then (1 : ℝ) else 0)
        + w ω * (if ∃ i, i ∈ S ∩ T ∧ i ∈ A ω then (1 : ℝ) else 0)))
      ≤ ∑ ω, (w ω * (if ∃ i, i ∈ S ∧ i ∈ A ω then (1 : ℝ) else 0)
        + w ω * (if ∃ i, i ∈ T ∧ i ∈ A ω then (1 : ℝ) else 0)) :=
    Finset.sum_le_sum fun ω _ => hterm ω
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  linarith [hsum]


theorem Conjectures.MolsTen.ChromaticPolynomialDeletionContraction : ∀ (n q : ℕ) (E : Finset (Fin n × Fin n)) (e : Fin n × Fin n), (Finset.univ.filter (fun f : Fin n → Fin q => (∀ a ∈ E, f a.1 ≠ f a.2) ∧ f e.1 ≠ f e.2)).card + (Finset.univ.filter (fun f : Fin n → Fin q => (∀ a ∈ E, f a.1 ≠ f a.2) ∧ f e.1 = f e.2)).card = (Finset.univ.filter (fun f : Fin n → Fin q => ∀ a ∈ E, f a.1 ≠ f a.2)).card := by
  intro n q E e
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun f : Fin n → Fin q => ∀ a ∈ E, f a.1 ≠ f a.2))
    (p := fun f : Fin n → Fin q => f e.1 ≠ f e.2)
  have h1 : (Finset.univ.filter (fun f : Fin n → Fin q => ∀ a ∈ E, f a.1 ≠ f a.2)).filter
        (fun f : Fin n → Fin q => f e.1 ≠ f e.2)
      = Finset.univ.filter (fun f : Fin n → Fin q => (∀ a ∈ E, f a.1 ≠ f a.2) ∧ f e.1 ≠ f e.2) := by
    ext f
    simp [and_comm]
  have h2 : (Finset.univ.filter (fun f : Fin n → Fin q => ∀ a ∈ E, f a.1 ≠ f a.2)).filter
        (fun f : Fin n → Fin q => ¬ f e.1 ≠ f e.2)
      = Finset.univ.filter (fun f : Fin n → Fin q => (∀ a ∈ E, f a.1 ≠ f a.2) ∧ f e.1 = f e.2) := by
    ext f
    simp [and_comm]
  rw [h1, h2] at hpart
  exact hpart


theorem Conjectures.MolsTen.MirrorDescentRegretCertificate : ∀ (T : ℕ) (x g : ℕ → ℝ) (u eta : ℝ) (D : ℝ → ℝ → ℝ), 0 < eta → (∀ t, 0 ≤ D u (x t)) → (∀ t, eta * (g t * (x (t + 1) - u)) ≤ D u (x t) - D u (x (t + 1)) - D (x (t + 1)) (x t)) → (∀ t, g t * (x t - x (t + 1)) ≤ (eta / 2) * (g t) ^ 2 + (1 / eta) * D (x (t + 1)) (x t)) → ∑ t ∈ Finset.range T, g t * (x t - u) ≤ D u (x 0) / eta + (eta / 2) * ∑ t ∈ Finset.range T, (g t) ^ 2 := by
  intro T x g u eta D heta hD hthree hstab
  have hstep : ∀ t, eta * (g t * (x t - u))
      ≤ (D u (x t) - D u (x (t + 1))) + (eta ^ 2 / 2) * (g t) ^ 2 := by
    intro t
    have h1 := hthree t
    have h2 := mul_le_mul_of_nonneg_left (hstab t) heta.le
    have heq1 : eta * (g t * (x t - u))
        = eta * (g t * (x (t + 1) - u)) + eta * (g t * (x t - x (t + 1))) := by ring
    have heq2 : eta * ((eta / 2) * (g t) ^ 2 + (1 / eta) * D (x (t + 1)) (x t))
        = (eta ^ 2 / 2) * (g t) ^ 2 + D (x (t + 1)) (x t) := by
      field_simp [(ne_of_gt heta)]
    rw [heq2] at h2
    rw [heq1]
    linarith
  have hsum : ∑ t ∈ Finset.range T, eta * (g t * (x t - u))
      ≤ ∑ t ∈ Finset.range T, ((D u (x t) - D u (x (t + 1))) + (eta ^ 2 / 2) * (g t) ^ 2) :=
    Finset.sum_le_sum fun t _ => hstep t
  have htele : ∑ t ∈ Finset.range T, (D u (x t) - D u (x (t + 1)))
      = D u (x 0) - D u (x T) := by
    have h := Finset.sum_range_sub (fun t => D u (x t)) T
    have heq : ∑ t ∈ Finset.range T, (D u (x t) - D u (x (t + 1)))
        = ∑ t ∈ Finset.range T, -(D u (x (t + 1)) - D u (x t)) := by
      apply Finset.sum_congr rfl
      intro t _
      ring
    rw [heq, Finset.sum_neg_distrib, h]
    ring
  rw [← Finset.mul_sum, Finset.sum_add_distrib, htele, ← Finset.mul_sum] at hsum
  have hDT : 0 ≤ D u (x T) := hD T
  have hdiv : eta * (∑ t ∈ Finset.range T, g t * (x t - u))
      ≤ D u (x 0) + (eta ^ 2 / 2) * ∑ t ∈ Finset.range T, (g t) ^ 2 := by
    linarith [hsum, hDT]
  refine le_of_mul_le_mul_right ?_ heta
  calc (∑ t ∈ Finset.range T, g t * (x t - u)) * eta
      = eta * (∑ t ∈ Finset.range T, g t * (x t - u)) := by ring
    _ ≤ D u (x 0) + (eta ^ 2 / 2) * ∑ t ∈ Finset.range T, (g t) ^ 2 := hdiv
    _ = (D u (x 0) / eta + (eta / 2) * ∑ t ∈ Finset.range T, (g t) ^ 2) * eta := by
        field_simp [(ne_of_gt heta)]
        ring


theorem Conjectures.MolsTen.RandomizedKaczmarzContraction : ∀ (m n : ℕ) (A : Fin m → Fin n → ℝ) (e : Fin n → ℝ) (lam : ℝ), (∀ i, ∑ j, (A i j) ^ 2 = 1) → lam * ∑ j, (e j) ^ 2 ≤ ∑ i, (∑ j, A i j * e j) ^ 2 → ∑ i, ∑ j, (e j - (∑ k, A i k * e k) * A i j) ^ 2 ≤ ((m : ℝ) - lam) * ∑ j, (e j) ^ 2 := by
  intro m n A e lam hrow hspec
  have hpyth : ∀ i, ∑ j, (e j - (∑ k, A i k * e k) * A i j) ^ 2
      = (∑ j, (e j) ^ 2) - (∑ k, A i k * e k) ^ 2 := by
    intro i
    set s : ℝ := ∑ k, A i k * e k with hs
    have hcross : ∑ j, e j * A i j = s := by
      rw [hs]
      apply Finset.sum_congr rfl
      intro j _
      ring
    calc ∑ j, (e j - s * A i j) ^ 2
        = ∑ j, ((e j) ^ 2 - 2 * s * (e j * A i j) + s ^ 2 * (A i j) ^ 2) := by
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = (∑ j, (e j) ^ 2) - 2 * s * (∑ j, e j * A i j)
            + s ^ 2 * (∑ j, (A i j) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (∑ j, (e j) ^ 2) - s ^ 2 := by
          rw [hcross, hrow i]
          ring
  calc ∑ i, ∑ j, (e j - (∑ k, A i k * e k) * A i j) ^ 2
      = ∑ i, ((∑ j, (e j) ^ 2) - (∑ k, A i k * e k) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        exact hpyth i
    _ = (m : ℝ) * (∑ j, (e j) ^ 2) - ∑ i, (∑ k, A i k * e k) ^ 2 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ((m : ℝ) - lam) * ∑ j, (e j) ^ 2 := by
        have h := hspec
        nlinarith [h]


theorem Conjectures.MolsTen.BatsonSpielmanSrivastavaAveraging : ∀ (n m : ℕ) (v : Fin m → Fin n → ℝ) (w : Fin m → ℝ) (B : Fin n → Fin n → ℝ), 0 < m → (∀ i, 0 < w i) → (∀ j k, ∑ i, w i * (v i j * v i k) = if j = k then 1 else 0) → ∃ i, (∑ j, ∑ k, v i j * B j k * v i k) ≤ (∑ j, B j j) / (∑ i, w i) := by
  intro n m v w B hm hw hframe
  have hwsum_pos : 0 < ∑ i, w i := by
    apply Finset.sum_pos
    · intro i _
      exact hw i
    · exact ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have havg : ∑ i, w i * (∑ j, ∑ k, v i j * B j k * v i k) = ∑ j, B j j := by
    calc ∑ i, w i * (∑ j, ∑ k, v i j * B j k * v i k)
        = ∑ i, ∑ j, ∑ k, B j k * (w i * (v i j * v i k)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
      _ = ∑ j, ∑ i, ∑ k, B j k * (w i * (v i j * v i k)) := Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ i, B j k * (w i * (v i j * v i k)) := by
          apply Finset.sum_congr rfl
          intro j _
          exact Finset.sum_comm
      _ = ∑ j, ∑ k, B j k * (if j = k then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro k _
          rw [← Finset.mul_sum, hframe j k]
      _ = ∑ j, B j j * (if j = j then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_eq_single j
          · intro k _ hk
            rw [if_neg (Ne.symm hk), mul_zero]
          · intro hj
            exact absurd (Finset.mem_univ j) hj
      _ = ∑ j, B j j := by
          apply Finset.sum_congr rfl
          intro j _
          simp
  by_contra hcon
  push_neg at hcon
  have hlt : ∑ i, w i * ((∑ j, B j j) / (∑ i, w i))
      < ∑ i, w i * (∑ j, ∑ k, v i j * B j k * v i k) := by
    apply Finset.sum_lt_sum
    · intro i _
      exact mul_le_mul_of_nonneg_left (hcon i).le (hw i).le
    · exact ⟨⟨0, hm⟩, Finset.mem_univ _,
        mul_lt_mul_of_pos_left (hcon ⟨0, hm⟩) (hw ⟨0, hm⟩)⟩
  rw [havg, ← Finset.sum_mul, mul_div_cancel₀ _ hwsum_pos.ne'] at hlt
  exact lt_irrefl _ hlt
