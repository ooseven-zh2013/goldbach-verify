import Mathlib


theorem Conjectures.MolsTen.AucRankPairCountingBound : ∀ (m n : ℕ) (c d t : Fin m → Fin n → ℝ), (∀ i j, c i j + d i j + t i j = 1) → (∀ i j, c i j ≤ 1) → ∑ i, ∑ j, c i j + ∑ i, ∑ j, d i j + ∑ i, ∑ j, t i j = (m : ℝ) * (n : ℝ) ∧ ∑ i, ∑ j, c i j ≤ (m : ℝ) * (n : ℝ) := by
  intro m n c d t hsum hc
  have heq : ∑ i, ∑ j, c i j + ∑ i, ∑ j, d i j + ∑ i, ∑ j, t i j
      = (m : ℝ) * (n : ℝ) := by
    have h : ∑ i, ∑ j, (c i j + d i j + t i j) = (m : ℝ) * (n : ℝ) := by
      simp [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_comm]
    simpa [Finset.sum_add_distrib] using h
  refine ⟨heq, ?_⟩
  calc ∑ i, ∑ j, c i j ≤ ∑ _i : Fin m, ∑ _j : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        exact hc i j
    _ = (m : ℝ) * (n : ℝ) := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]


theorem Conjectures.MolsTen.GrahamListSchedulingBound : ∀ (m n : ℕ) (load : Fin m → ℝ) (job : Fin n → ℝ) (C L p : ℝ), ∑ i, load i = ∑ i, job i → (∀ i, load i ≤ C) → C = L + p → L ≤ (∑ i, job i) / (m : ℝ) → ∑ i, job i ≤ (m : ℝ) * C ∧ C ≤ (∑ i, job i) / (m : ℝ) + p := by
  intro m n load job C L p hsum hload hC hL
  constructor
  · calc ∑ i, job i = ∑ i, load i := hsum.symm
      _ ≤ ∑ _i : Fin m, C := Finset.sum_le_sum fun i _ => hload i
      _ = (m : ℝ) * C := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  · linarith


theorem Conjectures.MolsTen.ReservoirSamplingProductIdentity : ∀ (n : ℕ) (k : ℝ), 0 < k → ∏ i ∈ Finset.range n, (k + (i : ℝ)) / (k + (i : ℝ) + 1) = k / (k + (n : ℝ)) := by
  intro n k hk
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      have hk1 : k + (n : ℝ) ≠ 0 :=
        ne_of_gt (by have h := Nat.cast_nonneg n; linarith)
      have hk2 : k + (n : ℝ) + 1 ≠ 0 :=
        ne_of_gt (by have h := Nat.cast_nonneg n; linarith)
      push_cast
      field_simp
      ring


theorem Conjectures.MolsTen.MisraGriesHeavyHitterBound : ∀ (n : ℕ) (c : Fin n → ℝ) (k d N : ℝ), (∀ i, 0 ≤ c i) → 0 < k + 1 → ∑ i, c i + (k + 1) * d = N → (k + 1) * d ≤ N ∧ d ≤ N / (k + 1) := by
  intro n c k d N hc hk hsum
  have hnn : 0 ≤ ∑ i, c i := Finset.sum_nonneg fun i _ => hc i
  constructor
  · linarith
  · rw [le_div_iff₀ hk]
    have hcomm : d * (k + 1) = (k + 1) * d := mul_comm _ _
    linarith


theorem Conjectures.MolsTen.CrdtVectorClockMergeBound : ∀ (n : ℕ) (a b c : Fin n → ℕ), (∀ i, a i ≤ c i) → (∀ i, b i ≤ c i) → ∑ i, max (a i) (b i) ≤ ∑ i, c i ∧ ∑ i, max (a i) (b i) = ∑ i, max (b i) (a i) ∧ ∀ i, max (a i) (max (a i) (b i)) = max (a i) (b i) := by
  intro n a b c ha hb
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.sum_le_sum fun i _ => max_le (ha i) (hb i)
  · exact Finset.sum_congr rfl fun i _ => max_comm _ _
  · intro i
    omega


theorem Conjectures.MolsTen.CountMinSketchMinEstimatorBound : ∀ (n : ℕ) (e : Fin n → ℝ), 0 < n → ∃ i, e i ≤ (∑ j, e j) / (n : ℝ) := by
  intro n e hn
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ e
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨i, ?_⟩
  have hsum : (n : ℝ) * e i ≤ ∑ j, e j := by
    calc (n : ℝ) * e i = ∑ _j : Fin n, e i := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ ∑ j, e j :=
          Finset.sum_le_sum fun j _ => hi j (Finset.mem_univ j)
  rw [le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < (n : ℝ))]
  have hcomm : e i * (n : ℝ) = (n : ℝ) * e i := mul_comm _ _
  linarith
