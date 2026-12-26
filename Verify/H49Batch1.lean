import Mathlib


theorem Conjectures.MolsTen.SunflowerPetalCountingIdentity : ∀ (n m : ℕ) (C : Finset (Fin m)) (P : Fin n → Finset (Fin m)), (∀ i, Disjoint C (P i)) → (∀ i j, i ≠ j → Disjoint (P i) (P j)) → (C ∪ Finset.biUnion Finset.univ P).card = C.card + ∑ i, (P i).card := by
  intro n m C P hC hP
  have hdisj : Disjoint C (Finset.biUnion Finset.univ P) := by
    rw [Finset.disjoint_biUnion_right]
    intro i _
    exact hC i
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_biUnion]
  intro i _ j _ hij
  exact hP i j hij


theorem Conjectures.MolsTen.PrueferLeafCountingBound : ∀ (n : ℕ) (c : Fin n → ℕ), 2 ≤ n → ∑ i, c i = n - 2 → 2 ≤ (Finset.univ.filter (fun i => c i = 0)).card ∧ ∑ i, (1 + c i) = 2 * n - 2 := by
  intro n c hn hsum
  have hdeg : ∑ i, (1 + c i) = 2 * n - 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, hsum]
    omega
  refine ⟨?_, hdeg⟩
  have hnonzero : (Finset.univ.filter (fun i => ¬ c i = 0)).card
      ≤ ∑ i, c i := by
    calc (Finset.univ.filter (fun i => ¬ c i = 0)).card
        = ∑ _i ∈ Finset.univ.filter (fun i => ¬ c i = 0), 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ c i = 0), c i := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' : ¬ c i = 0 := (Finset.mem_filter.mp hi).2
          omega
      _ ≤ ∑ i, c i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i _ _ => Nat.zero_le _
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (p := fun i => c i = 0)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  omega


theorem Conjectures.MolsTen.ShapleyEfficiencyAveragingIdentity : ∀ (m n : ℕ) (v : Fin m → ℕ → ℝ) (A B : ℝ), (∀ k, v k 0 = A) → (∀ k, v k n = B) → ∑ k, ∑ i ∈ Finset.range n, (v k (i + 1) - v k i) = (m : ℝ) * (B - A) := by
  intro m n v A B hA hB
  calc ∑ k, ∑ i ∈ Finset.range n, (v k (i + 1) - v k i)
      = ∑ _k : Fin m, (B - A) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_range_sub (fun i => v k i) n, hB k, hA k]
    _ = (m : ℝ) * (B - A) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]


theorem Conjectures.MolsTen.FosterLyapunovDriftBound : ∀ (n : ℕ) (V s : ℕ → ℝ) (eps b : ℝ), (∀ i, 0 ≤ V i) → (∀ i, V (i + 1) - V i ≤ -eps + b * s i) → (n : ℝ) * eps ≤ V 0 + b * ∑ i ∈ Finset.range n, s i := by
  intro n V s eps b hV hdrift
  have hsum : ∑ i ∈ Finset.range n, (V (i + 1) - V i)
      ≤ ∑ i ∈ Finset.range n, (-eps + b * s i) :=
    Finset.sum_le_sum fun i _ => hdrift i
  rw [Finset.sum_range_sub (fun i => V i) n] at hsum
  have hrhs : ∑ i ∈ Finset.range n, (-eps + b * s i)
      = -(n : ℝ) * eps + b * ∑ i ∈ Finset.range n, s i := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hrhs] at hsum
  have hVn := hV n
  linarith


theorem Conjectures.MolsTen.ParticleFilterEffectiveSampleSizeBound : ∀ (n : ℕ) (w : Fin n → ℝ), 0 < n → (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → 1 ≤ (n : ℝ) * ∑ i, (w i) ^ 2 ∧ ∑ i, (w i) ^ 2 ≤ 1 := by
  intro n w hn hw0 hw
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) w
  have h1 : 1 ≤ (n : ℝ) * ∑ i, (w i) ^ 2 := by
    simpa [hw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hcs
  refine ⟨h1, ?_⟩
  calc ∑ i, (w i) ^ 2 ≤ ∑ i, w i := by
        apply Finset.sum_le_sum
        intro i _
        have hle : w i ≤ 1 := by
          have h := Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)
          rw [hw] at h
          exact h
        nlinarith [mul_nonneg (hw0 i) (sub_nonneg.mpr hle)]
    _ = 1 := hw


theorem Conjectures.MolsTen.ConjugateGradientOrthogonalityCertificate : ∀ (n : ℕ) (r p : Fin n → ℝ) (beta : ℝ), ∑ i, r i * p i = 0 → ∑ i, r i * (r i + beta * p i) = ∑ i, (r i) ^ 2 ∧ ∑ i, (r i + beta * p i) ^ 2 = ∑ i, (r i) ^ 2 + beta ^ 2 * ∑ i, (p i) ^ 2 := by
  intro n r p beta horth
  constructor
  · calc ∑ i, r i * (r i + beta * p i)
        = ∑ i, ((r i) ^ 2 + beta * (r i * p i)) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, (r i) ^ 2 + beta * ∑ i, r i * p i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = ∑ i, (r i) ^ 2 := by rw [horth, mul_zero, add_zero]
  · calc ∑ i, (r i + beta * p i) ^ 2
        = ∑ i, (((r i) ^ 2 + beta ^ 2 * (p i) ^ 2)
            + (2 * beta) * (r i * p i)) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i, (r i) ^ 2 + beta ^ 2 * ∑ i, (p i) ^ 2)
            + (2 * beta) * ∑ i, r i * p i := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum]
      _ = ∑ i, (r i) ^ 2 + beta ^ 2 * ∑ i, (p i) ^ 2 := by
          rw [horth, mul_zero, add_zero]
