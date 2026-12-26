import Mathlib


theorem Conjectures.MolsTen.ControlVariateVarianceIdentity : ∀ (vx vy cov c : ℝ), 0 < vy → vx - 2 * c * cov + c ^ 2 * vy = (vx - cov ^ 2 / vy) + vy * (c - cov / vy) ^ 2 ∧ vx - cov ^ 2 / vy ≤ vx - 2 * c * cov + c ^ 2 * vy := by
  intro vx vy cov c hvy
  have hid : vx - 2 * c * cov + c ^ 2 * vy
      = (vx - cov ^ 2 / vy) + vy * (c - cov / vy) ^ 2 := by
    field_simp
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have h := mul_nonneg (le_of_lt hvy) (sq_nonneg (c - cov / vy))
  linarith


theorem Conjectures.MolsTen.CuckooHashingMaxLoadCountingBound : ∀ (n : ℕ) (d : Fin n → ℕ), 0 < n → ∃ i, (∀ j, d j ≤ d i) ∧ ∑ j, d j ≤ n * d i := by
  intro n d hn
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ d
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨i, fun j => hi j (Finset.mem_univ j), ?_⟩
  calc ∑ j, d j ≤ ∑ _j : Fin n, d i :=
        Finset.sum_le_sum fun j _ => hi j (Finset.mem_univ j)
    _ = n * d i := by simp


theorem Conjectures.MolsTen.LanczosOrthogonalityCertificate : ∀ (n : ℕ) (u v : Fin n → ℝ) (a b : ℝ), ∑ i, u i * v i = 0 → ∑ i, (a * u i + b * v i) ^ 2 = a ^ 2 * ∑ i, (u i) ^ 2 + b ^ 2 * ∑ i, (v i) ^ 2 ∧ ∑ i, u i * (a * u i + b * v i) = a * ∑ i, (u i) ^ 2 := by
  intro n u v a b horth
  constructor
  · calc ∑ i, (a * u i + b * v i) ^ 2
        = ∑ i, ((a ^ 2 * (u i) ^ 2 + b ^ 2 * (v i) ^ 2)
            + (2 * a * b) * (u i * v i)) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = a ^ 2 * ∑ i, (u i) ^ 2 + b ^ 2 * ∑ i, (v i) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, horth]
          ring
  · calc ∑ i, u i * (a * u i + b * v i)
        = ∑ i, (a * (u i) ^ 2 + b * (u i * v i)) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = a * ∑ i, (u i) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, horth]
          ring


theorem Conjectures.MolsTen.TrustRegionCauchyDecreaseBound : ∀ (G B t Δ : ℝ), 0 ≤ G → 0 ≤ B → 0 ≤ t → t ≤ Δ → B * Δ ≤ G → t * G / 2 ≤ t * G - t ^ 2 * B / 2 ∧ t * G - t ^ 2 * B / 2 ≤ t * G := by
  intro G B t Δ hG hB ht htΔ hBD
  have htB : t * B ≤ G := by
    have h1 : t * B ≤ Δ * B := mul_le_mul_of_nonneg_right htΔ hB
    have h2 : Δ * B = B * Δ := by ring
    linarith
  have h1 : t ^ 2 * B ≤ t * G := by
    have h := mul_le_mul_of_nonneg_left htB ht
    have heq : t ^ 2 * B = t * (t * B) := by ring
    linarith
  have h2 : 0 ≤ t ^ 2 * B := mul_nonneg (pow_nonneg ht 2) hB
  constructor <;> linarith


theorem Conjectures.MolsTen.BranchAndBoundNodeCountingBound : ∀ (d : ℕ) (nodes : ℕ → ℕ), (∀ i, nodes i ≤ 2 ^ i) → ∑ i ∈ Finset.range d, nodes i ≤ 2 ^ d - 1 := by
  intro d nodes h
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Finset.sum_range_succ]
      have h1 := h d
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by
        rw [pow_succ]
        ring
      omega


theorem Conjectures.MolsTen.AStarHeuristicConsistencyBound : ∀ (n : ℕ) (g h c : ℕ → ℝ), (∀ i, g (i + 1) = g i + c i) → (∀ i, h i ≤ c i + h (i + 1)) → (∀ i, g i + h i ≤ g (i + 1) + h (i + 1)) ∧ h 0 ≤ ∑ i ∈ Finset.range n, c i + h n := by
  intro n g h c hg hh
  refine ⟨fun i => by rw [hg i]; have := hh i; linarith, ?_⟩
  have key : ∀ k, h 0 ≤ ∑ i ∈ Finset.range k, c i + h k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ]
        have := hh k
        linarith
  exact key n
