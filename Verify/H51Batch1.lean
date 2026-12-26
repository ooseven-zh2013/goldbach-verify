import Mathlib

theorem Conjectures.MolsTen.RotaryEmbeddingNormPreservationIdentity : ∀ (x y u v c s : ℝ), c ^ 2 + s ^ 2 = 1 → (c * x - s * y) ^ 2 + (s * x + c * y) ^ 2 = x ^ 2 + y ^ 2 ∧ (c * x - s * y) * (c * u - s * v) + (s * x + c * y) * (s * u + c * v) = x * u + y * v := by
  intro x y u v c s h
  refine ⟨by linear_combination (x ^ 2 + y ^ 2) * h,
    by linear_combination (x * u + y * v) * h⟩

theorem Conjectures.MolsTen.StrassenMultiplicationIdentity : ∀ (a b c d e f g h : ℝ), (a + d) * (e + h) + d * (g - e) - (a + b) * h + (b - d) * (g + h) = a * e + b * g ∧ (a + d) * (e + h) - (c + d) * e + a * (f - h) + (c - a) * (e + f) = c * f + d * h ∧ a * (f - h) + (a + b) * h = a * f + b * h ∧ d * (g - e) + (c + d) * e = c * e + d * g := by
  intro a b c d e f g h
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem Conjectures.MolsTen.WolfeLineSearchCertificate : ∀ (f0 f c1 c2 α g gnew : ℝ), 0 < c1 → c1 < c2 → c2 < 1 → 0 < α → g < 0 → f ≤ f0 + c1 * α * g → c2 * g ≤ gnew → f < f0 ∧ -c1 * α * g ≤ f0 - f ∧ (1 - c2) * (-g) ≤ gnew - g := by
  intro f0 f c1 c2 α g gnew hc1 hc12 hc2 hα hg hdec hcurv
  have hprod : c1 * α * g < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hc1 hα) hg
  refine ⟨by linarith, by linarith, by linarith⟩

theorem Conjectures.MolsTen.InteriorPointDualityGapIdentity : ∀ (n : ℕ) (x s : Fin n → ℝ) (μ : ℝ), 0 < n → (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ s i) → (∀ i, x i * s i = μ) → ∑ i, x i * s i = (n : ℝ) * μ ∧ 0 ≤ μ ∧ (∑ i, x i * s i) / (n : ℝ) = μ := by
  intro n x s μ hn hx hs hμ
  have hsum : ∑ i, x i * s i = (n : ℝ) * μ := by
    rw [Finset.sum_congr rfl (fun i _ => hμ i), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hμ0 : 0 ≤ μ := by
    have h := mul_nonneg (hx ⟨0, hn⟩) (hs ⟨0, hn⟩)
    rw [hμ ⟨0, hn⟩] at h
    exact h
  refine ⟨hsum, hμ0, ?_⟩
  rw [hsum]
  exact mul_div_cancel_left₀ μ
    (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn))

theorem Conjectures.MolsTen.PolyakStepSizeDescentBound : ∀ (f fs Δ G η L : ℝ), Δ = f - fs → 0 ≤ Δ → 0 < G → η * G = Δ → 0 ≤ L → L * η ≤ 1 → f - η * G + (L / 2) * η ^ 2 * G ≤ fs + Δ / 2 ∧ 0 ≤ η := by
  intro f fs Δ G η L hΔ hΔ0 hG hη hL hLη
  have hη0 : 0 ≤ η := by
    by_contra h
    push_neg at h
    have := mul_neg_of_neg_of_pos h hG
    linarith
  have hterm : (L / 2) * η ^ 2 * G = (L * η) * Δ / 2 := by
    linear_combination (L * η / 2) * hη
  have hle : (L * η) * Δ / 2 ≤ Δ / 2 := by
    have h := mul_le_mul_of_nonneg_right hLη hΔ0
    linarith
  refine ⟨by linarith, hη0⟩

theorem Conjectures.MolsTen.SymplecticEulerModifiedEnergyIdentity : ∀ (x p h : ℝ), (x + h * (p - h * x)) ^ 2 + (p - h * x) ^ 2 - h * (x + h * (p - h * x)) * (p - h * x) = x ^ 2 + p ^ 2 - h * x * p ∧ (x + h * (p - h * x)) - h * (p - h * x) = x := by
  intro x p h
  exact ⟨by ring, by ring⟩
