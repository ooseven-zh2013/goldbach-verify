import Mathlib

theorem Conjectures.Bsd.PortIndependentOnehundredthirtysevenCoefficient : (by
  classical
  exact
    let localFactor : (E : WeierstrassCurve.Affine ℚ) → ℂ → Nat.Primes → ℂ :=
      fun E s p =>
        letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
        let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
        (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let IsLFunction : (E : WeierstrassCurve.Affine ℚ) → (ℂ → ℂ) → Prop :=
      fun E L => Differentiable ℂ L ∧
        ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      ∀ m : ℕ, (m : ℕ∞) ≤ analyticOrderAt L 1 →
        ∃ P : Fin m → E.Point,
          ∀ v : Fin m → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0) →
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      ((137 : ℕ) : ℕ∞) ≤ analyticOrderAt L 1 →
        ∃ P : Fin 137 → E.Point,
          (∀ v : Fin 137 → ℤ, (∑ i, v i • P i) = 0 → ∀ i : Fin 137, v i = 0) ∧
          (∀ i : Fin 137, P i ≠ 0) ∧
          (∀ (i : Fin 137) (n : ℤ), IsOfFinAddOrder (n • P i) → n = 0) ∧
          (∀ v : Fin 137 → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0))) := by
  intro localFactor IsLFunction h E instE L hL hm
  obtain ⟨P, hP⟩ := h E L hL 137 hm
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro v hv i
    have hv0 := hP v (by rw [hv]; exact ⟨1, by norm_num, by simp [Function.IsPeriodicPt, Function.IsFixedPt]⟩)
    rw [hv0]
    rfl
  · intro i hi
    have hsum : (∑ j, (Pi.single i (1 : ℤ) : Fin 137 → ℤ) j • P j) = 0 := by
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · simp
    have hv := hP (Pi.single i (1 : ℤ) : Fin 137 → ℤ) (by rw [hsum]; exact ⟨1, by norm_num, by simp [Function.IsPeriodicPt, Function.IsFixedPt]⟩)
    have hi1 := congrFun hv i
    simp at hi1
  · intro i n hn
    have hsum : (∑ j, (Pi.single i n : Fin 137 → ℤ) j • P j) = n • P i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · simp
    have hv := hP (Pi.single i n : Fin 137 → ℤ) (by rw [hsum]; exact hn)
    have hi1 := congrFun hv i
    simpa using hi1
  · intro v hv
    exact hP v hv
