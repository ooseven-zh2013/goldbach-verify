import Mathlib

theorem Conjectures.Bsd.PortRadcomTwohundredseventyeightCoefficient : (by
  classical
  exact
    let lf : WeierstrassCurve ℚ → ℂ → Nat.Primes → ℂ := fun E s p =>
      letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
      let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
      (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let IsL : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
    let Euler : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
    (∀ (a b : ℤ), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → ∀ (k : ℕ), 0 < k →
      (∃ (E : WeierstrassCurve ℚ), E.IsElliptic ∧
        ∃ u : WeierstrassCurve.VariableChange ℚ,
          u • E = WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ)
            (Int.castRingHom ℚ) ∧
          ∃ L : ℂ → ℂ, IsL E L ∧ analyticOrderAt L 1 = (k : ℕ∞)) →
      ∃ P : Fin k → (WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ)
          (Int.castRingHom ℚ)).toAffine.Point,
        ∀ v : Fin k → ℤ, (∑ i, v i • P i) = 0 → v = 0) →
    (∀ (a b : ℤ), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      (∃ (E : WeierstrassCurve ℚ), E.IsElliptic ∧
        ∃ u : WeierstrassCurve.VariableChange ℚ,
          u • E = WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ)
            (Int.castRingHom ℚ) ∧
          ∃ L : ℂ → ℂ, IsL E L ∧ analyticOrderAt L 1 = ((278 : ℕ) : ℕ∞)) →
      ∃ P : Fin 278 → (WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ)
          (Int.castRingHom ℚ)).toAffine.Point,
        (∀ i : Fin 278, P i ≠ 0) ∧
        (∀ (i : Fin 278) (n : ℤ), n • P i = 0 → n = 0) ∧
        (∀ v : Fin 278 → ℤ, (∑ i, v i • P i) = 0 → ∀ i : Fin 278, v i = 0) ∧
        Function.Injective (fun v : Fin 278 → ℤ => ∑ i, v i • P i))) := by
  intro lf IsL Euler h a b hab hex
  obtain ⟨P, hP⟩ := h a b hab 278 (by norm_num) hex
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hsum : (∑ j, (Pi.single i (1 : ℤ) : Fin 278 → ℤ) j • P j) = 0 := by
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · simp
    have hv := hP (Pi.single i (1 : ℤ) : Fin 278 → ℤ) hsum
    have hi1 := congrFun hv i
    simp at hi1
  · intro i n hn
    have hsum : (∑ j, (Pi.single i n : Fin 278 → ℤ) j • P j) = n • P i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · simp
    have hv := hP (Pi.single i n : Fin 278 → ℤ) (by rw [hsum]; exact hn)
    have hi1 := congrFun hv i
    simpa using hi1
  · intro v hv i
    have hv0 := hP v hv
    rw [hv0]
    rfl
  · intro v w hvw
    have hsub : (∑ i, (v i - w i) • P i) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, hvw, sub_self]
    have hv := hP (fun i => v i - w i) hsub
    funext i
    have hi1 := congrFun hv i
    simp only [Pi.zero_apply] at hi1
    exact sub_eq_zero.mp hi1
