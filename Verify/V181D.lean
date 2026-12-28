import Mathlib

theorem Conjectures.Bsd.PortStripDeficitOnehundredtwentythreeOnehundredtwentyfourth : (by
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
    (∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ L : ℂ → ℂ, IsL E L →
      ∀ s : ℂ, 1 < s.re → s.re ≤ 3 / 2 → L s ≠ 0) →
    (∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ L : ℂ → ℂ, IsL E L →
      ∀ r : ℕ, 0 < r → ((r : ℕ) : Cardinal) ≤ Module.rank ℤ E.toAffine.Point →
        ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          (r : ℝ) - 1 / 2 < x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re) →
    (∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ L : ℂ → ℂ, IsL E L →
      ((123 : ℕ) : Cardinal) ≤ Module.rank ℤ E.toAffine.Point →
      (∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (245 / 2 : ℝ) < x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re) ∧
      L ((109 / 108 : ℝ) : ℂ) ≠ 0 ∧ L ((108 / 107 : ℝ) : ℂ) ≠ 0 ∧
      L ((107 / 106 : ℝ) : ℂ) ≠ 0)) := by
  intro lf IsL Euler hstrip hdef E hE L hL hrank
  have hev := hdef E hE L hL 123 (by norm_num) hrank
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hev] with x hx
    linarith [hx]
  · exact hstrip E hE L hL ((109 / 108 : ℝ) : ℂ) (by
      simp only [Complex.ofReal_re]
      norm_num) (by
      simp only [Complex.ofReal_re]
      norm_num)
  · exact hstrip E hE L hL ((108 / 107 : ℝ) : ℂ) (by
      simp only [Complex.ofReal_re]
      norm_num) (by
      simp only [Complex.ofReal_re]
      norm_num)
  · exact hstrip E hE L hL ((107 / 106 : ℝ) : ℂ) (by
      simp only [Complex.ofReal_re]
      norm_num) (by
      simp only [Complex.ofReal_re]
      norm_num)
