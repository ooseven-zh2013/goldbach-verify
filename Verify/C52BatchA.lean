import Mathlib

theorem Conjectures.Bsd.PortExistenceOrderOfLfunctionNumberField : (by
  classical
  exact
    (∀ (K : Type) [Field K] [NumberField K],
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic],
      ∃ L : ℂ → ℂ, Meromorphic L ∧
        (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s)) →
    (∀ (K : Type) [Field K] [NumberField K],
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic],
      ∀ L : ℂ → ℂ, Meromorphic L →
        (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) →
        meromorphicOrderAt L 1 = Module.finrank ℤ E.Point) →
    (∀ (K : Type) [Field K] [NumberField K],
      ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic],
        ∃ L : ℂ → ℂ, Meromorphic L ∧
          (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
          meromorphicOrderAt L 1 = Module.finrank ℤ E.Point)) := by
  intro hL hO K hF hNF E hE
  haveI := hF
  haveI := hNF
  haveI := hE
  obtain ⟨L, hM, hA⟩ := hL K E
  exact ⟨L, hM, hA, hO K E L hM hA⟩

theorem Conjectures.Bsd.PortRankSaturationOfLowerCoreRational : (by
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
    let pointRank : WeierstrassCurve.Affine ℚ → Cardinal.{0} :=
      fun E => Module.rank ℤ E.Point;
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      ∀ m : ℕ, (m : ℕ∞) ≤ analyticOrderAt L 1 → (m : Cardinal) ≤ pointRank E) →
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      ∀ m : ℕ, (m : ℕ∞) ≤ analyticOrderAt L 1 →
        ∃ P : Fin m → E.Point,
          ∀ v : Fin m → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0) →
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      ∀ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) → pointRank E ≤ (a : Cardinal)) →
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      ∀ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) →
        pointRank E = (a : Cardinal) ∧
        ∃ P : Fin a → E.Point,
          ∀ v : Fin a → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0)) := by
  intro localFactor IsLFunction pointRank hLower hInd hCore E hE L hL a ha
  have h1 : (a : Cardinal) ≤ pointRank E := hLower E L hL a (le_of_eq ha.symm)
  have h2 : pointRank E ≤ (a : Cardinal) := hCore E L hL a ha
  obtain ⟨P, hP⟩ := hInd E L hL a (le_of_eq ha.symm)
  exact ⟨le_antisymm h2 h1, P, hP⟩
