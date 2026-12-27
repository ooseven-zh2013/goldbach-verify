import Mathlib

example : NumberField ℚ := inferInstance

example (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ)
    (hEq : ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) : True := trivial

theorem ProbeB2 : (by
  classical
  exact
    (∀ (K : Type) [Field K] [NumberField K],
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic],
      ∀ L : ℂ → ℂ, Meromorphic L →
        (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) →
        meromorphicOrderAt L 1 = Module.finrank ℤ E.Point) →
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      ∀ L : ℂ → ℂ, Meromorphic L →
        (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) →
        meromorphicOrderAt L 1 = Module.finrank ℤ E.Point)) := by
  intro h E hE L hM hEq
  exact @h ℚ _ _ E hE L hM hEq

theorem ProbeB3 : (by
  classical
  exact
    (∀ (K : Type) [Field K] [NumberField K],
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic],
      ∀ L : ℂ → ℂ, Meromorphic L →
        (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) →
        meromorphicOrderAt L 1 = Module.finrank ℤ E.Point) →
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      ∀ L : ℂ → ℂ, Meromorphic L →
        (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) →
        meromorphicOrderAt L 1 = Module.finrank ℤ E.Point)) := by
  intro h E hE L hM hEq
  haveI : NumberField ℚ := inferInstance
  haveI := hE
  exact h ℚ E L hM hEq
