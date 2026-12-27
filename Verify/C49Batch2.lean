import Mathlib

theorem Conjectures.Bsd.PortRadialOfErArithmeticRoot : (by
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
let IsC : WeierstrassCurve ℚ → (ℂ → ℂ) → (ℂ → ℂ) → Prop := fun E L Λ =>
  IsL E L ∧ Differentiable ℂ Λ ∧
  (∃ N : ℕ, 0 < N ∧ ∀ s : ℂ, 0 < s.re →
    Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s) ∧
  (∃ w : ℂ, (w = 1 ∨ w = -1) ∧ ∀ s : ℂ, Λ (2 - s) = w * Λ s)
let RankBound : WeierstrassCurve ℚ → Prop := fun E =>
  ∀ L : ℂ → ℂ, IsL E L → ∃ a : ℕ, analyticOrderAt L 1 = a ∧ (Module.rank ℤ E.toAffine.Point) ≤ a
let EllipticRH : WeierstrassCurve ℚ → Prop := fun E =>
  ∀ L Λ : ℂ → ℂ, IsC E L Λ → ∀ s : ℂ, Λ s = 0 → s.re = 1
let Radial : WeierstrassCurve ℚ → Prop := fun E =>
  ∃ L : ℂ → ℂ, Euler E L ∧
    (∀ s : ℂ, 1 < s.re → DifferentiableAt ℂ L s ∧ L s ≠ 0) ∧
    ∀ r : ℕ, (r : Cardinal) ≤ (Module.rank ℤ E.toAffine.Point) →
      ∀ c : ℝ, c < r → ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        c < x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re
let Arithmetic : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic → RankBound E ∧ EllipticRH E ∧ Radial E;
    (Arithmetic) →
    (∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ L : ℂ → ℂ, IsL E L →
    ∀ r : ℕ, 0 < r → (r : Cardinal) ≤ Module.rank ℤ E.toAffine.Point →
     ∀ᶠ x : ℝ in (nhdsWithin (0 : ℝ) (Set.Ioi 0)), (r:ℝ) - 1/2 < (fun x : ℝ => x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re) x)) := by
  intro lf IsL Euler IsC RankBound EllipticRH Radial Arithmetic h E hE L hL r _hrpos hrrank
  obtain ⟨-, -, hRad⟩ := h E hE
  obtain ⟨L0, hEuler, hdiff0, hrad⟩ := hRad
  have hopen : IsOpen {z : ℂ | 1 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hanL : AnalyticOnNhd ℂ L {z : ℂ | 1 < z.re} :=
    hL.1.differentiableOn.analyticOnNhd hopen
  have hdiffOn0 : DifferentiableOn ℂ L0 {z : ℂ | 1 < z.re} :=
    fun z hz => (hdiff0 z hz).1.differentiableWithinAt
  have hanL0 : AnalyticOnNhd ℂ L0 {z : ℂ | 1 < z.re} :=
    hdiffOn0.analyticOnNhd hopen
  have hev : L =ᶠ[nhds (2 : ℂ)] L0 := by
    have hmem : {z : ℂ | 3 / 2 < z.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hmem] with z hz
    exact (hL.2 z hz).unique (hEuler z hz)
  have hEq : Set.EqOn L L0 {z : ℂ | 1 < z.re} :=
    hanL.eqOn_of_preconnected_of_eventuallyEq hanL0
      ((convex_Ioi (1 : ℝ)).linear_preimage Complex.reLm).isPreconnected
      (by norm_num) hev
  have hderiv : ∀ x : ℝ, 0 < x →
      deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ)) =
        deriv L0 (1 + (x : ℂ)) / L0 (1 + (x : ℂ)) := by
    intro x hx
    have hmem : (1 + (x : ℂ)) ∈ {z : ℂ | 1 < z.re} := by
      have hre : (1 + (x : ℂ)).re = 1 + x := by simp
      simp only [Set.mem_setOf_eq]
      rw [hre]
      linarith
    have hev' : L =ᶠ[nhds (1 + (x : ℂ))] L0 := by
      filter_upwards [hopen.eventually_mem hmem] with z hz
      exact hEq hz
    rw [hev'.deriv_eq, hEq hmem]
  have hbound := hrad r hrrank ((r : ℝ) - 1 / 2) (by linarith)
  exact (hbound.and self_mem_nhdsWithin).mono fun x ⟨hx, hxpos⟩ => by
    show (r : ℝ) - 1 / 2 < x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re
    rw [hderiv x hxpos]
    exact hx
