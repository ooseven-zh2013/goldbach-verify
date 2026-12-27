import Mathlib

#check @HasProd.unique
#check @DifferentiableOn.analyticOnNhd
#check @AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
#check @Complex.reLm
#check @Convex.linear_preimage
#check @convex_Ioi
#check @Convex.isPreconnected

theorem Conjectures.Bsd.PortUpperOfErArithmeticRoot : (by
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
    (let localFactor : (E : WeierstrassCurve.Affine ℚ) → ℂ → Nat.Primes → ℂ :=
      fun E s p =>
        letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
        let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
        (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let IsLFunction : (E : WeierstrassCurve.Affine ℚ) → (ℂ → ℂ) → Prop :=
      fun E L => Differentiable ℂ L ∧
        ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)
    let pointRank : WeierstrassCurve.Affine ℚ → Cardinal.{0} :=
      fun E => Module.rank ℤ E.Point
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      (∀ s : ℂ, 3 / 2 < s.re → L s ≠ 0) ∧
      ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧ pointRank E ≤ (a : Cardinal))) := by
  intro lf IsL Euler IsC RankBound EllipticRH Radial Arithmetic h
    localFactor IsLFunction pointRank E hE L hL
  obtain ⟨hRB, -, hRad⟩ := h E hE
  have hL' : IsL E L := hL
  obtain ⟨a, ha, hrank⟩ := hRB L hL'
  obtain ⟨L0, hEuler, hdiff0, -⟩ := hRad
  refine ⟨?_, a, ha, ?_⟩
  · intro s hs
    rw [(hL'.2 s hs).unique (hEuler s hs)]
    exact (hdiff0 s (by linarith)).2
  · show Module.rank ℤ E.toAffine.Point ≤ (a : Cardinal)
    exact hrank

theorem Conjectures.Bsd.PortStripOfErArithmeticRoot : (by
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
    ∀ s : ℂ, 1 < s.re → s.re ≤ 3/2 → L s ≠ 0)) := by
  intro lf IsL Euler IsC RankBound EllipticRH Radial Arithmetic h E hE L hL s hs1 _hs2
  obtain ⟨-, -, hRad⟩ := h E hE
  obtain ⟨L0, hEuler, hdiff0, -⟩ := hRad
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
      ((convex_Ioi (1 : ℝ)).linear_preimage Complex.reLm).isPreconnected (by norm_num) hev
  rw [hEq hs1]
  exact (hdiff0 s hs1).2
