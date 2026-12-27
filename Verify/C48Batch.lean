import Mathlib

theorem Conjectures.Bsd.PortCoreOfUpper : (by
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
      fun E => Module.rank ℤ E.Point
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      (∀ s : ℂ, 3 / 2 < s.re → L s ≠ 0) ∧
      ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧ pointRank E ≤ (a : Cardinal)) →
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      ∀ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) → pointRank E ≤ (a : Cardinal))) := by
  intro lf IsL pr h E hE L hL a ha
  obtain ⟨-, a', ha', hr⟩ := h E L hL
  have haa : a' = a := by exact_mod_cast ha'.symm.trans ha
  subst haa
  exact hr

theorem Conjectures.Bsd.PortIndependentOfLower : (by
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
      fun E => Module.rank ℤ E.Point
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      ∀ m : ℕ, (m : ℕ∞) ≤ analyticOrderAt L 1 → (m : Cardinal) ≤ pointRank E) →
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      ∀ m : ℕ, (m : ℕ∞) ≤ analyticOrderAt L 1 →
        ∃ P : Fin m → E.Point,
          ∀ v : Fin m → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0)) := by
  intro lf IsL pr h E hE L hL m hm
  have hr : (m : Cardinal) ≤ Module.rank ℤ E.Point := h E L hL m hm
  obtain ⟨s, hs_card, hs⟩ := exists_finset_linearIndependent_of_le_rank hr
  have hcard : Fintype.card s = m := by simp [hs_card]
  let e := Fintype.equivFinOfCardEq hcard
  let P : Fin m → E.Point := fun i => ((e.symm i : s) : E.Point)
  have hP : LinearIndependent ℤ P := hs.comp e.symm e.symm.injective
  refine ⟨P, fun v hv => ?_⟩
  obtain ⟨n, hn, h0⟩ := hv.exists_nsmul_eq_zero
  have hsum : ∑ i, ((n : ℤ) * v i) • P i = 0 := by
    have h1 : (n : ℤ) • (∑ i, v i • P i) = 0 := by
      simpa using h0
    rw [Finset.smul_sum] at h1
    refine h1.trans_eq ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul]
  have hcoeff := (linearIndependent_iff'.mp hP) Finset.univ
    (fun i => (n : ℤ) * v i) (by simpa using hsum)
  funext i
  have hi := hcoeff i (Finset.mem_univ i)
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  exact (mul_eq_zero.mp hi).resolve_left hn'

