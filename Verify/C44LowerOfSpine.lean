import Mathlib
import Conjectures.Bsd.NonvanishingRational
import Conjectures.Bsd.ClosureLowShortBridge
import Conjectures.Bsd.ClosureRadcomIndependentOfShort

/-- Conditional assembly: the spine lower-short statement alone (no
arithmetic upper bound) implies both the independent-points and the
cardinal rank-lower rational statements. The finite analytic order,
previously extracted from an upper-bound hypothesis, instead comes
from nonvanishing of the Euler product on `Re s > 3/2`. Point
transport adapts the canonical `ClosureRadcomIndependentOfShort`
argument (Apache-2.0, openai/math). -/
theorem Conjectures.Bsd.PortLowerOfSpine : (by
  classical
  exact
    let IsLFunctionW : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop :=
      fun E L => Differentiable ℂ L ∧
        ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun p : Nat.Primes =>
          (letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
           ((E.baseChange (Padic p)).localPolynomial (PadicInt p)).eval₂
             (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹) (L s)
    let IsLFunctionA : (E : WeierstrassCurve.Affine ℚ) → (ℂ → ℂ) → Prop :=
      fun E L => Differentiable ℂ L ∧
        ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun p : Nat.Primes =>
          (letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
           ((E.baseChange (Padic (p : ℕ))).localPolynomial
             (PadicInt (p : ℕ))).eval₂
             (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹) (L s)
    (∀ (a b : ℤ), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → ∀ (k : ℕ), 0 < k →
      (∃ (E : WeierstrassCurve ℚ), E.IsElliptic ∧
        ∃ u : WeierstrassCurve.VariableChange ℚ,
          u • E = WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ)
            (Int.castRingHom ℚ) ∧
        ∃ L : ℂ → ℂ, IsLFunctionW E L ∧ analyticOrderAt L 1 = (k : ℕ∞)) →
      ∃ P : Fin k → (WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ :
          WeierstrassCurve ℤ) (Int.castRingHom ℚ)).toAffine.Point,
        ∀ v : Fin k → ℤ, (∑ i, v i • P i) = 0 → v = 0) →
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
        IsLFunctionA E L → ∀ m : ℕ, (m : ℕ∞) ≤ analyticOrderAt L 1 →
        ∃ P : Fin m → E.Point,
          ∀ v : Fin m → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0) ∧
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
        IsLFunctionA E L → ∀ m : ℕ, (m : ℕ∞) ≤ analyticOrderAt L 1 →
        (m : Cardinal) ≤ Module.rank ℤ E.Point)) := by
  intro IsLFunctionW IsLFunctionA spine
  have finiteOrder : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
      (L : ℂ → ℂ), IsLFunctionA E L →
      ∃ k : ℕ, analyticOrderAt L 1 = (k : ℕ∞) := by
    intro E _ L hL
    have hne : L 2 ≠ 0 :=
      Conjectures.Bsd.NonvanishingRational E L hL 2 (by norm_num)
    have hdiff : Differentiable ℂ L := hL.1
    have htop : analyticOrderAt L 1 ≠ ⊤ := by
      rcases (hdiff.analyticAt (1 : ℂ)).eventually_eq_zero_or_eventually_ne_zero
        with he | he
      · exfalso
        have ha : AnalyticOnNhd ℂ L Set.univ :=
          fun z _ => hdiff.analyticAt z
        have e : L = fun _ => (0 : ℂ) :=
          ha.eq_of_eventuallyEq analyticOnNhd_const (z₀ := (1 : ℂ)) he
        exact hne (congrFun e 2)
      · intro htop
        rw [analyticOrderAt_eq_top_iff] at htop
        obtain ⟨z, hz1, hz2⟩ := (he.and htop).exists
        exact hz1 hz2
    exact ENat.ne_top_iff_exists.mp htop
  have indep : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
      IsLFunctionA E L → ∀ m : ℕ, (m : ℕ∞) ≤ analyticOrderAt L 1 →
      ∃ P : Fin m → E.Point,
        ∀ v : Fin m → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0 := by
    intro E hE L hL m hm
    by_cases m0 : m = 0
    · subst m
      exact ⟨0, fun _ _ => Subsingleton.elim _ _⟩
    obtain ⟨k, hk⟩ := finiteOrder E L hL
    rw [hk, ENat.natCast_le_natCast] at hm
    set Ew : WeierstrassCurve ℚ := ⟨E.a₁, E.a₂, E.a₃, E.a₄, E.a₆⟩ with hEw_def
    have hEw : Ew.IsElliptic := hE
    obtain ⟨a, b, hab, c, hc⟩ :=
      Conjectures.Bsd.ClosureLowShortBridge.1 Ew hEw
    have hLW : IsLFunctionW Ew L := hL
    obtain ⟨P, ind⟩ := spine a b hab k
      (lt_of_lt_of_le (Nat.pos_of_ne_zero m0) hm)
      ⟨Ew, hEw, c, hc, L, hLW, hk⟩
    rw [← hc] at P ind
    have hp : LinearIndependent ℤ P := Fintype.linearIndependent_iff.mpr
      fun g hg i => congrFun (ind g hg) i
    have hq := (hp.comp _ (Fin.castLE_injective hm)).map'
      (ChangePoints.hom Ew c).toIntLinearMap
      (LinearMap.ker_eq_bot.mpr (ChangePoints.inj Ew c))
    refine ⟨(ChangePoints.hom Ew c).toIntLinearMap ∘ (P ∘ Fin.castLE hm),
      fun v hv => ?_⟩
    obtain ⟨n, hn, hz⟩ := hv.exists_nsmul_eq_zero
    have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    funext i
    apply (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hq
      (fun j => (n : ℤ) * v j) ?_ i)).resolve_left hn'
    rw [← Nat.cast_smul_eq_nsmul ℤ, Finset.smul_sum] at hz
    simpa only [mul_smul] using hz
  refine ⟨indep, fun E hE L hL m hm => ?_⟩
  obtain ⟨P, hP⟩ := indep E hE L hL m hm
  have hi : LinearIndependent ℤ P := Fintype.linearIndependent_iff.mpr (by
    intro v hv i
    exact congrFun (hP v (by rw [hv]; simp)) i)
  simpa using hi.cardinal_le_rank
