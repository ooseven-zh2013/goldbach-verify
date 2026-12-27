import Mathlib
import Conjectures.Bsd.NonvanishingRational
import Conjectures.Bsd.ClosureLowShortBridge
import Conjectures.Bsd.ClosureRadcomIndependentOfShort

#check @AnalyticAt.eventually_eq_zero_or_eventually_ne_zero
#check @ENat.ne_top_iff_exists
#check @ChangePoints.hom
#check @ChangePoints.inj
#check @Conjectures.Bsd.NonvanishingRational
#check @Conjectures.Bsd.ClosureLowShortBridge

-- defeq probes
example (E : WeierstrassCurve.Affine ℚ) :
    (⟨E.a₁, E.a₂, E.a₃, E.a₄, E.a₆⟩ : WeierstrassCurve ℚ).toAffine = E := rfl

example (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    (⟨E.a₁, E.a₂, E.a₃, E.a₄, E.a₆⟩ : WeierstrassCurve ℚ).IsElliptic := inferInstance

example (L : ℂ → ℂ) (h : Differentiable ℂ L)
    (he : ∀ᶠ z : ℂ in 𝓝[≠] (1 : ℂ), L z ≠ 0) :
    analyticOrderAt L 1 ≠ ⊤ := by
  intro htop
  rw [analyticOrderAt_eq_top_iff] at htop
  exact (he.and (htop.mono fun z hz => hz)).exists.elim
    fun z ⟨hz1, hz2⟩ => hz1 hz2
