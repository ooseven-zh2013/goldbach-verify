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

