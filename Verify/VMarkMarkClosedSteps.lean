import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

set_option maxErrors 200
open Conjectures.Bsd

namespace VMarkAux

theorem valid_zero (s : Finset ℕ) : (SeedC04.WallDom.rat s).Valid 0 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j h
    simp at h
  · intro i j h
    simp at h
  · intro i j
    simp [SeedC04.WallDom.rat, SeedC04.WallDom.axes, SeedC04.WallDom.field]

theorem valid_add (s : Finset ℕ) {A B : SeedC03.HMat ℕ}
    (hA : (SeedC04.WallDom.rat s).Valid A) (hB : (SeedC04.WallDom.rat s).Valid B) :
    (SeedC04.WallDom.rat s).Valid (A + B) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j h
    by_contra hi
    have h1 : A.mat.toMatrix i j = 0 := by
      by_contra hc; exact hi (hA.1.1 hc)
    have h2 : B.mat.toMatrix i j = 0 := by
      by_contra hc; exact hi (hB.1.1 hc)
    apply h
    show A.mat.toMatrix i j + B.mat.toMatrix i j = 0
    rw [h1, h2, add_zero]
  · intro i j h
    by_contra hj
    have h1 : A.mat.toMatrix i j = 0 := by
      by_contra hc; exact hj (hA.1.2 hc)
    have h2 : B.mat.toMatrix i j = 0 := by
      by_contra hc; exact hj (hB.1.2 hc)
    apply h
    show A.mat.toMatrix i j + B.mat.toMatrix i j = 0
    rw [h1, h2, add_zero]
  · intro i j
    have h1 := hA.2 i j
    have h2 := hB.2 i j
    show A.mat.toMatrix i j + B.mat.toMatrix i j ∈ _
    exact add_mem h1 h2

end VMarkAux

theorem Conjectures.Bsd.ClosureVmarkMarkClosedSteps :
    ∀ s : Finset ℕ, (Conjectures.Bsd.SeedC04.WallDom.axes s false).MarkClosed
        (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid ∧
      (Conjectures.Bsd.SeedC04.WallDom.axes s false).MarkSteps
        (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid := by
  intro s
  constructor
  · exact ⟨VMarkAux.valid_zero s, fun h1 h2 => VMarkAux.valid_add s h1 h2,
      fun h1 h2 => VMarkAux.valid_add s h1 h2⟩
  · intro H hH hstep hHne
    obtain ⟨c, u, q, hu, hq, rfl⟩ := hstep
    sorry
