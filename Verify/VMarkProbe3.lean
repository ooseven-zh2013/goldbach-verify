import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

set_option maxErrors 200
open Conjectures.Bsd

#print SeedC03.QMat.sq
#print SeedC03.QMat.Rows
#print SeedC03.HMat
#print SeedC03.QMat
#print SeedC03.QMat.single
#print SeedC03.HMat.mat
#check @SeedC03.HMat.ext_apply
example (s : Finset ℕ) : (SeedC04.WallDom.rat s).Valid 0 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro i j h <;> simp_all
example (s : Finset ℕ) {A B : SeedC03.HMat ℕ}
    (hA : (SeedC04.WallDom.rat s).Valid A) (hB : (SeedC04.WallDom.rat s).Valid B) :
    (SeedC04.WallDom.rat s).Valid (A + B) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j h
    have := hA.1.1 h
    have := hB.1.1 h
    simp_all [SeedC03.HMat.mat]
  · intro i j h
    have := hA.1.2 h
    have := hB.1.2 h
    simp_all [SeedC03.HMat.mat]
  · intro i j
    have := hA.2 i j
    have := hB.2 i j
    simp_all [SeedC03.HMat.mat]
