import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

set_option maxErrors 200
open Conjectures.Bsd

#print SeedC03.HMat.On
#print SeedC03.HMat.EntriesIn
#print SeedC03.QMat.On
#print SeedC03.QMat.Cols
#print SeedC03.QMat.EntriesIn
#print SeedC03.HMat.Step
#print SeedC03.HMat.diagonal
#print SeedC03.QRow.sq
#print SeedC03.QMat.unitRow
#print SeedC04.WallDom.axes
#print SeedC04.WallDom.MarkClosed
#print SeedC04.WallDom.MarkSteps
#check @SeedC03.HMat.ext_apply
#check @SeedC03.QMat.sq_eq_zero
#check @SeedC03.HMat.nonneg
example (s : Finset ℕ) : (SeedC04.WallDom.rat s).Valid 0 := by
  constructor
  · intro i j hi hj
    simp
  · intro i j
    simp
