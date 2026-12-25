import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15

set_option maxErrors 300
open Conjectures.Bsd.MegaC14C15
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.TowerUnified

#print Coh.Place.shift
#print Coh.r
#print Coh.d
#print Coh.Line
#check @Coh.Bundle.mul
#check @Coh.Over.mul
#check @Coh.Over.one
#print Pen.row
#print Pen.col
#check @Sheet.Arr.src_copair
#check @Sheet.Arr.tgt_copair
example {C : Sheet} (f g : C.Arr) : (f.copair g).src = Sheet.Ob.plus f.src g.src := rfl
example {C : Sheet} (f g : C.Arr) (h : f.tgt = g.tgt) : (f.copair g).tgt = f.tgt := by
  unfold Sheet.Arr.copair
  sorry
#print Conjectures.Bsd.SeedEcTower.HMat
#check @Conjectures.Bsd.SeedEcTower.HMat.quad
#print Conjectures.Bsd.SeedEcTower.HMat.quad
#print Conjectures.Bsd.SeedEcTower.QMat.sq
#print Conjectures.Bsd.SeedEcTower.QMat.Ray
#print Conjectures.Bsd.SeedEcTower.QMat.On
#check @Conjectures.Bsd.SeedEcTower.HMat.Graded
#print Conjectures.Bsd.SeedEcTower.HMat.Graded
example (A B : Conjectures.Bsd.SeedEcTower.HMat ℕ) : A + B = B + A := add_comm A B
example (A : Conjectures.Bsd.SeedEcTower.HMat ℕ) (q r : ℚ) : (q + r) • A = q • A + r • A := add_smul q r A
example (A B : Conjectures.Bsd.SeedEcTower.HMat ℕ) : A ≤ B ↔ 0 ≤ B - A := by sorry
#check @Conjectures.Bsd.SeedEcTower.HMat.le_def
#print Conjectures.Bsd.SeedEcTower.Color.coeff
#check @Sheet.Map.PP.map
#check @Sheet.Map.Total.all
#check @Coh.η
example {W : Coh} : W.η.Total := inferInstance
example {W : Coh} [Coh.Coords W] : W.Strict := inferInstance
example {W : Coh} [Coh.Coords W] : W.Here := inferInstance
example {W : Coh} [Coh.Coords W] : Coh.Zonal W := inferInstance
example {W : Coh} [Coh.Coords W] : W.C.Linear KB := inferInstance
#check @Mix.Laws.ex
#check @Mix.Laws.dom
#check @Mix.Laws.supp
#check @Mix.Laws.bundle
#check @Mix.Action.integral
#check @Mix.Core.mult_baseMult
#check @Mix.Transfer.im_le
#check @Mix.Energy.semi
