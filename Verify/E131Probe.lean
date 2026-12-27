import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Verify.E131SpineFixed

open Conjectures.Bsd

#check @RadcomMegaC04C06.PacketRFFull
#check @SpineP677.PacketRFFullFixed
#check @RadcomMegaC04C06.Coords
#check @RadcomMegaC07C08.Coords
#check @SeedC04.WallRep.IsRat
#print SeedC04.WallRep.IsRat
#print SeedC04.Box
example (A : SeedC03.HMat ℕ) (s : Finset ℕ) (v : SeedC03.QRow ℕ) :
    RadcomMegaC04C06.hmatSpan A s v = SpineP677.hmatSpanFixed A s v := rfl
example (B : SeedC04.Box) : B.nuLo = B.band.nuLo := rfl
example (B : SeedC04.Box) : B.nuHi = B.band.nuHi := rfl
example (B : SeedC04.Box) : B.ell = B.band.ell := rfl
example (A : SeedC03.HMat ℕ) (s : Finset ℕ) :
    (A.restr s).detP = SpineP677.hmatDetPFixed A s := rfl
example (t : ℝ) : RadcomC06Faithful.RatReal t ↔ RadcomMegaC07C08.RatReal t := Iff.rfl
example (A : SeedC03.HMat ℕ) (s : Finset ℕ) :
    A.PosDefOn s ↔ RadcomMegaC07C08.hmatPosDefOn A s := Iff.rfl
example {W : SeedC03.Coh} [W.Here] {P : SeedC04.GoodSet} [RadcomC06Faithful.RRegular W P]
    (i : RadcomC06Faithful.SlotV) :
    (RadcomMegaC04C06.pktGv W P i).arr = (RadcomMegaC07C08.CohExt.rGv W P i).arr := rfl
#print SeedC03.QMat.unitRow
#print SeedC03.HMat.restr
#check @RadcomC06Faithful.curveGrid
#print RadcomC06Faithful.curveGrid
example (E : SeedEcTower.Curve) (n : ℕ) : Finite (RadcomC06Faithful.curveGrid E (2 ^ n)) := by
  infer_instance
#check @SeedC03.Sheet.Ob.rk
example {C : SeedC03.Sheet} [C.Length] (X : C.Ob) : X.rk = SeedC03.len X.full := rfl
#check @RadcomMegaC04C06.cohUnary
#check @RadcomMegaC07C08.CohExt.unary
#check @RadcomMegaC04C06.cohJet
#check @RadcomMegaC07C08.CohExt.jet
#check @SeedC03.HMat.PosDef
#print SeedC03.HMat.PosDef
#check @SeedC03.HMat.detP
