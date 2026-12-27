import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.SpineFixed_01_Det

open Conjectures.Bsd

#check @RadcomMegaC04C06.PacketRFFull
#check @SpineP677.PacketRFFullFixed
#check @RadcomMegaC04C06.Coords
#check @RadcomMegaC07C08.Coords
#check @SeedC04.WallRep.IsRat
#print SeedC04.WallRep.IsRat
#check @SeedC04.Box
#print SeedC04.Box
example (A : SeedC03.HMat ℕ) (s : Finset ℕ) (v : SeedC03.QRow ℕ) :
    RadcomMegaC04C06.hmatSpan A s v = SpineP677.hmatSpanFixed A s v := rfl
example (B : SeedC04.Box) : B.nuLo = B.band.nuLo := rfl
example (B : SeedC04.Box) : B.nuHi = B.band.nuHi := rfl
example (B : SeedC04.Box) : B.ell = B.band.ell := rfl
example (A : SeedC03.HMat ℕ) (s : Finset ℕ) :
    (A.restr s).detP = SpineP677.hmatDetPFixed A s := rfl
example (t : ℝ) : RadcomC06Faithful.RatReal t ↔ RadcomMegaC07C08.RatReal t := Iff.rfl
#check @SeedC03.HMat.PosDefOn
#check @RadcomMegaC07C08.hmatPosDefOn
example (A : SeedC03.HMat ℕ) (s : Finset ℕ) :
    A.PosDefOn s ↔ RadcomMegaC07C08.hmatPosDefOn A s := Iff.rfl
example {W : SeedC03.Coh} [W.Here] {P : SeedC04.GoodSet} [RadcomC06Faithful.RRegular W P]
    (i : RadcomC06Faithful.SlotV) :
    (RadcomMegaC04C06.pktGv W P i).arr = (RadcomMegaC07C08.CohExt.rGv W P i).arr := rfl
#check @RadcomMegaC04C06.GridTest
#check @RadcomMegaC07C08.GridTest
#check @SeedC03.QMat.unitRow
#print SeedC03.QMat.unitRow
#check @SeedC03.HMat.restr
#print SeedC03.HMat.restr
