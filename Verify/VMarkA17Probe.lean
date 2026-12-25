import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

#print Conjectures.Bsd.SeedC03.HMat.PosDefOn
#print Conjectures.Bsd.SeedC03.HMat.quad
#print Conjectures.Bsd.SeedC03.QMat.Rows
#print Conjectures.Bsd.SeedC03.HMat.restr
#print Conjectures.Bsd.SeedC03.HMat.detP
#print Conjectures.Bsd.SeedC03.HMat.PosDef
#print Conjectures.Bsd.SeedC04.WallDom.rat
#print Conjectures.Bsd.SeedC03.HMat.diagId
#print Conjectures.Bsd.SeedC03.HMat.add_quad
#print Conjectures.Bsd.RadcomMegaC04C06.gridBound
#print Conjectures.Bsd.RadcomMegaC04C06.diagFrac
#print Conjectures.Bsd.SeedC03.HMat.mat

theorem A17ClosureVmarkTransferGridTargetShift : (∀ {E : Conjectures.Bsd.SeedEcTower.Curve} {s t : Finset ℕ} {K : ℝ} {B : Conjectures.Bsd.SeedC03.HMat ℕ} (g : Conjectures.Bsd.RadcomMegaC04C06.GridTest E), ((B + g.A).restr t).detP = (B.restr (t \ s)).detP * (g.A.restr s).detP → (∀ i, Conjectures.Bsd.RadcomMegaC04C06.hmatSpan (B + g.A) t (g.v i) = Conjectures.Bsd.RadcomMegaC04C06.hmatSpan g.A s (g.v i)) → Conjectures.Bsd.RadcomMegaC04C06.GridTestTarget {g with A := B + g.A} t K = (B.restr (t \ s)).detP * Conjectures.Bsd.RadcomMegaC04C06.GridTestTarget g s K) := by
  intro E s t K B g hdet hspan
  simp only [Conjectures.Bsd.RadcomMegaC04C06.GridTestTarget]
  rw [hdet, funext hspan]
  ring

theorem A17ClosureVmarkTransferDbTargetShift : (∀ {E : Conjectures.Bsd.SeedEcTower.Curve} {s t : Finset ℕ} {B : Conjectures.Bsd.SeedC03.HMat ℕ} (d : Conjectures.Bsd.RadcomMegaC04C06.DBTest E), ((B + d.A).restr t).detP = (B.restr (t \ s)).detP * (d.A.restr s).detP → Conjectures.Bsd.RadcomMegaC04C06.hmatSpan (B + d.A) t d.v = Conjectures.Bsd.RadcomMegaC04C06.hmatSpan d.A s d.v → Conjectures.Bsd.RadcomMegaC04C06.DBTestTarget {d with A := B + d.A} t = (B.restr (t \ s)).detP * Conjectures.Bsd.RadcomMegaC04C06.DBTestTarget d s) := by
  intro E s t B d hdet hspan
  simp only [Conjectures.Bsd.RadcomMegaC04C06.DBTestTarget]
  rw [hdet, hspan]
  ring

theorem A17ClosureVmarkTransferGridPriceShift : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] {E : Conjectures.Bsd.SeedEcTower.Curve} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E} {s t : Finset ℕ} {B : Conjectures.Bsd.SeedC03.HMat ℕ} (g : Conjectures.Bsd.RadcomMegaC04C06.GridTest E), (∀ i, Conjectures.Bsd.RadcomMegaC04C06.hmatSpan (B + g.A) t (g.v i) = Conjectures.Bsd.RadcomMegaC04C06.hmatSpan g.A s (g.v i)) → Conjectures.Bsd.RadcomMegaC04C06.pktGridPrice (q.shift B) s g = Conjectures.Bsd.RadcomMegaC04C06.pktGridPrice q t {g with A := B + g.A}) := by
  intro W _ P _ E q s t B g hspan
  simp only [Conjectures.Bsd.RadcomMegaC04C06.pktGridPrice, Conjectures.Bsd.RadcomMegaC04C06.pktGridCut, Conjectures.Bsd.RadcomMegaC04C06.pktGS, Conjectures.Bsd.RadcomMegaC04C06.pktS, Conjectures.Bsd.RadcomMegaC04C06.pktRf,
    Conjectures.Bsd.RadcomC06Faithful.PacketRF.shift, Conjectures.Bsd.SeedC04.WallRep.shift]
  rw [funext hspan]

theorem A17ClosureVmarkTransferDbPriceShift : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] {E : Conjectures.Bsd.SeedEcTower.Curve} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E} {B : Conjectures.Bsd.SeedC03.HMat ℕ} (d : Conjectures.Bsd.RadcomMegaC04C06.DBTest E), Conjectures.Bsd.RadcomMegaC04C06.pktDbPrice (q.shift B) d = Conjectures.Bsd.RadcomMegaC04C06.pktDbPrice q {d with A := B + d.A}) := by
  intro W _ P _ E q B d
  simp only [Conjectures.Bsd.RadcomMegaC04C06.pktDbPrice, Conjectures.Bsd.RadcomMegaC04C06.pktDbCut, Conjectures.Bsd.RadcomMegaC04C06.pktRf, Conjectures.Bsd.RadcomMegaC04C06.pktPacket,
    Conjectures.Bsd.RadcomC06Faithful.PacketRF.shift, Conjectures.Bsd.SeedC04.WallRep.shift]

theorem A17ClosureVmarkTransferSpanRestr : (∀ {A A' : Conjectures.Bsd.SeedC03.HMat ℕ} {s : Finset ℕ} {v : Conjectures.Bsd.SeedC03.QRow ℕ}, A.restr s = A'.restr s → Conjectures.Bsd.RadcomMegaC04C06.hmatSpan A s v = Conjectures.Bsd.RadcomMegaC04C06.hmatSpan A' s v) := by
  intro A A' s v h
  simp only [Conjectures.Bsd.RadcomMegaC04C06.hmatSpan, h]
