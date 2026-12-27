import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Verify.E131SpineFixed

open Conjectures.Bsd

#print SeedC04.WallRep.IsStd
#print SeedC03.HMat.PosDefOn
#print SeedEcTower.HMat.PosDefOn
#check @TowerUnified.HMatEquiv
#print TowerUnified.HMatEquiv
#print RadcomMegaC04C06.PacketRow
#check @SeedC07.RatReal
example (t : ℝ) : SeedC07.RatReal t ↔ RadcomMegaC07C08.RatReal t := Iff.rfl
#check @SeedC04.SlotV
example {W : SeedC03.Coh} [W.Here] {P : SeedC04.GoodSet} [RadcomC06Faithful.RRegular W P]
    (i : SeedC04.SlotV) :
    (RadcomMegaC04C06.pktGv W P i).arr = (RadcomMegaC07C08.CohExt.rGv W P i).arr := rfl
#check @SeedC03.Sheet.len
example {C : SeedC03.Sheet} [C.Length] (X : C.Ob) : X.rk = SeedC03.Sheet.len X.full := rfl
example {E : SeedEcTower.Curve} (r : RadcomMegaC07C08.GridTest E) (s : Finset ℕ) (K : ℝ) :
    SpineP677.priceTargetFixed (.grid r) s K =
      RadcomMegaC04C06.PRTestTarget
        (.grid ⟨r.A, r.B, r.I, r.v, r.n, r.cells⟩) s K := rfl
example {E : SeedEcTower.Curve} (r : RadcomMegaC07C08.DBTest E) (s : Finset ℕ) (K : ℝ) :
    SpineP677.priceTargetFixed (.db r) s K =
      RadcomMegaC04C06.PRTestTarget
        (.db ⟨r.A, r.B, r.w, r.v, r.c, r.u, r.t, r.anchors, r.d,
          r.tests.image (fun x => ⟨x.h, x.g, x.y, x.z⟩)⟩) s K := rfl

namespace E131

theorem fan07 {L Λ : Type*} [Lattice L] {lo hi a : ℝ} {P : Λ → ℝ → L}
    (h : RadcomMegaC04C06.IsFan lo hi a P) : RadcomMegaC07C08.IsFan lo hi a P :=
  ⟨h.le, h.pos, h.mem, h.anti, h.zero, h.full, fun hp => h.compl hp⟩

theorem fanStable07 {L Λ : Type*} [Lattice L] {lo hi a : ℝ} {P : Λ → ℝ → L} {u : L}
    (h : RadcomMegaC04C06.FanStable lo hi a P u) :
    RadcomMegaC07C08.FanStable lo hi a P u :=
  ⟨h.mem, fun hp => h.splits hp⟩

theorem fanFam07 {L Λ ι : Type*} [Lattice L] {lo hi : L} {s : Set ι}
    {a a' : ι → ℝ} {P : ι → Λ → ℝ → L}
    (ha : ∀ i ∈ s, a' i = a i)
    (h : RadcomMegaC04C06.IsFanFam lo hi s a P) :
    RadcomMegaC07C08.IsFanFam lo hi s a' P where
  le := h.le
  fan hi' := by
    rw [ha _ hi']
    exact fan07 (h.fan hi')
  stable hi' hj' hij g t := by
    rw [ha _ hi']
    exact fanStable07 (h.stable hi' hj' hij g t)

theorem rfPacket07 {W : SeedC03.Coh} [RadcomMegaC04C06.Zonal W]
    [RadcomMegaC07C08.Zonal W] {P : SeedC04.GoodSet} {E : SeedEcTower.Curve}
    {F : W.C.RF} {a : ℝ} {σ : RadcomMegaC04C06.RFPacket W E}
    (h : RadcomMegaC04C06.IsRFPacket F P a σ) :
    RadcomMegaC07C08.IsRFPacket F P a σ where
  fan B w := fan07 (h.fan B w)
  spec_fan hp hd B w := fan07 (h.spec_fan hp hd B w)
  map_rad := h.map_rad
  map_res := h.map_res

theorem coreFixed {W : SeedC03.Coh} [RadcomMegaC04C06.Coords W]
    [RadcomMegaC07C08.Coords W] {P : SeedC04.GoodSet}
    [RadcomC06Faithful.RRegular W P] {E : SeedEcTower.Curve}
    {q : RadcomC06Faithful.PacketRF W P E} {s : Finset ℕ} {c : ℝ}
    (h : RadcomMegaC04C06.PacketRFCore q s c) :
    SpineP677.PacketCoreFixed q s c where
  wall := by sorry
  le hv hr B w g b := by sorry
  packet_ok hv hpd hr := by sorry
  map_wall hv hp hr B w g b := by sorry
  inf hv hpd hr ht ht0 htle B w g := by sorry
  inf_spec hv hpd hr ht ht0 htle hp hd B w g := by sorry

end E131
