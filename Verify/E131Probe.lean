import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Verify.E131SpineFixed

open Conjectures.Bsd

#check @SpineP677.PacketCoreFixed
#check @SpineP677.PacketLawsFixed
#check @SpineP677.PacketBasicFixed
#check @Ring.inverse_eq_of_mul_eq_one
#check @SeedC03.QMat.of
#check @SeedC03.QMat.ext

namespace E131

theorem compl07 {L : Type*} [Lattice L] {lo hi x y : L}
    (h : RadcomMegaC04C06.IsComplOn lo hi x y) :
    RadcomMegaC07C08.IsComplOn lo hi x y := ⟨h.inf, h.sup⟩

theorem splits07 {L : Type*} [Lattice L] {x y u : L}
    (h : RadcomMegaC04C06.SplitsAt x y u) :
    RadcomMegaC07C08.SplitsAt x y u := ⟨h.lower, h.upper, h.sup⟩

theorem fan07 {L Λ : Type*} [Lattice L] {lo hi : L} {a : ℝ} {P : Λ → ℝ → L}
    (h : RadcomMegaC04C06.IsFan lo hi a P) : RadcomMegaC07C08.IsFan lo hi a P :=
  ⟨h.le, h.pos, h.mem, h.anti, h.zero, h.full, fun hp => compl07 (h.compl hp)⟩

theorem fanStable07 {L Λ : Type*} [Lattice L] {lo hi : L} {a : ℝ} {P : Λ → ℝ → L} {u : L}
    (h : RadcomMegaC04C06.FanStable lo hi a P u) :
    RadcomMegaC07C08.FanStable lo hi a P u :=
  ⟨h.mem, fun hp => splits07 (h.splits hp)⟩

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
  spec_fan := fun hp hd B w => fan07 (h.spec_fan hp hd B w)
  map_rad := h.map_rad
  map_res := h.map_res

theorem packetRow04 {s : Finset ℕ} {v : SeedC03.QRow ℕ}
    (h : SeedC04.PacketRow s v) : RadcomMegaC04C06.PacketRow s v := by
  cases h with
  | axis hi => exact .axis hi
  | pair hi hj hne hz => exact .pair hi hj hne hz

theorem posDefOn04 {A : SeedC03.HMat ℕ} {s : Finset ℕ}
    (h : RadcomMegaC07C08.hmatPosDefOn A s) : A.PosDefOn s := by
  intro x hrows hx
  have hx' : TowerUnified.QMatEquiv ℕ Unit x ≠ 0 := by
    intro hzero
    apply hx
    have := congrArg (TowerUnified.QMatEquiv ℕ Unit).symm hzero
    simpa using this
  have hrows' : SeedEcTower.QMat.Rows (TowerUnified.QMatEquiv ℕ Unit x) s :=
    fun hij => hrows hij
  have := h hrows' hx'
  simpa [SeedC03.HMat.quad, SeedEcTower.HMat.quad,
    TowerUnified.qmatEquiv_adj, TowerUnified.qmatEquiv_mul] using this

theorem ratReal04 {t : ℝ} (h : RadcomMegaC07C08.RatReal t) :
    SeedC04.RatReal t := h

theorem coreFixed {W : SeedC03.Coh} [RadcomMegaC04C06.Coords W]
    {P : SeedC04.GoodSet} [RadcomC06Faithful.RRegular W P]
    {E : SeedEcTower.Curve} {q : RadcomC06Faithful.PacketRF W P E}
    {s : Finset ℕ} {c : ℝ}
    (z07 : RadcomMegaC07C08.Zonal W)
    (hhere : z07.toHere = RadcomMegaC04C06.Zonal.toHere)
    (h : RadcomMegaC04C06.PacketRFCore q s c) :
    @SpineP677.PacketCoreFixed W z07.toHere P
      (cast (by rw [hhere]) ‹RadcomC06Faithful.RRegular W P›) E
      (cast (by rw [hhere]) q) z07 s c := by
  cases z07 with
  | mk here kit =>
    simp only [] at hhere
    subst hhere
    exact
      { wall := ⟨h.wall.laws, h.wall.cover, h.wall.rk⟩
        le := fun hv hr B w g b => h.le hv (packetRow04 hr) B w g b
        packet_ok := fun hv hpd hr =>
          rfPacket07 (h.packet hv (posDefOn04 hpd) (packetRow04 hr))
        map_wall := fun hv hp hr B w g b =>
          h.map_wall hv hp (packetRow04 hr) B w g b
        inf := fun hv hpd hr ht ht0 htle B w g =>
          h.inf hv (posDefOn04 hpd) (packetRow04 hr) (ratReal04 ht) ht0 htle B w g
        inf_spec := fun hv hpd hr ht ht0 htle hp hd B w g =>
          h.inf_spec hv (posDefOn04 hpd) (packetRow04 hr) (ratReal04 ht) ht0 htle
            hp hd B w g }

end E131
