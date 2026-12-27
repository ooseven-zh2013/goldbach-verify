import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Verify.E131SpineFixed

open Conjectures.Bsd

#print SeedC04.PacketRow
#print SeedC03.QMat
#print SeedC03.QMat.Rows
#print SeedC04.RatReal
#print SeedC03.Mold.plain
#check @TowerUnified.QMatEquiv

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
  spec_fan hp hd B w := fan07 (h.spec_fan hp hd B w)
  map_rad := h.map_rad
  map_res := h.map_res

def zonal07 (W : SeedC03.Coh) [RadcomMegaC04C06.Zonal W] :
    RadcomMegaC07C08.Zonal W where
  toHere := RadcomMegaC04C06.Zonal.toHere
  kit :=
    { pr := RadcomMegaC04C06.Zonal.kit.pr
      on := RadcomMegaC04C06.Zonal.kit.on
      natural := RadcomMegaC04C06.Zonal.kit.natural
      left := RadcomMegaC04C06.Zonal.kit.left
      right := RadcomMegaC04C06.Zonal.kit.right
      top := RadcomMegaC04C06.Zonal.kit.top
      bot := RadcomMegaC04C06.Zonal.kit.bot
      inf := RadcomMegaC04C06.Zonal.kit.inf
      sup := RadcomMegaC04C06.Zonal.kit.sup
      charge_tape := RadcomMegaC04C06.Zonal.kit.charge_tape }

def lit07 (W : SeedC03.Coh) [RadcomMegaC04C06.Coords W] :
    RadcomMegaC07C08.Lit W ⊤ where
  toReading :=
    { obj := RadcomMegaC04C06.lit W |>.obj
      obj_one := (RadcomMegaC04C06.lit W).obj_one
      obj_add := (RadcomMegaC04C06.lit W).obj_add
      obj_mul := (RadcomMegaC04C06.lit W).obj_mul
      neutral := (RadcomMegaC04C06.lit W).neutral
      map := (RadcomMegaC04C06.lit W).map
      map_on := (RadcomMegaC04C06.lit W).map_on
      map_id := (RadcomMegaC04C06.lit W).map_id
      map_add := (RadcomMegaC04C06.lit W).map_add
      map_comp := (RadcomMegaC04C06.lit W).map_comp
      map_ten := (RadcomMegaC04C06.lit W).map_ten
      map_fst := (RadcomMegaC04C06.lit W).map_fst
      map_snd := (RadcomMegaC04C06.lit W).map_snd
      map_swap := (RadcomMegaC04C06.lit W).map_swap
      map_lunit := (RadcomMegaC04C06.lit W).map_lunit
      map_runit := (RadcomMegaC04C06.lit W).map_runit
      map_assoc := (RadcomMegaC04C06.lit W).map_assoc
      ultra := (RadcomMegaC04C06.lit W).ultra
      ultra_le := (RadcomMegaC04C06.lit W).ultra_le
      rank := (RadcomMegaC04C06.lit W).rank }
  toTwist :=
    { line := (RadcomMegaC04C06.lit W).line
      isLine := (RadcomMegaC04C06.lit W).isLine
      line_zero := (RadcomMegaC04C06.lit W).line_zero
      line_add := (RadcomMegaC04C06.lit W).line_add
      monotone := (RadcomMegaC04C06.lit W).monotone
      d_line := (RadcomMegaC04C06.lit W).d_line
      cover := (RadcomMegaC04C06.lit W).cover }
  integral := (RadcomMegaC04C06.lit W).integral

def coords07 (W : SeedC03.Coh) [RadcomMegaC04C06.Coords W] :
    RadcomMegaC07C08.Coords W where
  toZonal := zonal07 W
  toCohLinear :=
    { c := SeedC03.Coh.Linear.c
      g := SeedC03.Coh.Linear.g
      c_compatible := SeedC03.Coh.Linear.c_compatible
      g_compatible := SeedC03.Coh.Linear.g_compatible
      η_linear := SeedC03.Coh.Linear.η_linear }
  coords := lit07 W
  agrees :=
    { line := RadcomMegaC04C06.Coords.agrees.line
      project := RadcomMegaC04C06.Coords.agrees.project
      scalar := RadcomMegaC04C06.Coords.agrees.scalar }

example (W : SeedC03.Coh) [RadcomMegaC04C06.Coords W] (w : ℝ) :
    @RadcomMegaC07C08.CohExt.unary W (coords07 W) 0 w =
      RadcomMegaC04C06.cohUnary W 0 w := rfl

theorem packetRow04 {s : Finset ℕ} {v : SeedC03.QRow ℕ}
    (h : SeedC04.PacketRow s v) : RadcomMegaC04C06.PacketRow s v := by
  cases h with
  | axis hi => exact .axis hi
  | pair hi hj hne hz => exact .pair hi hj hne hz

theorem posDefOn04 {A : SeedC03.HMat ℕ} {s : Finset ℕ}
    (h : RadcomMegaC07C08.hmatPosDefOn A s) : A.PosDefOn s := by
  intro x hrows hx
  sorry

theorem ratReal04 {t : ℝ} (h : RadcomMegaC07C08.RatReal t) :
    SeedC04.RatReal t := h

theorem coreFixed {W : SeedC03.Coh} [RadcomMegaC04C06.Coords W]
    {P : SeedC04.GoodSet} [RadcomC06Faithful.RRegular W P]
    {E : SeedEcTower.Curve} {q : RadcomC06Faithful.PacketRF W P E}
    {s : Finset ℕ} {c : ℝ}
    (h : RadcomMegaC04C06.PacketRFCore q s c) :
    @SpineP677.PacketCoreFixed W _ P _ E q (zonal07 W) s c where
  wall := ⟨h.wall.laws, h.wall.cover, h.wall.rk⟩
  le hv hr B w g b := h.le hv (packetRow04 hr) B w g b
  packet_ok hv hpd hr :=
    rfPacket07 (h.packet hv (posDefOn04 hpd) (packetRow04 hr))
  map_wall hv hp hr B w g b := h.map_wall hv hp (packetRow04 hr) B w g b
  inf hv hpd hr ht ht0 htle B w g :=
    h.inf hv (posDefOn04 hpd) (packetRow04 hr) (ratReal04 ht) ht0 htle B w g
  inf_spec hv hpd hr ht ht0 htle hp hd B w g :=
    h.inf_spec hv (posDefOn04 hpd) (packetRow04 hr) (ratReal04 ht) ht0 htle hp hd B w g

end E131
