import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Verify.E131SpineFixed

open Conjectures.Bsd

#check @SpineP677.PacketCoreFixed
#check @SpineP677.PacketLawsFixed
#check @SpineP677.PacketBasicFixed
#print RadcomMegaC07C08.Zonal
#check @RadcomMegaC07C08.Zonal.mk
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
    apply SeedC03.QMat.ext
    intro i j
    have h1 := congrArg (fun M : SeedEcTower.QMat ℕ Unit => M.toMatrix i j) hzero
    simpa using h1
  have hrows' : SeedEcTower.QMat.Rows (TowerUnified.QMatEquiv ℕ Unit x) s := by
    intro i j hij
    exact hrows hij
  have h2 := h hrows' hx'
  rw [SeedEcTower.HMat.quad, TowerUnified.hmatEquiv_mat, ← TowerUnified.qmatEquiv_adj,
    ← TowerUnified.qmatEquiv_mul, ← TowerUnified.qmatEquiv_mul] at h2
  exact h2

theorem ratReal04 {t : ℝ} (h : RadcomMegaC07C08.RatReal t) :
    SeedC04.RatReal t := h

theorem coreFixed {W : SeedC03.Coh} [RadcomMegaC04C06.Coords W]
    {P : SeedC04.GoodSet} [instR : RadcomC06Faithful.RRegular W P]
    {E : SeedEcTower.Curve} {q : RadcomC06Faithful.PacketRF W P E}
    {s : Finset ℕ} {c : ℝ}
    (z07 : RadcomMegaC07C08.Zonal W)
    (hhere : z07.toHere = RadcomMegaC04C06.Zonal.toHere)
    (h : RadcomMegaC04C06.PacketRFCore q s c) :
    @SpineP677.PacketCoreFixed W z07.toHere P
      (cast (show @RadcomC06Faithful.RRegular W RadcomMegaC04C06.Zonal.toHere P =
        @RadcomC06Faithful.RRegular W z07.toHere P from by rw [hhere]) instR) E
      (cast (show @RadcomC06Faithful.PacketRF W RadcomMegaC04C06.Zonal.toHere P instR E =
        @RadcomC06Faithful.PacketRF W z07.toHere P
          (cast (show @RadcomC06Faithful.RRegular W RadcomMegaC04C06.Zonal.toHere P =
            @RadcomC06Faithful.RRegular W z07.toHere P from by rw [hhere]) instR) E
        from by cases z07; simp only [] at hhere; subst hhere; rfl) q) z07 s c := by
  letI : RadcomMegaC07C08.Zonal W := z07
  cases z07
  simp only [] at hhere
  subst hhere
  letI : (RadcomC06Faithful.R W P).Length :=
    (RadcomC06Faithful.rpack W P).length
  exact
      { wall := ⟨h.wall.laws, h.wall.cover, h.wall.rk⟩
        le := fun hv hr B w g b => h.le hv (packetRow04 hr) B w g b
        packet_ok := fun hv hpd hr =>
          let hpkt := h.packet hv (posDefOn04 hpd) (packetRow04 hr)
          { fan := fun B w => fan07 (hpkt.fan B w)
            spec_fan := fun {p} hp {d} hd B w => fan07 (hpkt.spec_fan hp hd B w)
            map_rad := hpkt.map_rad
            map_res := hpkt.map_res }
        map_wall := fun hv hp hr B w g b =>
          h.map_wall hv hp (packetRow04 hr) B w g b
        inf := fun hv hpd hr ht ht0 htle B w g =>
          h.inf hv (posDefOn04 hpd) (packetRow04 hr) (ratReal04 ht) ht0 htle B w g
        inf_spec := by
          intro A v t hv hpd hr ht ht0 htle p d hp hd B w g
          exact h.inf_spec hv (posDefOn04 hpd) (packetRow04 hr) (ratReal04 ht)
            ht0 htle hp hd B w g }

theorem span_unitRow_diag {A : SeedC03.HMat ℕ} {s : Finset ℕ} {i : ℕ}
    (hi : i ∈ s) (hdiag : ∀ i j : ℕ, i ≠ j → A i j = 0)
    (hpd : A.PosDefOn s) :
    RadcomMegaC07C08.hmatDiagonal A i =
      RadcomMegaC04C06.hmatSpan A s (SeedC03.QMat.unitRow i) := by
  sorry

theorem lawsFixed {W : SeedC03.Coh} [RadcomMegaC04C06.Coords W]
    {P : SeedC04.GoodSet} [instR : RadcomC06Faithful.RRegular W P]
    {E : SeedEcTower.Curve} {q : RadcomC06Faithful.PacketRF W P E}
    {s : Finset ℕ} {c : ℝ}
    (z07 : RadcomMegaC07C08.Zonal W)
    (hhere : z07.toHere = RadcomMegaC04C06.Zonal.toHere)
    (h : RadcomMegaC04C06.PacketRFLaws q s c) :
    @SpineP677.PacketLawsFixed W z07.toHere P
      (cast (show @RadcomC06Faithful.RRegular W RadcomMegaC04C06.Zonal.toHere P =
        @RadcomC06Faithful.RRegular W z07.toHere P from by rw [hhere]) instR) E
      (cast (show @RadcomC06Faithful.PacketRF W RadcomMegaC04C06.Zonal.toHere P instR E =
        @RadcomC06Faithful.PacketRF W z07.toHere P
          (cast (show @RadcomC06Faithful.RRegular W RadcomMegaC04C06.Zonal.toHere P =
            @RadcomC06Faithful.RRegular W z07.toHere P from by rw [hhere]) instR) E
        from by cases z07; simp only [] at hhere; subst hhere; rfl) q) z07 s c := by
  letI : RadcomMegaC07C08.Zonal W := z07
  cases z07
  simp only [] at hhere
  subst hhere
  exact
    { toPacketCoreFixed := coreFixed _ rfl h.toPacketRFCore
      fam := fun hv hpd hdiag B w =>
        fanFam07 (fun i hi =>
          span_unitRow_diag hi hdiag (posDefOn04 hpd))
          (h.fam hv (posDefOn04 hpd) hdiag B w)
      pair := fun hv hpd hdiag hi hj hij hz B w g g' ⦃b b'⦄ hb hb' =>
        h.pair hv (posDefOn04 hpd) hdiag hi hj hij hz B w g g' hb hb' }

theorem basicFixed {W : SeedC03.Coh} [RadcomMegaC04C06.Coords W]
    {P : SeedC04.GoodSet} [instR : RadcomC06Faithful.RRegular W P]
    {E : SeedEcTower.Curve} {q : RadcomC06Faithful.PacketRF W P E}
    {s : Finset ℕ} {c : ℝ}
    (z07 : RadcomMegaC07C08.Zonal W)
    (hhere : z07.toHere = RadcomMegaC04C06.Zonal.toHere)
    (h : RadcomMegaC04C06.PacketRFBasic q s c) :
    @SpineP677.PacketBasicFixed W z07.toHere P
      (cast (show @RadcomC06Faithful.RRegular W RadcomMegaC04C06.Zonal.toHere P =
        @RadcomC06Faithful.RRegular W z07.toHere P from by rw [hhere]) instR) E
      (cast (show @RadcomC06Faithful.PacketRF W RadcomMegaC04C06.Zonal.toHere P instR E =
        @RadcomC06Faithful.PacketRF W z07.toHere P
          (cast (show @RadcomC06Faithful.RRegular W RadcomMegaC04C06.Zonal.toHere P =
            @RadcomC06Faithful.RRegular W z07.toHere P from by rw [hhere]) instR) E
        from by cases z07; simp only [] at hhere; subst hhere; rfl) q) z07 s c := by
  letI : RadcomMegaC07C08.Zonal W := z07
  cases z07
  simp only [] at hhere
  subst hhere
  exact
    { toPacketLawsFixed := lawsFixed _ rfl h.toPacketRFLaws
      reg := fun hv hr B w g ⦃b⦄ hb =>
        h.reg hv (packetRow04 hr) B w g (ratReal04 hb) }

end E131
