import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Verify.E131SpineFixed

open Conjectures.Bsd

#print SeedC03.Coh.Here
#print RadcomC06Faithful.RRegular
#print SeedC03.Coh.Linear
#check @SeedC04.PacketRow
#check @SeedC04.RatReal
#check @SeedC03.HeckeWeil.AR.len
example {C : SeedC03.Sheet} [C.Length] (X : C.Ob) :
    X.rk = SeedC03.HeckeWeil.AR.len X.full := rfl
#print SeedC03.QMat.mul
#print SeedC03.QMat.tr
#print SeedC03.QMat.adj
#print SeedC03.HMat.quad
#check @RadcomC06Faithful.PacketRF
#print RadcomC06Faithful.PacketRF

namespace E131

theorem fan07 {L Λ : Type*} [Lattice L] {lo hi : L} {a : ℝ} {P : Λ → ℝ → L}
    (h : RadcomMegaC04C06.IsFan lo hi a P) : RadcomMegaC07C08.IsFan lo hi a P :=
  ⟨h.le, h.pos, h.mem, h.anti, h.zero, h.full, fun hp => h.compl hp⟩

theorem fanStable07 {L Λ : Type*} [Lattice L] {lo hi : L} {a : ℝ} {P : Λ → ℝ → L} {u : L}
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

-- statement elaboration test: existential Coords07 with same q
example {W : SeedC03.Coh} [RadcomMegaC04C06.Coords W] {P : SeedC04.GoodSet}
    [RadcomC06Faithful.RRegular W P] {E : SeedEcTower.Curve}
    {q : RadcomC06Faithful.PacketRF W P E} {s : Finset ℕ} {c K : ℝ}
    (h : RadcomMegaC04C06.PacketRFFull q s c K) :
    ∃ c07 : RadcomMegaC07C08.Coords W,
      @SpineP677.PacketRFFullFixed W c07 P _ E q s c K := by
  sorry

end E131
