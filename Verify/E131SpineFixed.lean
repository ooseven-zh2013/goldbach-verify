import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureExportRadcomC06Ext4

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   OAI/NumberTheory/BSD/RADCOM/{HMat/Det,C04/Packet/Full,C07/D/Stage}
   and the corresponding community PacketExt, Horizontal and C07Stage fields.
   Keep the original wall domain. The rank and both price tests use the same
   clipped determinant of the actual finite restriction. Every span is the
   reciprocal span of RADCOM/HMat/Span on the restriction to s. -/
noncomputable section
namespace Conjectures.Bsd.SpineP677

open Filter Set MeasureTheory
open scoped BigOperators Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomC06Faithful

open Conjectures.Bsd.RadcomMegaC07C08
open Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt

def restrictForm (A : SeedC03.HMat ℕ) (s : Finset ℕ) : SeedC03.HMat s :=
  (TowerUnified.HMatEquiv s).symm ((TowerUnified.HMatEquiv ℕ A).restr s)

def hmatDetPFixed (A : SeedC03.HMat ℕ) (s : Finset ℕ) : ℝ :=
  (restrictForm A s).detP

theorem fixed_nonneg (A : SeedC03.HMat ℕ) (s : Finset ℕ) : 0 ≤ hmatDetPFixed A s :=
  SeedC03.HMat.detP_nonneg _

theorem fixed_off {A : SeedC03.HMat ℕ} {s : Finset ℕ} (h : ¬ (restrictForm A s).PosDef) :
    hmatDetPFixed A s = 0 :=
  SeedC03.HMat.detP_of_not_posDef h

theorem fixed_on {A : SeedC03.HMat ℕ} {s : Finset ℕ} (h : (restrictForm A s).PosDef) :
    hmatDetPFixed A s = (restrictForm A s).det :=
  h.detP_eq

/-- Verbatim port of the upstream span in RADCOM/HMat/Span:
    span A s v = ((A.restr s)^-1 .quad (pick s * v.adj))^-1.
    The vector u is pick s * v.adj, and the inverse of the restricted
    matrix is the ring inverse, as in the merged C04 to C06 port. -/
def hmatSpanFixed (A : SeedC03.HMat ℕ) (s : Finset ℕ) (v : SeedC03.QRow ℕ) : ℝ :=
  let u : SeedC03.QMat (↥s) Unit :=
    ⟨fun i _ => star (v () i.val),
      ⟨Finset.univ, Finset.univ, fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩
  ((u.adj * Ring.inverse (A.restr s).mat * u).tr)⁻¹

/-- Grid depths of C04/Packet/Tests, with the reciprocal span. -/
def gridAFixed {E : SeedEcTower.Curve} (r : GridTest E) (s : Finset ℕ) (i : ℕ) : ℝ :=
  hmatSpanFixed r.A s (r.v i)

/-- Validity of a diagonal test as in C04/Packet/Tests, with the reciprocal span. -/
structure DBValidFixed {E : SeedEcTower.Curve} (r : DBTest E) (s : Finset ℕ) : Prop where
  valid : (WallDom.rat s).Valid r.A
  pd : hmatPosDefOn r.A s
  row : PacketRow s r.v
  pos : 0 < r.c
  rat : RadcomMegaC07C08.RatReal r.c
  diag : DiagBound.Valid r.B (hmatSpanFixed r.A s r.v) r.c r.u r.t r.anchors r.d
  allowed : ∀ x ∈ r.tests, DiagBound.Allowed r.B (fun _ => True) r.u r.t r.anchors r.d x

/-- Validity of a price test. Grid validity involves no span. -/
def PRValidFixed {E : SeedEcTower.Curve} (r : PRTest E) (s : Finset ℕ) : Prop :=
  match r with
  | .grid g => g.Valid s
  | .db d => DBValidFixed d s

def priceTargetFixed {E : SeedEcTower.Curve} (r : PRTest E) (s : Finset ℕ) (K : ℝ) : ℝ :=
  match r with
  | .grid g => hmatDetPFixed g.A s * g.B.mass *
      RadcomMegaC07C08.PacketGrid.bound g.B K (gridAFixed g s) g.I g.n
  | .db d => hmatDetPFixed d.A s * d.B.mass * d.c *
      DiagBound.frac d.B (hmatSpanFixed d.A s d.v) d.c d.u d.t d.anchors d.d

section
variable {W : Coh} [W.Here] {P : GoodSet} [RRegular W P] {E : SeedEcTower.Curve}
variable (q : PacketRF W P E)

def wallIsRatFixed (s : Finset ℕ) (c : ℝ) : Prop :=
  letI : (R W P).Length := (rpack W P).length
  q.toWallRep.Laws (.axes s false) ∧ q.toWallRep.Cover (.axes s false) ∧
  ∀ ⦃A⦄, (WallDom.axes s false).Valid A → (q.X A).rk = c * hmatDetPFixed A s

structure PacketCoreFixed [Zonal W] (s : Finset ℕ) (c : ℝ) : Prop where
  wall : wallIsRatFixed q s c
  le {A v} : (WallDom.rat s).Valid A → PacketRow s v → ∀ B w g b,
    q.cut A B w v g b ≤ (gS q A B w).full
  packet_ok {A v} : (WallDom.rat s).Valid A → hmatPosDefOn A s → PacketRow s v →
    IsRFPacket (PacketRFExt.rf q A) P (hmatSpanFixed A s v) (packet q A v)
  map_wall {A v} {p : Wall ℤ} : (WallDom.rat s).Valid A → (WallDom.rat s).Step p →
    PacketRow s v → ∀ B w g b,
    ((CohExt.rGv W P (.slot B w)).arr (q.d p A)).map (q.cut A B w v g b) ≤
      q.cut (A + p.wt) B w v g b
  inf {A v} {t : ℝ} : (WallDom.rat s).Valid A → hmatPosDefOn A s → PacketRow s v →
    RadcomMegaC07C08.RatReal t → 0 ≤ t → t ≤ hmatSpanFixed A s v → ∀ B w g,
    q.cut A B w v g (hmatSpanFixed A s v - t) ⊓
      ((CohExt.rGv W P (.slot B w)).arr (q.into ⟨v, 0, t⟩ A)).im = ⊥
  inf_spec {A v} {t : ℝ} : (WallDom.rat s).Valid A → hmatPosDefOn A s → PacketRow s v →
    RadcomMegaC07C08.RatReal t → 0 ≤ t → t ≤ hmatSpanFixed A s v → ∀ {p : Nat.Primes} {d : ℝ},
    p ∈ P → 0 ≤ d → ∀ B w g,
    spec q p d A B w v g (hmatSpanFixed A s v - t) ⊓
      ((W.place (some p)).redArr d ((CohExt.rVertexStrict W P (.slot B w)).arr (q.into ⟨v, 0, t⟩ A))).im = ⊥

structure PacketLawsFixed [Zonal W] (s : Finset ℕ) (c : ℝ) : Prop extends PacketCoreFixed q s c where
  fam {A} : (WallDom.rat s).Valid A → hmatPosDefOn A s → hmatDiag A → ∀ B w,
    IsFanFam ⊥ (gS q A B w).full s (hmatDiagonal A) (fun i => axes q A i B w)
  pair {A} {i j : ℕ} {z : ℤ} : (WallDom.rat s).Valid A → hmatPosDefOn A s → hmatDiag A →
    i ∈ s → j ∈ s → i ≠ j → (z = 1 ∨ z = -1) →
    ∀ B w (g g' : curveDyadic E) ⦃b b' : ℝ⦄, 0 ≤ b → 0 ≤ b' →
    q.cut A B w (SeedC03.QMat.unitRow i + z • SeedC03.QMat.unitRow j)
      (by letI := curvePointAdd E; exact g + z • g') (b + b') ≤
      q.cut A B w (SeedC03.QMat.unitRow i) g b ⊔ q.cut A B w (SeedC03.QMat.unitRow j) g' b'

structure PacketBasicFixed [Zonal W] (s : Finset ℕ) (c : ℝ) : Prop extends PacketLawsFixed q s c where
  reg {A v} : (WallDom.rat s).Valid A → PacketRow s v →
    rfPacketRat (PacketRFExt.rf q A) (packet q A v)

end

section Price
variable {W : Coh} [Coords W] {P : GoodSet} [RRegular W P] {E : SeedEcTower.Curve}
variable (q : PacketRF W P E)

/-- The grid kernel of C04/Packet/Pricing at the reciprocal grid depths. -/
def gridCutFixed (s : Finset ℕ) (r : GridTest E) : W.G.Cut :=
  PacketGrid.ker ⊥ (gS q r.A r.B r.B.mass).full (gridAFixed r s)
    (fun i => q.cut r.A r.B r.B.mass (r.v i)) r.I r.n r.cells

def gridPriceFixed (s : Finset ℕ) (r : GridTest E) : ℝ :=
  CohExt.qdeg W (PacketRFExt.S q r.A r.B r.B.mass) (gridCutFixed q s r)

/-- The diagonal price involves no span; only its validity and target do. -/
def priceFixed (s : Finset ℕ) : PRTest E → ℝ
  | .grid g => gridPriceFixed q s g
  | .db d => PacketRFExt.dbPrice q d

end Price

structure PacketRFFullFixed {W : Coh} [Coords W] {P : GoodSet} [RRegular W P]
    {E : SeedEcTower.Curve} (q : PacketRF W P E) (s : Finset ℕ) (c K : ℝ) : Prop
    extends PacketBasicFixed q s c where
  K_nonneg : 0 ≤ K
  priceBound : ∀ ⦃r : PRTest E⦄, PRValidFixed r s → priceFixed q s r ≤ c * priceTargetFixed r s K

structure PhaseVValidFixed {T : SeedEcTower.Tower} [T.CoreBridge]
    {W : Coh} [Coords W] {P : GoodSet} [RRegular W P] {G : QGroup}
    (v : PhaseV T W P G) (ys : Finset ℕ) (c K : ℝ) : Prop extends v.Actions ys where
  full : PacketRFFullFixed v.q ys c K

structure C07InputFixed {T : SeedEcTower.Tower} {W : Coh} [Coords W]
    (P : GoodSet) [RRegular W P] (Y : TowerUnified.Tests T (cohN W)) (K : ℝ) : Prop where
  primes : ∀ h : SeedEcTower.Color, ∀ p ∈ P, CurveGood (h.curve T.E) p
  good : TestsExt.Good Y
  tagged : TestsExt.Tagged Y
  nonneg : 0 ≤ K
  supply (s : Finset ℕ) : s.Nonempty → (∀ i ∈ s, SeedEcTower.color i = .E) →
    ∃ (q : PacketRF W P T.E) (m : TowerUnified.MarkMap T (R W P)),
      PacketRFFullFixed q s 1 K ∧ PacketRFExt.Marked q s m

end Conjectures.Bsd.SpineP677
end
