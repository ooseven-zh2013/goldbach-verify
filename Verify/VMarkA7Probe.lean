import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

/-! A7 bridge assembly probe: wallpencil-bridge from the two opened lemmas
(pen-rawex-extension, wallpd-domain), taken here as hypotheses hExt/hDom.
Not a submission file. -/

noncomputable section
open Conjectures.Bsd
open SeedC03 SeedC03.Sheet SeedC04

#check @TowerUnified.Pen.of
#check @TowerUnified.Pen.of_map
#check @TowerUnified.Pen.Grid
#check @TowerUnified.Pen.Act
#check @RadcomMegaC07C08.PenExt.ExAt
#check @RadcomMegaC07C08.PenExt.PD
#check @SeedEcTower.Tower.exists_pencil
#check @SeedEcTower.QMat.sq_unitRow
#check @SeedEcTower.QMat.Ray.unitRow
#check @SeedC03.Sheet.Arr.im_neg
#check @SeedC03.Sheet.Arr.im_le_full
#check @SeedC03.Sheet.Ob.rk_eq_zero
#check @TowerUnified.hmat_on_iff
#check @TowerUnified.hmat_step_iff
#check @TowerUnified.hmatEquiv_add
#check @SeedEcTower.Tower.BasicLaws.H_zero

namespace A7Assembly

variable {C : Sheet} [C.Length] [C.Ranked] [C.Linear KB] [C.Reg]
  {J : Type} {W : WallRep C J} {s : Finset ℕ} {c : ℝ}
  {T : SeedEcTower.Tower} [T.Laws] {m : TowerUnified.MarkMap T C}

/-- Rational PD domain (wallDom). -/
def D (s : Finset ℕ) : Set (SeedEcTower.HMat ℕ) :=
  {A | A ∈ RadcomMegaC07C08.PenExt.pdDom s ∧
    ((TowerUnified.HMatEquiv ℕ).symm A).EntriesIn qRat}

/-- Marker pen on the rational PD domain. -/
def F0 : TowerUnified.Pen T C :=
  TowerUnified.Pen.of s (D s)
    (fun A => W.X ((TowerUnified.HMatEquiv ℕ).symm A))
    (fun A B => m (((TowerUnified.HMatEquiv ℕ).symm B) -
      ((TowerUnified.HMatEquiv ℕ).symm A)) ((TowerUnified.HMatEquiv ℕ).symm A))

theorem equiv_sub (A B : SeedEcTower.HMat ℕ) :
    TowerUnified.HMatEquiv ℕ
        (((TowerUnified.HMatEquiv ℕ).symm B) - ((TowerUnified.HMatEquiv ℕ).symm A)) =
      B - A := by
  have hneg : TowerUnified.HMatEquiv ℕ (-((TowerUnified.HMatEquiv ℕ).symm A)) = -A := by
    have h := TowerUnified.hmatEquiv_smul_real (-1 : ℝ) ((TowerUnified.HMatEquiv ℕ).symm A)
    simp only [Equiv.apply_symm_apply] at h
    simpa using h
  rw [sub_eq_add_neg, TowerUnified.hmatEquiv_add, hneg,
    Equiv.apply_symm_apply, sub_eq_add_neg]

theorem symm_add (A B : SeedEcTower.HMat ℕ) :
    (TowerUnified.HMatEquiv ℕ).symm (A + B) =
      (TowerUnified.HMatEquiv ℕ).symm A + (TowerUnified.HMatEquiv ℕ).symm B := by
  apply (TowerUnified.HMatEquiv ℕ).injective
  rw [TowerUnified.hmatEquiv_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

theorem valid_of_mem {A : SeedEcTower.HMat ℕ} (hA : A ∈ D s) :
    (WallDom.rat s).Valid ((TowerUnified.HMatEquiv ℕ).symm A) := by
  refine ⟨?_, hA.2⟩
  have hon : A.On s := hA.1.1.on
  have h := (TowerUnified.hmat_on_iff ((TowerUnified.HMatEquiv ℕ).symm A) s).mp
  rw [Equiv.apply_symm_apply] at h
  exact h hon

theorem valid_sub {A B : SeedEcTower.HMat ℕ} (hA : A ∈ D s) (hB : B ∈ D s) :
    (WallDom.rat s).Valid
      (((TowerUnified.HMatEquiv ℕ).symm B) - ((TowerUnified.HMatEquiv ℕ).symm A)) := by
  have ha := valid_of_mem hA
  have hb := valid_of_mem hB
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j hne
    by_contra hi
    apply hne
    have h1 : ((TowerUnified.HMatEquiv ℕ).symm B) i j = 0 := by
      by_contra h0; exact hi (hb.1.1 h0)
    have h2 : ((TowerUnified.HMatEquiv ℕ).symm A) i j = 0 := by
      by_contra h0; exact hi (ha.1.1 h0)
    show ((TowerUnified.HMatEquiv ℕ).symm B) i j -
        ((TowerUnified.HMatEquiv ℕ).symm A) i j = 0
    rw [h1, h2, sub_self]
  · intro i j hne
    by_contra hj
    apply hne
    have h1 : ((TowerUnified.HMatEquiv ℕ).symm B) i j = 0 := by
      by_contra h0; exact hj (hb.1.2 h0)
    have h2 : ((TowerUnified.HMatEquiv ℕ).symm A) i j = 0 := by
      by_contra h0; exact hj (ha.1.2 h0)
    show ((TowerUnified.HMatEquiv ℕ).symm B) i j -
        ((TowerUnified.HMatEquiv ℕ).symm A) i j = 0
    rw [h1, h2, sub_self]
  · intro i j
    show ((TowerUnified.HMatEquiv ℕ).symm B) i j -
        ((TowerUnified.HMatEquiv ℕ).symm A) i j ∈ qRat
    exact sub_mem (hb.2 i j) (ha.2 i j)

theorem one_mem_H0 : (1 : T.A) ∈ T.H 0 := by
  rw [T.H_zero]
  exact Submodule.mem_one.mpr ⟨1, map_one _⟩

theorem scalar_mem_H0 (a : KB) : algebraMap KB T.A a ∈ T.H 0 := by
  rw [T.H_zero]
  exact Submodule.mem_one.mpr ⟨a, rfl⟩

theorem step_diagId (i : ℕ) : (SeedEcTower.HMat.diagId {i}).Step :=
  ⟨SeedEcTower.color i, SeedEcTower.QMat.unitRow i, 1,
    SeedEcTower.QMat.Ray.unitRow i, one_pos, by
      rw [SeedEcTower.QMat.sq_unitRow]; simp⟩

variable (hm : TowerUnified.MarkLaws W (WallDom.rat s) (WallDom.rat s).Valid m)
  (hc : TowerUnified.MarkCover W (WallDom.rat s) (WallDom.rat s).Valid m)
  (hlin : TowerUnified.MarkLinear W (WallDom.rat s) m)
  (hr : W.IsRat s c)
  (hlex : ∀ {A H : SeedC03.HMat ℕ} {x y : T.A},
    (WallDom.rat s).Valid A → (WallDom.rat s).Valid H → H.Step →
    TowerUnified.towerPencil T H x y →
    ((m H A x).pair (m H A y)).Mono ∧
    Sheet.Exact ((m H A x).pair (m H A y)) ((-m H (A + H) y).copair (m H (A + H) x)))

theorem map_eq {A B : SeedEcTower.HMat ℕ} {x : T.A}
    (hA : A ∈ D s) (hB : B ∈ D s) (hx : x ∈ T.H (B - A)) :
    (F0 (W := W) (s := s) (m := m)).map A B x =
      m (((TowerUnified.HMatEquiv ℕ).symm B) - ((TowerUnified.HMatEquiv ℕ).symm A))
        ((TowerUnified.HMatEquiv ℕ).symm A) x := by
  apply TowerUnified.Pen.of_map
  have hx' : x ∈ TowerUnified.towerH T
      (((TowerUnified.HMatEquiv ℕ).symm B) - ((TowerUnified.HMatEquiv ℕ).symm A)) := by
    unfold TowerUnified.towerH
    rw [equiv_sub]
    exact hx
  have h := hm.on (valid_of_mem hA) (valid_sub hA hB) hx'
  have hobj : ∀ X : SeedEcTower.HMat ℕ,
      (F0 (W := W) (s := s) (m := m)).obj X = W.X ((TowerUnified.HMatEquiv ℕ).symm X) :=
    fun _ => rfl
  rw [hobj, hobj]
  have hsum : (TowerUnified.HMatEquiv ℕ).symm A +
        (((TowerUnified.HMatEquiv ℕ).symm B) - ((TowerUnified.HMatEquiv ℕ).symm A)) =
      (TowerUnified.HMatEquiv ℕ).symm B := by abel
  rw [hsum] at h
  exact h

theorem act : (F0 (W := W) (s := s) (m := m)).Act where
  width hA := hA.1.1
  map_one {A} hA := by
    rw [map_eq hm hA hA (by rw [sub_self]; exact one_mem_H0),
      sub_self]
    exact hm.one (valid_of_mem hA)
  map_add {A B x y} hA hB hx hy := by
    rw [map_eq hm hA hB (add_mem hx hy), map_eq hm hA hB hx, map_eq hm hA hB hy]
    have hx' : x ∈ TowerUnified.towerH T
        (((TowerUnified.HMatEquiv ℕ).symm B) - ((TowerUnified.HMatEquiv ℕ).symm A)) := by
      unfold TowerUnified.towerH; rw [equiv_sub]; exact hx
    have hy' : y ∈ TowerUnified.towerH T
        (((TowerUnified.HMatEquiv ℕ).symm B) - ((TowerUnified.HMatEquiv ℕ).symm A)) := by
      unfold TowerUnified.towerH; rw [equiv_sub]; exact hy
    exact hm.add (valid_of_mem hA) (valid_sub hA hB) hx' hy'
  map_comp {A B E x y} hA hB hE hx hy := by
    rw [map_eq hm hB hE hy, map_eq hm hA hB hx,
      map_eq hm hA hE (by
        have h := T.mul_mem hy hx
        rwa [show E - B + (B - A) = E - A by abel] at h)]
    have hx' : x ∈ TowerUnified.towerH T
        (((TowerUnified.HMatEquiv ℕ).symm B) - ((TowerUnified.HMatEquiv ℕ).symm A)) := by
      unfold TowerUnified.towerH; rw [equiv_sub]; exact hx
    have hy' : y ∈ TowerUnified.towerH T
        (((TowerUnified.HMatEquiv ℕ).symm E) - ((TowerUnified.HMatEquiv ℕ).symm B)) := by
      unfold TowerUnified.towerH; rw [equiv_sub]; exact hy
    have h := hm.mul (valid_of_mem hA) (valid_sub hA hB) (valid_sub hB hE) hx' hy'
    have hsum : ((TowerUnified.HMatEquiv ℕ).symm B - (TowerUnified.HMatEquiv ℕ).symm A) +
          ((TowerUnified.HMatEquiv ℕ).symm E - (TowerUnified.HMatEquiv ℕ).symm B) =
        (TowerUnified.HMatEquiv ℕ).symm E - (TowerUnified.HMatEquiv ℕ).symm A := by abel
    have hbase : (TowerUnified.HMatEquiv ℕ).symm A +
          ((TowerUnified.HMatEquiv ℕ).symm B - (TowerUnified.HMatEquiv ℕ).symm A) =
        (TowerUnified.HMatEquiv ℕ).symm B := by abel
    rw [hsum, hbase] at h
    exact h.symm

theorem linear : RadcomMegaC07C08.PenExt.Linear (F0 (W := W) (s := s) (m := m)) where
  map_sca {A} hA a := by
    rw [map_eq hm hA hA (by
      rw [sub_self]; exact scalar_mem_H0 a), sub_self]
    exact hlin (valid_of_mem hA) a

end A7Assembly
end
