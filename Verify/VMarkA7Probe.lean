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
#check @SeedEcTower.HMat.Step.axis
#check @SeedC03.Sheet.Arr.im_copair
#check @SeedC03.Sheet.Arr.im_neg
#check @SeedC03.Sheet.Arr.im_le_full
#check @SeedC03.Sheet.Ob.rk_eq_zero
#check @TowerUnified.hmat_on_iff
#check @TowerUnified.hmat_step_iff
#check @TowerUnified.hmatEquiv_add
#check @SeedEcTower.Tower.one_mem
#check @SeedEcTower.Tower.scalar_mem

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
  exact ⟨hb.1.sub ha.1, hb.2.sub ha.2⟩

end A7Assembly
end
