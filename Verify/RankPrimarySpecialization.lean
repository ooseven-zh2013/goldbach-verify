import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank

set_option maxHeartbeats 1200000 in
theorem Conjectures.CenterManuscripts.RankPrimarySpecialization : (by
  classical
  exact let A := ℚ × ℚ × ℚ × ℚ × ℚ; let W := fun a : A => (⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∃ F : A →. ℕ, Partrec F ∧ ∀ a : A, ∀ [h : (W a).IsElliptic], let L := AlgebraicClosure ℚ; let G := L ≃ₐ[ℚ] L; let B := ((W a).toAffine.baseChange L).Point; let act := fun σ : G => WeierstrassCurve.Affine.Point.map (W' := (W a).toAffine) σ.toAlgHom; let lc := fun (z : G → B) (V : Type) [Field V] [Algebra ℚ V] => ∀ ι : L →ₐ[ℚ] AlgebraicClosure V, ∃ P : ((W a).toAffine.baseChange (AlgebraicClosure V)).Point, ∀ (τ : AlgebraicClosure V ≃ₐ[V] AlgebraicClosure V) (σ : G), (∀ x, τ (ι x) = ι (σ x)) → WeierstrassCurve.Affine.Point.map (W' := (W a).toAffine) ι (z σ) = WeierstrassCurve.Affine.Point.map (W' := (W a).toAffine) τ.toAlgHom P - P; let Z := fun z : G → B => IsLocallyConstant z ∧ (∀ σ τ, z (σ * τ) = z σ + act σ (z τ)) ∧ (∀ v : NumberField.InfinitePlace ℚ, lc z v.Completion) ∧ ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), lc z (v.adicCompletion ℚ); let X := fun p : ℕ => Quot (fun z w : {z : G → B // Z z ∧ ∃ j : ℕ, ∃ P : B, ∀ σ, (p^j) • z σ = act σ P - P} => ∃ T : B, ∀ σ, z.val σ - w.val σ = act σ T - T); (∃ p : ℕ, Nat.Prime p ∧ Finite (X p)) → ∃ r ∈ F a, r = Module.finrank ℤ (W a).toAffine.Point) := by
  classical
  intro A W
  obtain ⟨F₀, hF, spec⟩ := Conjectures.CenterManuscripts.FieldPrimaryRank
  have hvalid : minpoly ℚ (0 : ℚ) = FieldSysCommon.pol [0,1] ∧
      Algebra.adjoin ℚ ({(0 : ℚ)} : Set ℚ) = ⊤ := by
    constructor
    · simp [FieldSysCommon.pol_cons, minpoly.zero, show FieldSysCommon.pol [] = 0 by rfl]
    · exact eq_top_iff.mpr fun q _ => (Algebra.adjoin ℚ ({(0 : ℚ)} : Set ℚ)).algebraMap_mem q
  let code := fun a : A => (([0,1] : List ℚ), [a.1], [a.2.1], [a.2.2.1],
    [a.2.2.2.1], [a.2.2.2.2])
  have codeC : Computable code := by
    have sing : Computable (fun q : ℚ => [q]) :=
      (Primrec.list_cons.comp Primrec.id (Primrec.const [])).to_comp
    exact (Computable.const _).pair ((sing.comp Computable.fst).pair
      ((sing.comp (Computable.fst.comp Computable.snd)).pair
      ((sing.comp (Computable.fst.comp (Computable.snd.comp Computable.snd))).pair
      ((sing.comp (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))).pair
        (sing.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))))))
  refine ⟨fun a => F₀ (code a), hF.comp codeC, ?_⟩
  intro a h
  have cv (q : ℚ) : FieldSysCommon.val (0 : ℚ) [q] = q := by
    simp [FieldSysCommon.val_cons]
  let E : WeierstrassCurve ℚ := (⟨FieldSysCommon.val (0 : ℚ) [a.1],
      FieldSysCommon.val (0 : ℚ) [a.2.1],
      FieldSysCommon.val (0 : ℚ) [a.2.2.1],
      FieldSysCommon.val (0 : ℚ) [a.2.2.2.1],
      FieldSysCommon.val (0 : ℚ) [a.2.2.2.2]⟩ : WeierstrassCurve ℚ)
  have ec : E = W a := by simp only [E, cv, W]
  let good (V : WeierstrassCurve ℚ) (dec : DecidableEq ℚ) : Prop :=
    letI : DecidableEq ℚ := dec
    ∀ (_e : V.IsElliptic),
    let L := AlgebraicClosure ℚ; let G := L ≃ₐ[ℚ] L; let B := (V.toAffine.baseChange L).Point; let act := fun σ : G => WeierstrassCurve.Affine.Point.map (W' := V.toAffine) σ.toAlgHom; let lc := fun (z : G → B) (V' : Type) [Field V'] [Algebra ℚ V'] => ∀ ι : L →ₐ[ℚ] AlgebraicClosure V', ∃ P : (V.toAffine.baseChange (AlgebraicClosure V')).Point, ∀ (τ : AlgebraicClosure V' ≃ₐ[V'] AlgebraicClosure V') (σ : G), (∀ x, τ (ι x) = ι (σ x)) → WeierstrassCurve.Affine.Point.map (W' := V.toAffine) ι (z σ) = WeierstrassCurve.Affine.Point.map (W' := V.toAffine) τ.toAlgHom P - P; let Z := fun z : G → B => IsLocallyConstant z ∧ (∀ σ τ, z (σ * τ) = z σ + act σ (z τ)) ∧ (∀ v : NumberField.InfinitePlace ℚ, lc z v.Completion) ∧ ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), lc z (v.adicCompletion ℚ); let X := fun p : ℕ => Quot (fun z w : {z : G → B // Z z ∧ ∃ j : ℕ, ∃ P : B, ∀ σ, (p^j) • z σ = act σ P - P} => ∃ T : B, ∀ σ, z.val σ - w.val σ = act σ T - T); (∃ p : ℕ, Nat.Prime p ∧ Finite (X p)) → ∃ r ∈ F₀ (code a), r = Module.finrank ℤ V.toAffine.Point
  have aux : good E (Classical.typeDecidableEq ℚ) := by
    intro inst
    exact @spec ℚ _ _ 0 [0,1] hvalid [a.1] [a.2.1] [a.2.2.1] [a.2.2.2.1] [a.2.2.2.2] inst
  have ed : Classical.typeDecidableEq ℚ = (inferInstance : DecidableEq ℚ) :=
    Subsingleton.elim _ _
  rw [ec, ed] at aux
  exact aux h
