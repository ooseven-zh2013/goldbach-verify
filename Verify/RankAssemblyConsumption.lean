import Mathlib
import Verify.RankPrimarySpecialization

set_option maxHeartbeats 1200000 in
theorem rank_assembly_consumption : (by
  classical
  exact (let A := ℚ × ℚ × ℚ × ℚ × ℚ; let W := fun a : A => (⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a : A, ∀ [h : (W a).IsElliptic], let L := AlgebraicClosure ℚ; let G := L ≃ₐ[ℚ] L; let B := ((W a).toAffine.baseChange L).Point; let act := fun σ : G => WeierstrassCurve.Affine.Point.map (W' := (W a).toAffine) σ.toAlgHom; let lc := fun (z : G → B) (V : Type) [Field V] [Algebra ℚ V] => ∀ ι : L →ₐ[ℚ] AlgebraicClosure V, ∃ P : ((W a).toAffine.baseChange (AlgebraicClosure V)).Point, ∀ (τ : AlgebraicClosure V ≃ₐ[V] AlgebraicClosure V) (σ : G), (∀ x, τ (ι x) = ι (σ x)) → WeierstrassCurve.Affine.Point.map (W' := (W a).toAffine) ι (z σ) = WeierstrassCurve.Affine.Point.map (W' := (W a).toAffine) τ.toAlgHom P - P; let Z := fun z : G → B => IsLocallyConstant z ∧ (∀ σ τ, z (σ * τ) = z σ + act σ (z τ)) ∧ (∀ v : NumberField.InfinitePlace ℚ, lc z v.Completion) ∧ ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), lc z (v.adicCompletion ℚ); let X := fun p : ℕ => Quot (fun z w : {z : G → B // Z z ∧ ∃ j : ℕ, ∃ P : B, ∀ σ, (p^j) • z σ = act σ P - P} => ∃ T : B, ∀ σ, z.val σ - w.val σ = act σ T - T); ∃ p : ℕ, Nat.Prime p ∧ Finite (X p)) →
    (let A := ℚ × ℚ × ℚ × ℚ × ℚ; let W := fun a : A => (⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∃ r : A → ℕ, Computable r ∧ (∀ a : A, ¬ (W a).IsElliptic → r a = 0) ∧ ∀ a : A, ∀ [h : (W a).IsElliptic], r a = Module.finrank ℤ (W a).toAffine.Point)) := by
  classical
  intro H A W
  obtain ⟨F, hF, spec⟩ := Conjectures.CenterManuscripts.RankPrimarySpecialization
  have discC : Computable (fun a : A => (W a).Δ) := by
    have c1 : Computable (fun a : A => a.1) := Computable.fst
    have c2 : Computable (fun a : A => a.2.1) := Computable.fst.comp Computable.snd
    have c3 : Computable (fun a : A => a.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have c4 : Computable (fun a : A => a.2.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have c6 : Computable (fun a : A => a.2.2.2.2) :=
      Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have negC : Computable (fun q : ℚ => -q) := by
      simpa using FieldSysCommon.qmul.comp (Computable.const (-1 : ℚ)) (Computable.id : Computable (fun x : ℚ => x))
    have subC : Computable₂ (fun a b : ℚ => a - b) := by
      simpa only [sub_eq_add_neg] using
        (FieldSysCommon.qadd.comp (Computable.fst : Computable (@Prod.fst ℚ ℚ))
          (negC.comp Computable.snd)).to₂
    have sqC : Computable (fun a : ℚ => a^2) := by
      simpa only [pow_two, id_eq] using FieldSysCommon.qmul.comp Computable.id Computable.id
    have cubeC : Computable (fun a : ℚ => a^3) := by
      simpa only [pow_succ _ 2, id_eq] using FieldSysCommon.qmul.comp sqC Computable.id
    have b2 : Computable (fun a => (W a).b₂) :=
      FieldSysCommon.qadd.comp (sqC.comp c1) (FieldSysCommon.qmul.comp (Computable.const 4) c2)
    have b4 : Computable (fun a => (W a).b₄) :=
      FieldSysCommon.qadd.comp (FieldSysCommon.qmul.comp (Computable.const 2) c4)
        (FieldSysCommon.qmul.comp c1 c3)
    have b6 : Computable (fun a => (W a).b₆) :=
      FieldSysCommon.qadd.comp (sqC.comp c3) (FieldSysCommon.qmul.comp (Computable.const 4) c6)
    have b8 : Computable (fun a => (W a).b₈) :=
      subC.comp (FieldSysCommon.qadd.comp
        (subC.comp (FieldSysCommon.qadd.comp (FieldSysCommon.qmul.comp (sqC.comp c1) c6)
          (FieldSysCommon.qmul.comp (FieldSysCommon.qmul.comp (Computable.const 4) c2) c6))
          (FieldSysCommon.qmul.comp (FieldSysCommon.qmul.comp c1 c3) c4))
        (FieldSysCommon.qmul.comp c2 (sqC.comp c3))) (sqC.comp c4)
    exact FieldSysCommon.qadd.comp
      (subC.comp (subC.comp (FieldSysCommon.qmul.comp (negC.comp (sqC.comp b2)) b8)
        (FieldSysCommon.qmul.comp (Computable.const 8) (cubeC.comp b4)))
        (FieldSysCommon.qmul.comp (Computable.const 27) (sqC.comp b6)))
      (FieldSysCommon.qmul.comp (FieldSysCommon.qmul.comp
        (FieldSysCommon.qmul.comp (Computable.const 9) b2) b4) b6)
  let G : A →. ℕ := fun a =>
    bif decide ((W a).Δ = 0) then Part.some 0 else F a
  have hG : Partrec G := by
    have test : Computable (fun a : A => decide ((W a).Δ = 0)) :=
      Primrec.eq.decide.to_comp.comp discC (Computable.const 0)
    exact Partrec.cond test (Computable.const 0).partrec hF
  let r : A → ℕ := fun a =>
    if (W a).IsElliptic then Module.finrank ℤ (W a).toAffine.Point else 0
  refine ⟨r, hG.of_eq_tot ?_, ?_, ?_⟩
  · intro a
    by_cases hel : (W a).IsElliptic
    · haveI := hel
      have hd : (W a).Δ ≠ 0 := (W a).isUnit_Δ.ne_zero
      obtain ⟨v, hv, hvr⟩ := spec a (H a)
      simpa [G, r, hel, hd, hvr] using hv
    · have hd : (W a).Δ = 0 := by
        simpa [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero] using hel
      simp [G, r, hel, hd]
  · intro a ha
    simp [r, ha]
  · intro a h
    simp [r, h]
