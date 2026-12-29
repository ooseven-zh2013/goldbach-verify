import Mathlib

theorem Conjectures.Liuxiv.UnitaryNormSubgroup : (∀ (F E I : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
  [Fintype I] [DecidableEq I] (σ : E ≃ₐ[F] E),
  Module.finrank F E = 2 → σ ≠ 1 →
  ∀ H : Matrix I I E, H.det ≠ 0 → (H.map σ).transpose = H →
    ∃ U : Subgroup (Matrix.GeneralLinearGroup I E),
      (∀ A, A ∈ U ↔ (A.val.map σ).transpose * H * A.val = H) ∧
      ∀ A ∈ U, Algebra.norm F A.val.det = 1) := by
  intro F E I _ _ _ _ _ _ σ hfin hσ H hHdet _
  obtain ⟨t, ht⟩ : ∃ t : E, σ t ≠ t := by
    by_contra h
    push_neg at h
    apply hσ
    ext x
    simp [h x]
  have hli : LinearIndependent F ![1, t] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hg
    have key : g 0 = 0 ∧ g 1 = 0 := by
      by_cases hc : g 1 = 0
      · constructor
        · rw [hc, zero_smul] at hg
          have hg2 : algebraMap F E (g 0) = 0 := by
            simpa [Algebra.smul_def] using hg
          exact (map_eq_zero_iff _
            (FaithfulSMul.algebraMap_injective F E)).mp hg2
        · exact hc
      · exfalso
        apply ht
        have h1 : algebraMap F E (g 1) * t = algebraMap F E (-g 0) := by
          have h2 := hg
          simp only [Algebra.smul_def, mul_one] at h2
          rw [map_neg]
          linear_combination h2
        have h3 : t = algebraMap F E (-g 0 / g 1) := by
          have hc' : algebraMap F E (g 1) ≠ 0 := by
            exact fun h => hc ((map_eq_zero_iff _
              (FaithfulSMul.algebraMap_injective F E)).mp h)
          calc t = (algebraMap F E (g 1))⁻¹ * (algebraMap F E (g 1) * t) := by
                rw [← mul_assoc, inv_mul_cancel₀ hc', one_mul]
            _ = algebraMap F E (-g 0 / g 1) := by
                rw [h1, map_div₀, div_eq_mul_inv, mul_comm]
        rw [h3]
        exact σ.commutes _
    intro i
    fin_cases i
    · exact key.1
    · exact key.2
  set b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hfin]) with hbdef
  have hb0 : b 0 = 1 := by simp [hbdef]
  have hb1 : b 1 = t := by simp [hbdef]
  have coord : ∀ x : E, ∃ u v : F,
      x = algebraMap F E u + algebraMap F E v * t := by
    intro x
    refine ⟨b.repr x 0, b.repr x 1, ?_⟩
    have h := b.sum_repr x
    rw [Fin.sum_univ_two, hb0, hb1] at h
    exact h.symm.trans (by simp only [Algebra.smul_def, mul_one])
  have repr_coord : ∀ (x : E) (u v : F),
      x = algebraMap F E u + algebraMap F E v * t →
      b.repr x 0 = u ∧ b.repr x 1 = v := by
    intro x u v hx
    have hx' : x = u • b 0 + v • b 1 := by
      rw [hx, hb0, hb1]
      simp [Algebra.smul_def]
    constructor <;> rw [hx'] <;> simp
  obtain ⟨p, q, ht2⟩ := coord (t ^ 2)
  have hσt : σ t = algebraMap F E q - t := by
    have h1 : (σ t) ^ 2 = algebraMap F E p + algebraMap F E q * σ t := by
      have h2 := congrArg σ ht2
      simpa [map_pow, map_add, map_mul, σ.commutes] using h2
    have hfactor : (σ t - t) * (σ t + t - algebraMap F E q) = 0 := by
      linear_combination h1 - ht2
    rcases mul_eq_zero.mp hfactor with h | h
    · exfalso
      exact ht (sub_eq_zero.mp h)
    · linear_combination h
  have norm_formula : ∀ d : E, algebraMap F E (Algebra.norm F d) = d * σ d := by
    intro d
    obtain ⟨a, c, hd⟩ := coord d
    have hσd : σ d = algebraMap F E a + algebraMap F E c * σ t := by
      rw [hd]
      simp [map_add, map_mul, σ.commutes]
    have hdt : d * t = algebraMap F E (c * p) + algebraMap F E (a + c * q) * t := by
      rw [hd]
      simp only [map_add, map_mul]
      linear_combination (algebraMap F E c) * ht2
    have hnorm : Algebra.norm F d = a * (a + c * q) - c * p * c := by
      have hlmul : ∀ y : E, Algebra.lmul F E d y = d * y := fun y => rfl
      rw [Algebra.norm_apply, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
      have e00 : LinearMap.toMatrix b b (Algebra.lmul F E d) 0 0 = a := by
        simp only [LinearMap.toMatrix_apply, hb0, hlmul, mul_one]
        exact (repr_coord d a c hd).1
      have e10 : LinearMap.toMatrix b b (Algebra.lmul F E d) 1 0 = c := by
        simp only [LinearMap.toMatrix_apply, hb0, hlmul, mul_one]
        exact (repr_coord d a c hd).2
      have e01 : LinearMap.toMatrix b b (Algebra.lmul F E d) 0 1 = c * p := by
        simp only [LinearMap.toMatrix_apply, hb1, hlmul]
        exact (repr_coord (d * t) (c * p) (a + c * q) hdt).1
      have e11 : LinearMap.toMatrix b b (Algebra.lmul F E d) 1 1 = a + c * q := by
        simp only [LinearMap.toMatrix_apply, hb1, hlmul]
        exact (repr_coord (d * t) (c * p) (a + c * q) hdt).2
      rw [e00, e11, e01, e10]
    rw [hnorm]
    simp only [map_sub, map_add, map_mul]
    rw [hσd, hd, hσt]
    linear_combination ((algebraMap F E c) ^ 2) * ht2
  let φ : E →+* E := σ.toRingHom
  have hmap : ∀ M : Matrix I I E, M.map σ = M.map φ := fun M => rfl
  have hmap_mul : ∀ M N : Matrix I I E,
      (M * N).map σ = M.map σ * N.map σ := by
    intro M N
    rw [hmap, hmap, hmap, Matrix.map_mul]
  have hmap_one : (1 : Matrix I I E).map σ = 1 := by
    rw [hmap]
    exact Matrix.map_one φ (map_zero φ) (map_one φ)
  refine ⟨{ carrier := {A | (A.val.map σ).transpose * H * A.val = H},
            one_mem' := ?_, mul_mem' := ?_, inv_mem' := ?_ }, ?_, ?_⟩
  · intro A B hA hB
    have hA' : (A.val.map σ).transpose * H * A.val = H := hA
    have hB' : (B.val.map σ).transpose * H * B.val = H := hB
    show (((A * B).val.map σ).transpose * H * (A * B).val = H)
    have hval : (A * B).val = A.val * B.val := rfl
    rw [hval, hmap_mul, Matrix.transpose_mul]
    calc (B.val.map σ).transpose * (A.val.map σ).transpose * H * (A.val * B.val)
        = (B.val.map σ).transpose * ((A.val.map σ).transpose * H * A.val) *
            B.val := by simp only [mul_assoc]
      _ = (B.val.map σ).transpose * H * B.val := by rw [hA']
      _ = H := hB'
  · show ((1 : Matrix.GeneralLinearGroup I E).val.map σ).transpose * H *
        (1 : Matrix.GeneralLinearGroup I E).val = H
    simp [hmap_one]
  · intro A hA
    have hA' : (A.val.map σ).transpose * H * A.val = H := hA
    show (((A⁻¹).val.map σ).transpose * H * (A⁻¹).val = H)
    have hinvval : (A⁻¹).val = A.inv := rfl
    have hAAinv : A.val * A.inv = 1 := A.val_inv
    have hmapinv : (A.val.map σ) * (A.inv.map σ) = 1 := by
      rw [← hmap_mul, hAAinv, hmap_one]
    rw [hinvval]
    calc (A.inv.map σ).transpose * H * A.inv
        = (A.inv.map σ).transpose * ((A.val.map σ).transpose * H * A.val) *
            A.inv := by rw [hA']
      _ = ((A.inv.map σ).transpose * (A.val.map σ).transpose) * H *
            (A.val * A.inv) := by simp only [mul_assoc]
      _ = H := by
          rw [← Matrix.transpose_mul, hmapinv, hAAinv]
          simp
  · intro A
    exact Iff.rfl
  · intro A hA
    have hA' : (A.val.map σ).transpose * H * A.val = H := hA
    have hdet : σ A.val.det * A.val.det = 1 := by
      have h := congrArg Matrix.det hA'
      simp only [Matrix.det_mul, Matrix.det_transpose] at h
      have hdetmap : (A.val.map φ).det = φ A.val.det :=
        (RingHom.map_det φ A.val).symm
      have hφ : ∀ x : E, φ x = σ x := fun x => rfl
      rw [hmap, hdetmap, hφ] at h
      have h2 : (σ A.val.det * A.val.det) * H.det = 1 * H.det := by
        linear_combination h
      exact mul_right_cancel₀ hHdet h2
    apply FaithfulSMul.algebraMap_injective F E
    rw [norm_formula A.val.det, map_one, mul_comm]
    exact hdet
