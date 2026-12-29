import Mathlib
#check @isLocallyConstant_iff_eventually_eq
#check @IsLocallyConstant.sum
#check @IsLocallyConstant.add
#check @IsClosed.isClosedEmbedding_subtypeVal
#check @IsClosedEmbedding.isCompact_preimage
#check @IsCompact.mul
#check @IsCompact.inv
#check @exists_isCompact_mem_nhds
#check @IsCompact.exists_mem_nhds
#check @MeasureTheory.integral_biUnion_finset
#check @MeasureTheory.integral_iUnion
#check @MeasureTheory.integral_finset_sum_measure
#check @MeasureTheory.Measure.map_mul_left_eq_self
#check @MeasureTheory.Measure.haarScalarFactor_pos_of_isHaarMeasure
#check @MeasureTheory.Measure.map_mul_right_eq_smul_haarScalarFactor
#check @MeasureTheory.integral_mul_right_eq_haarScalarFactor_smul
#check @MeasureTheory.Measure.IsHaarMeasure.integral_mul_right
#check @Homeomorph.measurableEmbedding
#check @MeasureTheory.setIntegral_map
#check @MeasureTheory.integral_map_equiv
#check @eventually_of_mem
#check @Filter.EventuallyEq.eventually_eq
#check @Summable.hasSum
#check @summable_of_finite_support
#check @Function.support_subset_iff
#check @tsum_subtype_eq_of_support_subset
#check @LinearMap.comp_sum
#check @Finset.sum_comp
#check @LinearMap.sum_comp
#check @Module.finrank_pos
#check @Submodule.exists_mem_ne_zero_of_ne_bot
#check @Nat.card_pos
#check @IsOpen.trans
#check @IsOpenEmbedding.isOpenMap
#check @Continuous.mul_left
#check @continuous_mul_left
#check @MeasureTheory.IntegrableOn.mono_set
#check @MeasureTheory.Measure.restrict_restrict
#check @Set.PairwiseDisjoint
#check @Finset.set_biUnion_coe

namespace V249

variable {A V : Type} [Group A] [Finite A] [AddCommGroup V] [Module ℂ V]
  (σ : A →* (V ≃ₗ[ℂ] V))

lemma sigma_mul_apply (a b : A) (v : V) : σ (a * b) v = σ a (σ b v) := by
  rw [map_mul]; rfl

lemma sum_sigma_apply_fixed (v : V) (b : A) :
    σ b ((∑ a, (σ a).toLinearMap) v) = (∑ a, (σ a).toLinearMap) v := by
  rw [LinearMap.sum_apply, map_sum]
  simp only [LinearEquiv.coe_coe]
  rw [← Equiv.sum_comp (Equiv.mulLeft b) (fun a => σ a v)]
  apply Finset.sum_congr rfl
  intro a _
  rw [sigma_mul_apply]

lemma sum_sigma_eq_zero_of_fixed_trivial
    (hfix : ∀ v : V, (∀ a : A, σ a v = v) → v = 0) :
    (∑ a, (σ a).toLinearMap) = 0 := by
  ext v
  simp only [LinearMap.zero_apply]
  apply hfix
  intro b
  exact sum_sigma_apply_fixed σ v b

lemma trace_sum_sigma (W : Submodule ℂ V)
    (hW : ∀ v : V, v ∈ W ↔ ∀ a : A, σ a v = v) :
    LinearMap.trace ℂ V (∑ a, (σ a).toLinearMap)
      = (Nat.card A : ℂ) * Module.finrank ℂ W := by
  have hcard : (Nat.card A : ℂ) ≠ 0 := by
    exact_mod_cast Nat.card_pos.ne'
  set S : V →ₗ[ℂ] V := ∑ a, (σ a).toLinearMap with hS
  set E : V →ₗ[ℂ] V := (Nat.card A : ℂ)⁻¹ • S with hE
  have hproj : LinearMap.IsProj W E := by
    constructor
    · intro x hx
      have hSx : S x = (Nat.card A : ℂ) • x := by
        rw [hS, LinearMap.sum_apply]
        simp only [LinearEquiv.coe_coe, (hW x).mp hx]
        rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]
        simp [nsmul_eq_smul_cast ℂ]
      rw [hE]
      simp [LinearMap.smul_apply, hSx, smul_smul, hcard]
    · intro x
      rw [hW]
      intro b
      have : σ b (E x) = E x := by
        rw [hE]
        simp only [LinearMap.smul_apply, map_smul]
        congr 1
        exact sum_sigma_apply_fixed σ x b
      exact this
  have htraceE : LinearMap.trace ℂ V E = Module.finrank ℂ W :=
    LinearMap.IsProj.trace hproj
  have hSE : S = (Nat.card A : ℂ) • E := by
    rw [hE, smul_smul, mul_inv_cancel₀ hcard, one_smul]
  rw [← hS, hSE, map_smul, htraceE, smul_eq_mul]

end V249


open Topology Filter

namespace V249

-- B1 finite support
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

lemma finite_support (Γ K : Subgroup G) [DiscreteTopology Γ]
    (hΓ : IsClosed (Γ : Set G)) (hK : IsCompact (K : Set G)) (g : G) :
    {γ : Γ | γ.val * g ∈ K}.Finite := by
  have hmap : IsClosedEmbedding (fun γ : Γ => γ.val * g) := by
    have h1 : IsClosedEmbedding (fun γ : Γ => γ.val) :=
      hΓ.isClosedEmbedding_subtypeVal
    have h2 : IsClosedEmbedding (fun x : G => x * g) :=
      (Homeomorph.mulRight g).isClosedEmbedding
    exact h2.comp h1
  have hcomp : IsCompact {γ : Γ | γ.val * g ∈ K} := by
    have : {γ : Γ | γ.val * g ∈ K} = (fun γ : Γ => γ.val * g) ⁻¹' (K : Set G) := rfl
    rw [this]
    exact hmap.isCompact_preimage hK
  exact hcomp.finite_of_discrete

lemma finite_near (Γ K : Subgroup G) [DiscreteTopology Γ]
    (hΓ : IsClosed (Γ : Set G)) (hK : IsCompact (K : Set G))
    {C : Set G} (hC : IsCompact C) :
    {γ : Γ | ∃ x ∈ C, γ.val * x ∈ K}.Finite := by
  have hset : {γ : Γ | ∃ x ∈ C, γ.val * x ∈ K}
      = Subtype.val ⁻¹' ((K : Set G) * C⁻¹) := by
    ext γ
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_mul, Set.mem_inv]
    constructor
    · rintro ⟨x, hxC, hxK⟩
      exact ⟨γ.val * x, hxK, x⁻¹, hxC, by group⟩
    · rintro ⟨k, hkK, y, hyC, hky⟩
      refine ⟨y⁻¹, by simpa using hyC, ?_⟩
      have : γ.val = k * y := hky.symm
      rw [this]
      simpa using hkK
  have hcomp : IsCompact {γ : Γ | ∃ x ∈ C, γ.val * x ∈ K} := by
    rw [hset]
    exact hΓ.isClosedEmbedding_subtypeVal.isCompact_preimage (hK.mul hC.inv)
  exact hcomp.finite_of_discrete

end V249
