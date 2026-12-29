import Mathlib
#print IsLocallyConstant
#print LinearMap.IsProj
#check @isLocallyConstant_of_eventually_eq
#check @local_compact_nhds
#check @Filter.eventually_all_finset
#check @MeasureTheory.Measure.haarScalarFactor_smul_map_mul_right
#check @MeasureTheory.Measure.smul_haarScalarFactor_map_mul_right
#check @MeasureTheory.Measure.map_mul_right_haarScalarFactor
#check @MeasureTheory.Measure.IsHaarMeasure.exists_smul_eq
#check @MeasureTheory.Measure.isHaarMeasure_unique
#check @MeasureTheory.Measure.IsHaarMeasure.map_mul_right
#check @MeasureTheory.Measure.map_mul_left_haarScalarFactor
#check @MeasureTheory.integral_finset_sum
#check @MeasureTheory.integral_smul_measure
#check @IsLocallyConstant.const
#check @Continuous.aestronglyMeasurable
#check @MeasureTheory.Measure.restrict_map
#check @Homeomorph.isClosedEmbedding
#check @IsCompact.exists_isOpen_subset
#check @exists_compact_subset


namespace V249

variable {A V : Type} [Group A] [Fintype A] [AddCommGroup V] [Module ℂ V]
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
    · intro x
      rw [hW]
      intro b
      have : σ b (E x) = E x := by
        rw [hE]
        simp only [LinearMap.smul_apply, map_smul]
        congr 1
        exact sum_sigma_apply_fixed σ x b
      exact this
    · intro x hx
      have hSx : S x = (Nat.card A : ℂ) • x := by
        rw [hS, LinearMap.sum_apply]
        simp only [LinearEquiv.coe_coe, (hW x).mp hx]
        rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]
        simp [nsmul_eq_smul_cast ℂ]
      rw [hE]
      simp [LinearMap.smul_apply, hSx, smul_smul, hcard]
  have htraceE : LinearMap.trace ℂ V E = Module.finrank ℂ W :=
    LinearMap.IsProj.trace hproj
  have hSE : S = (Nat.card A : ℂ) • E := by
    rw [hE, smul_smul, mul_inv_cancel₀ hcard, one_smul]
  rw [← hS, hSE, LinearMap.trace_smul, htraceE]

end V249


open Topology Filter
open scoped Pointwise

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
  exact isCompact_iff_finite.mp hcomp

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
  exact isCompact_iff_finite.mp hcomp

end V249


open Topology Filter

namespace V249

variable {G F V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [Group F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

lemma phi_locallyConstant (K : Subgroup G) (hKopen : IsOpen (K : Set G))
    (hKclosed : IsClosed (K : Set G)) (r : K →* F)
    (hrker : IsOpen (r.ker : Set K)) (ρ : F →* (V ≃ₗ[ℂ] V)) :
    IsLocallyConstant (fun g : G => if h : g ∈ K then
      LinearMap.trace ℂ V (ρ (r ⟨g, h⟩)).toLinearMap else 0) := by
  apply isLocallyConstant_of_eventually_eq
  intro x
  by_cases hx : x ∈ K
  · -- fiber of r over r ⟨x,hx⟩ is open in K, its image open in G
    have hfiber : IsOpen {k : K | r k = r ⟨x, hx⟩} := by
      have hset : {k : K | r k = r ⟨x, hx⟩}
          = (fun k : K => (⟨x, hx⟩ : K)⁻¹ * k) ⁻¹' (r.ker : Set K) := by
        ext k
        simp only [Set.mem_setOf_eq, Set.mem_preimage, MonoidHom.mem_ker,
          map_mul, map_inv]
        constructor
        · intro h; rw [h]; simp
        · intro h
          have := congrArg (fun y => r ⟨x, hx⟩ * y) h
          simpa using this
      rw [hset]
      exact hrker.preimage (continuous_const.mul continuous_id)
    have hU : IsOpen (Subtype.val '' {k : K | r k = r ⟨x, hx⟩}) :=
      hKopen.trans hfiber
    have hxU : x ∈ Subtype.val '' {k : K | r k = r ⟨x, hx⟩} :=
      ⟨⟨x, hx⟩, rfl, rfl⟩
    filter_upwards [hU.mem_nhds hxU] with y hy
    obtain ⟨k, hk, rfl⟩ := hy
    simp only [dif_pos k.property, dif_pos hx]
    congr 2
    exact hk
  · have hU : IsOpen (K : Set G)ᶜ := hKclosed.isOpen_compl
    filter_upwards [hU.mem_nhds hx] with y hy
    simp [dif_neg hy, dif_neg hx]

end V249


open Topology Filter

namespace V249

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G]

-- assumes finite_near from segB
lemma periodize_locallyConstant (Γ K : Subgroup G) [DiscreteTopology Γ]
    (hΓ : IsClosed (Γ : Set G)) (hK : IsCompact (K : Set G))
    (φ : G → ℂ) (hφ : IsLocallyConstant φ)
    (hφ0 : ∀ g : G, g ∉ K → φ g = 0) :
    IsLocallyConstant (fun g : G => ∑' γ : Γ, φ (γ.val * g)) := by
  apply isLocallyConstant_of_eventually_eq
  intro g0
  obtain ⟨C, ⟨hCnhds, hCcomp⟩, -⟩ :=
    (local_compact_nhds g0).mem_iff.mp Filter.univ_mem
  have hAfin := finite_near Γ K hΓ hK hCcomp (C := C)
  set A : Finset Γ := hAfin.toFinset with hA
  have hsum : ∀ x ∈ C, (∑' γ : Γ, φ (γ.val * x))
      = ∑ γ ∈ A, φ (γ.val * x) := by
    intro x hxC
    apply tsum_eq_sum
    intro γ hγ
    apply hφ0
    intro hγx
    apply hγ
    rw [hA, Set.Finite.mem_toFinset]
    exact ⟨x, hxC, hγx⟩
  have hg0C : g0 ∈ C := mem_of_mem_nhds hCnhds
  have hev : ∀ᶠ x in 𝓝 g0, ∀ γ ∈ A, φ (γ.val * x) = φ (γ.val * g0) := by
    rw [Filter.eventually_all_finset]
    intro γ _
    have h1 : IsLocallyConstant (fun x : G => φ (γ.val * x)) :=
      hφ.comp_continuous (continuous_const.mul continuous_id)
    exact h1.eventually_eq g0
  filter_upwards [hCnhds, hev] with x hxC hxeq
  rw [hsum x hxC, hsum g0 hg0C]
  exact Finset.sum_congr rfl hxeq

end V249
