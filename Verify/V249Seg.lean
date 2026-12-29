import Mathlib
#check @TopologicalSpace.SecondCountableTopology.of_subtype
#check @IsClosed.locallyCompactSpace
#check @IsClosed.locallyCompactSpace_of_isClosed
example {G : Type} [Group G] [TopologicalSpace G] [SecondCountableTopology G]
    (U : Subgroup G) : SecondCountableTopology U := by infer_instance
example {G : Type} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    (U : Subgroup G) (hU : IsClosed (U : Set G)) : LocallyCompactSpace U := by
  exact?


namespace V249

variable {A V : Type} [Group A] [Fintype A] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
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
  show σ b (σ a v) = σ (b * a) v
  exact (sigma_mul_apply σ b a v).symm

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
        simp [Nat.cast_smul_eq_nsmul]
      rw [hE]
      simp [LinearMap.smul_apply, hSx, smul_smul, hcard]
  have htraceE : LinearMap.trace ℂ V E = Module.finrank ℂ W :=
    LinearMap.IsProj.trace hproj
  have hSE : S = (Nat.card A : ℂ) • E := by
    rw [hE, smul_smul, mul_inv_cancel₀ hcard, one_smul]
  rw [hSE, map_smul, htraceE, smul_eq_mul]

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
      exact ⟨γ.val * x, hxK, x⁻¹, by simpa using hxC, by group⟩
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


open Topology Filter

namespace V249

variable {G F V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [Group F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]


lemma isLocallyConstant_of_eventually {X Y : Type} [TopologicalSpace X] {f : X → Y}
    (h : ∀ x : X, ∀ᶠ y in 𝓝 x, f y = f x) : IsLocallyConstant f := by
  intro s
  rw [isOpen_iff_mem_nhds]
  intro x hx
  filter_upwards [h x] with y hy
  show f y ∈ s
  rw [hy]
  exact hx

lemma phi_locallyConstant (K : Subgroup G) (hKopen : IsOpen (K : Set G))
    (hKclosed : IsClosed (K : Set G)) (r : K →* F)
    (hrker : IsOpen (r.ker : Set K)) (ρ : F →* (V ≃ₗ[ℂ] V)) :
    IsLocallyConstant (fun g : G => @dite ℂ (g ∈ K) (Classical.propDecidable _)
      (fun h => LinearMap.trace ℂ V (ρ (r ⟨g, h⟩)).toLinearMap) (fun _ => 0)) := by
  apply isLocallyConstant_of_eventually
  intro x
  by_cases hx : x ∈ K
  · -- fiber of r over r ⟨x,hx⟩ is open in K, its image open in G
    have hfiber : IsOpen {k : K | r k = r ⟨x, hx⟩} := by
      have hset : {k : K | r k = r ⟨x, hx⟩}
          = (fun k : K => (⟨x, hx⟩ : K)⁻¹ * k) ⁻¹' (r.ker : Set K) := by
        ext k
        simp only [Set.mem_setOf_eq, Set.mem_preimage, SetLike.mem_coe,
          MonoidHom.mem_ker, map_mul, map_inv]
        constructor
        · intro h; rw [h]; simp
        · intro h
          have := congrArg (fun y => r ⟨x, hx⟩ * y) h
          simpa using this
      rw [hset]
      exact hrker.preimage (continuous_const.mul continuous_id)
    have hU : IsOpen (Subtype.val '' {k : K | r k = r ⟨x, hx⟩}) :=
      hfiber.trans hKopen
    have hxU : x ∈ Subtype.val '' {k : K | r k = r ⟨x, hx⟩} :=
      ⟨⟨x, hx⟩, rfl, rfl⟩
    filter_upwards [hU.mem_nhds hxU] with y hy
    obtain ⟨k, hk, rfl⟩ := hy
    simp only [dif_pos k.property, dif_pos hx]
    have hk' : r k = r ⟨x, hx⟩ := hk
    show LinearMap.trace ℂ V (ρ (r k)).toLinearMap
      = LinearMap.trace ℂ V (ρ (r ⟨x, hx⟩)).toLinearMap
    rw [hk']
  · have hU : IsOpen (K : Set G)ᶜ := hKclosed.isOpen_compl
    filter_upwards [hU.mem_nhds hx] with y hy
    show (@dite ℂ (y ∈ K) (Classical.propDecidable _)
        (fun h => LinearMap.trace ℂ V (ρ (r ⟨y, h⟩)).toLinearMap) (fun _ => 0))
      = (@dite ℂ (x ∈ K) (Classical.propDecidable _)
        (fun h => LinearMap.trace ℂ V (ρ (r ⟨x, h⟩)).toLinearMap) (fun _ => 0))
    rw [dif_neg hy, dif_neg hx]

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
  apply isLocallyConstant_of_eventually
  intro g0
  obtain ⟨C, hCnhds, -, hCcomp⟩ :=
    local_compact_nhds (x := g0) (n := Set.univ) Filter.univ_mem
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


open Topology Filter MeasureTheory

namespace V249

variable {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
  [MeasurableSpace U] [BorelSpace U] [T2Space U]

/-- Integral over a right translate of a fundamental domain, for a
left-invariant function, equals integral over the domain. -/
lemma integral_image_mul_right_eq (μ : Measure U) [μ.IsHaarMeasure]
    (ΓU : Subgroup U) (D : Set U) (hDopen : IsOpen D)
    (hfund : ∀ u : U, ∃! d : D, u * d.val⁻¹ ∈ ΓU) (hDcomp : IsCompact D)
    (f : U → ℂ) (hfcont : Continuous f) (hfinv : ∀ δ : ΓU, ∀ u : U, f (δ.val * u) = f u)
    (t : U)
    (hfin : {δ : ΓU | (D ∩ (fun u : U => δ.val * u) ⁻¹' ((· * t) '' D)).Nonempty}.Finite) :
    ∫ u in (· * t) '' D, f u ∂μ = ∫ u in D, f u ∂μ := by
  set S : Finset ΓU := hfin.toFinset with hS
  set E : ΓU → Set U := fun δ => D ∩ (fun u : U => δ.val * u) ⁻¹' ((· * t) '' D) with hE
  have hDtopen : IsOpen ((· * t) '' D) :=
    (Homeomorph.mulRight t).isOpenMap D hDopen
  have hEopen : ∀ δ : ΓU, IsOpen (E δ) := fun δ =>
    hDopen.inter (hDtopen.preimage (continuous_const_mul δ.val))
  -- E δ partition D
  have hEunion : ⋃ δ ∈ S, E δ = D := by
    apply Set.Subset.antisymm
    · intro x hx
      simp only [Set.mem_iUnion, Set.mem_sep_iff] at hx
      obtain ⟨δ, _, hxE⟩ := hx
      exact hxE.1
    · intro d hd
      obtain ⟨d', hd', -⟩ := hfund (d * t⁻¹)
      -- δ₀ = (d*t⁻¹)*d'⁻¹ ∈ ΓU, δ = δ₀⁻¹, then δ*d = d'*t
      set δ₀ : ΓU := ⟨(d * t⁻¹) * d'.val⁻¹, hd'⟩ with hδ₀
      have hδS : δ₀⁻¹ ∈ S := by
        rw [hS, Set.Finite.mem_toFinset]
        exact ⟨d, hd, ⟨d'.val, d'.property, by
          show d'.val * t = δ₀⁻¹.val * d
          simp [hδ₀]; group⟩⟩
      have hdE : d ∈ E δ₀⁻¹ := by
        refine ⟨hd, d'.val, d'.property, ?_⟩
        show d'.val * t = δ₀⁻¹.val * d
        simp [hδ₀]; group
      exact Set.mem_biUnion hδS hdE
  have hEdisj : (S : Set ΓU).PairwiseDisjoint E := by
    intro δ _ ε _ hδε
    rw [Function.onFun]
    apply Set.disjoint_left.mpr
    rintro d ⟨hdD, d1, hd1D, hd1⟩ ⟨-, d2, hd2D, hd2⟩
    -- δ*d = d1*t, ε*d = d2*t; uniqueness for u=d1 gives d2=d1, then δ=ε
    obtain ⟨d', hd', huniq⟩ := hfund d1
    have h1 : (⟨d1, hd1D⟩ : D) = d' := huniq ⟨d1, hd1D⟩ (by simp)
    have h2 : (⟨d2, hd2D⟩ : D) = d' := huniq ⟨d2, hd2D⟩ (by
      show d1 * d2⁻¹ ∈ ΓU
      have hδε' : d1 * d2⁻¹ = δ.val * ε.val⁻¹ := by
        have e1 : δ.val * d = d1 * t := hd1.symm
        have e2 : ε.val * d = d2 * t := hd2.symm
        calc d1 * d2⁻¹ = (δ.val * d * t⁻¹) * (ε.val * d * t⁻¹)⁻¹ := by
              rw [e1, e2]; group
          _ = δ.val * ε.val⁻¹ := by group
      rw [hδε']
      exact ΓU.mul_mem δ.property (ΓU.inv_mem ε.property))
    have hd12 : d1 = d2 := by
      have := h1.trans h2.symm
      exact congrArg Subtype.val this
    apply hδε
    apply Subtype.ext
    have e1 : δ.val * d = d1 * t := hd1.symm
    have e2 : ε.val * d = d2 * t := hd2.symm
    rw [hd12] at e1
    exact mul_right_cancel (e1.trans e2.symm)
  -- F δ = (δ*·)''D ∩ (·*t)''D partition (·*t)''D
  set F : ΓU → Set U := fun δ => (fun u : U => δ.val * u) '' D ∩ (· * t) '' D with hF
  have hFopen : ∀ δ : ΓU, IsOpen (F δ) := fun δ =>
    ((Homeomorph.mulLeft δ.val).isOpenMap D hDopen).inter hDtopen
  have hFunon : ⋃ δ ∈ S, F δ = (· * t) '' D := by
    apply Set.Subset.antisymm
    · intro x hx
      simp only [Set.mem_iUnion, Set.mem_sep_iff] at hx
      obtain ⟨δ, _, hxF⟩ := hx
      exact hxF.2
    · intro x hx
      obtain ⟨d, hd, huniq⟩ := hfund x
      set δ : ΓU := ⟨x * d.val⁻¹, hd⟩ with hδ
      have hδS : δ ∈ S := by
        rw [hS, Set.Finite.mem_toFinset]
        refine ⟨d.val, d.property, ?_⟩
        show δ.val * d.val ∈ (· * t) '' D
        have : δ.val * d.val = x := by simp [hδ]
        rw [this]; exact hx
      have hxF : x ∈ F δ := by
        constructor
        · exact ⟨d.val, d.property, by simp [hδ]⟩
        · exact hx
      exact Set.mem_biUnion hδS hxF
  have hFdisj : (S : Set ΓU).PairwiseDisjoint F := by
    intro δ _ ε _ hδε
    rw [Function.onFun]
    apply Set.disjoint_left.mpr
    rintro x ⟨⟨d1, hd1D, hd1⟩, -⟩ ⟨⟨d2, hd2D, hd2⟩, -⟩
    obtain ⟨d', hd', huniq⟩ := hfund x
    have h1 : (⟨d1, hd1D⟩ : D) = d' := huniq ⟨d1, hd1D⟩ (by
      show x * d1⁻¹ ∈ ΓU
      have : x * d1⁻¹ = δ.val := by rw [← hd1]; group
      rw [this]; exact δ.property)
    have h2 : (⟨d2, hd2D⟩ : D) = d' := huniq ⟨d2, hd2D⟩ (by
      show x * d2⁻¹ ∈ ΓU
      have : x * d2⁻¹ = ε.val := by rw [← hd2]; group
      rw [this]; exact ε.property)
    have hd12 : d1 = d2 := congrArg Subtype.val (h1.trans h2.symm)
    apply hδε
    apply Subtype.ext
    have hd1' : δ.val * d1 = x := hd1
    have hd2' : ε.val * d2 = x := hd2
    calc δ.val = x * d1⁻¹ := by rw [← hd1']; group
      _ = x * d2⁻¹ := by rw [hd12]
      _ = ε.val := by rw [← hd2']; group
  have hEF : ∀ δ : ΓU, ∫ u in E δ, f u ∂μ = ∫ u in F δ, f u ∂μ := by
    intro δ
    have himg : (fun u : U => δ.val * u) '' E δ = F δ := by
      show (fun u : U => δ.val * u) '' (D ∩ (fun u : U => δ.val * u) ⁻¹' ((· * t) '' D))
        = (fun u : U => δ.val * u) '' D ∩ (· * t) '' D
      rw [Set.image_inter (mul_right_injective δ.val)]
      congr 1
      ext x
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · intro hx
        exact ⟨δ.val⁻¹ * x, by simpa using hx, by group⟩
    rw [← himg]
    have hmap : (μ.restrict (E δ)).map (fun u : U => δ.val * u)
        = μ.restrict ((fun u : U => δ.val * u) '' E δ) := by
      have h1 : (μ.map (fun u : U => δ.val * u)).restrict
            ((fun u : U => δ.val * u) '' E δ)
          = (μ.restrict ((fun u : U => δ.val * u) ⁻¹'
              ((fun u : U => δ.val * u) '' E δ))).map (fun u : U => δ.val * u) :=
        Measure.restrict_map (measurable_const_mul δ.val)
          ((Homeomorph.mulLeft δ.val).isOpenMap _ (hEopen δ)).measurableSet
      rw [MeasureTheory.Measure.IsMulLeftInvariant.map_mul_left_eq_self δ.val,
        Set.preimage_image_eq _ (mul_right_injective δ.val)] at h1
      exact h1.symm
    calc ∫ u in E δ, f u ∂μ
        = ∫ u in E δ, f (δ.val * u) ∂μ := by
          apply setIntegral_congr_fun (hEopen δ).measurableSet
          intro u _
          exact (hfinv δ u).symm
      _ = ∫ u, f u ∂((μ.restrict (E δ)).map (fun u : U => δ.val * u)) := by
          rw [integral_map (measurable_const_mul δ.val).aemeasurable
            hfcont.aestronglyMeasurable]
      _ = ∫ u in (fun u : U => δ.val * u) '' E δ, f u ∂μ := by rw [hmap]
  calc ∫ u in (· * t) '' D, f u ∂μ
      = ∑ δ ∈ S, ∫ u in F δ, f u ∂μ := by
        rw [← hFunon]
        exact integral_biUnion_finset S (fun δ _ => (hFopen δ).measurableSet) hFdisj
          (fun δ _ => (hfcont.continuousOn.integrableOn_compact
            (hDcomp.image (continuous_id.mul continuous_const))).mono_set
            (Set.inter_subset_right))
    _ = ∑ δ ∈ S, ∫ u in E δ, f u ∂μ :=
        Finset.sum_congr rfl (fun δ _ => (hEF δ).symm)
    _ = ∫ u in D, f u ∂μ := by
        rw [← hEunion]
        exact (integral_biUnion_finset S (fun δ _ => (hEopen δ).measurableSet) hEdisj
          (fun δ _ => (hfcont.continuousOn.integrableOn_compact hDcomp).mono_set
            Set.inter_subset_left)).symm

end V249


open Topology Filter

namespace V249

variable {G F V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [Group F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {Γ K : Subgroup G} [DiscreteTopology Γ] {r : K →* F} {ρ : F →* (V ≃ₗ[ℂ] V)}

noncomputable def Phi (K : Subgroup G) (r : K →* F) (ρ : F →* (V ≃ₗ[ℂ] V)) :
    G → (V →ₗ[ℂ] V) :=
  fun x => @dite (V →ₗ[ℂ] V) (x ∈ K) (Classical.propDecidable _)
    (fun h => (ρ (r ⟨x, h⟩)).toLinearMap) (fun _ => 0)

lemma Phi_of_mem {x : G} (hx : x ∈ K) :
    Phi K r ρ x = (ρ (r ⟨x, hx⟩)).toLinearMap := dif_pos hx

lemma Phi_of_not_mem {x : G} (hx : x ∉ K) : Phi K r ρ x = 0 := dif_neg hx

lemma Phi_mul_left (k : K) (x : G) :
    Phi K r ρ (k.val * x) = (ρ (r k)).toLinearMap ∘ₗ Phi K r ρ x := by
  by_cases hx : x ∈ K
  · have hkx : k.val * x ∈ K := K.mul_mem k.property hx
    rw [Phi_of_mem hkx, Phi_of_mem hx]
    have h1 : (⟨k.val * x, hkx⟩ : K) = k * ⟨x, hx⟩ := rfl
    rw [h1, map_mul, map_mul]
    rfl
  · have hkx : k.val * x ∉ K := by
      intro h
      apply hx
      have : x = k.val⁻¹ * (k.val * x) := by group
      rw [this]
      exact K.mul_mem (K.inv_mem k.property) h
    rw [Phi_of_not_mem hkx, Phi_of_not_mem hx, LinearMap.comp_zero]

lemma Phi_mul_right (x : G) (k : K) :
    Phi K r ρ (x * k.val) = Phi K r ρ x ∘ₗ (ρ (r k)).toLinearMap := by
  by_cases hx : x ∈ K
  · have hxk : x * k.val ∈ K := K.mul_mem hx k.property
    rw [Phi_of_mem hxk, Phi_of_mem hx]
    have h1 : (⟨x * k.val, hxk⟩ : K) = ⟨x, hx⟩ * k := rfl
    rw [h1, map_mul, map_mul]
    rfl
  · have hxk : x * k.val ∉ K := by
      intro h
      apply hx
      have : x = (x * k.val) * k.val⁻¹ := by group
      rw [this]
      exact K.mul_mem h (K.inv_mem k.property)
    rw [Phi_of_not_mem hxk, Phi_of_not_mem hx, LinearMap.zero_comp]

noncomputable def Ssum (hΓ : IsClosed (Γ : Set G)) (hK : IsCompact (K : Set G))
    (g : G) : V →ₗ[ℂ] V :=
  ∑ γ ∈ (finite_support Γ K hΓ hK g).toFinset, Phi K r ρ (γ.val * g)

lemma Ssum_mul_right_ker (hΓ : IsClosed (Γ : Set G)) (hK : IsCompact (K : Set G))
    (γ0 : Γ) (g : G) (k : K) (hk : r k = 1) :
    Ssum (Γ := Γ) (K := K) (r := r) (ρ := ρ) hΓ hK (γ0.val * g * k.val)
      = Ssum (Γ := Γ) (K := K) (r := r) (ρ := ρ) hΓ hK g := by
  unfold Ssum
  apply Finset.sum_bij (fun γ _ => γ * γ0)
  · intro γ hγ
    rw [Set.Finite.mem_toFinset] at hγ ⊢
    simp only [Set.mem_setOf_eq] at hγ ⊢
    have h1 : (γ * γ0).val * g * k.val ∈ K := by
      have : (γ * γ0).val * g * k.val = γ.val * (γ0.val * g * k.val) := by
        simp [mul_assoc]
      rw [this]; exact hγ
    have h2 : (γ * γ0).val * g = ((γ * γ0).val * g * k.val) * k.val⁻¹ := by group
    rw [h2]
    exact K.mul_mem h1 (K.inv_mem k.property)
  · intro γ1 _ γ2 _ h
    exact mul_right_cancel h
  · intro γ hγ
    rw [Set.Finite.mem_toFinset] at hγ
    simp only [Set.mem_setOf_eq] at hγ
    refine ⟨γ * γ0⁻¹, ?_, by group⟩
    rw [Set.Finite.mem_toFinset]
    simp only [Set.mem_setOf_eq]
    have h1 : (γ * γ0⁻¹).val * (γ0.val * g * k.val)
        = (γ.val * g) * k.val := by simp [mul_assoc]
    rw [h1]
    exact K.mul_mem hγ k.property
  · intro γ _
    have h1 : γ.val * (γ0.val * g * k.val) = ((γ * γ0).val * g) * k.val := by
      simp [mul_assoc]
    rw [h1, Phi_mul_right, hk]
    simp

lemma Ssum_left_H (hΓ : IsClosed (Γ : Set G)) (hK : IsCompact (K : Set G))
    (h : ↥(Γ ⊓ K)) (g : G) :
    (ρ (r ⟨h.val, (Subgroup.mem_inf.mp h.property).2⟩)).toLinearMap ∘ₗ
        Ssum (Γ := Γ) (K := K) (r := r) (ρ := ρ) hΓ hK g
      = Ssum (Γ := Γ) (K := K) (r := r) (ρ := ρ) hΓ hK g := by
  ext v
  unfold Ssum
  rw [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  apply Finset.sum_bij (fun γ _ => (⟨h.val, (Subgroup.mem_inf.mp h.property).1⟩ : Γ) * γ)
  · intro γ hγ
    rw [Set.Finite.mem_toFinset] at hγ ⊢
    simp only [Set.mem_setOf_eq] at hγ ⊢
    have : ((⟨h.val, (Subgroup.mem_inf.mp h.property).1⟩ : Γ) * γ).val * g
        = h.val * (γ.val * g) := by simp [mul_assoc]
    rw [this]
    exact K.mul_mem (Subgroup.mem_inf.mp h.property).2 hγ
  · intro γ1 _ γ2 _ h'
    exact mul_left_cancel h'
  · intro γ hγ
    rw [Set.Finite.mem_toFinset] at hγ
    simp only [Set.mem_setOf_eq] at hγ
    refine ⟨(⟨h.val, (Subgroup.mem_inf.mp h.property).1⟩ : Γ)⁻¹ * γ, ?_, by group⟩
    rw [Set.Finite.mem_toFinset]
    simp only [Set.mem_setOf_eq]
    have h1 : ((⟨h.val, (Subgroup.mem_inf.mp h.property).1⟩ : Γ)⁻¹ * γ).val * g
        = h.val⁻¹ * (γ.val * g) := by simp [mul_assoc]
    rw [h1]
    exact K.mul_mem (K.inv_mem (Subgroup.mem_inf.mp h.property).2) hγ
  · intro γ _
    have h1 : ((⟨h.val, (Subgroup.mem_inf.mp h.property).1⟩ : Γ) * γ).val * g
        = h.val * (γ.val * g) := by simp [mul_assoc]
    rw [h1]
    have h2 := LinearMap.congr_fun (Phi_mul_left (K := K) (r := r) (ρ := ρ)
      ⟨h.val, (Subgroup.mem_inf.mp h.property).2⟩ (γ.val * g)) v
    simpa using h2.symm

lemma Ssum_mul_right_K (hΓ : IsClosed (Γ : Set G)) (hK : IsCompact (K : Set G))
    (x : G) (k : K) :
    Ssum (Γ := Γ) (K := K) (r := r) (ρ := ρ) hΓ hK (x * k.val)
      = Ssum (Γ := Γ) (K := K) (r := r) (ρ := ρ) hΓ hK x ∘ₗ (ρ (r k)).toLinearMap := by
  ext v
  unfold Ssum
  rw [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.sum_apply]
  have hset : {γ : Γ | γ.val * (x * k.val) ∈ K} = {γ : Γ | γ.val * x ∈ K} := by
    ext γ
    simp only [Set.mem_setOf_eq]
    constructor
    · intro h
      have h1 : γ.val * x = (γ.val * (x * k.val)) * k.val⁻¹ := by group
      rw [h1]
      exact K.mul_mem h (K.inv_mem k.property)
    · intro h
      have h1 : γ.val * (x * k.val) = (γ.val * x) * k.val := by group
      rw [h1]
      exact K.mul_mem h k.property
  have hfin : (finite_support Γ K hΓ hK (x * k.val)).toFinset
      = (finite_support Γ K hΓ hK x).toFinset := by
    ext γ
    simp only [Set.Finite.mem_toFinset]
    rw [hset]
  rw [hfin]
  apply Finset.sum_congr rfl
  intro γ _
  have h1 : γ.val * (x * k.val) = (γ.val * x) * k.val := by group
  rw [h1, Phi_mul_right]
  rfl

lemma Ssum_one (hΓ : IsClosed (Γ : Set G)) (hK : IsCompact (K : Set G))
    [Fintype ↥(Γ ⊓ K)] :
    Ssum (Γ := Γ) (K := K) (r := r) (ρ := ρ) hΓ hK 1
      = ∑ h : ↥(Γ ⊓ K), (ρ (r ⟨h.val, (Subgroup.mem_inf.mp h.property).2⟩)).toLinearMap := by
  unfold Ssum
  rw [← Finset.sum_attach]
  set A : Finset Γ := (finite_support Γ K hΓ hK 1).toFinset with hA
  have hγK : ∀ γ : A, γ.val.val ∈ K := by
    intro γ
    have hγ : γ.val ∈ (finite_support Γ K hΓ hK 1).toFinset := γ.property
    rw [Set.Finite.mem_toFinset] at hγ
    simpa using hγ
  let e : A ≃ ↥(Γ ⊓ K) :=
    { toFun := fun γ => ⟨γ.val.val, ⟨γ.val.property, hγK γ⟩⟩
      invFun := fun h => ⟨⟨h.val, (Subgroup.mem_inf.mp h.property).1⟩, by
        show (⟨h.val, (Subgroup.mem_inf.mp h.property).1⟩ : Γ)
          ∈ (finite_support Γ K hΓ hK 1).toFinset
        rw [Set.Finite.mem_toFinset]
        simpa using (Subgroup.mem_inf.mp h.property).2⟩
      left_inv := fun γ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun h => Subtype.ext rfl }
  apply Fintype.sum_equiv e
  intro γ
  show Phi K r ρ (γ.val.val * 1)
    = (ρ (r ⟨γ.val.val, hγK γ⟩)).toLinearMap
  rw [mul_one, Phi_of_mem (hγK γ)]

end V249


open Topology Filter MeasureTheory
open scoped NNReal

namespace V249

-- scalar right-translation lemma, using segE partition lemma
lemma integral_mul_right_fund {U : Type} [Group U] [TopologicalSpace U]
    [IsTopologicalGroup U] [MeasurableSpace U] [BorelSpace U] [T2Space U]
    [SecondCountableTopology U] [LocallyCompactSpace U]
    (μ : Measure U) [μ.IsHaarMeasure] (ΓU : Subgroup U) (D : Set U)
    (hDopen : IsOpen D) (hDcomp : IsCompact D) (hfund : ∀ u : U, ∃! d : D, u * d.val⁻¹ ∈ ΓU)
    (f : U → ℂ) (hfcont : Continuous f)
    (hfinv : ∀ δ : ΓU, ∀ u : U, f (δ.val * u) = f u) (t : U)
    (hfin : {δ : ΓU | (D ∩ (fun u : U => δ.val * u) ⁻¹' ((· * t) '' D)).Nonempty}.Finite) :
    ∃ c : ℝ≥0, 0 < c ∧ ∫ u in D, f (u * t) ∂μ = (c : ℂ) • ∫ u in D, f u ∂μ := by
  -- D is nonempty (fundamental domain)
  obtain ⟨d0, -, -⟩ := hfund 1
  have hDnonempty : D.Nonempty := ⟨d0.val, d0.property⟩
  -- ν = μ.map (· * t) is left invariant and sigma-finite
  set ν : Measure U := μ.map (· * t) with hνdef
  haveI : ν.IsMulLeftInvariant := by
    constructor
    intro a
    have hcomp : (fun u : U => a * u) ∘ (· * t) = (· * t) ∘ (fun u : U => a * u) := by
      funext u
      simp [mul_assoc]
    rw [hνdef, Measure.map_map (measurable_const_mul a) (measurable_mul_const t),
      hcomp, ← Measure.map_map (measurable_mul_const t) (measurable_const_mul a),
      MeasureTheory.Measure.IsMulLeftInvariant.map_mul_left_eq_self a]
  haveI : IsFiniteMeasureOnCompacts ν := by
    constructor
    intro K hKcomp
    rw [hνdef, Measure.map_apply (measurable_mul_const t) hKcomp.measurableSet]
    have hpre : IsCompact ((· * t) ⁻¹' K) := by
      have : (· * t) ⁻¹' K = (· * t⁻¹) '' K := by
        ext x
        simp only [Set.mem_preimage, Set.mem_image]
        constructor
        · intro hx
          exact ⟨x * t, hx, by group⟩
        · rintro ⟨y, hy, rfl⟩
          simpa using hy
      rw [this]
      exact hKcomp.image (continuous_id.mul continuous_const)
    exact hpre.measure_lt_top
  -- both μ and ν are scalar multiples of haarMeasure on D
  set K₀ : TopologicalSpace.PositiveCompacts U :=
    ⟨D, hDcomp, by rw [hDopen.interior_eq]; exact hDnonempty⟩ with hK₀def
  have hK₀coe : (K₀ : Set U) = D := rfl
  have hμeq : μ = μ D • Measure.haarMeasure K₀ := by
    have h := Measure.haarMeasure_unique μ K₀
    rwa [hK₀coe] at h
  have hνeq : ν = ν D • Measure.haarMeasure K₀ := by
    have h := Measure.haarMeasure_unique ν K₀
    rwa [hK₀coe] at h
  have hμDpos : 0 < μ D := MeasureTheory.Measure.IsOpenPosMeasure.open_pos μ hDopen hDnonempty
  have hμDfin : μ D < ⊤ := hDcomp.measure_lt_top
  have hνD : ν D = μ ((· * t⁻¹) '' D) := by
    rw [hνdef, Measure.map_apply (measurable_mul_const t) hDopen.measurableSet]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · intro hx
      exact ⟨x * t, hx, by group⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  have hνDpos : 0 < ν D := by
    rw [hνD]
    apply MeasureTheory.Measure.IsOpenPosMeasure.open_pos μ
    · exact (Homeomorph.mulRight t⁻¹).isOpenMap D hDopen
    · exact hDnonempty.image _
  have hνDfin : ν D < ⊤ := by
    rw [hνD]
    exact (hDcomp.image (continuous_id.mul continuous_const)).measure_lt_top
  -- c = ν(D) / μ(D) in ℝ≥0
  set c : ℝ≥0 := (ν D).toNNReal / (μ D).toNNReal with hcdef
  have hcpos : 0 < c := by
    rw [hcdef]
    apply div_pos
    · exact ENNReal.toNNReal_pos hνDpos.ne' hνDfin.ne
    · exact ENNReal.toNNReal_pos hμDpos.ne' hμDfin.ne
  have hcmap : ν = c • μ := by
    rw [hνeq, hμeq]
    show ν D • Measure.haarMeasure K₀ = ((c : ℝ≥0∞) * μ D) • Measure.haarMeasure K₀
    congr 1
    -- (c : ℝ≥0∞) * μ D = ν D
    have h1 : ((c : ℝ≥0) : ℝ≥0∞) * μ D = ν D := by
      rw [hcdef, ENNReal.coe_div, ENNReal.coe_toNNReal hνDfin.ne,
        ENNReal.coe_toNNReal hμDfin.ne]
      field_simp
    exact h1.symm
  refine ⟨c, hcpos, ?_⟩
  have h1 : ∫ u in D, f (u * t) ∂μ = ∫ u in (· * t) '' D, f u ∂ν := by
    rw [hνdef, Measure.restrict_map (measurable_mul_const t)
      ((Homeomorph.mulRight t).isOpenMap D hDopen).measurableSet,
      Set.preimage_image_eq _ (mul_left_injective t),
      integral_map (measurable_mul_const t).aemeasurable hfcont.aestronglyMeasurable]
  rw [h1, hcmap, integral_smul_measure,
    integral_image_mul_right_eq μ ΓU D hDopen hfund hDcomp f hfcont hfinv t hfin]
  simp [smul_eq_mul]

end V249


open Topology Filter MeasureTheory
open scoped Pointwise

namespace V249

theorem depthZeroPoincare : (∀ (G F V : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [Group F] [Finite F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Γ K : Subgroup G) [DiscreteTopology Γ] (r : K →* F)
    (ρ : F →* (V ≃ₗ[ℂ] V)) (𝒩 : Set (Subgroup F)),
    IsClosed (Γ : Set G) → IsCompact (K : Set G) → IsOpen (K : Set G) →
    Function.Surjective r → IsOpen (r.ker : Set K) →
    (∀ N ∈ 𝒩, ∀ v : V, (∀ a ∈ N, ρ a v = v) → v = 0) →
    let φ : G → ℂ := fun g => @dite ℂ (g ∈ K) (Classical.propDecidable _)
      (fun h => LinearMap.trace ℂ V (ρ (r ⟨g, h⟩)).toLinearMap) (fun _ => 0)
    let P := fun g : G => ∑' γ : Γ, φ (γ.val * g)
    ∀ W : Submodule ℂ V,
    (∀ v, v ∈ W ↔ ∀ k : K, k.val ∈ Γ → ρ (r k) v = v) →
    (∀ g, {γ : Γ | γ.val * g ∈ K}.Finite) ∧
    (∀ (γ : Γ) (g : G) (k : K), r k = 1 → P (γ.val * g * k.val) = P g) ∧
    IsLocallyConstant P ∧
    P 1 = (Nat.card ↥(Γ ⊓ K) : ℂ) * Module.finrank ℂ W ∧
    ((∃ g, P g ≠ 0) ↔ W ≠ ⊥) ∧
    ∀ (U : Subgroup G) [MeasurableSpace U] [BorelSpace U]
      (μ : MeasureTheory.Measure U) [MeasureTheory.Measure.IsHaarMeasure μ] (D : Set U),
      IsClosed (U : Set G) → IsCompact D → IsOpen D →
      (∀ u : U, ∃! d : D, (u * d.val⁻¹).val ∈ Γ) →
      (∀ y : G, ∃ N ∈ 𝒩, ∀ a ∈ N, ∃ k : K, r k = a ∧ y⁻¹ * k.val * y ∈ U) →
      ∀ g : G, MeasureTheory.IntegrableOn (fun u : U => P (u.val * g)) D μ ∧
        MeasureTheory.integral (μ.restrict D) (fun u : U => P (u.val * g)) = 0) := by
  intro G F V _ _ _ _ _ _ _ _ _ _ _ Γ K _ r ρ 𝒩 hΓclosed hKcomp hKopen _hrsurj hrker h𝒩 φ P W hW
  have hφdef : φ = fun g => @dite ℂ (g ∈ K) (Classical.propDecidable _)
      (fun h => LinearMap.trace ℂ V (ρ (r ⟨g, h⟩)).toLinearMap) (fun _ => 0) := rfl
  have hPdef : P = fun g => ∑' γ : Γ, φ (γ.val * g) := rfl
  have hKclosed : IsClosed (K : Set G) := hKcomp.isClosed
  -- φ = trace ∘ Phi
  have hφtrace : ∀ x : G, φ x = LinearMap.trace ℂ V (Phi K r ρ x) := by
    intro x
    by_cases hx : x ∈ K
    · rw [hφdef]; simp [hx, Phi_of_mem hx]
    · rw [hφdef]; simp [hx, Phi_of_not_mem hx]
  have hPtrace : ∀ g : G, P g
      = LinearMap.trace ℂ V (Ssum (Γ := Γ) (K := K) (r := r) (ρ := ρ) hΓclosed hKcomp g) := by
    intro g
    unfold Ssum
    rw [map_sum]
    have h1 : P g = ∑ γ ∈ (finite_support Γ K hΓclosed hKcomp g).toFinset, φ (γ.val * g) := by
      rw [hPdef]
      apply tsum_eq_sum
      intro γ hγ
      rw [Set.Finite.mem_toFinset] at hγ
      simp only [Set.mem_setOf_eq, not_not] at hγ
      rw [hφdef]; simp [hγ]
    rw [h1]
    apply Finset.sum_congr rfl
    intro γ _
    exact hφtrace _
  -- Fintype ↥(Γ ⊓ K)
  haveI : Fintype ↥(Γ ⊓ K) := by
    have e : ↥(Γ ⊓ K) ≃ {γ : Γ // γ.val * 1 ∈ K} :=
      { toFun := fun h => ⟨⟨h.val, (Subgroup.mem_inf.mp h.property).1⟩,
          by simpa using (Subgroup.mem_inf.mp h.property).2⟩
        invFun := fun γ => ⟨γ.val.val, ⟨γ.val.property, by simpa using γ.property⟩⟩
        left_inv := fun h => Subtype.ext rfl
        right_inv := fun γ => Subtype.ext (Subtype.ext rfl) }
    haveI := (finite_support Γ K hΓclosed hKcomp 1).fintype
    exact Fintype.ofEquiv _ e.symm
  -- σH : ↥(Γ ⊓ K) →* (V ≃ₗ[ℂ] V)
  set σH : ↥(Γ ⊓ K) →* (V ≃ₗ[ℂ] V) :=
    ρ.comp (r.comp (Subgroup.inclusion inf_le_right)) with hσHdef
  have hσH : ∀ h : ↥(Γ ⊓ K), σH h = ρ (r ⟨h.val, (Subgroup.mem_inf.mp h.property).2⟩) :=
    fun h => rfl
  have hWfixed : ∀ v : V, v ∈ W ↔ ∀ h : ↥(Γ ⊓ K), σH h v = v := by
    intro v
    constructor
    · intro hv h
      rw [hσH]
      exact (hW v).mp hv ⟨h.val, (Subgroup.mem_inf.mp h.property).2⟩
        (Subgroup.mem_inf.mp h.property).1
    · intro hv
      apply (hW v).mpr
      intro k hkΓ
      have := hv ⟨k.val, ⟨hkΓ, k.property⟩⟩
      rwa [hσH] at this
  have hcardH : (Nat.card ↥(Γ ⊓ K) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.card_pos.ne'
  -- component 4 : P 1
  have hP1 : P 1 = (Nat.card ↥(Γ ⊓ K) : ℂ) * Module.finrank ℂ W := by
    rw [hPtrace 1, Ssum_one hΓclosed hKcomp]
    have hsum : (∑ h : ↥(Γ ⊓ K), (ρ (r ⟨h.val, (Subgroup.mem_inf.mp h.property).2⟩)).toLinearMap)
        = ∑ h : ↥(Γ ⊓ K), (σH h).toLinearMap := by
      apply Finset.sum_congr rfl
      intro h _
      rw [hσH]
    rw [hsum]
    exact trace_sum_sigma σH W hWfixed
  -- W = ⊥ → P ≡ 0
  have hPzero : W = ⊥ → ∀ g : G, P g = 0 := by
    intro hWbot g
    have hsum0 : (∑ h : ↥(Γ ⊓ K), (σH h).toLinearMap) = 0 := by
      apply sum_sigma_eq_zero_of_fixed_trivial
      intro v hv
      have hvW : v ∈ W := (hWfixed v).mpr hv
      rw [hWbot] at hvW
      simpa using hvW
    have hS : Ssum (Γ := Γ) (K := K) (r := r) (ρ := ρ) hΓclosed hKcomp g = 0 := by
      have h1 : (Nat.card ↥(Γ ⊓ K) : ℂ) •
            Ssum (Γ := Γ) (K := K) (r := r) (ρ := ρ) hΓclosed hKcomp g
          = (∑ h : ↥(Γ ⊓ K), (σH h).toLinearMap) ∘ₗ
            Ssum (Γ := Γ) (K := K) (r := r) (ρ := ρ) hΓclosed hKcomp g := by
        ext v
        rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sum_apply]
        have h2 : ∀ h : ↥(Γ ⊓ K), (σH h).toLinearMap
              (Ssum (Γ := Γ) (K := K) (r := r) (ρ := ρ) hΓclosed hKcomp g v)
            = Ssum (Γ := Γ) (K := K) (r := r) (ρ := ρ) hΓclosed hKcomp g v := by
          intro h
          have := Ssum_left_H (Γ := Γ) (K := K) (r := r) (ρ := ρ) hΓclosed hKcomp h g
          rw [← hσH h] at this
          exact LinearMap.congr_fun this v
        rw [Finset.sum_congr rfl (fun h _ => h2 h), Finset.sum_const, Finset.card_univ,
          Nat.card_eq_fintype_card]
        simp [Nat.cast_smul_eq_nsmul]
      rw [hsum0, LinearMap.zero_comp] at h1
      exact (smul_eq_zero.mp h1).resolve_left hcardH
    rw [hPtrace g, hS]
    simp
  -- component 3 : locally constant
  have hφloc : IsLocallyConstant φ := by
    rw [hφdef]
    exact phi_locallyConstant K hKopen hKclosed r hrker ρ
  have hPloc : IsLocallyConstant P := by
    rw [hPdef]
    exact periodize_locallyConstant Γ K hΓclosed hKcomp φ hφloc (by
      intro g hg
      rw [hφdef]; simp [hg])
  refine ⟨fun g => finite_support Γ K hΓclosed hKcomp g, ?_, hPloc, hP1, ?_, ?_⟩
  · -- invariance
    intro γ g k hk
    rw [hPtrace, hPtrace, Ssum_mul_right_ker hΓclosed hKcomp γ g k hk]
  · -- nonvanishing criterion
    constructor
    · rintro ⟨g, hg⟩ hWbot
      exact hg (hPzero hWbot g)
    · intro hWne
      refine ⟨1, ?_⟩
      rw [hP1]
      apply mul_ne_zero hcardH
      intro hfin
      apply hWne
      exact Submodule.finrank_eq_zero.mp (by exact_mod_cast hfin)
  · -- Haar vanishing
    intro U _ _ μ _ D hUclosed hDcomp hDopen hfund h𝒩U g
    have hPcont : Continuous P := hPloc.continuous
    have hfcont : Continuous (fun u : U => P (u.val * g)) :=
      hPcont.comp (continuous_subtype_val.mul continuous_const)
    refine ⟨hfcont.continuousOn.integrableOn_compact hDcomp, ?_⟩
    -- ΓU = comap of Γ to U
    set ΓU : Subgroup U := Γ.comap U.subtype with hΓUdef
    have hfund' : ∀ u : U, ∃! d : D, u * d.val⁻¹ ∈ ΓU := by
      intro u
      obtain ⟨d, hd, huniq⟩ := hfund u
      refine ⟨d, hd, fun d' hd' => huniq d' hd'⟩
    have hfinv : ∀ δ : ΓU, ∀ u : U, P ((δ.val * u).val * g) = P (u.val * g) := by
      intro δ u
      have hδΓ : δ.val.val ∈ Γ := δ.property
      have h1 : (δ.val * u).val * g = (⟨δ.val.val, hδΓ⟩ : Γ).val * (u.val * g) * (1 : K).val := by
        simp [mul_assoc]
      rw [h1, hPtrace, hPtrace,
        Ssum_mul_right_ker hΓclosed hKcomp ⟨δ.val.val, hδΓ⟩ (u.val * g) 1 (by simp)]
    -- choose N and lifts
    obtain ⟨N, hNmem, hN⟩ := h𝒩U g⁻¹
    haveI : Fintype N := Fintype.ofFinite N
    have hchoice : ∀ a : N, ∃ k : K, r k = a.val ∧ g * k.val * g⁻¹ ∈ U := by
      intro a
      obtain ⟨k, hk1, hk2⟩ := hN a.val a.property
      exact ⟨k, hk1, by simpa using hk2⟩
    choose kk hkk_r hkk_U using hchoice
    -- pointwise average vanishing
    have havg : ∀ x : G, ∑ a : N, P (x * (kk a).val) = 0 := by
      intro x
      have hsumρ : (∑ a : N, (ρ a.val).toLinearMap) = 0 := by
        have h := sum_sigma_eq_zero_of_fixed_trivial (ρ.comp N.subtype) (by
          intro v hv
          apply h𝒩 N hNmem v
          intro a ha
          exact hv ⟨a, ha⟩)
        simpa using h
      calc ∑ a : N, P (x * (kk a).val)
          = LinearMap.trace ℂ V (∑ a : N,
              Ssum (Γ := Γ) (K := K) (r := r) (ρ := ρ) hΓclosed hKcomp (x * (kk a).val)) := by
            rw [map_sum]
            exact Finset.sum_congr rfl (fun a _ => hPtrace _)
        _ = LinearMap.trace ℂ V
              (Ssum (Γ := Γ) (K := K) (r := r) (ρ := ρ) hΓclosed hKcomp x ∘ₗ
                (∑ a : N, (ρ a.val).toLinearMap)) := by
            congr 1
            ext v
            rw [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
            apply Finset.sum_congr rfl
            intro a _
            rw [Ssum_mul_right_K hΓclosed hKcomp x (kk a), hkk_r a]
            rfl
        _ = 0 := by rw [hsumρ]; simp
    -- finiteness of relevant δ, for each a
    have hfin : ∀ a : N,
        {δ : ΓU | (D ∩ (fun u : U => δ.val * u) ⁻¹'
          ((· * (⟨g * (kk a).val * g⁻¹, hkk_U a⟩ : U)) '' D)).Nonempty}.Finite := by
      intro a
      -- image under δ ↦ δ.val.val lands in Γ ∩ compact
      set t : U := ⟨g * (kk a).val * g⁻¹, hkk_U a⟩ with htdef
      set C : Set G := ((fun u : U => u.val) '' D * {t.val}) * ((fun u : U => u.val) '' D)⁻¹ with hCdef
      have hCcomp : IsCompact C := by
        apply IsCompact.mul _ _
        · exact (hDcomp.image continuous_subtype_val).mul isCompact_singleton
        · exact (hDcomp.image continuous_subtype_val).inv
      have hΓCfin : {γ : Γ | γ.val ∈ C}.Finite := by
        have hcomp : IsCompact {γ : Γ | γ.val ∈ C} :=
          hΓclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hCcomp
        exact hcomp.finite_of_discrete
      apply Set.Finite.of_finite_image (f := fun δ : ΓU => (⟨δ.val.val, δ.property⟩ : Γ))
      · -- image finite
        apply Set.Finite.subset hΓCfin
        rintro γ ⟨δ, hδ, rfl⟩
        obtain ⟨d, hdD, d', hd'D, hd'⟩ := hδ
        -- δ.val * d = d' * t, so δ.val.val = d'.val * t.val * d.val⁻¹ ∈ C
        have h1 : δ.val.val = d'.val * t.val * d.val⁻¹ := by
          have h2 : δ.val * d = d' * t := hd'.symm
          have h3 : δ.val.val * d.val = d'.val * t.val := by
            have := congrArg Subtype.val h2
            simpa using this
          calc δ.val.val = (δ.val.val * d.val) * d.val⁻¹ := by group
            _ = d'.val * t.val * d.val⁻¹ := by rw [h3]
        rw [hCdef]
        simp only [Set.mem_mul, Set.mem_inv, Set.mem_image, Set.mem_singleton_iff]
        exact ⟨d'.val * t.val, ⟨d'.val, ⟨d', hd'D, rfl⟩, t.val, rfl, rfl⟩, d.val⁻¹,
          by show (d.val⁻¹)⁻¹ ∈ (fun u : U => u.val) '' D; simpa using (⟨d, hdD, by simp⟩ : ∃ u ∈ D, u.val = (d.val⁻¹)⁻¹),
          by rw [h1]⟩
      · -- injective on the set
        intro δ1 _ δ2 _ h
        apply Subtype.ext
        apply Subtype.ext
        have h' : (⟨δ1.val.val, δ1.property⟩ : Γ) = ⟨δ2.val.val, δ2.property⟩ := h
        exact congrArg (fun γ : Γ => γ.val) h'
    haveI : SecondCountableTopology U := by
      infer_instance
    haveI : LocallyCompactSpace U := by
      infer_instance
    -- apply scalar lemma for each a and average
    have hscalar : ∀ a : N, ∃ c : ℝ≥0, 0 < c ∧
        ∫ u in D, P (u.val * g * (kk a).val) ∂μ
          = (c : ℂ) • ∫ u in D, P (u.val * g) ∂μ := by
      intro a
      obtain ⟨c, hcpos, hc⟩ := integral_mul_right_fund μ ΓU D hDopen hDcomp hfund'
        (fun u : U => P (u.val * g)) hfcont hfinv
        (⟨g * (kk a).val * g⁻¹, hkk_U a⟩ : U) (hfin a)
      refine ⟨c, hcpos, ?_⟩
      have hfun : (fun u : U => P (u.val * g * (kk a).val))
          = (fun u : U => P ((u * (⟨g * (kk a).val * g⁻¹, hkk_U a⟩ : U)).val * g)) := by
        funext u
        congr 1
        simp only [Subgroup.coe_mul, Subgroup.coe_mk]
        group
      rw [hfun]
      exact hc
    choose cc hccpos hcc using hscalar
    have hsum0 : (∑ a : N, (cc a : ℂ)) • (∫ u in D, P (u.val * g) ∂μ) = 0 := by
      rw [Finset.sum_smul]
      calc ∑ a : N, (cc a : ℂ) • (∫ u in D, P (u.val * g) ∂μ)
          = ∑ a : N, ∫ u in D, P (u.val * g * (kk a).val) ∂μ :=
            Finset.sum_congr rfl (fun a _ => (hcc a).symm)
        _ = ∫ u in D, ∑ a : N, P (u.val * g * (kk a).val) ∂μ := by
            have hint : ∀ a : N, IntegrableOn
                (fun u : U => P (u.val * g * (kk a).val)) D μ := fun a =>
              (hPcont.comp ((continuous_subtype_val.mul continuous_const).mul
                continuous_const)).continuousOn.integrableOn_compact hDcomp
            have hsumint : ∀ s : Finset N,
                IntegrableOn (fun u : U => ∑ b ∈ s, P (u.val * g * (kk b).val)) D μ ∧
                (∑ a ∈ s, ∫ u in D, P (u.val * g * (kk a).val) ∂μ)
                  = ∫ u in D, ∑ a ∈ s, P (u.val * g * (kk a).val) ∂μ := by
              intro s
              classical
              induction s using Finset.induction with
              | empty =>
                constructor
                · simpa using (integrable_const (0 : ℂ)).integrableOn
                · simp
              | insert a s ha ih =>
                have hpoint : ∀ u : U, (∑ b ∈ insert a s, P (u.val * g * (kk b).val))
                    = P (u.val * g * (kk a).val)
                      + ∑ b ∈ s, P (u.val * g * (kk b).val) :=
                  fun u => Finset.sum_insert ha
                constructor
                · simp only [hpoint]
                  exact (hint a).add ih.1
                · simp only [hpoint]
                  rw [Finset.sum_insert ha, ih.2, integral_add (hint a) ih.1]
            exact (hsumint Finset.univ).2
        _ = 0 := by
            simp only [havg, integral_zero]
    have hcoeff : (∑ a : N, (cc a : ℂ)) ≠ 0 := by
      have hpos : 0 < ∑ a : N, cc a :=
        Finset.sum_pos (fun a _ => hccpos a) Finset.univ_nonempty
      have : ((∑ a : N, cc a : ℝ≥0) : ℂ) ≠ 0 := by
        exact_mod_cast hpos.ne'
      simpa using this
    have hI : (∫ u in D, P (u.val * g) ∂μ) = 0 :=
      (smul_eq_zero.mp hsum0).resolve_left hcoeff
    exact hI

end V249
