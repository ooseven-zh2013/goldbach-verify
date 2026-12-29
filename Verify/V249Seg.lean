import Mathlib
open MeasureTheory
#check @MeasureTheory.Measure.IsMulLeftInvariant.map_mul_left_eq_self
#check @MeasureTheory.Measure.map_mul_left_eq_self
#check @integral_finset_sum
#check @MeasureTheory.setIntegral_congr_fun
#check @Fintype.ofEquiv
#check @Set.Finite.fintype
#check @Submodule.finrank_eq_zero
#check @MeasureTheory.Measure.haarScalarFactor_def
#check @MeasureTheory.Measure.haarScalarFactor_smul
#check @MeasureTheory.Measure.smul_map_mul_right
#check @MeasureTheory.Measure.map_mul_right_smul
example (μ : MeasureTheory.Measure (Multiplicative ℤ)) [μ.IsHaarMeasure] (t : Multiplicative ℤ) :
    ∃ c : ℝ≥0, 0 < c ∧ μ.map (· * t) = c • μ := by exact?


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
  rw [← sigma_mul_apply]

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
  apply isLocallyConstant_of_eventually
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


open Topology Filter MeasureTheory

namespace V249

variable {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
  [MeasurableSpace U] [BorelSpace U]

/-- Integral over a right translate of a fundamental domain, for a
left-invariant function, equals integral over the domain. -/
lemma integral_image_mul_right_eq (μ : Measure U) [μ.IsHaarMeasure]
    (ΓU : Subgroup U) (D : Set U) (hDopen : IsOpen D)
    (hfund : ∀ u : U, ∃! d : D, u * d.val⁻¹ ∈ ΓU)
    (f : U → ℂ) (hfcont : Continuous f) (hfinv : ∀ δ : ΓU, ∀ u : U, f (δ.val * u) = f u)
    (t : U)
    (hfin : {δ : ΓU | (D ∩ (fun u : U => δ.val * u) ⁻¹' ((· * t) '' D)).Nonempty}.Finite) :
    ∫ u in (· * t) '' D, f u ∂μ = ∫ u in D, f u ∂μ := by
  set S : Finset ΓU := hfin.toFinset with hS
  set E : ΓU → Set U := fun δ => D ∩ (fun u : U => δ.val * u) ⁻¹' ((· * t) '' D) with hE
  have hDtopen : IsOpen ((· * t) '' D) :=
    (Homeomorph.mulRight t).isOpenMap D hDopen
  have hEopen : ∀ δ : ΓU, IsOpen (E δ) := fun δ =>
    hDopen.inter (hDtopen.preimage (continuous_const.mul continuous_id))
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
      refine Set.mem_biUnion (δ := δ₀⁻¹) ?_ ?_
      · rw [hS, Set.Finite.mem_toFinset]
        exact ⟨d, hd, ⟨d'.val, d'.property, by
          show δ₀⁻¹.val * d = d'.val * t
          simp [hδ₀]; group⟩⟩
      · refine ⟨hd, d'.val, d'.property, ?_⟩
        show δ₀⁻¹.val * d = d'.val * t
        simp [hδ₀]; group
  have hEdisj : (S : Set ΓU).PairwiseDisjoint E := by
    intro δ _ ε _ hδε
    rw [Function.onFun]
    apply Set.disjoint_left.mpr
    rintro d ⟨hdD, d1, hd1D, hd1⟩ ⟨-, d2, hd2D, hd2⟩
    -- δ*d = d1*t, ε*d = d2*t; uniqueness for u=d1 gives d2=d1, then δ=ε
    obtain ⟨d', hd', huniq⟩ := hfund d1
    have h1 : (⟨d1, hd1D⟩ : D) = d' := huniq ⟨d1, hd1D⟩ (by simp)
    have h2 : (⟨d2, hd2D⟩ : D) = d' := huniq ⟨d2, hd2D⟩ (by
      have hδε' : d1 * d2⁻¹ = δ.val * ε.val⁻¹ := by
        have e1 : δ.val * d = d1 * t := hd1
        have e2 : ε.val * d = d2 * t := hd2
        calc d1 * d2⁻¹ = (δ.val * d * t⁻¹) * (ε.val * d * t⁻¹)⁻¹ := by
              rw [← e1, ← e2]; group
          _ = δ.val * ε.val⁻¹ := by group
      rw [hδε']
      exact ΓU.mul_mem δ.property (ΓU.inv_mem ε.property))
    have hd12 : d1 = d2 := by
      have := h1.trans h2.symm
      exact congrArg Subtype.val this
    apply hδε
    apply Subtype.ext
    have e1 : δ.val * d = d1 * t := hd1
    have e2 : ε.val * d = d2 * t := hd2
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
      refine Set.mem_biUnion (δ := δ) ?_ ?_
      · rw [hS, Set.Finite.mem_toFinset]
        refine ⟨d.val, d.property, ?_⟩
        show δ.val * d.val ∈ (· * t) '' D
        have : δ.val * d.val = x := by simp [hδ]; group
        rw [this]; exact hx
      · constructor
        · exact ⟨d.val, d.property, by simp [hδ]; group⟩
        · exact hx
  have hFdisj : (S : Set ΓU).PairwiseDisjoint F := by
    intro δ _ ε _ hδε
    rw [Function.onFun]
    apply Set.disjoint_left.mpr
    rintro x ⟨⟨d1, hd1D, hd1⟩, -⟩ ⟨⟨d2, hd2D, hd2⟩, -⟩
    obtain ⟨d', hd', huniq⟩ := hfund x
    have h1 : (⟨d1, hd1D⟩ : D) = d' := huniq ⟨d1, hd1D⟩ (by
      have : x * d1⁻¹ = δ.val := by rw [← hd1]; group
      rw [this]; exact δ.property)
    have h2 : (⟨d2, hd2D⟩ : D) = d' := huniq ⟨d2, hd2D⟩ (by
      have : x * d2⁻¹ = ε.val := by rw [← hd2]; group
      rw [this]; exact ε.property)
    have hd12 : d1 = d2 := congrArg Subtype.val (h1.trans h2.symm)
    apply hδε
    apply Subtype.ext
    rw [← hd1, ← hd2, hd12]
  have hEF : ∀ δ : ΓU, ∫ u in E δ, f u ∂μ = ∫ u in F δ, f u ∂μ := by
    intro δ
    have himg : (fun u : U => δ.val * u) '' E δ = F δ := by
      rw [hE, hF, Set.image_inter (mul_left_injective δ.val)]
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
      rw [← Measure.restrict_map (Homeomorph.mulLeft δ.val).measurableEmbedding]
      congr 1
      exact MeasureTheory.Measure.map_mul_left_eq_self μ δ.val
    calc ∫ u in E δ, f u ∂μ
        = ∫ u in E δ, f (δ.val * u) ∂μ := by
          apply setIntegral_congr_fun (hEopen δ).measurableSet
          intro u _
          exact (hfinv δ u).symm
      _ = ∫ u, f u ∂((μ.restrict (E δ)).map (fun u : U => δ.val * u)) := by
          rw [integral_map (continuous_const.mul continuous_id).measurable
            hfcont.aestronglyMeasurable]
      _ = ∫ u in (fun u : U => δ.val * u) '' E δ, f u ∂μ := by rw [hmap]
  calc ∫ u in (· * t) '' D, f u ∂μ
      = ∑ δ ∈ S, ∫ u in F δ, f u ∂μ := by
        rw [← hFunon]
        exact integral_biUnion_finset hFdisj (fun δ _ => (hFopen δ).measurableSet) f
    _ = ∑ δ ∈ S, ∫ u in E δ, f u ∂μ :=
        Finset.sum_congr rfl (fun δ _ => (hEF δ).symm)
    _ = ∫ u in D, f u ∂μ := by
        rw [← hEunion]
        exact (integral_biUnion_finset hEdisj (fun δ _ => (hEopen δ).measurableSet) f).symm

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
    (h : Γ ⊓ K) (g : G) :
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
    rw [h1, Phi_mul_left]
    rfl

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
    [Fintype (Γ ⊓ K)] :
    Ssum (Γ := Γ) (K := K) (r := r) (ρ := ρ) hΓ hK 1
      = ∑ h : Γ ⊓ K, (ρ (r ⟨h.val, (Subgroup.mem_inf.mp h.property).2⟩)).toLinearMap := by
  unfold Ssum
  apply Finset.sum_bij (fun γ hγ => (⟨γ.val, ⟨γ.property,
    by
      rw [Set.Finite.mem_toFinset] at hγ
      simpa using hγ⟩⟩ : Γ ⊓ K))
  · intro γ _
    exact Finset.mem_univ _
  · intro γ1 _ γ2 _ h
    apply Subtype.ext
    exact congrArg Subtype.val h
  · intro h _
    refine ⟨⟨h.val, (Subgroup.mem_inf.mp h.property).1⟩, ?_, ?_⟩
    · rw [Set.Finite.mem_toFinset]
      simpa using (Subgroup.mem_inf.mp h.property).2
    · apply Subtype.ext; rfl
  · intro γ hγ
    rw [Set.Finite.mem_toFinset] at hγ
    simp only [Set.mem_setOf_eq, mul_one] at hγ
    rw [Phi_of_mem hγ]

end V249
