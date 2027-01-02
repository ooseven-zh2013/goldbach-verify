import Mathlib
import Conjectures.LanglandsBridges.V4EllipticLeviDegreeUntwisting.AdelicChar

/- T3 remove-finite-central, round 2: abstract central lattice extension.
   Given the degree homomorphism `δ : A →* Multiplicative (Fin n → ℤ)` from
   the adapted adelic degree character construction and the central character
   `χc` of the cuspidal generator, a character `χΛ` of the degree lattice
   exists whose pullback `θ = χΛ ∘ δ` cancels `χc` on the centre up to a
   uniform finite power, provided `χc` has finite exponent `M` on
   `ker δ ∩ centre`.  This replaces prescribing `c₀` from Satake parameters:
   the shift for WTDU is then read off from the upper formula for `θ`.
   Proof code only. -/

namespace RemoveLattice

noncomputable section

open V4ELDU

/-- Lattice extension of the inverse central character along `δ|centre`,
    up to the finite exponent on `ker δ ∩ centre`. -/
theorem exists_chiLambda_of_central {A : Type} [Group A] {n : ℕ}
    (δ : A →* Multiplicative (Fin n → ℤ))
    (χc : Subgroup.center A →* ℂˣ)
    (M : ℕ) (hM : 0 < M)
    (hker : ∀ a : Subgroup.center A, δ a.val = 1 → (χc a) ^ M = 1) :
    ∃ χΛ : Multiplicative (Fin n → ℤ) →* ℂˣ,
      ∀ a : Subgroup.center A, (χc a * χΛ (δ a.val)) ^ M = 1 := by
  letI : CommGroup (Subgroup.center A) :=
    { (inferInstance : Group (Subgroup.center A)) with
      mul_comm := fun a b => Subtype.ext
        ((Subgroup.mem_center_iff.mp a.property b.val).symm) }
  -- Image of the centre under the additive degree map, as a ℤ-submodule.
  let Im : Submodule ℤ (Fin n → ℤ) :=
    { carrier := {y | ∃ a : Subgroup.center A,
        Multiplicative.toAdd (δ a.val) = y}
      zero_mem' := ⟨1, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a, ha⟩ ⟨b, hb⟩
        refine ⟨a * b, ?_⟩
        rw [← ha, ← hb]
        show Multiplicative.toAdd (δ (a.val * b.val)) = _
        rw [map_mul, toAdd_mul]
      smul_mem' := by
        intro c _ ⟨a, ha⟩
        refine ⟨a ^ c, ?_⟩
        rw [← ha]
        show Multiplicative.toAdd (δ (a.val ^ c)) = c • Multiplicative.toAdd (δ a.val)
        rw [map_zpow, toAdd_zpow] }
  have hmem : ∀ a : Subgroup.center A, Multiplicative.toAdd (δ a.val) ∈ Im :=
    fun a => ⟨a, rfl⟩
  -- Basis of `Im` (free, finite index since `Im ≤ Fin n → ℤ`), lifted to centre.
  let basis := Module.Free.chooseBasis ℤ Im
  haveI : Module.Finite ℤ Im :=
    Module.Finite.of_injective Im.subtype (fun x y h => Subtype.ext h)
  letI := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ Im)
  choose lift hlift using fun i => (basis i).property
  -- Character on `Im` sending the basis to inverse central values.
  let χIm : Im →ₗ[ℤ] Additive ℂˣ :=
    basis.constr ℤ (fun i => Additive.ofMul (χc (lift i))⁻¹)
  obtain ⟨F_ext, hF_ext⟩ := extend_hom_from_submodule Im χIm.toAddMonoidHom
  let χΛ : Multiplicative (Fin n → ℤ) →* ℂˣ :=
    { toFun := fun e => Additive.toMul (F_ext (Multiplicative.toAdd e))
      map_one' := by simp
      map_mul' := fun e₁ e₂ => by
        change Additive.toMul (F_ext (Multiplicative.toAdd (e₁ * e₂))) = _
        rw [toAdd_mul, map_add, toMul_add] }
  refine ⟨χΛ, fun a => ?_⟩
  let y : Im := ⟨Multiplicative.toAdd (δ a.val), hmem a⟩
  -- Section element `a'` in the centre with the same degree as `a`.
  let a' : Subgroup.center A :=
    ∏ i, (lift i) ^ (basis.repr y i)
  have hδa' : δ a'.val = δ a.val := by
    apply Multiplicative.toAdd.injective
    have h1 : Multiplicative.toAdd (δ a'.val) =
        ∑ i, basis.repr y i • (basis i).val := by
      have hprod : δ a'.val = ∏ i, (δ (lift i).val) ^ (basis.repr y i) := by
        have hcoe : a'.val = ∏ i, ((lift i) ^ (basis.repr y i) : Subgroup.center A).val :=
          map_prod (Subgroup.center A).subtype _ _
        rw [hcoe, map_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Subgroup.coe_zpow, map_zpow]
      rw [hprod, toAdd_prod]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [toAdd_zpow, hlift i]
    rw [h1]
    have h2 : (∑ i, basis.repr y i • basis i) = y := basis.sum_repr y
    have h3 := congrArg Subtype.val h2
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h3
    rw [h3]
  have hχΛ : χΛ (δ a.val) = (χc a')⁻¹ := by
    have h1 : F_ext (Multiplicative.toAdd (δ a.val)) = χIm y :=
      hF_ext _ (hmem a)
    have h2 : χIm y = ∑ i, basis.repr y i • Additive.ofMul (χc (lift i))⁻¹ := by
      conv_lhs => rw [← basis.sum_repr y]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul]
      congr 1
      simp [χIm, Module.Basis.constr_basis]
    change Additive.toMul (F_ext (Multiplicative.toAdd (δ a.val))) = (χc a')⁻¹
    rw [h1, h2, toMul_sum]
    have h3 : χc a' = ∏ i, (χc (lift i)) ^ (basis.repr y i) := by
      change χc (∏ i, (lift i) ^ (basis.repr y i)) = _
      rw [map_prod]
      exact Finset.prod_congr rfl fun i _ => map_zpow χc _ _
    rw [h3, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [toMul_zsmul]
    simp [inv_zpow]
  have hker_a : (χc (a / a')) ^ M = 1 := by
    apply hker
    change δ ((a / a' : Subgroup.center A) : A) = 1
    rw [Subgroup.coe_div, map_div, hδa']; simp
  have heq : χc a * χΛ (δ a.val) = χc (a / a') := by
    rw [hχΛ, map_div]
    rw [div_eq_mul_inv]
  rw [heq]
  exact hker_a

/-- Reading the WTDU shift off a lattice character: for
    `θ = χΛ ∘ δ` with `δ(mulSingle b_e)` given by
    `i₀ ↦ c * pair (B i₀) e`, the upper formula holds with
    `shift j = ι⁻¹ (χΛ (i₀ ↦ c * B i₀ j))`.  No `c₀` from Satake
    parameters is needed; `ι : k ≃+* ℂ` is an isomorphism. -/
theorem exists_shift_of_chiLambda {k : Type} [Field k] {n r : ℕ}
    (ι : k ≃+* ℂ) (χΛ : Multiplicative (Fin n → ℤ) →* ℂˣ)
    (B : Fin n → Fin r → ℤ) (c : ℤ) :
    ∃ shift : Fin r → kˣ, ∀ e : Fin r → ℤ,
      χΛ (Multiplicative.ofAdd (fun i₀ => c * ∑ j, B i₀ j * e j)) =
        ∏ j, (Units.map ι.toMonoidHom (shift j)) ^ e j := by
  refine ⟨fun j => Units.map ι.symm.toMonoidHom
    (χΛ (Multiplicative.ofAdd (fun i₀ => c * B i₀ j))), fun e => ?_⟩
  have hvec : (fun i₀ => c * ∑ j, B i₀ j * e j) =
      ∑ j, e j • (fun i₀ => c * B i₀ j) := by
    funext i₀
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hvec, ofAdd_sum, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [ofAdd_zsmul, map_zpow]
  congr 1
  apply Units.ext
  simp


end

end RemoveLattice

