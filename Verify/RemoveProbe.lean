import Mathlib
import Conjectures.LanglandsBridges.V4EllipticLeviDegreeUntwisting.AdelicChar

/- T3 remove-finite-central, round 2 probe.
   Adaptation of ELDU `build_adelic_degree_character` to c = 0 / G₀ = G / D₀ = D
   and the remove-finite-central local groups `H v = eqs ∧ j⁻¹ g j ∈ lc d`,
   with conjugate rat/rad.  Additionally outputs the degree homomorphism
   `δ : A →* Multiplicative (Fin n → ℤ)` with `ψ = χΛ ∘ δ`, local constancy
   and rat/K triviality of `δ`, and torsion triviality of `ψ`, as required
   by WTDU.  Proof code only. -/

namespace V4ELDU
noncomputable section

open scoped BigOperators Classical
open Filter Topology V4WTDU

set_option maxHeartbeats 1600000 in
theorem build_adelic_degree_character_remove
    (p n r : ℕ) [hp : Fact p.Prime]
    (F k : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [Field k] (ι : k ≃+* ℂ)
    (S : Set (MvPolynomial (Z n) ℤ)) (w u : Fin n → X r) (D : Finset (X r × X r)) (h : X r)
    (G : Subgroup (Mat n (AlgebraicClosure F))ˣ)
    (V : LB4.Place F → ValuationSubring (AlgebraicClosure F))
    (σ τ : LB4.Aut F →* Equiv.Perm (Fin n))
    (hG_eqs : ∀ g : (Mat n (AlgebraicClosure F))ˣ, g ∈ G ↔
      ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure F)) (cd g.val g.inv) f = 0)
    (hG_md : md (AlgebraicClosure F) G w D)
    (hu_span : ∀ a : X r, ∃ e : Fin n → ℤ, ∀ j, a j = ∑ i, e i * u i j)
    (_hσ_open : IsOpen (σ.ker : Set (LB4.Aut F)))
    (hσ_G : ∀ g : LB4.Aut F, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (hp_wu : ∀ g : LB4.Aut F, ∀ i j, pair (w (σ g i)) (u (τ g j)) = pair (w i) (u j))
    (hV : ∀ v, (V v).comap (algebraMap F (AlgebraicClosure F)) = v.val)
    (d : LB4.Aut F → G)
    (j : ∀ v : LB4.Place F, (Mat n (LB4.K (V v)))ˣ)
    (hj_eqs : ∀ v : LB4.Place F, ∀ f ∈ S,
      MvPolynomial.eval₂ (Int.castRingHom (LB4.K (V v))) (cd (j v).val (j v).inv) f = 0)
    (c₀ : Fin r → kˣ)
    (hc₀_sat : ∀ e : X r, (∃ M : ℕ, 0 < M ∧ M • e ∈
      Submodule.span ℤ (({x : X r | ∃ d ∈ D, x = d.2}) ∪
        {x : X r | ∃ (g : LB4.Aut F) (i : Fin n), x = u (τ g i) - u i})) → ev c₀ e = 1)
    (b_deg : ℕ) (degW : LB4.Aut F → ℤ)
    (hb_pos : 0 < b_deg)
    (hdeg_frob : ∀ (v : LB4.Place F) (a : LB4.D (V v)), LB4.Frob v (V v) a →
      0 < degW a.val ∧ LB4.size v = (p ^ b_deg) ^ (degW a.val).toNat)
    (H : ∀ v : LB4.Place F, Subgroup (Mat n (LB4.K (V v)))ˣ)
    (K : ∀ v : LB4.Place F, Subgroup ↥(H v))
    (hH : ∀ v g, g ∈ H v ↔
      (∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom (LB4.K (V v))) (cd g.val g.inv) f = 0) ∧
        (j v).inv * g.val * (j v).val ∈ closure {a : Mat n (LB4.K (V v)) |
          ∃ b : Mat n (AlgebraicClosure F),
            ((∀ i j, IsSeparable F (b i j)) ∧ ∀ g₁ : LB4.Aut F,
              (d g₁).val.val * (Matrix.of fun i j => g₁ (b (σ g₁⁻¹ i) (σ g₁⁻¹ j))) *
                (d g₁).val.inv = b) ∧
            ∀ i j, a i j = LB4.inc (V v) (b i j)})
    (hK : ∀ v, ∀ g : H v, g ∈ K v ↔
      ∀ i j, g.val.val i j ∈ (Valued.v (R := LB4.K (V v))).valuationSubring ∧
        g.val.inv i j ∈ (Valued.v (R := LB4.K (V v))).valuationSubring) :
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
    let rat := fun x : A => ∃ y : Mat n (AlgebraicClosure F),
      ((∀ i j, IsSeparable F (y i j)) ∧ ∀ g : LB4.Aut F,
        (d g).val.val * (Matrix.of fun i j => g (y (σ g⁻¹ i) (σ g⁻¹ j))) *
          (d g).val.inv = y) ∧
      ∀ v, (x v).val.val = (j v).val *
        (Matrix.of fun a b => LB4.inc (V v) (y a b)) * (j v).inv
    let rad := fun (b : X r) (a : G) (x : A) => ∀ v : LB4.Place F, ∀ i₁ j₁,
      pair (w i₁) b ≤ pair (w j₁) b →
      (((Matrix.of fun i j => LB4.inc (V v) (a.val.inv i j)) * (j v).inv) *
        (x v).val.val *
        ((j v).val * (Matrix.of fun i j => LB4.inc (V v) (a.val.val i j)))) i₁ j₁ =
        (1 : Mat n (LB4.K (V v))) i₁ j₁
    ∃ (ψ : A →* ℂˣ) (δ : A →* Multiplicative (Fin n → ℤ))
      (χΛ : Multiplicative (Fin n → ℤ) →* ℂˣ),
      IsLocallyConstant ψ ∧ (∀ x, rat x → ψ x = 1) ∧
      (∀ x : A, (∀ v, x v ∈ K v) → ψ x = 1) ∧
      (∀ b a x, rad b a x → ψ x = 1) ∧
      IsLocallyConstant δ ∧ (∀ x, rat x → δ x = 1) ∧
      (∀ x : A, (∀ v, x v ∈ K v) → δ x = 1) ∧ ψ = χΛ.comp δ ∧
      (∀ a : A, ∀ m : ℕ, 0 < m → a ^ m = 1 → ψ a = 1) ∧
      ∀ v : LB4.Place F,
        ∀ g : LB4.D (V v), LB4.Frob v (V v) g →
        ∀ t : LB4.K (V v),
          (t ∈ LB4.base (V v) ∧ t ≠ 0 ∧ ∀ x ∈ LB4.base (V v),
            (x ∈ (Valued.v (R := LB4.K (V v))).valuationSubring ∧
              (x = 0 ∨ x⁻¹ ∉ (Valued.v (R := LB4.K (V v))).valuationSubring)) ↔
            ∃ y ∈ LB4.base (V v), y ∈ (Valued.v (R := LB4.K (V v))).valuationSubring ∧ x = t * y) →
        ∀ (a : H v) (e : X r),
          (∀ i j, pair (w i) h ≤ pair (w j) h →
            a.val.val i j = if i = j then t ^ pair (w i) e else 0) →
          (ψ (RestrictedProduct.mulSingle K v a)).val = ∏ j, ι ((c₀ j ^ degW g.val).val) ^ e j ∧
          Multiplicative.toAdd (δ (RestrictedProduct.mulSingle K v a)) =
            fun i₀ => (LB4.fdeg p v : ℤ) * pair (gBlockSum w D (fun g => σ g) i₀) e := by
  intro A rat rad
  let : CharP F p := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) F).injective p
  -- Step 1 (remove adaptation, c = 0 / G₀ = G / D₀ = D): block-diagonality of
  -- every eqs unit, submatrix multiplicativity, and detBlock conjugation
  -- invariance.  `H v` is eqs plus `j⁻¹ g j ∈ lc d`, so detBlock is still
  -- defined on `x` itself; conjugation by the eqs unit `j v` (block-diagonal
  -- by `entries_zero_of_eqs`) relates it to the `lc d` side.
  have hEqs_inv : ∀ (E : Type) [Field E] (inc : AlgebraicClosure F →+* E)
      (u : (Mat n E)ˣ),
      (∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom E) (cd u.val u.inv) f = 0) →
      ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom E) (cd u⁻¹.val u⁻¹.inv) f = 0 := by
    intro E _ inc u hu
    letI : Algebra (AlgebraicClosure F) E := inc.toAlgebra
    obtain ⟨Q, hQ⟩ := ICv.groupE inc S G hG_eqs
    have huQ : u ∈ Q := (hQ u).mpr hu
    exact (hQ u⁻¹).mp (Q.inv_mem huQ)
  have hblock_of_eqs : ∀ (E : Type) [Field E] (inc : AlgebraicClosure F →+* E)
      (u : (Mat n E)ˣ),
      (∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom E) (cd u.val u.inv) f = 0) →
      ∀ i j : Fin n, ¬ gBlockRel w D (fun g => σ g) i j → u.val i j = 0 := by
    intro E _ inc u hu i j hne
    unfold gBlockRel at hne; push Not at hne
    obtain ⟨e, he1, _, hpair⟩ := hne
    exact entries_zero_of_eqs n r (AlgebraicClosure F) E inc S G w D
      hG_eqs hG_md e he1 u hu i j hpair
  have hblock_mul : ∀ {E : Type} [Field E] (X Y : Mat n E),
      (∀ i j, ¬ gBlockRel w D (fun g => σ g) i j → X i j = 0) →
      (∀ i j, ¬ gBlockRel w D (fun g => σ g) i j → Y i j = 0) →
      ∀ i j, ¬ gBlockRel w D (fun g => σ g) i j → (X * Y) i j = 0 := by
    intro E _ X Y hX hY i j hij
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hil : gBlockRel w D (fun g => σ g) i l
    · have hlj : ¬ gBlockRel w D (fun g => σ g) l j :=
        fun h => hij (gBlockRel_trans hil h)
      rw [hY l j hlj, mul_zero]
    · rw [hX i l hil, zero_mul]
  let blk := fun i₀ : Fin n => gBlockSet w D (fun g => σ g) i₀
  have hmem_blk : ∀ (i₀ l : Fin n), l ∈ blk i₀ ↔ gBlockRel w D (fun g => σ g) i₀ l := by
    intro i₀ l
    simp only [blk, gBlockSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have hsub_mul_right : ∀ {E : Type} [Field E] (X Y : Mat n E) (i₀ : Fin n),
      (∀ i j, ¬ gBlockRel w D (fun g => σ g) i j → Y i j = 0) →
      (X * Y).submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val) =
      X.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val) *
      Y.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val) := by
    intro E _ X Y i₀ hY
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    rw [Finset.sum_coe_sort (blk i₀) (fun l => X a.val l * Y l b.val)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_
    have hbrel : gBlockRel w D (fun g => σ g) i₀ b.val :=
      (hmem_blk i₀ b.val).mp b.property
    have hne : ¬ gBlockRel w D (fun g => σ g) l b.val := fun hrel =>
      hl ((hmem_blk i₀ l).mpr (gBlockRel_trans hbrel (gBlockRel_symm hrel)))
    rw [hY l b.val hne, mul_zero]
  have hsub_mul_left : ∀ {E : Type} [Field E] (X Y : Mat n E) (i₀ : Fin n),
      (∀ i j, ¬ gBlockRel w D (fun g => σ g) i j → X i j = 0) →
      (X * Y).submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val) =
      X.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val) *
      Y.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val) := by
    intro E _ X Y i₀ hX
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    rw [Finset.sum_coe_sort (blk i₀) (fun l => X a.val l * Y l b.val)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_
    have harel : gBlockRel w D (fun g => σ g) i₀ a.val :=
      (hmem_blk i₀ a.val).mp a.property
    have hne : ¬ gBlockRel w D (fun g => σ g) a.val l := fun hrel =>
      hl ((hmem_blk i₀ l).mpr (gBlockRel_trans harel hrel))
    rw [hX a.val l hne, zero_mul]
  have hdet_conj_block : ∀ {E : Type} [Field E] (u : (Mat n E)ˣ) (M : Mat n E)
      (i₀ : Fin n),
      (∀ i j, ¬ gBlockRel w D (fun g => σ g) i j → u.val i j = 0) →
      (∀ i j, ¬ gBlockRel w D (fun g => σ g) i j → u.inv i j = 0) →
      ((u.inv * M * u.val).submatrix (fun a : blk i₀ => a.val)
        (fun a : blk i₀ => a.val)).det =
      (M.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)).det := by
    intro E _ u M i₀ hu huinv
    rw [mul_assoc, hsub_mul_left u.inv (M * u.val) i₀ huinv,
      hsub_mul_right M u.val i₀ hu, Matrix.det_mul, Matrix.det_mul]
    have hprod : (u.inv.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)).det *
        (u.val.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)).det = 1 := by
      rw [← Matrix.det_mul, ← hsub_mul_right u.inv u.val i₀ hu, u.inv_val]
      have h1 : ((1 : Mat n E).submatrix (fun a : blk i₀ => a.val)
          (fun a : blk i₀ => a.val)) = 1 := by
        ext a b; simp only [Matrix.submatrix_apply, Matrix.one_apply, Subtype.ext_iff]
      rw [h1, Matrix.det_one]
    calc (u.inv.submatrix _ _).det * ((M.submatrix _ _).det * (u.val.submatrix _ _).det)
        = ((u.inv.submatrix _ _).det * (u.val.submatrix _ _).det) *
            (M.submatrix _ _).det := by ring
      _ = (M.submatrix _ _).det := by rw [hprod, one_mul]
  have hblock_eqs_unit : ∀ (v : LB4.Place F) (u : (Mat n (LB4.K (V v)))ˣ),
      (∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom (LB4.K (V v))) (cd u.val u.inv) f = 0) →
      (∀ i j, ¬ gBlockRel w D (fun g => σ g) i j → u.val i j = 0) ∧
      (∀ i j, ¬ gBlockRel w D (fun g => σ g) i j → u.inv i j = 0) := by
    intro v u hu
    refine ⟨hblock_of_eqs _ (LB4.inc (V v)) u hu, ?_⟩
    have h := hblock_of_eqs _ (LB4.inc (V v)) u⁻¹ (hEqs_inv _ (LB4.inc (V v)) u hu)
    intro i j hij
    exact h i j hij
  have hHv_block : ∀ (v : LB4.Place F) (x : H v) (i j : Fin n),
      ¬ gBlockRel w D (fun g => σ g) i j → x.val.val i j = 0 := by
    intro v x i j hij
    exact hblock_of_eqs _ (LB4.inc (V v)) x.val ((hH v x.val).mp x.property).1 i j hij
  have hsub_mul : ∀ (v : LB4.Place F) (i₀ : Fin n) (x y : H v),
      ((x * y).val.val.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)) =
      (x.val.val.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)) *
      (y.val.val.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)) := by
    intro v i₀ x y
    have hxy : (x * y).val.val = x.val.val * y.val.val := rfl
    rw [hxy]
    exact hsub_mul_right _ _ i₀ (hHv_block v y)
  let detGBlock : ∀ (v : LB4.Place F) (i₀ : Fin n), H v →* (LB4.K (V v))ˣ := fun v i₀ =>
    { toFun := fun x =>
        { val := (x.val.val.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)).det
          inv := (x⁻¹.val.val.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)).det
          val_inv := by
            rw [← Matrix.det_mul, ← hsub_mul v i₀ x x⁻¹, mul_inv_cancel]
            have h1 : ((1 : H v).val.val.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)) = 1 := by
              ext a b; simp only [Matrix.submatrix_apply, Subgroup.coe_one, Units.val_one,
                Matrix.one_apply, Subtype.ext_iff]
            rw [h1, Matrix.det_one]
          inv_val := by
            rw [← Matrix.det_mul, ← hsub_mul v i₀ x⁻¹ x, inv_mul_cancel]
            have h1 : ((1 : H v).val.val.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)) = 1 := by
              ext a b; simp only [Matrix.submatrix_apply, Subgroup.coe_one, Units.val_one,
                Matrix.one_apply, Subtype.ext_iff]
            rw [h1, Matrix.det_one] }
      map_one' := by
        apply Units.ext
        change ((1 : H v).val.val.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)).det = 1
        have h1 : ((1 : H v).val.val.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)) = 1 := by
          ext a b; simp only [Matrix.submatrix_apply, Subgroup.coe_one, Units.val_one,
            Matrix.one_apply, Subtype.ext_iff]
        rw [h1, Matrix.det_one]
      map_mul' := fun x y => by
        apply Units.ext
        change ((x * y).val.val.submatrix _ _).det = _ * _
        rw [hsub_mul v i₀ x y, Matrix.det_mul] }
  -- Step 2: Every `detGBlock v i₀ x` lies in `LB4.base (V v)`, giving an integer valuation `ordBlock v i₀ x`.
  have hdesc_rat : ∀ (i₀ : Fin n) (y : Mat n (AlgebraicClosure F)),
      (∀ i j, IsSeparable F (y i j)) →
      (∀ g : LB4.Aut F, (d g).val.val *
        (Matrix.of fun i j => g (y (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv = y) →
      ∃ r_y : F, algebraMap F (AlgebraicClosure F) r_y =
        (y.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)).det := by
    intro i₀ y hsep hγ
    let d_y : AlgebraicClosure F := (y.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)).det
    have hd_sep : d_y ∈ separableClosure F (AlgebraicClosure F) := by
      rw [show d_y = (y.submatrix _ _).det from rfl, Matrix.det_apply]
      refine sum_mem fun π _ => ?_
      rw [Units.smul_def]
      exact zsmul_mem (prod_mem fun a _ => mem_separableClosure_iff.mpr (hsep (π a).val a.val)) _
    have hd_fix : ∀ g : LB4.Aut F, g d_y = d_y := by
      intro g
      -- `y = (d g) * M_g * (d g)⁻¹` with `M_g i j = g (y (σ g⁻¹ i) (σ g⁻¹ j))`;
      -- detBlock is conjugation-invariant (d g ∈ G is block-diagonal) and
      -- `detBlock M_g = g (detBlock y)` by reindexing the block by `σ g`.
      have hdg_block : (∀ i j, ¬ gBlockRel w D (fun g => σ g) i j →
            (d g).val.val i j = 0) ∧
          (∀ i j, ¬ gBlockRel w D (fun g => σ g) i j → (d g).val.inv i j = 0) := by
        have h1 := hblock_of_eqs (AlgebraicClosure F) (RingHom.id _) (d g).val
          ((hG_eqs (d g).val).mp (d g).property)
        have h2 := hblock_of_eqs (AlgebraicClosure F) (RingHom.id _) ((d g)⁻¹).val
          ((hG_eqs ((d g)⁻¹).val).mp (d g)⁻¹.property)
        exact ⟨h1, fun i j hij => h2 i j hij⟩
      have hdet_y : d_y =
          ((Matrix.of fun i j => g (y (σ g⁻¹ i) (σ g⁻¹ j))).submatrix
            (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)).det := by
        have h1 : d_y = (((d g).val.val *
            (Matrix.of fun i j => g (y (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv).submatrix
            (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)).det :=
          congrArg (fun Y : Mat n (AlgebraicClosure F) =>
            (Y.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)).det)
            (hγ g).symm
        rw [h1]
        exact hdet_conj_block ((d g).val⁻¹)
          (Matrix.of fun i j => g (y (σ g⁻¹ i) (σ g⁻¹ j))) i₀
          hdg_block.2 hdg_block.1
      have hdet_M : ((Matrix.of fun i j => g (y (σ g⁻¹ i) (σ g⁻¹ j))).submatrix
            (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)).det = g d_y := by
        change ((Matrix.of fun i j => g (y (σ g⁻¹ i) (σ g⁻¹ j))).submatrix _ _).det =
          g.toRingHom ((y.submatrix (fun a : blk i₀ => a.val)
            (fun a : blk i₀ => a.val)).det)
        let perm_g : blk i₀ ≃ blk i₀ :=
          { toFun := fun a => ⟨σ g a.val, (mem_gBlockSet_sigma_iff w D (fun g => σ g) i₀ g a.val).mpr a.property⟩
            invFun := fun a => ⟨σ g⁻¹ a.val, (mem_gBlockSet_sigma_iff w D (fun g => σ g) i₀ g⁻¹ a.val).mpr a.property⟩
            left_inv := fun a => Subtype.ext (by simp)
            right_inv := fun a => Subtype.ext (by simp) }
        have hmat : (Matrix.of fun i j => g (y (σ g⁻¹ i) (σ g⁻¹ j))).submatrix
              (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val) =
            g.toRingHom.mapMatrix (Matrix.reindex perm_g perm_g
              (y.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val))) := by
          ext a b
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
            Matrix.reindex_apply, Matrix.of_apply, perm_g]
          rfl
        rw [hmat, ← RingHom.map_det, Matrix.det_reindex_self]
      rw [← hdet_M]
      exact hdet_y.symm
    exact LB4.rational_of_fixed p hd_sep hd_fix
  have hdet_in_base : ∀ (v : LB4.Place F) (i₀ : Fin n) (x : H v),
      (detGBlock v i₀ x).val ∈ LB4.base (V v) := by
    intro v i₀ x
    have hx_loc := ((hH v x.val).mp x.property).2
    let detFun : Mat n (LB4.K (V v)) → LB4.K (V v) := fun M =>
      (M.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)).det
    have hcont_det : Continuous detFun := by
      have heq : detFun = fun M => ∑ π : Equiv.Perm (blk i₀),
          ((Equiv.Perm.sign π : ℤ) : LB4.K (V v)) * ∏ a : blk i₀, M (π a).val a.val := by
        funext M
        rw [show detFun M = (M.submatrix _ _).det from rfl, Matrix.det_apply]
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [Units.smul_def, zsmul_eq_mul]; rfl
      rw [heq]
      have hsum : ∀ s : Finset (Equiv.Perm (blk i₀)),
          Continuous (fun M : Mat n (LB4.K (V v)) => ∑ π ∈ s,
            ((Equiv.Perm.sign π : ℤ) : LB4.K (V v)) * ∏ a : blk i₀, M (π a).val a.val) := by
        intro s; induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert π s hπ ih =>
          simp_rw [Finset.sum_insert hπ]
          refine Continuous.add (continuous_const.mul ?_) ih
          have hprod : ∀ t : Finset (blk i₀), Continuous (fun M : Mat n (LB4.K (V v)) =>
              ∏ a ∈ t, M (π a).val a.val) := by
            intro t; induction t using Finset.induction_on with
            | empty => simpa using continuous_const
            | @insert a t ha iht =>
              simp_rw [Finset.prod_insert ha]
              have ha_cont : Continuous (fun M : Mat n (LB4.K (V v)) => M (π a).val a.val) :=
                (continuous_apply a.val).comp (continuous_apply (π a).val)
              exact ha_cont.mul iht
          exact hprod Finset.univ
      exact hsum Finset.univ
    have hmem_cl : detFun ((j v).inv * x.val.val * (j v).val) ∈
        closure (LB4.base (V v) : Set (LB4.K (V v))) := by
      refine map_mem_closure hcont_det hx_loc ?_
      rintro _ ⟨b, ⟨hsep, hγ⟩, hinc⟩
      obtain ⟨r_b, hr_b⟩ := hdesc_rat i₀ b hsep hγ
      apply subset_closure
      refine ⟨r_b, ?_⟩
      change LB4.inc (V v) (algebraMap F (AlgebraicClosure F) r_b) = detFun _
      rw [hr_b]
      simp only [detFun, Matrix.det_apply, map_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [Units.smul_def, Units.smul_def, map_zsmul, map_prod]
      congr 1
      exact Finset.prod_congr rfl fun a _ => (hinc (π a).val a.val).symm
    have hclosed_base : IsClosed (LB4.base (V v) : Set (LB4.K (V v))) := isClosed_closure
    rw [hclosed_base.closure_eq] at hmem_cl
    have hconj : detFun ((j v).inv * x.val.val * (j v).val) = (detGBlock v i₀ x).val :=
      hdet_conj_block (j v) x.val.val i₀
        (hblock_eqs_unit v (j v) (hj_eqs v)).1 (hblock_eqs_unit v (j v) (hj_eqs v)).2
    rwa [hconj] at hmem_cl
  -- Choose a uniformizer `t_v` at each place `v` and extract exact integer valuation `ordBlock v i₀ x`.
  choose t_v ht_v using fun v : LB4.Place F => LB4.exists_uniform (v := v) (T := V v) (hV v)
  have hval_base_zpow : ∀ (v : LB4.Place F) (z : LB4.K (V v)),
      z ∈ LB4.base (V v) → z ≠ 0 → ∃ m : ℤ, Valued.v z = Valued.v (t_v v) ^ m := by
    intro v z hz hne
    obtain ⟨b, hb⟩ := LB4.val_representative (LB4.incl (V v)) z hz
    have hb0 : b ≠ 0 := fun h0 => hne (by
      have h1 : Valued.v z = 0 := by rw [← hb, h0, map_zero, map_zero]
      exact (Valuation.zero_iff _).mp h1)
    obtain ⟨s, S_fin, _, hvo, _⟩ := LB4.all_degrees p V t_v hV ht_v (Units.mk0 b hb0)
    exact ⟨s v, hb.symm.trans (hvo v)⟩
  let ordVal : ∀ (v : LB4.Place F) (i₀ : Fin n), H v → ℤ := fun v i₀ x =>
    (hval_base_zpow v (detGBlock v i₀ x).val (hdet_in_base v i₀ x) (detGBlock v i₀ x).ne_zero).choose
  have hordVal_spec : ∀ (v : LB4.Place F) (i₀ : Fin n) (x : H v),
      Valued.v (detGBlock v i₀ x).val = Valued.v (t_v v) ^ ordVal v i₀ x := fun v i₀ x =>
    (hval_base_zpow v (detGBlock v i₀ x).val (hdet_in_base v i₀ x) (detGBlock v i₀ x).ne_zero).choose_spec
  have hordVal_mul : ∀ (v : LB4.Place F) (i₀ : Fin n) (x y : H v),
      ordVal v i₀ (x * y) = ordVal v i₀ x + ordVal v i₀ y := by
    intro v i₀ x y
    apply LB4.uniform_inj (ht_v v)
    dsimp only
    rw [← hordVal_spec v i₀ (x * y), map_mul, Units.val_mul, map_mul,
      hordVal_spec v i₀ x, hordVal_spec v i₀ y, zpow_add₀ (LB4.uniform_pos (ht_v v)).ne']
  have hordVal_K : ∀ (v : LB4.Place F) (i₀ : Fin n) (x : H v), x ∈ K v → ordVal v i₀ x = 0 := by
    intro v i₀ x hx
    have hO := (hK v x).mp hx
    have hmem_det : ∀ (M : Mat n (LB4.K (V v))),
        (∀ i j, M i j ∈ (Valued.v (R := LB4.K (V v))).valuationSubring) →
        (M.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)).det ∈
          (Valued.v (R := LB4.K (V v))).valuationSubring := by
      intro M hM
      rw [Matrix.det_apply]
      refine sum_mem fun π _ => ?_
      rw [Units.smul_def]
      exact zsmul_mem (prod_mem fun a _ => hM (π a).val a.val) _
    have hle1 : Valued.v (detGBlock v i₀ x).val ≤ 1 := hmem_det x.val.val (fun i j => (hO i j).1)
    have hle2 : Valued.v (detGBlock v i₀ x).inv ≤ 1 := hmem_det x.val.inv (fun i j => (hO i j).2)
    have heq1 : Valued.v (detGBlock v i₀ x).val = 1 := by
      rw [Units.inv_eq_val_inv, Units.val_inv_eq_inv_val, map_inv₀,
        inv_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr (detGBlock v i₀ x).ne_zero))] at hle2
      exact le_antisymm hle1 hle2
    apply LB4.uniform_inj (ht_v v)
    dsimp only
    rw [← hordVal_spec v i₀ x, heq1, zpow_zero]
  -- Step 3: Global degree homomorphisms `degG i₀ : A →+ ℤ`.
  have hsupp_fin : ∀ (i₀ : Fin n) (x : A),
      (Function.support fun v : LB4.Place F => (LB4.fdeg p v : ℤ) * ordVal v i₀ (x v)).Finite := by
    intro i₀ x
    have hx_ev : {v : LB4.Place F | x v ∉ K v}.Finite := x.property
    refine hx_ev.subset fun v hv => ?_
    intro hvK
    exact hv (by simp [hordVal_K v i₀ (x v) hvK])
  let degG : Fin n → A → ℤ := fun i₀ x =>
    ∑ᶠ v : LB4.Place F, (LB4.fdeg p v : ℤ) * ordVal v i₀ (x v)
  have hdegG_one : ∀ i₀, degG i₀ 1 = 0 := fun i₀ => by
    have h0 : ∀ v, ordVal v i₀ ((1 : A) v) = 0 := fun v => hordVal_K v i₀ 1 (K v).one_mem
    simp [degG, h0]
  have hdegG_mul : ∀ i₀ (x y : A), degG i₀ (x * y) = degG i₀ x + degG i₀ y := by
    intro i₀ x y
    simp only [degG]
    have hfun : (fun v : LB4.Place F => (LB4.fdeg p v : ℤ) * ordVal v i₀ ((x * y) v)) =
        fun v => (LB4.fdeg p v : ℤ) * ordVal v i₀ (x v) + (LB4.fdeg p v : ℤ) * ordVal v i₀ (y v) := by
      funext v; rw [show (x * y) v = x v * y v from rfl, hordVal_mul, mul_add]
    rw [hfun]
    exact finsum_add_distrib (hsupp_fin i₀ x) (hsupp_fin i₀ y)
  -- Step 4: Match `gBlockSum` to `ev c₀` via `extend_hom_from_submodule`!
  let Φ : X r →ₗ[ℤ] (Fin n → ℤ) :=
    { toFun := fun e i₀ => pair (gBlockSum w D (fun g => σ g) i₀) e
      map_add' := fun e₁ e₂ => funext fun i₀ => by simp [pair, mul_add, Finset.sum_add_distrib]
      map_smul' := fun m e => funext fun i₀ => by
        simp [pair, Finset.mul_sum]; congr 1; ext j; ring }
  -- Prove `Φ e = 0 → ev c₀ e = 1` using `projCenter` + averaging over `Γ / σ.ker`!
  have hker_kill : ∀ e : X r, Φ e = 0 → ev c₀ e = 1 := by
    intro e hΦe
    -- Construct `gammaAction` on `X r` for `(w, u, σ, τ)`.
    have huniq_w : ∀ {e₁ e₂ : X r}, (∀ i, pair (w i) e₁ = pair (w i) e₂) → e₁ = e₂ := by
      intro e₁ e₂ he; funext j
      obtain ⟨c_w, hc_w⟩ := hG_md.2.2.2.1 (Pi.single j 1)
      have aux : ∀ x : X r, x j = ∑ i, c_w i * pair (w i) x := by
        intro x
        have h1 : x j = ∑ l, (Pi.single j (1 : ℤ) : X r) l * x l := by simp [Pi.single_apply]
        rw [h1]; simp_rw [hc_w, Finset.sum_mul, pair, Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm]
      rw [aux e₁, aux e₂]; exact Finset.sum_congr rfl fun i _ => congrArg (c_w i * ·) (he i)
    let γRaw : LB4.Aut F → X r → X r := fun g x l => ∑ j, (hu_span x).choose j * u (τ g j) l
    have hγRaw_spec : ∀ g x i, pair (w (σ g i)) (γRaw g x) = pair (w i) x := by
      intro g x i
      let coeff := (hu_span x).choose
      have hcoeff : ∀ l, x l = ∑ j, coeff j * u j l := (hu_span x).choose_spec
      change ∑ l, w (σ g i) l * (∑ j, coeff j * u (τ g j) l) = ∑ l, w i l * x l
      simp_rw [hcoeff, Finset.mul_sum]; rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : ∑ l, w (σ g i) l * (coeff j * u (τ g j) l) = coeff j * pair (w (σ g i)) (u (τ g j)) := by
        simp [pair, Finset.mul_sum]; congr 1; ext l; ring
      have h2 : ∑ l, w i l * (coeff j * u j l) = coeff j * pair (w i) (u j) := by
        simp [pair, Finset.mul_sum]; congr 1; ext l; ring
      rw [h1, h2, hp_wu g i j]
    have hγ_u : ∀ g i, γRaw g (u i) = u (τ g i) := fun g i => huniq_w fun l => by
      obtain ⟨l', rfl⟩ := (σ g).surjective l
      rw [hγRaw_spec g (u i) l', hp_wu g l' i]
    have hγ_span : ∀ g x, γRaw g x - x ∈
        Submodule.span ℤ {y : X r | ∃ (g' : LB4.Aut F) (i : Fin n), y = u (τ g' i) - u i} := by
      intro g x
      let coeff := (hu_span x).choose
      have hcoeff : x = ∑ j, coeff j • u j := funext fun l => by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (hu_span x).choose_spec l
      have hdiff : γRaw g x - x = ∑ j, coeff j • (u (τ g j) - u j) := by
        apply huniq_w; intro i
        have hsub : ∀ a b : X r, pair (w i) (a - b) = pair (w i) a - pair (w i) b := fun a b => by
          simp [pair, mul_sub, Finset.sum_sub_distrib]
        have hsum_p : ∀ (m : Fin n) (f : Fin n → X r), pair (w m) (∑ j, f j) = ∑ j, pair (w m) (f j) := fun m f => by
          simp [pair, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
        have hsmul_p : ∀ (m : Fin n) (c : ℤ) (a : X r), pair (w m) (c • a) = c * pair (w m) a := fun m c a => by
          simp [pair, Finset.mul_sum]; congr 1; ext l; ring
        rw [hsub, hsum_p i]
        obtain ⟨i', rfl⟩ := (σ g).surjective i
        rw [hγRaw_spec g x i']
        conv_lhs => rw [hcoeff]
        rw [hsum_p i', hsum_p (σ g i'), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hsmul_p i', hsmul_p (σ g i'), hsmul_p (σ g i'), hsub, hp_wu g i' j, mul_sub]
      rw [hdiff]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, j, rfl⟩)
    -- Average `γRaw g` over the finite image `σ '' Set.univ`!
    let σIm : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun π => ∃ g : LB4.Aut F, σ g = π
    choose lift_π hlift_π using fun π : σIm => (Finset.mem_filter.mp π.property).2
    have hσIm_ne : σIm.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, ⟨1, map_one σ⟩⟩⟩
    let D_im : ℕ := σIm.card
    have hD_im_pos : 0 < D_im := Finset.card_pos.mpr hσIm_ne
    -- Apply `orth_split_coroot_center_simple hG_md` to `e_avg := ∑ π : σIm, γRaw (lift_π π) e`!
    let e_avg : X r := ∑ π : σIm, γRaw (lift_π π) e
    have he_avg_diff : D_im • e - e_avg ∈
        Submodule.span ℤ {y : X r | ∃ (g' : LB4.Aut F) (i : Fin n), y = u (τ g' i) - u i} := by
      have h1 : D_im • e - e_avg = ∑ π : σIm, -(γRaw (lift_π π) e - e) := by
        simp_rw [neg_sub]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe]
      rw [h1]
      exact Submodule.sum_mem _ fun π _ => Submodule.neg_mem _ (hγ_span (lift_π π) e)
    obtain ⟨M₀, hM₀_pos, hsplit⟩ := orth_split_coroot_center_simple hG_md
    obtain ⟨e_c, e_z, hsplit_eq, hez_orth, hec_coroot⟩ := hsplit e_avg
    -- Show `e_z` is BOTH central (`pair d.1 e_z = 0`) AND `σ(Γ)`-invariant (`pair (w (σ g i)) e_z = pair (w i) e_z`),
    -- and then `pair (gBlockSum i₀) e_z = 0` forces `e_z = 0`!
    have he_avg_inv : ∀ (g : LB4.Aut F) (i : Fin n), pair (w (σ g i)) e_avg = pair (w i) e_avg := by
      intro g i
      have hsum_p : ∀ (f : σIm → X r), pair (w (σ g i)) (∑ π : σIm, f π) =
          ∑ π : σIm, pair (w (σ g i)) (f π) := fun f => by
        simp [pair, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
      have hsum_p2 : ∀ (f : σIm → X r), pair (w i) (∑ π : σIm, f π) =
          ∑ π : σIm, pair (w i) (f π) := fun f => by
        simp [pair, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
      rw [hsum_p, hsum_p2]
      have hact_π : ∀ (π : σIm) (j : Fin n), pair (w j) (γRaw (lift_π π) e) = pair (w (π.val⁻¹ j)) e := by
        intro π j
        have h1 := hγRaw_spec (lift_π π) e (π.val⁻¹ j)
        rw [hlift_π π] at h1
        have h2 : π.val (π.val⁻¹ j) = j := by change (π.val * π.val⁻¹) j = j; simp
        rwa [h2] at h1
      simp_rw [hact_π]
      let mul_g : σIm ≃ σIm :=
        { toFun := fun π => ⟨σ g * π.val, by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            obtain ⟨h_π, hh_π⟩ := (Finset.mem_filter.mp π.property).2
            exact ⟨g * h_π, by rw [map_mul, hh_π]⟩⟩
          invFun := fun π => ⟨(σ g)⁻¹ * π.val, by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            obtain ⟨h_π, hh_π⟩ := (Finset.mem_filter.mp π.property).2
            exact ⟨g⁻¹ * h_π, by rw [map_mul, map_inv, hh_π]⟩⟩
          left_inv := fun π => Subtype.ext (by simp)
          right_inv := fun π => Subtype.ext (by simp) }
      rw [← Equiv.sum_comp mul_g]
      refine Finset.sum_congr rfl fun π _ => ?_
      change pair (w ((σ g * π.val)⁻¹ (σ g i))) e = pair (w (π.val⁻¹ i)) e
      rw [mul_inv_rev]
      change pair (w (π.val⁻¹ (((σ g)⁻¹ * σ g) i))) e = pair (w (π.val⁻¹ i)) e
      rw [inv_mul_cancel]; rfl
    -- Show `pair (gBlockSum i₀) e_avg = 0` and `pair (gBlockSum i₀) d.2 = 0` for all `d ∈ D`!
    have hsum_orth_coroot : ∀ (i₀ : Fin n), ∀ d ∈ D,
        pair (gBlockSum w D (fun g => σ g) i₀) d.2 = 0 := by
      intro i₀ d hd
      obtain ⟨⟨hd1_ne, _⟩, _, g_r, _, hg_r⟩ := (hG_md.2.2.2.2.2.2 d.1 d.2).mp hd
      have hdet : g_r.val.det ≠ 0 := by
        have h1 : g_r.val.det * g_r.inv.det = 1 := by rw [← Matrix.det_mul, g_r.val_inv, Matrix.det_one]
        exact left_ne_zero_of_mul_eq_one h1
      rw [Matrix.det_apply] at hdet
      obtain ⟨π, _, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
      have hnz : ∀ i : Fin n, g_r.val (π i) i ≠ 0 := fun i hi => hπ (by
        rw [Finset.prod_eq_zero (f := fun i : Fin n => g_r.val (π i) i) (Finset.mem_univ i) hi, smul_zero])
      have hev_inj : ∀ a : X r, (∀ t : Fin r → (AlgebraicClosure F)ˣ, ev t a = 1) → a = 0 := by
        intro a ha; funext j; by_contra haj
        have hm : 0 < (a j).natAbs := Int.natAbs_pos.mpr haj
        have hroot : ∀ s : (AlgebraicClosure F)ˣ, s.val ^ (a j).natAbs = 1 := by
          intro s
          have hs := ha (Function.update 1 j s)
          have hp : ev (Function.update (1 : Fin r → (AlgebraicClosure F)ˣ) j s) a = s ^ a j := by
            unfold ev; rw [Finset.prod_eq_single j]
            · simp
            · intro i _ hij; simp [hij]
            · intro h; exact (h (Finset.mem_univ j)).elim
          rw [hp] at hs
          rcases Int.natAbs_eq (a j) with hpos | hneg
          · rw [hpos, zpow_natCast] at hs
            have h1 := congrArg Units.val hs
            rwa [Units.val_pow_eq_pow_val, Units.val_one] at h1
          · rw [hneg, zpow_neg, zpow_natCast, inv_eq_one] at hs
            have h1 := congrArg Units.val hs
            rwa [Units.val_pow_eq_pow_val, Units.val_one] at h1
        let poly : Polynomial (AlgebraicClosure F) := Polynomial.X ^ (a j).natAbs - 1
        have hpoly_ne : poly ≠ 0 := fun h0 => by
          have hc0 := congrArg (fun p : Polynomial (AlgebraicClosure F) => p.coeff (a j).natAbs) h0
          simp only [poly, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
            ↓reduceIte, Polynomial.coeff_zero] at hc0
          rw [ite_eq_right hm.ne', sub_zero] at hc0
          exact one_ne_zero hc0
        have hinf : ({x : AlgebraicClosure F | x ≠ 0}).Infinite := by
          have h1 := (Set.infinite_univ (α := AlgebraicClosure F)).sdiff (Set.finite_singleton 0)
          convert h1 using 1; ext x; simp
        exact hinf ((Finset.finite_toSet poly.roots.toFinset).subset fun x hx => by
          have hs : x ^ (a j).natAbs = 1 := hroot (Units.mk0 x hx)
          rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne]
          simp [poly, hs])
      have hwt : ∀ i : Fin n, w i = w (π i) - pair (w (π i)) d.2 • d.1 := by
        intro i; apply sub_eq_zero.mp; apply hev_inj; intro t
        have hmul : g_r.val * T w t = T w (fun l => t l / ev t d.1 ^ d.2 l) * g_r.val := by
          calc g_r.val * T w t = (g_r.val * T w t * g_r.inv) * g_r.val := by
                rw [Matrix.mul_assoc, Matrix.mul_assoc, g_r.inv_val, Matrix.mul_one]
            _ = _ := by rw [hg_r t]
        have hent := congrArg (fun M : Mat n (AlgebraicClosure F) => M (π i) i) hmul
        simp only [T, Matrix.mul_diagonal, Matrix.diagonal_mul] at hent
        have heq_u : ev t (w i) = ev (fun l => t l / ev t d.1 ^ d.2 l) (w (π i)) :=
          Units.ext (mul_left_cancel₀ (hnz i) (hent.trans (mul_comm _ _)))
        have hrhs : ev (fun l => t l / ev t d.1 ^ d.2 l) (w (π i)) =
            ev t (w (π i) - pair (w (π i)) d.2 • d.1) := by
          unfold ev
          have h1 : ∀ l, (t l / (∏ a, t a ^ d.1 a) ^ d.2 l) ^ w (π i) l =
              t l ^ w (π i) l * ((∏ a, t a ^ d.1 a) ^ (-(w (π i) l * d.2 l))) := by
            intro l; rw [div_eq_mul_inv, mul_zpow, inv_zpow, ← zpow_neg, ← zpow_mul]; congr 2; ring
          simp_rw [h1, Finset.prod_mul_distrib]
          rw [TcV.powers]
          have hsum : (∑ l, -(w (π i) l * d.2 l)) = -(pair (w (π i)) d.2) := by
            simp [pair, Finset.sum_neg_distrib]
          rw [hsum, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun l _ => ?_
          rw [← zpow_mul, ← zpow_add]
          congr 1; change w (π i) l + d.1 l * -pair (w (π i)) d.2 = w (π i) l - pair (w (π i)) d.2 * d.1 l; ring
        rw [hrhs] at heq_u
        have hev_sub : ∀ x y : X r, ev t (x - y) = ev t x / ev t y := fun x y => by
          unfold ev; simp_rw [Pi.sub_apply, zpow_sub, ← div_eq_mul_inv, Finset.prod_div_distrib]
        rw [hev_sub, heq_u, div_self']
      have hπ_mem : ∀ i, i ∈ blk i₀ ↔ π i ∈ blk i₀ := fun i => by
        simp only [blk, gBlockSet, Finset.mem_filter, Finset.mem_univ, true_and]
        have hrel : gBlockRel w D (fun g => σ g) i (π i) := fun e' he1 _ => by
          rw [hwt i]; unfold pair
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
            mul_assoc, ← Finset.mul_sum]
          rw [show ∑ l, d.1 l * e' l = 0 from he1 d hd, mul_zero, sub_zero]
        exact ⟨fun h => gBlockRel_trans h hrel, fun h => gBlockRel_trans h (gBlockRel_symm hrel)⟩
      have hsum_eq : gBlockSum w D (fun g => σ g) i₀ =
          gBlockSum w D (fun g => σ g) i₀ - pair (gBlockSum w D (fun g => σ g) i₀) d.2 • d.1 := by
        have hbij : ∑ i ∈ blk i₀, w (π i) = gBlockSum w D (fun g => σ g) i₀ :=
          Finset.sum_bij (fun i _ => π i) (fun i hi => (hπ_mem i).mp hi)
            (fun _ _ _ _ h => π.injective h)
            (fun j hj => ⟨π.symm j, (hπ_mem (π.symm j)).mpr (by simpa using hj), by simp⟩)
            (fun _ _ => rfl)
        have hbij2 : ∑ i ∈ blk i₀, pair (w (π i)) d.2 = pair (gBlockSum w D (fun g => σ g) i₀) d.2 := by
          have h1 : ∑ i ∈ blk i₀, pair (w (π i)) d.2 = ∑ j ∈ blk i₀, pair (w j) d.2 :=
            Finset.sum_bij (fun i _ => π i) (fun i hi => (hπ_mem i).mp hi)
              (fun _ _ _ _ h => π.injective h)
              (fun j hj => ⟨π.symm j, (hπ_mem (π.symm j)).mpr (by simpa using hj), by simp⟩)
              (fun _ _ => rfl)
          rw [h1]; unfold gBlockSum pair; simp_rw [Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]
        calc gBlockSum w D (fun g => σ g) i₀
            = ∑ i ∈ blk i₀, (w (π i) - pair (w (π i)) d.2 • d.1) := Finset.sum_congr rfl fun i _ => hwt i
          _ = (∑ i ∈ blk i₀, w (π i)) - (∑ i ∈ blk i₀, pair (w (π i)) d.2) • d.1 := by
              rw [Finset.sum_sub_distrib, Finset.sum_smul]
          _ = _ := by rw [hbij, hbij2]
      have hzero : pair (gBlockSum w D (fun g => σ g) i₀) d.2 • d.1 = 0 := by
        have h := congrArg (fun z => z - gBlockSum w D (fun g => σ g) i₀) hsum_eq
        simp only [sub_self, sub_sub_cancel_left] at h
        exact neg_eq_zero.mp h.symm
      by_contra hne; apply hd1_ne; funext j
      have hj := congrFun hzero j; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      exact (mul_eq_zero.mp hj).resolve_left hne
    have hec_orth_sum : ∀ i₀, pair (gBlockSum w D (fun g => σ g) i₀) e_c = 0 := by
      intro i₀
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_zero, ← prQ_toRat]
      refine Submodule.span_induction ?_ (by simp [prQ])
        (fun a b _ _ ha hb => by rw [prQ_add_right, ha, hb, add_zero])
        (fun c' a _ ha => by rw [prQ_smul_right, ha, mul_zero]) hec_coroot
      rintro _ ⟨b', hb', rfl⟩
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hb'
      rcases hb' with ⟨d, hd, rfl⟩
      rw [prQ_toRat, hsum_orth_coroot i₀ d hd, Int.cast_zero]
    have he_avg_orth_sum : ∀ i₀, pair (gBlockSum w D (fun g => σ g) i₀) e_avg = 0 := by
      intro i₀
      have hsum_p : ∀ (f : σIm → X r), pair (gBlockSum w D (fun g => σ g) i₀) (∑ π : σIm, f π) =
          ∑ π : σIm, pair (gBlockSum w D (fun g => σ g) i₀) (f π) := fun f => by
        simp [pair, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
      rw [hsum_p]
      refine Finset.sum_eq_zero fun π _ => ?_
      have h1 : pair (gBlockSum w D (fun g => σ g) i₀) (γRaw (lift_π π) e) =
          pair (gBlockSum w D (fun g => σ g) i₀) e := by
        unfold gBlockSum pair
        simp_rw [Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_bij (fun i _ => (σ (lift_π π))⁻¹ i)
          (fun i hi => by
            have := (mem_gBlockSet_sigma_iff w D (fun g => σ g) i₀ (lift_π π)⁻¹ i).mpr hi
            simpa [map_inv] using this)
          (fun _ _ _ _ h => (σ (lift_π π))⁻¹.injective h)
          (fun j hj => ⟨σ (lift_π π) j, (mem_gBlockSet_sigma_iff w D (fun g => σ g) i₀ (lift_π π) j).mpr hj,
            by simp⟩)
          (fun i _ => by
            have := hγRaw_spec (lift_π π) e ((σ (lift_π π))⁻¹ i)
            simpa [pair] using this)
      rw [h1]
      exact congrFun hΦe i₀
    -- Show `e_z` is `σ(Γ)`-invariant (`e_z = M₀ • e_avg - e_c`, and `e_z` is the `BForm`-orthogonal
    -- projection of `M₀ • e_avg` onto `VCenter D`, which commutes with `σ(Γ)`!).
    -- Even simpler: `e_avg` is `σ(Γ)`-invariant AND `BForm` is `σ(Γ)`-invariant, so `projCenter (toRat e_avg)`
    -- is `σ(Γ)`-invariant! Check directly: for `g : Aut F`, `gammaActionQ g (projCenter (toRat e_avg))`
    -- lies in `VCenter D` and its difference from `toRat e_avg` lies in `VCoroot D`!
    -- Wait: we can prove `e_z` is `σ(Γ)`-invariant by checking `BForm` orthogonality directly:
    -- Let `e_z_avg := ∑ π : σIm, γRaw (lift_π π) e_z`. Since `D_im • e_z - e_z_avg` is in `(1-Γ)X`...
    -- EVEN SIMPLER!! Just average `e_z` over `σIm`! Wait: `γRaw g` preserves `VCenter D`!
    have hγ_pres_center : ∀ (g : LB4.Aut F) (x : X r),
        (∀ d ∈ D, pair d.1 x = 0) → ∀ d ∈ D, pair d.1 (γRaw g x) = 0 := by
      intro g x hx d hd
      -- By `hσ_G` and `hfix_c`, `σ g` preserves `G` and hence permutes roots `d.1` (`d ∈ D`)!
      obtain ⟨⟨hd1_ne, t_d, ht_d⟩, _, _⟩ := (hG_md.2.2.2.2.2.2 d.1 d.2).mp hd
      obtain ⟨i, j, hij⟩ : ∃ i j, t_d i j ≠ 0 := by
        by_contra! h0; exact ht_d.1 (Matrix.ext h0)
      have hd1_eq : d.1 = w i - w j := (ht_d.2.1 i j hij).symm
      -- Need `w ((σ g)⁻¹ i) - w ((σ g)⁻¹ j)` to be a root of `G` (hence orthogonal to `x`)!
      -- Proof: `T w (fun l => s ^ x l)` is central in `G` (by `central_torus_of_eval_roots_eq_one`)!
      -- Conjugate `G` by `σ g⁻¹`: `y ∈ G → y^(σ g⁻¹) ∈ G`!
      -- Actually `central_of_orth_roots_entries` directly gives `∀ y ∈ G, pair (w a) x ≠ pair (w b) x → y a b = 0`!
      -- For `t_d` (tangent vector of `G` with `t_d i j ≠ 0`), apply `central_of_orth_roots_entries`?
      -- Wait: `t_d` is in the Lie algebra, and `pin` gives `coeff 1 = 0` for `f = X_{i,j}` if `pair (w a) x ≠ pair (w b) x`!
      -- YES!! Look at `hG_md` + `ht_d`: if `pair (w ((σ g)⁻¹ i)) x ≠ pair (w ((σ g)⁻¹ j)) x`, then
      -- EVERY `y ∈ G` has `y ((σ g)⁻¹ i) ((σ g)⁻¹ j) = 0`, so by `hσ_G`, EVERY `z ∈ G` has `z i j = 0`!
      -- Taking `f := MvPolynomial.X (true, i, j)` in `ht_d.2.2` gives `t_d i j = 0`, CONTRADICTION!!
      by_contra hne
      have hpair_ne : pair (w ((σ g)⁻¹ i)) x ≠ pair (w ((σ g)⁻¹ j)) x := by
        intro heq; apply hne
        rw [hd1_eq]
        have hsub : ∀ a b : X r, pair (a - b) (γRaw g x) = pair a (γRaw g x) - pair b (γRaw g x) := by
          intro a b; simp [pair, sub_mul, Finset.sum_sub_distrib]
        rw [hsub]
        have hi' := hγRaw_spec g x ((σ g)⁻¹ i)
        have hj' := hγRaw_spec g x ((σ g)⁻¹ j)
        have hi'' : pair (w i) (γRaw g x) = pair (w ((σ g)⁻¹ i)) x := by simpa using hi'
        have hj'' : pair (w j) (γRaw g x) = pair (w ((σ g)⁻¹ j)) x := by simpa using hj'
        rw [hi'', hj'', heq, sub_self]
      have hvan_ij : ∀ z ∈ G, z.val i j = 0 := by
        intro z hz
        obtain ⟨y, hyG, hy_eq⟩ := hσ_G g⁻¹ z hz
        have hy0 := central_of_orth_roots_entries n r (AlgebraicClosure F) G w D hG_md x hx
          y hyG ((σ g)⁻¹ i) ((σ g)⁻¹ j) hpair_ne
        have h2 := hy_eq i j
        rw [map_inv] at h2
        exact h2.symm.trans hy0
      have hpin_eval := ht_d.2.2 (MvPolynomial.X (true, i, j)) (fun z hz => by simpa [cd] using hvan_ij z hz)
      simp [cd, Polynomial.coeff_C] at hpin_eval
      exact hij hpin_eval
    -- Now average `e_z` over `σIm`: `e_z_avg := ∑ π : σIm, γRaw (lift_π π) e_z`!
    let e_z_avg : X r := ∑ π : σIm, γRaw (lift_π π) e_z
    have heza_center : ∀ d ∈ D, pair d.1 e_z_avg = 0 := by
      intro d hd
      have hsum_p : pair d.1 e_z_avg = ∑ π : σIm, pair d.1 (γRaw (lift_π π) e_z) := by
        simp [e_z_avg, pair, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
      rw [hsum_p]
      exact Finset.sum_eq_zero fun π _ => hγ_pres_center (lift_π π) e_z hez_orth d hd
    have heza_inv : ∀ (g : LB4.Aut F) (i : Fin n), pair (w (σ g i)) e_z_avg = pair (w i) e_z_avg := by
      intro g i
      have hsum_p : ∀ (a : X r) (f : σIm → X r), pair a (∑ π : σIm, f π) = ∑ π : σIm, pair a (f π) := by
        intro a f; simp [pair, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
      rw [hsum_p, hsum_p]
      have hact_π : ∀ (π : σIm) (j : Fin n), pair (w j) (γRaw (lift_π π) e_z) = pair (w (π.val⁻¹ j)) e_z := by
        intro π j
        have h1 := hγRaw_spec (lift_π π) e_z (π.val⁻¹ j)
        rw [hlift_π π] at h1
        have h2 : π.val (π.val⁻¹ j) = j := by change (π.val * π.val⁻¹) j = j; simp
        rwa [h2] at h1
      simp_rw [hact_π]
      let mul_g : σIm ≃ σIm :=
        { toFun := fun π => ⟨σ g * π.val, by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            obtain ⟨h_π, hh_π⟩ := (Finset.mem_filter.mp π.property).2
            exact ⟨g * h_π, by rw [map_mul, hh_π]⟩⟩
          invFun := fun π => ⟨(σ g)⁻¹ * π.val, by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            obtain ⟨h_π, hh_π⟩ := (Finset.mem_filter.mp π.property).2
            exact ⟨g⁻¹ * h_π, by rw [map_mul, map_inv, hh_π]⟩⟩
          left_inv := fun π => Subtype.ext (by simp)
          right_inv := fun π => Subtype.ext (by simp) }
      rw [← Equiv.sum_comp mul_g]
      refine Finset.sum_congr rfl fun π _ => ?_
      change pair (w ((σ g * π.val)⁻¹ (σ g i))) e_z = pair (w (π.val⁻¹ i)) e_z
      rw [mul_inv_rev]
      change pair (w (π.val⁻¹ (((σ g)⁻¹ * σ g) i))) e_z = pair (w (π.val⁻¹ i)) e_z
      rw [inv_mul_cancel]; rfl
    -- Show `pair (gBlockSum i₀) e_z_avg = 0` for all `i₀`, hence `e_z_avg = 0`!
    have heza_zero : e_z_avg = 0 := by
      apply huniq_w; intro i₀
      have hsum_ez : pair (gBlockSum w D (fun g => σ g) i₀) e_z = 0 := by
        have h1 : pair (gBlockSum w D (fun g => σ g) i₀) (M₀ • e_avg) =
            pair (gBlockSum w D (fun g => σ g) i₀) (e_c + e_z) := congrArg _ hsplit_eq
        have hadd_p : ∀ a x y : X r, pair a (x + y) = pair a x + pair a y := fun a x y => by
          simp [pair, mul_add, Finset.sum_add_distrib]
        have hsmul_p : ∀ a (m : ℕ) (x : X r), pair a (m • x) = (m : ℤ) * pair a x := fun a m x => by
          simp [pair, Finset.mul_sum]; congr 1; ext l; ring
        rw [hsmul_p, hadd_p, he_avg_orth_sum i₀, mul_zero, hec_orth_sum i₀, zero_add] at h1
        exact h1.symm
      have hsum_eza : pair (gBlockSum w D (fun g => σ g) i₀) e_z_avg = 0 := by
        have hsum_p : pair (gBlockSum w D (fun g => σ g) i₀) e_z_avg =
            ∑ π : σIm, pair (gBlockSum w D (fun g => σ g) i₀) (γRaw (lift_π π) e_z) := by
          simp [e_z_avg, pair, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
        rw [hsum_p]
        refine Finset.sum_eq_zero fun π _ => ?_
        have h1 : pair (gBlockSum w D (fun g => σ g) i₀) (γRaw (lift_π π) e_z) =
            pair (gBlockSum w D (fun g => σ g) i₀) e_z := by
          unfold gBlockSum pair
          simp_rw [Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_bij (fun i _ => (σ (lift_π π))⁻¹ i)
            (fun i hi => by
              have := (mem_gBlockSet_sigma_iff w D (fun g => σ g) i₀ (lift_π π)⁻¹ i).mpr hi
              simpa [map_inv] using this)
            (fun _ _ _ _ h => (σ (lift_π π))⁻¹.injective h)
            (fun j hj => ⟨σ (lift_π π) j, (mem_gBlockSet_sigma_iff w D (fun g => σ g) i₀ (lift_π π) j).mpr hj,
              by simp⟩)
            (fun i _ => by
              have := hγRaw_spec (lift_π π) e_z ((σ (lift_π π))⁻¹ i)
              simpa [pair] using this)
        rw [h1, hsum_ez]
      have hconst : pair (gBlockSum w D (fun g => σ g) i₀) e_z_avg =
          ((blk i₀).card : ℤ) * pair (w i₀) e_z_avg := by
        unfold gBlockSum pair
        simp_rw [Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]
        have h1 : ∀ i ∈ blk i₀, (∑ l, w i l * e_z_avg l) = pair (w i₀) e_z_avg := fun i hi =>
          ((Finset.mem_filter.mp hi).2 e_z_avg heza_center heza_inv).symm
        calc ∑ i ∈ blk i₀, ∑ l, w i l * e_z_avg l
            = ∑ _i ∈ blk i₀, pair (w i₀) e_z_avg := Finset.sum_congr rfl h1
          _ = ((blk i₀).card : ℤ) * pair (w i₀) e_z_avg := by simp [pair]
      rw [hconst] at hsum_eza
      have hcard_pos : 0 < (blk i₀).card := Finset.card_pos.mpr
        ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, gBlockRel_refl w D (fun g => σ g) i₀⟩⟩
      have h0 := (mul_eq_zero.mp hsum_eza).resolve_left (by exact_mod_cast hcard_pos.ne')
      simpa [pair] using h0
    -- Conclude `K_c * M₀ * D_im • e` lies in `Span_ℤ({d.2} ∪ {u(τ g i) - u i})`!
    have hec_span : ∃ K_c : ℕ, 0 < K_c ∧ K_c • e_c ∈
        Submodule.span ℤ {x : X r | ∃ d ∈ D, x = d.2} := by
      have hle_c : VCoroot D ≤ Submodule.span ℚ (Set.range fun d : D => toRat d.val.2) := by
        rw [VCoroot, Submodule.span_le]
        rintro _ ⟨b', hb', rfl⟩
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hb'
        rcases hb' with ⟨d, hd, rfl⟩
        exact Submodule.subset_span ⟨⟨d, hd⟩, rfl⟩
      have hmem_c := hle_c hec_coroot
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem_c
      obtain ⟨f, hf⟩ := hmem_c
      let K_c : ℕ := ∏ d : D, (f d).den
      have hKc_pos : 0 < K_c := Finset.prod_pos fun d _ => Rat.den_pos _
      let m_c : D → ℤ := fun d => (((K_c / (f d).den : ℕ) : ℤ) * (f d).num)
      refine ⟨K_c, hKc_pos, ?_⟩
      have hKe : K_c • e_c = ∑ d : D, m_c d • d.val.2 := by
        apply toRat_injective
        rw [toRat_nsmul, ← hf]
        have hsum_rat : toRat (∑ d : D, m_c d • d.val.2) = ∑ d : D, (m_c d : ℚ) • toRat d.val.2 := by
          funext l; simp [toRat, Finset.sum_apply]
        rw [hsum_rat, Finsupp.sum_fintype f (fun (i : D) a => a • toRat i.val.2) (fun _ => zero_smul ℚ _), Finset.smul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [smul_smul]; congr 1
        simp only [m_c, Int.cast_mul, Int.cast_natCast]
        have hdvd : (f d).den ∣ K_c := Finset.dvd_prod_of_mem _ (Finset.mem_univ d)
        have hden_ne : ((f d).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_pos _).ne'
        have hnum : ((f d).num : ℚ) = f d * ((f d).den : ℚ) := by
          symm; calc f d * ((f d).den : ℚ) = (f d).num / (f d).den * (f d).den := by rw [Rat.num_div_den]
            _ = _ := div_mul_cancel₀ _ hden_ne
        rw [hnum]
        calc (K_c : ℚ) * f d = f d * (((K_c / (f d).den) * (f d).den : ℕ) : ℚ) := by
              rw [Nat.div_mul_cancel hdvd]; ring
          _ = ((K_c / (f d).den : ℕ) : ℚ) * (f d * ((f d).den : ℚ)) := by rw [Nat.cast_mul]; ring
      rw [hKe]
      exact Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨d.val, d.property, rfl⟩)
    obtain ⟨K_c, hKc_pos, hKc_mem⟩ := hec_span
    let SpanAll : Submodule ℤ (X r) := Submodule.span ℤ (({x : X r | ∃ d ∈ D, x = d.2}) ∪
      {x : X r | ∃ (g : LB4.Aut F) (i : Fin n), x = u (τ g i) - u i})
    have hez_in : D_im • e_z ∈ SpanAll := by
      have h1 : D_im • e_z = D_im • e_z - e_z_avg := by rw [heza_zero, sub_zero]
      rw [h1]
      have h2 : D_im • e_z - e_z_avg = ∑ π : σIm, -(γRaw (lift_π π) e_z - e_z) := by
        simp only [e_z_avg, D_im, neg_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_coe]
      rw [h2]
      exact Submodule.sum_mem _ fun π _ => Submodule.neg_mem _
        (Submodule.span_mono Set.subset_union_right (hγ_span (lift_π π) e_z))
    apply hc₀_sat e
    refine ⟨K_c * D_im * M₀ * D_im, Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hKc_pos hD_im_pos) hM₀_pos) hD_im_pos, ?_⟩
    have hdecomp : (K_c * D_im * M₀ * D_im) • e =
        (K_c * D_im * M₀) • (D_im • e - e_avg) + D_im • (K_c • e_c) + K_c • (D_im • e_z) := by
      funext l
      simp only [Pi.smul_apply, Pi.add_apply, nsmul_eq_mul]
      have hs := congrFun hsplit_eq l
      simp only [Pi.smul_apply, Pi.add_apply, nsmul_eq_mul] at hs
      calc ((K_c * D_im * M₀ * D_im : ℕ) : ℤ) * e l
          = ((K_c * D_im * M₀ : ℕ) : ℤ) * ((D_im : ℤ) * e l - e_avg l) +
            ((K_c * D_im : ℕ) : ℤ) * ((M₀ : ℤ) * e_avg l) := by push_cast; ring
        _ = ((K_c * D_im * M₀ : ℕ) : ℤ) * ((D_im : ℤ) * e l - e_avg l) +
            ((K_c * D_im : ℕ) : ℤ) * (e_c l + e_z l) := by rw [hs]
        _ = ((K_c * D_im * M₀ : ℕ) : ℤ) * ((D_im : ℤ) * e l - e_avg l) +
            (D_im : ℤ) * ((K_c : ℤ) * e_c l) + (K_c : ℤ) * ((D_im : ℤ) * e_z l) := by push_cast; ring
    rw [hdecomp]
    exact SpanAll.add_mem (SpanAll.add_mem
      (SpanAll.smul_mem ((K_c * D_im * M₀ : ℕ) : ℤ)
        (Submodule.span_mono Set.subset_union_right he_avg_diff))
      (SpanAll.smul_mem (D_im : ℤ) (Submodule.span_mono Set.subset_union_left hKc_mem)))
      (SpanAll.smul_mem (K_c : ℤ) hez_in)
  -- Factor `χ_c : X r →+ Additive ℂˣ` through `Φ.range` and extend to `Fin n → ℤ`!
  let χ_c : X r →+ Additive ℂˣ :=
    { toFun := fun e => Additive.ofMul (Units.map ι.toMonoidHom (ev c₀ e))
      map_zero' := by simp [ev]
      map_add' := fun e₁ e₂ => by
        change Additive.ofMul (Units.map ι.toMonoidHom (ev c₀ (e₁ + e₂))) =
          Additive.ofMul (Units.map ι.toMonoidHom (ev c₀ e₁)) +
          Additive.ofMul (Units.map ι.toMonoidHom (ev c₀ e₂))
        rw [← ofMul_mul, ← map_mul]
        congr 2; unfold ev; simp [zpow_add, Finset.prod_mul_distrib] }
  let Im : Submodule ℤ (Fin n → ℤ) := LinearMap.range Φ
  choose pre hpre using fun y : Im => y.property
  let χ_Im : Im →+ Additive ℂˣ :=
    { toFun := fun y => χ_c (pre y)
      map_zero' := by
        have h0 : Φ (pre 0) = 0 := hpre 0
        have hev1 : ev c₀ (pre 0) = 1 := hker_kill (pre 0) h0
        simp [χ_c, hev1]
      map_add' := fun y₁ y₂ => by
        have hdiff : Φ (pre (y₁ + y₂) - (pre y₁ + pre y₂)) = 0 := by
          rw [map_sub, map_add, hpre, hpre, hpre]; change (y₁.val + y₂.val) - (y₁.val + y₂.val) = 0; abel
        have hev1 : ev c₀ (pre (y₁ + y₂) - (pre y₁ + pre y₂)) = 1 := hker_kill _ hdiff
        have h0 : χ_c (pre (y₁ + y₂) - (pre y₁ + pre y₂)) = 0 := by simp [χ_c, hev1]
        rw [map_sub, map_add, sub_eq_zero] at h0
        exact h0 }
  obtain ⟨F_ext, hF_ext⟩ := extend_hom_from_submodule Im χ_Im
  have hF_Φ : ∀ e : X r, F_ext (Φ e) = χ_c e := by
    intro e
    have hmem : Φ e ∈ Im := ⟨e, rfl⟩
    rw [hF_ext (Φ e) hmem]
    change χ_c (pre ⟨Φ e, hmem⟩) = χ_c e
    have hdiff : Φ (pre ⟨Φ e, hmem⟩ - e) = 0 := by rw [map_sub, hpre, sub_self]
    have h0 : χ_c (pre ⟨Φ e, hmem⟩ - e) = 0 := by simp [χ_c, hker_kill _ hdiff]
    rwa [map_sub, sub_eq_zero] at h0
  choose b_c hb_c using fun i₀ : Fin n =>
    complex_units_exists_pow (Additive.toMul (F_ext (Pi.single i₀ 1))) hb_pos
  -- Step 5: Define `ψ x := ∏ i₀, b_c i₀ ^ degG i₀ x` and verify ALL 5 properties!
  let ψ : A →* ℂˣ :=
    { toFun := fun x => ∏ i₀ : Fin n, b_c i₀ ^ degG i₀ x
      map_one' := by simp [hdegG_one]
      map_mul' := fun x y => by simp [hdegG_mul, zpow_add, Finset.prod_mul_distrib] }
  have hψ_K : ∀ x : A, (∀ v, x v ∈ K v) → ψ x = 1 := by
    intro x hx
    change ∏ i₀ : Fin n, b_c i₀ ^ degG i₀ x = 1
    apply Finset.prod_eq_one; intro i₀ _
    have h0 : degG i₀ x = 0 := by
      simp only [degG, hordVal_K _ i₀ _ (hx _), mul_zero, finsum_zero]
    rw [h0, zpow_zero]
  let δhom : A →* Multiplicative (Fin n → ℤ) :=
    { toFun := fun x => Multiplicative.ofAdd (fun i₀ => degG i₀ x)
      map_one' := by
        change Multiplicative.ofAdd _ = 1
        rw [← ofAdd_zero]
        congr 1; funext i₀; exact hdegG_one i₀
      map_mul' := fun x y => by
        change Multiplicative.ofAdd _ =
          Multiplicative.ofAdd _ * Multiplicative.ofAdd _
        rw [← ofAdd_add]
        congr 1; funext i₀; exact hdegG_mul i₀ x y }
  let χΛ : Multiplicative (Fin n → ℤ) →* ℂˣ :=
    { toFun := fun e => ∏ i₀ : Fin n, b_c i₀ ^ (Multiplicative.toAdd e i₀)
      map_one' := by simp
      map_mul' := fun e₁ e₂ => by simp [zpow_add, Finset.prod_mul_distrib] }
  have hdegG_K : ∀ x : A, (∀ v, x v ∈ K v) → ∀ i₀, degG i₀ x = 0 := by
    intro x hx i₀
    simp only [degG, hordVal_K _ i₀ _ (hx _), mul_zero, finsum_zero]
  have hδ_K : ∀ x : A, (∀ v, x v ∈ K v) → δhom x = 1 := by
    intro x hx
    change Multiplicative.ofAdd _ = 1
    rw [← ofAdd_zero]
    congr 1; funext i₀; exact hdegG_K x hx i₀
  have hlc_gen : ∀ {T : Type} [Group T] (φ : A →* T),
      (∀ x : A, (∀ v, x v ∈ K v) → φ x = 1) → IsLocallyConstant φ := by
    intro T _ φ hφK
    have hK_open : ∀ v, IsOpen (K v : Set (H v)) := by
      intro v
      have hO_open : IsOpen ((Valued.v (R := LB4.K (V v))).valuationSubring : Set (LB4.K (V v))) :=
        Valued.isOpen_valuationSubring (LB4.K (V v))
      have hset : (K v : Set (H v)) =
          ⋂ (i : Fin n) (j : Fin n),
            ((fun g : H v => g.val.val i j) ⁻¹' ((Valued.v (R := LB4.K (V v))).valuationSubring : Set _)) ∩
            ((fun g : H v => g.val.inv i j) ⁻¹' ((Valued.v (R := LB4.K (V v))).valuationSubring : Set _)) := by
        ext g; simp [hK]
      rw [hset]
      let Mv := Matrix (Fin n) (Fin n) (LB4.K (V v))
      have hval_cont : Continuous (fun g : H v => (g.val.val : Mv)) :=
        (continuous_fst.comp (continuous_induced_dom (f := Units.embedProduct Mv))).comp
          continuous_subtype_val
      have hinv_cont : Continuous (fun g : H v => (g.val.inv : Mv)) :=
        (MulOpposite.continuous_unop.comp
          (continuous_snd.comp (continuous_induced_dom (f := Units.embedProduct Mv)))).comp
          continuous_subtype_val
      refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => IsOpen.inter ?_ ?_
      · exact hO_open.preimage ((continuous_apply j).comp ((continuous_apply i).comp hval_cont))
      · exact hO_open.preimage ((continuous_apply j).comp ((continuous_apply i).comp hinv_cont))
    have hmul_cont_v : ∀ (v : LB4.Place F) (c : H v), Continuous (fun g : H v => c * g) := by
      intro v c
      let Mv := Matrix (Fin n) (Fin n) (LB4.K (V v))
      rw [continuous_induced_rng]
      change Continuous (fun g : H v => (c.val * g.val : Mvˣ))
      rw [continuous_induced_rng]
      have hval_cont : Continuous (fun g : H v => (g.val.val : Mv)) :=
        (continuous_fst.comp (continuous_induced_dom (f := Units.embedProduct Mv))).comp
          continuous_subtype_val
      have hinv_cont : Continuous (fun g : H v => (g.val.inv : Mv)) :=
        (MulOpposite.continuous_unop.comp
          (continuous_snd.comp (continuous_induced_dom (f := Units.embedProduct Mv)))).comp
          continuous_subtype_val
      have hmat_mul_left : ∀ (C : Mv), Continuous (fun X : Mv => C * X) := by
        intro C
        refine continuous_pi fun i => continuous_pi fun j => ?_
        have hsum : ∀ s : Finset (Fin n), Continuous (fun X : Mv => ∑ l ∈ s, C i l * X l j) := by
          intro s; induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert l s hl ih =>
            simp_rw [Finset.sum_insert hl]
            have hx : Continuous (fun X : Mv => X l j) :=
              (continuous_apply j).comp (continuous_apply l)
            exact (continuous_const.mul hx).add ih
        have heq : (fun X : Mv => (C * X) i j) = fun X : Mv => ∑ l : Fin n, C i l * X l j :=
          funext fun X => Matrix.mul_apply
        rw [heq]
        exact hsum Finset.univ
      have hmat_mul_right : ∀ (C : Mv), Continuous (fun X : Mv => X * C) := by
        intro C
        refine continuous_pi fun i => continuous_pi fun j => ?_
        have hsum : ∀ s : Finset (Fin n), Continuous (fun X : Mv => ∑ l ∈ s, X i l * C l j) := by
          intro s; induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert l s hl ih =>
            simp_rw [Finset.sum_insert hl]
            have hx : Continuous (fun X : Mv => X i l) :=
              (continuous_apply l).comp (continuous_apply i)
            exact (hx.mul continuous_const).add ih
        have heq : (fun X : Mv => (X * C) i j) = fun X : Mv => ∑ l : Fin n, X i l * C l j :=
          funext fun X => Matrix.mul_apply
        rw [heq]
        exact hsum Finset.univ
      exact Continuous.prodMk ((hmat_mul_left c.val.val).comp hval_cont)
        (MulOpposite.continuous_op.comp ((hmat_mul_right c.val.inv).comp hinv_cont))
    rw [IsLocallyConstant.iff_eventually_eq]
    intro a
    have hSa_fin : {v : LB4.Place F | a v ∉ K v}.Finite := a.property
    let S_a : Finset (LB4.Place F) := hSa_fin.toFinset
    have hopen_out : IsOpen {x : A | ∀ v, v ∉ S_a → x v ∈ K v} := by
      have h1 : IsOpen {x : A | ∀ v ∈ (S_aᶜ : Set (LB4.Place F)), x v ∈ K v} :=
        RestrictedProduct.isOpen_forall_imp_mem (A := fun v => (K v : Set (H v)))
          (fun v => hK_open v)
      exact h1
    have hopen_in : IsOpen {x : A | ∀ v ∈ S_a, (a v)⁻¹ * x v ∈ K v} := by
      have heq : {x : A | ∀ v ∈ S_a, (a v)⁻¹ * x v ∈ K v} =
          ⋂ v ∈ (S_a : Set (LB4.Place F)),
            (fun x : A => x v) ⁻¹' ((fun y : H v => (a v)⁻¹ * y) ⁻¹' (K v : Set (H v))) := by
        ext x; simp
      rw [heq]
      refine S_a.finite_toSet.isOpen_biInter fun v _ =>
        ((hK_open v).preimage (hmul_cont_v v (a v)⁻¹)).preimage (RestrictedProduct.continuous_eval v)
    have hnbhd : {x : A | ∀ v, (a⁻¹ * x) v ∈ K v} ∈ 𝓝 a := by
      have heq : {x : A | ∀ v, (a⁻¹ * x) v ∈ K v} =
          {x : A | ∀ v, v ∉ S_a → x v ∈ K v} ∩ {x : A | ∀ v ∈ S_a, (a v)⁻¹ * x v ∈ K v} := by
        ext x; constructor
        · intro hx
          refine ⟨fun v hv => ?_, fun v _ => hx v⟩
          have haK : a v ∈ K v := by
            by_contra hnot; exact hv (hSa_fin.mem_toFinset.mpr hnot)
          have hmul : a v * ((a v)⁻¹ * x v) ∈ K v := (K v).mul_mem haK (hx v)
          simpa [mul_inv_cancel_left] using hmul
        · rintro ⟨hout, hin⟩ v
          by_cases hv : v ∈ S_a
          · exact hin v hv
          · have haK : a v ∈ K v := by
              by_contra hnot; exact hv (hSa_fin.mem_toFinset.mpr hnot)
            exact (K v).mul_mem ((K v).inv_mem haK) (hout v hv)
      rw [heq]
      refine (hopen_out.inter hopen_in).mem_nhds ⟨fun v hv => ?_, fun v _ => ?_⟩
      · by_contra hnot; exact hv (hSa_fin.mem_toFinset.mpr hnot)
      · rw [inv_mul_cancel]; exact (K v).one_mem
    filter_upwards [hnbhd] with x hx
    have h1 : φ (a⁻¹ * x) = 1 := hφK (a⁻¹ * x) hx
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    exact h1.symm
  have hdegG_rat : ∀ x : A, rat x → ∀ i₀, degG i₀ x = 0 := by
    intro x hx i₀
    obtain ⟨y, ⟨hsep, hγ⟩, hinc⟩ := hx
    obtain ⟨r_y, hr_y⟩ := hdesc_rat i₀ y hsep hγ
    have hdet_x : ∀ v : LB4.Place F, (detGBlock v i₀ (x v)).val =
        LB4.inc (V v) (algebraMap F (AlgebraicClosure F) r_y) := by
      intro v
      have hconj : (detGBlock v i₀ (x v)).val =
          ((Matrix.of fun a b => LB4.inc (V v) (y a b)).submatrix
            (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)).det := by
        change ((x v).val.val.submatrix _ _).det = _
        rw [hinc v]
        exact hdet_conj_block ((j v)⁻¹)
          (Matrix.of fun a b => LB4.inc (V v) (y a b)) i₀
          (hblock_eqs_unit v (j v) (hj_eqs v)).2
          (hblock_eqs_unit v (j v) (hj_eqs v)).1
      rw [hconj, hr_y, ← RingHom.map_det]
      congr 1
      ext a b
      rfl
    have hry_ne : r_y ≠ 0 := by
      intro h0
      obtain ⟨k_F, _, _, _, hglob_F⟩ := V4WTDU.exists_isGlobalFunctionField_const p F
      obtain ⟨v₀⟩ := Liuxiv.nonempty_place hglob_F
      let v : LB4.Place F := LB4.placeMap hglob_F v₀
      have hdet_eq := hdet_x v
      rw [h0, map_zero, map_zero] at hdet_eq
      exact (detGBlock v i₀ (x v)).ne_zero hdet_eq
    obtain ⟨o, S_fin, ho_out, hvo, hsum0⟩ := LB4.all_degrees p V t_v hV ht_v (Units.mk0 r_y hry_ne)
    have hord_eq : ∀ v : LB4.Place F, ordVal v i₀ (x v) = o v := by
      intro v
      apply LB4.uniform_inj (ht_v v)
      dsimp only
      rw [← hordVal_spec v i₀ (x v), ← hvo v]
      congr 1
      exact hdet_x v
    simp only [degG, hord_eq]
    rw [finsum_eq_sum_of_support_subset _ (fun v hv => by
      by_contra hnot; exact hv (by simp [ho_out v hnot]))]
    exact hsum0
  have hψ_rat : ∀ x, rat x → ψ x = 1 := by
    intro x hx
    change ∏ i₀ : Fin n, b_c i₀ ^ degG i₀ x = 1
    exact Finset.prod_eq_one fun i₀ _ => by rw [hdegG_rat x hx i₀, zpow_zero]
  have hδ_rat : ∀ x, rat x → δhom x = 1 := by
    intro x hx
    change Multiplicative.ofAdd _ = 1
    rw [← ofAdd_zero]
    congr 1; funext i₀; exact hdegG_rat x hx i₀
  have hdegG_pow : ∀ (m : ℕ) (a : A) (i₀ : Fin n),
      degG i₀ (a ^ m) = (m : ℤ) * degG i₀ a := by
    intro m
    induction m with
    | zero => intro a i₀; simp [hdegG_one]
    | succ m ih =>
        intro a i₀
        rw [pow_succ, hdegG_mul, ih]
        push_cast; ring
  have hψ_torsion : ∀ a : A, ∀ m : ℕ, 0 < m → a ^ m = 1 → ψ a = 1 := by
    intro a m hm ha
    change ∏ i₀ : Fin n, b_c i₀ ^ degG i₀ a = 1
    refine Finset.prod_eq_one fun i₀ _ => ?_
    have h0 : (m : ℤ) * degG i₀ a = 0 := by
      rw [← hdegG_pow m a i₀, ha, hdegG_one]
    have hdeg0 : degG i₀ a = 0 :=
      (mul_eq_zero.mp h0).resolve_left (by exact_mod_cast hm.ne')
    rw [hdeg0, zpow_zero]
  refine ⟨ψ, δhom, χΛ, hlc_gen ψ hψ_K, hψ_rat, hψ_K, ?_,
    hlc_gen δhom hδ_K, hδ_rat, hδ_K, rfl, hψ_torsion, ?_⟩
  · -- `rad b a x → ψ x = 1`: detBlock conjugation by `j v * inc a` (both
    -- block-diagonal) reduces to the graded-triangular determinant.
    intro b a x hrad
    change ∏ i₀ : Fin n, b_c i₀ ^ degG i₀ x = 1
    apply Finset.prod_eq_one; intro i₀ _
    have hord0 : ∀ v : LB4.Place F, ordVal v i₀ (x v) = 0 := by
      intro v
      have hdet1 : (detGBlock v i₀ (x v)).val = 1 := by
        let u : (Mat n (LB4.K (V v)))ˣ := j v *
          Units.map (RingHom.mapMatrix (LB4.inc (V v))).toMonoidHom a.val
        have hblock_inc : ∀ (z : G), ∀ i₁ j₁,
            ¬ gBlockRel w D (fun g => σ g) i₁ j₁ →
            (Matrix.of fun i j => LB4.inc (V v) (z.val.val i j)) i₁ j₁ = 0 := by
          intro z i₁ j₁ hij
          show LB4.inc (V v) (z.val.val i₁ j₁) = 0
          rw [hblock_of_eqs (AlgebraicClosure F) (RingHom.id _) z.val
            ((hG_eqs z.val).mp z.property) i₁ j₁ hij, map_zero]
        have hblock_inc_inv : ∀ i₁ j₁,
            ¬ gBlockRel w D (fun g => σ g) i₁ j₁ →
            (Matrix.of fun i j => LB4.inc (V v) (a.val.inv i j)) i₁ j₁ = 0 := by
          intro i₁ j₁ hij
          show LB4.inc (V v) (a.val.inv i₁ j₁) = 0
          have h := hblock_of_eqs (AlgebraicClosure F) (RingHom.id _) (a⁻¹).val
            ((hG_eqs (a⁻¹).val).mp a⁻¹.property) i₁ j₁ hij
          rw [show (a⁻¹).val.val i₁ j₁ = a.val.inv i₁ j₁ from rfl] at h
          rw [h, map_zero]
        have hu_block : ∀ i₁ j₁, ¬ gBlockRel w D (fun g => σ g) i₁ j₁ →
            u.val i₁ j₁ = 0 := by
          intro i₁ j₁ hij
          show ((j v).val * (Matrix.of fun i j => LB4.inc (V v) (a.val.val i j))) i₁ j₁ = 0
          exact hblock_mul _ _ (hblock_eqs_unit v (j v) (hj_eqs v)).1
            (hblock_inc a) i₁ j₁ hij
        have huinv_block : ∀ i₁ j₁, ¬ gBlockRel w D (fun g => σ g) i₁ j₁ →
            u.inv i₁ j₁ = 0 := by
          intro i₁ j₁ hij
          show ((Matrix.of fun i j => LB4.inc (V v) (a.val.inv i j)) * (j v).inv) i₁ j₁ = 0
          exact hblock_mul _ _ hblock_inc_inv
            (hblock_eqs_unit v (j v) (hj_eqs v)).2 i₁ j₁ hij
        have hconj : ((u.inv * (x v).val.val * u.val).submatrix
              (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)).det =
            (detGBlock v i₀ (x v)).val :=
          hdet_conj_block u (x v).val.val i₀ hu_block huinv_block
        rw [← hconj]
        change ((((Matrix.of fun i j => LB4.inc (V v) (a.val.inv i j)) * (j v).inv) *
            (x v).val.val *
            ((j v).val * (Matrix.of fun i j => LB4.inc (V v) (a.val.val i j)))).submatrix
          (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)).det = 1
        rw [det_of_graded_tri (fun a : blk i₀ => pair (w a.val) b)]
        · refine Finset.prod_eq_one fun a _ => ?_
          have := hrad v a.val a.val le_rfl
          simpa [Matrix.submatrix_apply] using this
        · intro a₁ a₂ hle hne
          have hne_val : a₁.val ≠ a₂.val := fun h => hne (Subtype.ext h)
          have := hrad v a₁.val a₂.val hle
          simpa [Matrix.submatrix_apply, Matrix.one_apply_ne hne_val] using this
      apply LB4.uniform_inj (ht_v v)
      dsimp only
      rw [← hordVal_spec v i₀ (x v), hdet1, map_one, zpow_zero]
    have hdeg0 : degG i₀ x = 0 := by simp [degG, hord0]
    rw [hdeg0, zpow_zero]
  · -- Evaluation on `mulSingle K v a` for `upper a e`!
    intro v g hg t ht a e hupper
    have hval_t : Valued.v t = Valued.v (t_v v) := by
      have hlt_iff : ∀ y : LB4.K (V v),
          (y ∈ (Valued.v (R := LB4.K (V v))).valuationSubring ∧
            (y = 0 ∨ y⁻¹ ∉ (Valued.v (R := LB4.K (V v))).valuationSubring)) ↔ Valued.v y < 1 := by
        intro y
        change (Valued.v y ≤ 1 ∧ (y = 0 ∨ ¬ Valued.v y⁻¹ ≤ 1)) ↔ Valued.v y < 1
        by_cases hy0 : y = 0
        · subst hy0; simp
        · rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr hy0))]
          exact ⟨fun ⟨_, h⟩ => lt_of_not_ge (h.resolve_left hy0), fun hlt => ⟨hlt.le, Or.inr (not_le_of_gt hlt)⟩⟩
      have ht_lb4 : LB4.Uniform (V v) t :=
        ⟨ht.1, ht.2.1, fun y hy => by rw [← hlt_iff y]; exact ht.2.2 y hy⟩
      exact ht_lb4.same (ht_v v)
    have hord_a : ∀ i₀ : Fin n, ordVal v i₀ a = pair (gBlockSum w D (fun g => σ g) i₀) e := by
      intro i₀
      have hdet_a : (detGBlock v i₀ a).val = t ^ pair (gBlockSum w D (fun g => σ g) i₀) e := by
        change (a.val.val.submatrix (fun x : blk i₀ => x.val) (fun x : blk i₀ => x.val)).det = _
        rw [det_of_graded_tri (fun x : blk i₀ => pair (w x.val) h)]
        · have hdiag : ∀ x : blk i₀, a.val.val x.val x.val = t ^ pair (w x.val) e := fun x => by
            simpa using hupper x.val x.val le_rfl
          simp_rw [Matrix.submatrix_apply, hdiag]
          rw [Finset.prod_coe_sort (blk i₀) (fun i => t ^ pair (w i) e)]
          have ht0 : t ≠ 0 := ht.2.1
          have hprod : ∀ s : Finset (Fin n), (∏ i ∈ s, t ^ pair (w i) e) = t ^ ∑ i ∈ s, pair (w i) e := by
            intro s; induction s using Finset.induction_on with
            | empty => simp
            | @insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ ht0]
          rw [hprod]
          congr 1; unfold gBlockSum pair
          simp_rw [Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]
        · intro x₁ x₂ hle hne
          have hne_v : x₁.val ≠ x₂.val := fun h => hne (Subtype.ext h)
          simpa [hne_v] using hupper x₁.val x₂.val hle
      apply LB4.uniform_inj (ht_v v)
      dsimp only
      rw [← hordVal_spec v i₀ a, hdet_a, map_zpow₀, hval_t]
    have hdeg_a : ∀ i₀ : Fin n, degG i₀ (RestrictedProduct.mulSingle K v a) =
        (LB4.fdeg p v : ℤ) * pair (gBlockSum w D (fun g => σ g) i₀) e := by
      intro i₀
      simp only [degG]
      rw [finsum_eq_single _ v (fun w' hw' => by
        have h1 : RestrictedProduct.mulSingle K v a w' = 1 :=
          RestrictedProduct.mulSingle_eq_of_ne K a hw'
        rw [h1, hordVal_K w' i₀ 1 (K w').one_mem, mul_zero])]
      rw [RestrictedProduct.mulSingle_eq_same, hord_a i₀]
    obtain ⟨hdeg_pos, hsz_eq⟩ := hdeg_frob v g hg
    have hfdeg_eq : (LB4.fdeg p v : ℤ) = (b_deg : ℤ) * degW g.val := by
      have h1 : LB4.fdeg p v = b_deg * (degW g.val).toNat := by
        unfold LB4.fdeg; rw [hsz_eq, ← pow_mul, Nat.log_pow hp.out.one_lt]
      rw [h1, Nat.cast_mul, Int.toNat_of_nonneg hdeg_pos.le]
    have hψ_val : ψ (RestrictedProduct.mulSingle K v a) =
        (Units.map ι.toMonoidHom (ev c₀ e)) ^ degW g.val := by
      have hprod : ∏ i₀ : Fin n, b_c i₀ ^ ((b_deg : ℤ) * Φ e i₀) =
          Units.map ι.toMonoidHom (ev c₀ e) := by
        have hstep : ∏ i₀ : Fin n, (b_c i₀ ^ b_deg) ^ Φ e i₀ =
            Additive.toMul (F_ext (Φ e)) := by
          have hdecomp : Φ e = ∑ i₀ : Fin n, Φ e i₀ • Pi.single i₀ (1 : ℤ) := by
            funext i₀; simp [Finset.sum_apply, Pi.single_apply]
          conv_rhs => rw [hdecomp, map_sum]
          rw [toMul_sum]
          refine Finset.prod_congr rfl fun i₀ _ => ?_
          rw [map_zsmul, toMul_zsmul, hb_c i₀]
        rw [hF_Φ e] at hstep
        change ∏ i₀ : Fin n, (b_c i₀ ^ b_deg) ^ Φ e i₀ = Units.map ι.toMonoidHom (ev c₀ e) at hstep
        simpa only [← zpow_natCast, ← zpow_mul] using hstep
      change ∏ i₀ : Fin n, b_c i₀ ^ degG i₀ (RestrictedProduct.mulSingle K v a) = _
      rw [← hprod, ← Finset.prod_zpow]
      refine Finset.prod_congr rfl fun i₀ _ => ?_
      rw [hdeg_a, hfdeg_eq, ← zpow_mul]
      congr 1
      change (b_deg : ℤ) * degW g.val * Φ e i₀ = (b_deg : ℤ) * Φ e i₀ * degW g.val
      ring
    refine ⟨?_, funext fun i₀ => hdeg_a i₀⟩
    rw [hψ_val, Units.val_zpow_eq_zpow_val]
    simp only [Units.coe_map, ev, map_prod, Units.coe_prod,
      Units.val_zpow_eq_zpow_val]
    rw [← Finset.prod_zpow]
    refine Finset.prod_congr rfl fun j _ => ?_
    change (ι ((c₀ j).val ^ e j)) ^ degW g.val = (ι ((c₀ j).val ^ degW g.val)) ^ e j
    rw [map_zpow₀, map_zpow₀, ← zpow_mul, ← zpow_mul, mul_comm]


end

end V4ELDU
