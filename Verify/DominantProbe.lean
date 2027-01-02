import Mathlib
import Conjectures.LanglandsBridges.V4WeilTraceDegreeUntwisting
import Conjectures.LanglandsBridges.V4EllipticLeviDegreeUntwisting.AutomorphicTwist
import Conjectures.LanglandsBridges.V4EllipticLeviDegreeUntwisting.SatakeShift

/- T3 dominant/remove-finite-central probe.
   Single-file compatibility of WTDU untwisting with ELDU twist lemmas,
   central eigencharacter extraction, and twist transfer of the cuspidal
   premises (without the KU hypothesis ELDU's version requires). -/

open Filter Topology

namespace DominantProbe

noncomputable section

variable {A : Type} [Group A] [TopologicalSpace A]

def tr (a : A) (g : A → ℂ) : A → ℂ := fun x => g (x * a)

def spanOf (f : A → ℂ) : Submodule ℂ (A → ℂ) :=
  Submodule.span ℂ (Set.range fun a => tr a f)

lemma tr_one (g : A → ℂ) : tr 1 g = g := by
  ext x; simp [tr]

lemma tr_mul (a b : A) (g : A → ℂ) : tr (a * b) g = tr a (tr b g) := by
  ext x; simp [tr, mul_assoc]

lemma tr_inv_tr (a : A) (g : A → ℂ) : tr a⁻¹ (tr a g) = g := by
  rw [← tr_mul]; simp [tr_one]

lemma tr_add (a : A) (g h : A → ℂ) : tr a (g + h) = tr a g + tr a h := rfl

lemma tr_smul (a : A) (c : ℂ) (g : A → ℂ) : tr a (c • g) = c • tr a g := rfl

lemma mem_spanOf_self (f : A → ℂ) : f ∈ spanOf f :=
  Submodule.subset_span ⟨1, tr_one f⟩

lemma tr_mem_spanOf (a : A) {f g : A → ℂ} (hg : g ∈ spanOf f) :
    tr a g ∈ spanOf f := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
      obtain ⟨b, rfl⟩ := hg
      exact Submodule.subset_span ⟨a * b, tr_mul a b f⟩
  | zero => rw [show tr a (0 : A → ℂ) = 0 from rfl]; exact Submodule.zero_mem _
  | add g h _ _ ihg ihh => rw [tr_add]; exact add_mem ihg ihh
  | smul c g _ ih => rw [tr_smul]; exact Submodule.smul_mem _ _ ih

def stab (f : A → ℂ) : Subgroup A where
  carrier := {a | tr a f = f}
  one_mem' := tr_one f
  mul_mem' := by
    intro a b ha hb
    show tr (a * b) f = f
    rw [tr_mul, hb, ha]
  inv_mem' := by
    intro a ha
    show tr a⁻¹ f = f
    have h := congrArg (tr a⁻¹) ha
    rw [tr_inv_tr] at h
    exact h.symm

lemma isOpen_stab {f : A → ℂ}
    (hlc : IsLocallyConstant (fun a => tr a f)) :
    IsOpen ((stab f : Subgroup A) : Set A) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hx' : tr x f = f := hx
  filter_upwards [hlc.eventually_eq x] with y hy
  show tr y f = f
  rw [hy, hx']

/-- Central eigencharacter from the cuspidal premises with `N = ⊥`. -/
theorem central_eigen (f : A → ℂ) (N : Submodule ℂ (A → ℂ))
    (hN : N = ⊥) (hfN : f ∉ N)
    (hirred : ∀ g ∈ spanOf f, IsLocallyConstant (fun a => tr a g) ∧
      (g ∉ N → spanOf g ⊔ N = spanOf f))
    (hadm : ∀ J : Subgroup A, IsOpen (J : Set A) →
      ∃ Y : Submodule ℂ (A → ℂ), FiniteDimensional ℂ Y ∧
        ∀ g ∈ spanOf f, (∀ j ∈ J, tr j g = g) → g ∈ Y)
    (a : A) (ha : ∀ b : A, Commute a b) :
    ∃ lam : ℂˣ, tr a f = (lam : ℂ) • f ∧
      ∀ g ∈ spanOf f, tr a g = (lam : ℂ) • g := by
  have hf0 : f ≠ 0 := by
    intro h; apply hfN; rw [h, hN]; exact Submodule.zero_mem _
  obtain ⟨Y, hYfd, hY⟩ := hadm (stab f)
    (isOpen_stab (hirred f (mem_spanOf_self f)).1)
  -- `W` = span elements fixed by `stab f`; finite-dimensional since `W ≤ Y`.
  let W : Submodule ℂ (A → ℂ) :=
    { carrier := {g | g ∈ spanOf f ∧ ∀ j ∈ stab f, tr j g = g}
      add_mem' := by
        rintro g h ⟨hg, hgf⟩ ⟨hh, hhf⟩
        exact ⟨add_mem hg hh, fun j hj => by rw [tr_add, hgf j hj, hhf j hj]⟩
      zero_mem' := ⟨Submodule.zero_mem _, fun j _ => by ext x; simp only [tr, Pi.zero_apply]⟩
      smul_mem' := by
        intro c g ⟨hg, hgf⟩
        exact ⟨Submodule.smul_mem _ _ hg, fun j hj => by rw [tr_smul, hgf j hj]⟩ }
  have hWY : W ≤ Y := fun g hg => hY g (show g ∈ spanOf f ∧ ∀ j ∈ stab f, tr j g = g from hg).1 (show g ∈ spanOf f ∧ ∀ j ∈ stab f, tr j g = g from hg).2
  have hfW : f ∈ W := ⟨mem_spanOf_self f, fun j hj => hj⟩
  haveI : FiniteDimensional ℂ W :=
    Module.Finite.of_injective (Submodule.inclusion hWY)
      (Submodule.inclusion_injective hWY)
  have htrW : ∀ g ∈ W, tr a g ∈ W := by
    intro g hg0
    have hg : g ∈ spanOf f ∧ ∀ j ∈ stab f, tr j g = g := hg0
    refine ⟨tr_mem_spanOf a hg.1, fun j hj => ?_⟩
    ext x
    show g (x * j * a) = g (x * a)
    have hja : j * a = a * j := (ha j).symm.eq
    have h1 : x * j * a = x * a * j := by rw [mul_assoc, hja, ← mul_assoc]
    rw [h1]
    exact congrFun (hg.2 j hj) (x * a)
  -- Linear endomorphism of `W` given by `tr a`.
  let Tlin : (A → ℂ) →ₗ[ℂ] (A → ℂ) :=
    { toFun := tr a
      map_add' := fun g h => tr_add a g h
      map_smul' := fun c g => tr_smul a c g }
  let T : Module.End ℂ W :=
    (Tlin.comp W.subtype).codRestrict W (fun g => htrW g g.property)
  haveI : Nontrivial W := ⟨⟨f, hfW⟩, 0, fun h => hf0 (by
    have := congrArg Subtype.val h; simpa using this)⟩
  obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue T
  obtain ⟨v, hv⟩ := hlam.exists_hasEigenvector
  have hvT : T v = lam • v := Module.End.mem_eigenspace_iff.mp hv.1
  have hv0 : (v : A → ℂ) ≠ 0 := fun h => hv.2 (Subtype.ext h)
  have hvspan : (v : A → ℂ) ∈ spanOf f := (show (v : A → ℂ) ∈ spanOf f ∧ ∀ j ∈ stab f, tr j (v : A → ℂ) = (v : A → ℂ) from v.property).1
  have hveig : tr a (v : A → ℂ) = lam • (v : A → ℂ) :=
    congrArg Subtype.val hvT
  have hspanv : spanOf (v : A → ℂ) = spanOf f := by
    have h := (hirred _ hvspan).2 (fun hm => hv0 (by simpa [hN] using hm))
    rwa [hN, sup_bot_eq] at h
  have hall : ∀ g ∈ spanOf f, tr a g = lam • g := by
    intro g hg
    rw [← hspanv] at hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
        obtain ⟨b, rfl⟩ := hg
        ext x
        show (v : A → ℂ) (x * a * b) = lam * (v : A → ℂ) (x * b)
        have hab : x * a * b = x * b * a := by
          rw [mul_assoc, (ha b).eq, ← mul_assoc]
        rw [hab]
        exact congrFun hveig (x * b)
    | zero => ext x; simp only [tr, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, mul_zero]
    | add g h _ _ ihg ihh => rw [tr_add, ihg, ihh, smul_add]
    | smul c g _ ih => rw [tr_smul, ih, smul_smul, smul_smul, mul_comm c lam]
  have hlam0 : lam ≠ 0 := by
    intro h
    apply hf0
    have h1 : tr a f = 0 := by
      rw [hall f (mem_spanOf_self f), h, zero_smul]
    have h2 := congrArg (tr a⁻¹) h1
    rw [tr_inv_tr] at h2
    rw [h2]; ext x; rfl
  exact ⟨Units.mk0 lam hlam0, hall f (mem_spanOf_self f), hall⟩

/-- Twist transfer of the cuspidal premises by a character `θ`
    trivial on rational points, on `K`-points and on radical points.
    (ELDU's version additionally assumes a KU property not present in
    the remove-finite-central statement; this is the needed subset.) -/
theorem twist_properties {X : Type} (rat : A → Prop) (rad : X → A → Prop)
    (fix hasRoot : X → Prop)
    (θ : A →* ℂˣ) (hθlc : IsLocallyConstant θ)
    (hθrat : ∀ x, rat x → θ x = 1)
    (hθrad : ∀ b x, rad b x → θ x = 1)
    (f : A → ℂ) (N : Submodule ℂ (A → ℂ))
    (hNle : N ≤ spanOf f) (hfN : f ∉ N)
    (hNtr : ∀ g ∈ N, ∀ a, tr a g ∈ N)
    (hfrat : ∀ b, rat b → ∀ x, f (b * x) = f x)
    (hirred : ∀ g ∈ spanOf f, IsLocallyConstant (fun a => tr a g) ∧
      (g ∉ N → spanOf g ⊔ N = spanOf f))
    (hadm : ∀ J : Subgroup A, IsOpen (J : Set A) →
      ∃ Y : Submodule ℂ (A → ℂ), FiniteDimensional ℂ Y ∧
        ∀ g ∈ spanOf f, (∀ j ∈ J, tr j g = g) → g ∈ Y)
    {cusp : Prop}
    (hcusp : cusp → N = ⊥ ∧ ∀ b, fix b → hasRoot b → ∀ x : A,
      ∃ R : Finset A, R.Nonempty ∧ (∀ y ∈ R, rad b y) ∧
        ∀ z, rad b z → (∑ y ∈ R, f (y * z * x)) = 0) :
    let f' := V4ELDU.mulBy θ f
    let N' := N.map (V4ELDU.mulBy θ).toLinearMap
    N' ≤ spanOf f' ∧ f' ∉ N' ∧ (∀ g ∈ N', ∀ a, tr a g ∈ N') ∧
    (∀ b, rat b → ∀ x, f' (b * x) = f' x) ∧
    (∀ g ∈ spanOf f', IsLocallyConstant (fun a => tr a g) ∧
      (g ∉ N' → spanOf g ⊔ N' = spanOf f')) ∧
    (∀ J : Subgroup A, IsOpen (J : Set A) →
      ∃ Y : Submodule ℂ (A → ℂ), FiniteDimensional ℂ Y ∧
        ∀ g ∈ spanOf f', (∀ j ∈ J, tr j g = g) → g ∈ Y) ∧
    (cusp → N' = ⊥ ∧ ∀ b, fix b → hasRoot b → ∀ x : A,
      ∃ R : Finset A, R.Nonempty ∧ (∀ y ∈ R, rad b y) ∧
        ∀ z, rad b z → (∑ y ∈ R, f' (y * z * x)) = 0) := by
  intro f' N'
  have hspan : ∀ g : A → ℂ, spanOf (V4ELDU.mulBy θ g) =
      (spanOf g).map (V4ELDU.mulBy θ).toLinearMap :=
    fun g => V4ELDU.span_mulBy θ g
  have htrθ : ∀ (a : A) (g : A → ℂ),
      tr a (V4ELDU.mulBy θ g) = (θ a).val • V4ELDU.mulBy θ (tr a g) :=
    fun a g => V4ELDU.tr_mulBy θ a g
  have hmem : ∀ (g : A → ℂ), V4ELDU.mulBy θ g ∈ N' ↔ g ∈ N := by
    intro g
    constructor
    · intro h
      obtain ⟨g', hg', hgg⟩ := h
      have : g' = g := (V4ELDU.mulBy θ).injective hgg
      rwa [this] at hg'
    · intro h
      exact ⟨g, h, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show N' ≤ spanOf (V4ELDU.mulBy θ f); rw [hspan]; exact Submodule.map_mono hNle
  · intro h; exact hfN ((hmem f).mp h)
  · rintro _ ⟨g, hg, rfl⟩ a
    show tr a (V4ELDU.mulBy θ g) ∈ N'
    rw [htrθ]
    exact Submodule.smul_mem _ _ ⟨tr a g, hNtr g hg a, rfl⟩
  · intro b hb x
    simp only [f', V4ELDU.mulBy_apply, map_mul, hθrat b hb, one_mul, hfrat b hb x]
  · intro g hg0
    have hg : g ∈ (spanOf f).map (V4ELDU.mulBy θ).toLinearMap := by
      rw [← hspan f]; exact hg0
    obtain ⟨g', hg', rfl⟩ := hg
    obtain ⟨hlc, hirr⟩ := hirred g' hg'
    refine ⟨V4ELDU.isLocallyConstant_tr_mulBy θ hθlc g' hlc, fun hnot => ?_⟩
    have hg'N : g' ∉ N := fun h => hnot ⟨g', h, rfl⟩
    show spanOf (V4ELDU.mulBy θ g') ⊔ N.map (V4ELDU.mulBy θ).toLinearMap =
      spanOf (V4ELDU.mulBy θ f)
    rw [hspan, hspan, ← Submodule.map_sup, hirr hg'N]
  · intro J hJ
    obtain ⟨Y, hYfd, hY⟩ := hadm (J ⊓ θ.ker) (V4ELDU.open_ker_inter θ hθlc J hJ)
    refine ⟨Y.map (V4ELDU.mulBy θ).toLinearMap,
      Module.Finite.map Y _, ?_⟩
    intro g hg0 hfix
    have hg : g ∈ (spanOf f).map (V4ELDU.mulBy θ).toLinearMap := by
      rw [← hspan f]; exact hg0
    obtain ⟨g', hg', rfl⟩ := hg
    refine ⟨g', hY g' hg' (fun j hj => ?_), rfl⟩
    have hjθ : θ j = 1 := hj.2
    have h : tr j (V4ELDU.mulBy θ g') = V4ELDU.mulBy θ g' := hfix j hj.1
    rw [htrθ, hjθ] at h
    simp only [Units.val_one, one_smul] at h
    exact (V4ELDU.mulBy θ).injective h
  · intro hc
    obtain ⟨hbot, hsum⟩ := hcusp hc
    refine ⟨by show N.map (V4ELDU.mulBy θ).toLinearMap = ⊥; rw [hbot]; exact Submodule.map_bot _, fun b hb hr x => ?_⟩
    obtain ⟨R, hRne, hRrad, hR0⟩ := hsum b hb hr x
    refine ⟨R, hRne, hRrad, fun z hz => ?_⟩
    have hpull : (∑ y ∈ R, f' (y * z * x)) =
        (θ x).val * ∑ y ∈ R, f (y * z * x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      simp only [f', V4ELDU.mulBy_apply, map_mul, hθrad b y (hRrad y hy),
        hθrad b z hz, one_mul]
    rw [hpull, hR0 z hz, mul_zero]

end

end DominantProbe
