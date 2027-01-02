import Mathlib
import Conjectures.LanglandsBridges.V4WeilTraceDegreeUntwisting
import Conjectures.LanglandsBridges.V4EllipticLeviDegreeUntwisting.AutomorphicTwist
import Conjectures.LanglandsBridges.V4EllipticLeviDegreeUntwisting.SatakeShift

/- T3 dominant/remove-finite-central probe.
   Imports above test single-file compatibility of the WTDU untwisting
   theorem with the ELDU automorphic-twist lemmas (no name collision).
   Below: central eigencharacter extraction from the cuspidal premises
   (N = ⊥, irreducibility, admissibility, local constancy), which is
   the first step in removing the finite-central-character hypothesis:
   a central element acts on the cuspidal span by a scalar. -/

open Filter Topology

namespace DominantProbe

noncomputable section

variable {A : Type} [Group A] [TopologicalSpace A]

/-- Right translation, as in the frozen statement. -/
def tr (a : A) (g : A → ℂ) : A → ℂ := fun x => g (x * a)

def spanOf (f : A → ℂ) : Submodule ℂ (A → ℂ) :=
  Submodule.span ℂ (Set.range fun a => tr a f)

lemma tr_one (g : A → ℂ) : tr 1 g = g := by
  ext x; simp [tr]

lemma tr_mul (a b : A) (g : A → ℂ) : tr (a * b) g = tr a (tr b g) := by
  ext x; simp [tr, mul_assoc]

lemma tr_inv_tr (a : A) (g : A → ℂ) : tr a⁻¹ (tr a g) = g := by
  rw [← tr_mul]; simp [tr_one]

lemma mem_spanOf_self (f : A → ℂ) : f ∈ spanOf f := by
  apply Submodule.subset_span
  exact ⟨1, tr_one f⟩

lemma tr_mem_spanOf (a : A) {f g : A → ℂ} (hg : g ∈ spanOf f) :
    tr a g ∈ spanOf f := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
      obtain ⟨b, rfl⟩ := hg
      apply Submodule.subset_span
      exact ⟨a * b, (tr_mul a b f).symm⟩
  | zero => simp [tr]
  | add g h _ _ ihg ihh =>
      have : tr a (g + h) = tr a g + tr a h := rfl
      rw [this]; exact add_mem ihg ihh
  | smul c g _ ih =>
      have : tr a (c • g) = c • tr a g := rfl
      rw [this]; exact Submodule.smul_mem _ _ ih

/-- The stabilizer of `f` under right translation is an open subgroup,
    by local constancy of `a ↦ tr a f`. -/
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
    rwa [tr_inv_tr] at h

lemma isOpen_stab {f : A → ℂ}
    (hlc : IsLocallyConstant (fun a => tr a f)) :
    IsOpen ((stab f : Subgroup A) : Set A) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hx' : tr x f = f := hx
  have hev := hlc.eventually_eq x
  filter_upwards [hev] with y hy
  show tr y f = f
  rw [hy, hx']

/-- Central eigencharacter: under the cuspidal premises with `N = ⊥`,
    every central `a` acts on `f` (hence on the whole span) by a
    nonzero scalar. -/
theorem central_eigen (f : A → ℂ) (N : Submodule ℂ (A → ℂ))
    (hN : N = ⊥) (hfN : f ∉ N)
    (hirred : ∀ g ∈ spanOf f, IsLocallyConstant (fun a => tr a g) ∧
      (g ∉ N → spanOf g ⊔ N = spanOf f))
    (hadm : ∀ J : Subgroup A, IsOpen (J : Set A) →
      ∃ Y : Submodule ℂ (A → ℂ), FiniteDimensional ℂ Y ∧
        ∀ g ∈ spanOf f, (∀ j ∈ J, tr j g = g) → g ∈ Y)
    (a : A) (ha : ∀ b : A, Commute a b) :
    ∃ λ : ℂˣ, tr a f = (λ : ℂ) • f ∧
      ∀ g ∈ spanOf f, tr a g = (λ : ℂ) • g := by
  have hf0 : f ≠ 0 := by
    intro h; apply hfN; rw [h, hN]; exact Submodule.zero_mem _
  obtain ⟨Y, hYfd, hY⟩ := hadm (stab f)
    (isOpen_stab (hirred f (mem_spanOf_self f)).1)
  -- Finite-dimensional invariant subspace `Y ⊓ spanOf f`.
  set W := Y ⊓ spanOf f with hW
  have hfW : f ∈ W := ⟨hY f (mem_spanOf_self f) (fun j hj => hj),
    mem_spanOf_self f⟩
  have htrW : ∀ g ∈ W, tr a g ∈ W := by
    intro g hg
    refine ⟨hY _ (tr_mem_spanOf a hg.2) ?_, tr_mem_spanOf a hg.2⟩
    intro j hj
    -- `j` fixes `g`? No: `g ∈ Y` need not be `stab f`-fixed.
    sorry
  sorry

end

end DominantProbe

#check @Module.End.HasEigenvalue
#check @Module.End.exists_eigenvalue
#check @Module.End.HasEigenvalue.exists_hasEigenvector
#check @Module.End.HasEigenvector
