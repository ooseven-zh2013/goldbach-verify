import Mathlib
import Verify.CuspidalProbe

/- T3 excursion line, second round (cuspidal-excursion-proper-ideal).
   The excursion operator datum: operators `op y F` on the cuspidal
   module `V`, indexed by a Weil tuple `y` and a regular function `F`
   on the dual group, commuting with the adelic translations, forming
   an algebra in `F`, with the word-trace and Frobenius/Hecke scalar
   identities, local constancy on the geometric subgroup and inertia
   invariance.  We prove:
   (1) `scalar_of_commuting`: any operator commuting with the adelic
       translations on an irreducible module with a finite-dimensional
       fixed space (the frozen `span f`, `N = ⊥`, finite-dimensional
       `J`-fixed input) acts by a scalar -- the Schur step, via an
       eigenvalue on the fixed space and irreducibility of the
       eigenspace.  This is what forces the scalar `lam` of an
       excursion operator once it is constructed to commute.
   (2) `proper_of_datum`: an excursion datum yields the full
       proper-ideal conclusion, with `tr γ` the scalar of the trace
       excursion operator at `γ`; bad discrepancies have scalar `0`
       (word identity, resp. Frobenius/Hecke identity), while the
       constant `1` has scalar `1`.
   Remaining gap (named, not assumed away): constructing `op` from the
   frozen cuspidal input -- creation/contraction (rad averaging) and
   partial Frobenius -- and verifying the datum axioms, in particular
   commutation with translations and the Frobenius/Hecke identity
   `lam = F (t v)` from the spherical Hecke eigenvalue at `v ∈ U`.
   Proof code only. -/

namespace Excursion2

open Filter Topology

noncomputable section

variable {n : ℕ} {k Γ : Type} [Field k] [TopologicalSpace k]
  [ContinuousAdd k] [ContinuousMul k] [Group Γ] [TopologicalSpace Γ]
  {τ : Γ →* Equiv.Perm (Fin n)} {W gm : Set Γ}
  {L : Subgroup (Matrix (Fin n) (Fin n) k)ˣ}

/-! ### Regular functions: closure properties -/

/-- The polynomial part of `Cuspidal.reg`. -/
def polyFn {m : ℕ} (F : (Fin m → L) → k) : Prop :=
  ∃ p : MvPolynomial (Fin m × (Bool × Fin n × Fin n)) k,
    ∀ x : Fin m → L,
      F x = MvPolynomial.eval
        (fun a => if a.2.1 then (x a.1).val.val a.2.2.1 a.2.2.2
          else (x a.1).val.inv a.2.2.1 a.2.2.2) p

lemma reg_poly {m : ℕ} {y : Fin m → Γ} {F : (Fin m → L) → k}
    (h : Cuspidal.reg τ y F) : polyFn F := h.1

lemma poly_const {m : ℕ} (c : k) : polyFn (fun _ : Fin m → L => c) :=
  ⟨MvPolynomial.C c, fun _ => by simp⟩

lemma poly_add {m : ℕ} {F G : (Fin m → L) → k}
    (hF : polyFn F) (hG : polyFn G) : polyFn (F + G) := by
  obtain ⟨p, hp⟩ := hF
  obtain ⟨q, hq⟩ := hG
  exact ⟨p + q, fun x => by simp [Pi.add_apply, hp x, hq x]⟩

lemma poly_mul {m : ℕ} {F G : (Fin m → L) → k}
    (hF : polyFn F) (hG : polyFn G) : polyFn (F * G) := by
  obtain ⟨p, hp⟩ := hF
  obtain ⟨q, hq⟩ := hG
  exact ⟨p * q, fun x => by simp [Pi.mul_apply, hp x, hq x]⟩

lemma poly_smul {m : ℕ} (c : k) {F : (Fin m → L) → k}
    (hF : polyFn F) : polyFn (c • F) := by
  obtain ⟨p, hp⟩ := hF
  exact ⟨MvPolynomial.C c * p, fun x => by simp [Pi.smul_apply, hp x]⟩

lemma poly_sum {m ι : ℕ} (s : Finset (Fin ι))
    {F : Fin ι → (Fin m → L) → k} (hF : ∀ j ∈ s, polyFn (F j)) :
    polyFn (fun x => ∑ j ∈ s, F j x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using poly_const (0 : k)
  | insert a s ha ih =>
    have heq : (fun x => ∑ j ∈ insert a s, F j x)
        = F a + (fun x => ∑ j ∈ s, F j x) := by
      funext x
      rw [Finset.sum_insert ha]
      rfl
    rw [heq]
    exact poly_add (hF a (Finset.mem_insert_self a s))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

lemma poly_entry {m : ℕ} (i : Fin m) (a b : Fin n) :
    polyFn (fun x : Fin m → L => (x i).val.val a b) :=
  ⟨MvPolynomial.X (i, (true, a, b)), fun _ => by simp⟩

theorem reg_const {m : ℕ} {y : Fin m → Γ} (c : k) :
    Cuspidal.reg τ y (fun _ : Fin m → L => c) :=
  ⟨poly_const c, fun _ _ _ _ => rfl⟩

theorem reg_add {m : ℕ} {y : Fin m → Γ} {F G : (Fin m → L) → k}
    (hF : Cuspidal.reg τ y F) (hG : Cuspidal.reg τ y G) :
    Cuspidal.reg τ y (F + G) :=
  ⟨poly_add hF.1 hG.1, fun a x b hb => by
    simp only [Pi.add_apply, hF.2 a x b hb, hG.2 a x b hb]⟩

theorem reg_mul {m : ℕ} {y : Fin m → Γ} {F G : (Fin m → L) → k}
    (hF : Cuspidal.reg τ y F) (hG : Cuspidal.reg τ y G) :
    Cuspidal.reg τ y (F * G) :=
  ⟨poly_mul hF.1 hG.1, fun a x b hb => by
    simp only [Pi.mul_apply, hF.2 a x b hb, hG.2 a x b hb]⟩

theorem reg_smul {m : ℕ} {y : Fin m → Γ} (c : k) {F : (Fin m → L) → k}
    (hF : Cuspidal.reg τ y F) : Cuspidal.reg τ y (c • F) :=
  ⟨poly_smul c hF.1, fun a x b hb => by
    simp only [Pi.smul_apply, hF.2 a x b hb]⟩

theorem reg_sub {m : ℕ} {y : Fin m → Γ} {F G : (Fin m → L) → k}
    (hF : Cuspidal.reg τ y F) (hG : Cuspidal.reg τ y G) :
    Cuspidal.reg τ y (F - G) := by
  have heq : F - G = F + (-1 : k) • G := by
    funext x
    show F x - G x = F x + (-1 : k) * G x
    ring
  rw [heq]
  exact reg_add hF (reg_smul (-1) hG)

theorem reg_sum {m ι : ℕ} {y : Fin m → Γ} (s : Finset (Fin ι))
    {F : Fin ι → (Fin m → L) → k}
    (hF : ∀ j ∈ s, Cuspidal.reg τ y (F j)) :
    Cuspidal.reg τ y (fun x => ∑ j ∈ s, F j x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using reg_const (0 : k)
  | insert a s ha ih =>
    have heq : (fun x => ∑ j ∈ insert a s, F j x)
        = F a + (fun x => ∑ j ∈ s, F j x) := by
      funext x
      rw [Finset.sum_insert ha]
      rfl
    rw [heq]
    exact reg_add (hF a (Finset.mem_insert_self a s))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

/-- The word-trace function of a Weil tuple. -/
def wordFn {m : ℕ} (y : Fin m → Γ) (w : List (Fin m)) :
    (Fin m → L) → k :=
  fun x => Matrix.trace
    ((w.map fun i => (x i).val.val * LangNext.perm k τ (y i)).prod)

/-- The trace function at a single Weil element. -/
def traceFn (γ : Γ) : (Fin 1 → L) → k :=
  wordFn (τ := τ) (L := L) (fun _ : Fin 1 => γ) [0]

lemma poly_word_entry {m : ℕ} (y : Fin m → Γ) (w : List (Fin m))
    (i j : Fin n) :
    polyFn (fun x : Fin m → L =>
      ((w.map fun t => (x t).val.val * LangNext.perm k τ (y t)).prod) i j) := by
  induction w generalizing i j with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    by_cases h : i = j
    · subst h
      simpa using poly_const (1 : k)
    · simpa [Matrix.one_apply_ne h] using poly_const (0 : k)
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons]
    have heq : (fun x : Fin m → L =>
          (((x a).val.val * LangNext.perm k τ (y a)) *
            (w.map fun t => (x t).val.val * LangNext.perm k τ (y t)).prod) i j)
        = fun x => ∑ l : Fin n,
            ((x a).val.val * LangNext.perm k τ (y a)) i l *
              ((w.map fun t => (x t).val.val * LangNext.perm k τ (y t)).prod) l j := by
      funext x
      rw [Matrix.mul_apply]
    rw [heq]
    apply poly_sum (ι := n) Finset.univ
    intro l _
    apply poly_mul _ (ih l j)
    have heq2 : (fun x : Fin m → L =>
          ((x a).val.val * LangNext.perm k τ (y a)) i l)
        = fun x => ∑ t : Fin n, (x a).val.val i t *
            LangNext.perm k τ (y a) t l := by
      funext x
      rw [Matrix.mul_apply]
    rw [heq2]
    apply poly_sum (ι := n) Finset.univ
    intro t _
    exact poly_mul (poly_entry a i t) (poly_const _)

lemma word_conj {m : ℕ} (y : Fin m → Γ) (w : List (Fin m))
    (a : L) (x b : Fin m → L)
    (hb : ∀ i, (b i).val.val
      = a.val.val * (x i).val.val * LangNext.act τ (y i) a.val.inv) :
    (w.map fun t => (b t).val.val * LangNext.perm k τ (y t)).prod
      = a.val.val *
          (w.map fun t => (x t).val.val * LangNext.perm k τ (y t)).prod *
          a.val.inv := by
  induction w with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Matrix.mul_one]
    exact (Units.mul_inv a.val).symm
  | cons t w ih =>
    simp only [List.map_cons, List.prod_cons]
    have hfactor : (b t).val.val * LangNext.perm k τ (y t)
        = a.val.val * ((x t).val.val * LangNext.perm k τ (y t)) * a.val.inv := by
      rw [hb t]
      calc (a.val.val * (x t).val.val * LangNext.act τ (y t) a.val.inv) *
              LangNext.perm k τ (y t)
          = a.val.val * (x t).val.val *
              (LangNext.act τ (y t) a.val.inv * LangNext.perm k τ (y t)) := by
            noncomm_ring
        _ = a.val.val * (x t).val.val *
              (LangNext.perm k τ (y t) * a.val.inv) := by
            rw [LangNext.act_mul_perm]
        _ = a.val.val * ((x t).val.val * LangNext.perm k τ (y t)) *
              a.val.inv := by
            noncomm_ring
    rw [hfactor, ih]
    have hinv : a.val.inv * a.val.val = 1 := Units.inv_mul a.val
    calc (a.val.val * ((x t).val.val * LangNext.perm k τ (y t)) * a.val.inv) *
            (a.val.val *
              (w.map fun s => (x s).val.val * LangNext.perm k τ (y s)).prod *
              a.val.inv)
        = a.val.val * ((x t).val.val * LangNext.perm k τ (y t)) *
            (a.val.inv * a.val.val) *
            (w.map fun s => (x s).val.val * LangNext.perm k τ (y s)).prod *
            a.val.inv := by
          noncomm_ring
      _ = a.val.val *
            (((x t).val.val * LangNext.perm k τ (y t)) *
              (w.map fun s => (x s).val.val * LangNext.perm k τ (y s)).prod) *
            a.val.inv := by
          rw [hinv]
          noncomm_ring

theorem reg_word {m : ℕ} (y : Fin m → Γ) (w : List (Fin m)) :
    Cuspidal.reg τ y (wordFn (τ := τ) (L := L) y w) := by
  constructor
  · have heq : wordFn (τ := τ) (L := L) y w
        = fun x => ∑ i : Fin n,
            ((w.map fun t => (x t).val.val * LangNext.perm k τ (y t)).prod) i i := by
      funext x
      rfl
    rw [heq]
    apply poly_sum (ι := n) Finset.univ
    intro i _
    exact poly_word_entry y w i i
  · intro a x b hb
    show wordFn (τ := τ) (L := L) y w b = wordFn (τ := τ) (L := L) y w x
    unfold wordFn
    rw [word_conj y w a x b hb]
    calc Matrix.trace (a.val.val *
            (w.map fun t => (x t).val.val * LangNext.perm k τ (y t)).prod *
            a.val.inv)
        = Matrix.trace (a.val.inv * (a.val.val *
            (w.map fun t => (x t).val.val * LangNext.perm k τ (y t)).prod)) :=
          Matrix.trace_mul_comm _ _
      _ = Matrix.trace
            (w.map fun t => (x t).val.val * LangNext.perm k τ (y t)).prod := by
          rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

theorem reg_trace (γ : Γ) :
    Cuspidal.reg τ (fun _ : Fin 1 => γ) (traceFn (τ := τ) (L := L) γ) :=
  reg_word _ _

theorem reg_proj {m : ℕ} {y : Fin m → Γ} (i : Fin m)
    {F : (Fin 1 → L) → k} (hF : Cuspidal.reg τ (fun _ : Fin 1 => y i) F) :
    Cuspidal.reg τ y (fun x => F (fun _ => x i)) := by
  obtain ⟨⟨p, hp⟩, hinv⟩ := hF
  constructor
  · refine ⟨MvPolynomial.rename (fun a : Fin 1 × (Bool × Fin n × Fin n) =>
      (i, a.2)) p, fun x => ?_⟩
    change F (fun _ => x i) = _
    rw [hp (fun _ => x i), MvPolynomial.eval_rename]
    congr 1
    funext a
    simp [Function.comp_apply]
  · intro a x b hb
    exact hinv a (fun _ => x i) (fun _ => b i) (fun _ => hb i)

/-! ### The Schur step: commuting operators act by scalars -/

/-- The `J`-fixed submodule for a translation action. -/
def fixedSubmodule {V A : Type} [AddCommGroup V] [Module k V] [Group A]
    (actA : A → Module.End k V) (J : Subgroup A) : Submodule k V where
  carrier := {g | ∀ j ∈ J, actA j g = g}
  add_mem' := fun hg hh j hj => by rw [map_add, hg j hj, hh j hj]
  zero_mem' := fun j _ => map_zero _
  smul_mem' := fun c g hg j hj => by rw [map_smul, hg j hj]

/-- An operator commuting with all adelic translations on an irreducible
module with a finite-dimensional fixed space containing a nonzero vector
acts by a scalar.  In the frozen statement: `V = span f`, irreducibility
is `span g ⊔ N = span f` with `N = ⊥`, and the finite-dimensional fixed
space comes from the open subgroup fixing `f` and the finite-dimensional
`Y` containing its fixed vectors. -/
theorem scalar_of_commuting {V A : Type} [AddCommGroup V] [Module k V]
    [Group A] [IsAlgClosed k]
    (actA : A → Module.End k V)
    (hirred : ∀ W : Submodule k V, W ≠ ⊥ →
      (∀ a g, g ∈ W → actA a g ∈ W) → W = ⊤)
    (J : Subgroup A) (f : V) (hf : f ≠ 0)
    (hJf : ∀ j ∈ J, actA j f = f)
    (hfin : FiniteDimensional k (fixedSubmodule actA J))
    (E : Module.End k V)
    (hcomm : ∀ a g, E (actA a g) = actA a (E g)) :
    ∃ lam : k, ∀ g, E g = lam • g := by
  classical
  haveI := hfin
  have hmaps : ∀ g ∈ fixedSubmodule actA J, E g ∈ fixedSubmodule actA J := by
    intro g hg j hj
    rw [← hcomm j g, hg j hj]
  haveI : Nontrivial (fixedSubmodule actA J) := by
    refine ⟨⟨f, hJf⟩, 0, fun h => hf ?_⟩
    have := congrArg Subtype.val h
    simpa using this
  let T : Module.End k (fixedSubmodule actA J) := E.restrict hmaps
  obtain ⟨lam, hlam⟩ := T.exists_eigenvalue
  obtain ⟨v, hv⟩ := hlam.exists_hasEigenvector
  have hmem : (v : V) ∈ Module.End.eigenspace E lam := by
    apply Module.End.mem_eigenspace_iff.mpr
    have h := congrArg Subtype.val hv.apply_eq_smul
    simpa [T] using h
  have hne : Module.End.eigenspace E lam ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr
      ⟨v.val, hmem, fun e => hv.2 (Subtype.ext e)⟩
  have hinv : ∀ a g, g ∈ Module.End.eigenspace E lam →
      actA a g ∈ Module.End.eigenspace E lam := by
    intro a g hg
    apply Module.End.mem_eigenspace_iff.mpr
    rw [hcomm a g, Module.End.mem_eigenspace_iff.mp hg, map_smul]
  have htop : Module.End.eigenspace E lam = ⊤ := hirred _ hne hinv
  exact ⟨lam, fun g => Module.End.mem_eigenspace_iff.mp
    (show g ∈ Module.End.eigenspace E lam by
      rw [htop]; exact Submodule.mem_top)⟩

/-! ### The excursion datum and the proper-ideal conclusion -/

/-- An excursion operator datum on the cuspidal module `V`: operators
indexed by Weil tuples and regular functions, commuting with the adelic
translations, an algebra in the regular function, acting by the scalar
`lam`, with the word-trace identity, the Frobenius/Hecke identity at the
torus points `t v`, local constancy on `gm` and inertia invariance of the
trace operators.  Constructing this datum from the frozen cuspidal input
(creation/contraction via rad averaging, partial Frobenius, Hecke
compatibility at `v ∈ U`) is the remaining gap; `scalar_of_commuting`
shows the scalar is forced once the operators commute. -/
structure Datum {U : Type} {inertia fr : U → Set Γ} (t : U → L)
    {V A : Type} [AddCommGroup V] [Module k V] [Group A]
    (actA : A → Module.End k V) (f : V) where
  op : ∀ {m : ℕ} (y : Fin m → Γ) (F : (Fin m → L) → k),
    Cuspidal.reg τ y F → Module.End k V
  lam : ∀ {m : ℕ} (y : Fin m → Γ) (F : (Fin m → L) → k),
    Cuspidal.reg τ y F → k
  op_eq : ∀ {m : ℕ} (y : Fin m → Γ) (F : (Fin m → L) → k)
    (hF : Cuspidal.reg τ y F) (g : V), op y F hF g = lam y F hF • g
  comm : ∀ {m : ℕ} (y : Fin m → Γ) (F : (Fin m → L) → k)
    (hF : Cuspidal.reg τ y F) (a : A) (g : V),
    op y F hF (actA a g) = actA a (op y F hF g)
  add_ax : ∀ {m : ℕ} (y : Fin m → Γ) (F G : (Fin m → L) → k)
    (hF : Cuspidal.reg τ y F) (hG : Cuspidal.reg τ y G),
    op y (F + G) (reg_add hF hG) = op y F hF + op y G hG
  smul_ax : ∀ {m : ℕ} (y : Fin m → Γ) (c : k) (F : (Fin m → L) → k)
    (hF : Cuspidal.reg τ y F),
    op y (c • F) (reg_smul c hF) = c • op y F hF
  mul_ax : ∀ {m : ℕ} (y : Fin m → Γ) (F G : (Fin m → L) → k)
    (hF : Cuspidal.reg τ y F) (hG : Cuspidal.reg τ y G),
    op y (F * G) (reg_mul hF hG) = (op y F hF) ∘ₗ (op y G hG)
  one_ax : ∀ {m : ℕ} (y : Fin m → Γ),
    op y (fun _ : Fin m → L => 1) (reg_const 1) = LinearMap.id
  word_ax : ∀ {m : ℕ} (y : Fin m → Γ), (∀ i, y i ∈ W) →
    ∀ w : List (Fin m),
    lam y (wordFn (τ := τ) (L := L) y w) (reg_word (τ := τ) (L := L) y w)
      = lam (fun _ : Fin 1 => (w.map y).prod)
          (traceFn (τ := τ) (L := L) (w.map y).prod) (reg_trace (τ := τ) (L := L) _)
  fr_ax : ∀ {m : ℕ} (y : Fin m → Γ) (i : Fin m) (v : U), y i ∈ fr v →
    ∀ (F : (Fin 1 → L) → k) (hF : Cuspidal.reg τ (fun _ : Fin 1 => y i) F),
    lam y (fun x => F (fun _ => x i)) (reg_proj i hF) = F (fun _ => t v)
  cont_ax : ∀ a ∈ W, ∀ x ∈ gm, ∃ Uset : Set Γ, IsOpen Uset ∧ x ∈ Uset ∧
    ∀ x' ∈ Uset ∩ gm,
      op (fun _ : Fin 1 => x' * a) (traceFn (τ := τ) (L := L) (x' * a)) (reg_trace (τ := τ) (L := L) _) =
        op (fun _ : Fin 1 => x * a) (traceFn (τ := τ) (L := L) (x * a)) (reg_trace (τ := τ) (L := L) _)
  inertia_ax : ∀ (v : U), ∀ g ∈ inertia v, ∀ a ∈ W,
    op (fun _ : Fin 1 => g * a) (traceFn (τ := τ) (L := L) (g * a)) (reg_trace (τ := τ) (L := L) _) =
      op (fun _ : Fin 1 => a) (traceFn (τ := τ) (L := L) a) (reg_trace (τ := τ) (L := L) _)

namespace Datum

variable {U : Type} {inertia fr : U → Set Γ} {t : U → L}
  {V A : Type} [AddCommGroup V] [Module k V] [Group A]
  {actA : A → Module.End k V} {f : V} (D : Datum t actA f) (hf : f ≠ 0)

/-- The excursion trace: scalar of the trace operator at `γ`. -/
def tr (γ : Γ) : k :=
  D.lam (fun _ : Fin 1 => γ) (traceFn (τ := τ) (L := L) γ) (reg_trace (τ := τ) (L := L) γ)

lemma lam_eq_of_op_eq {m : ℕ} {y : Fin m → Γ} {F G : (Fin m → L) → k}
    {hF : Cuspidal.reg τ y F} {hG : Cuspidal.reg τ y G}
    (h : D.op y F hF = D.op y G hG) :
    D.lam y F hF = D.lam y G hG := by
  apply smul_left_injective k hf
  rw [← D.op_eq y F hF f, ← D.op_eq y G hG f, h]

lemma lam_add {m : ℕ} {y : Fin m → Γ} {F G : (Fin m → L) → k}
    (hF : Cuspidal.reg τ y F) (hG : Cuspidal.reg τ y G) :
    D.lam y (F + G) (reg_add hF hG) = D.lam y F hF + D.lam y G hG := by
  apply smul_left_injective k hf
  rw [← D.op_eq y (F + G) (reg_add hF hG) f, D.add_ax y F G hF hG]
  simp [LinearMap.add_apply, D.op_eq y F hF f, D.op_eq y G hG f, add_smul]

lemma lam_smul {m : ℕ} {y : Fin m → Γ} (c : k) {F : (Fin m → L) → k}
    (hF : Cuspidal.reg τ y F) :
    D.lam y (c • F) (reg_smul c hF) = c * D.lam y F hF := by
  apply smul_left_injective k hf
  rw [← D.op_eq y (c • F) (reg_smul c hF) f, D.smul_ax y c F hF]
  simp [D.op_eq y F hF f, smul_smul]

lemma lam_mul {m : ℕ} {y : Fin m → Γ} {F G : (Fin m → L) → k}
    (hF : Cuspidal.reg τ y F) (hG : Cuspidal.reg τ y G) :
    D.lam y (F * G) (reg_mul hF hG) = D.lam y F hF * D.lam y G hG := by
  apply smul_left_injective k hf
  rw [← D.op_eq y (F * G) (reg_mul hF hG) f, D.mul_ax y F G hF hG]
  simp [LinearMap.comp_apply, D.op_eq y F hF, D.op_eq y G hG f,
    smul_smul, mul_comm]

lemma lam_one {m : ℕ} {y : Fin m → Γ} :
    D.lam y (fun _ : Fin m → L => 1) (reg_const 1) = 1 := by
  apply smul_left_injective k hf
  rw [← D.op_eq y (fun _ : Fin m → L => 1) (reg_const 1) f, D.one_ax y]
  simp

lemma lam_const {m : ℕ} {y : Fin m → Γ} (c : k) :
    D.lam y (fun _ : Fin m → L => c) (reg_const c) = c := by
  have heq : (fun _ : Fin m → L => c) = c • (fun _ : Fin m → L => 1) := by
    funext x
    simp
  have h := D.lam_smul hf c (reg_const (1 : k) (y := y))
  rw [D.lam_one hf] at h
  rw [mul_one] at h
  have h2 : D.lam y (fun _ : Fin m → L => c) (reg_const c)
      = D.lam y (c • (fun _ : Fin m → L => 1)) (reg_smul c (reg_const 1)) := by
    congr 2
    exact heq
  rw [h2, h]

lemma lam_sub {m : ℕ} {y : Fin m → Γ} {F G : (Fin m → L) → k}
    (hF : Cuspidal.reg τ y F) (hG : Cuspidal.reg τ y G) :
    D.lam y (F - G) (reg_sub hF hG) = D.lam y F hF - D.lam y G hG := by
  have heq : F - G = F + (-1 : k) • G := by
    funext x
    show F x - G x = F x + (-1 : k) * G x
    ring
  have h2 : D.lam y (F - G) (reg_sub hF hG)
      = D.lam y (F + (-1 : k) • G) (reg_add hF (reg_smul (-1) hG)) := by
    congr 2
    exact heq
  rw [h2, D.lam_add hf hF (reg_smul (-1) hG), D.lam_smul hf (-1) hG]
  ring

lemma lam_sum {m ι : ℕ} {y : Fin m → Γ} (s : Finset (Fin ι))
    {F : Fin ι → (Fin m → L) → k}
    (hF : ∀ j ∈ s, Cuspidal.reg τ y (F j)) :
    D.lam y (fun x => ∑ j ∈ s, F j x) (reg_sum s hF)
      = ∑ j ∈ s, D.lam y (F j) (hF j (Finset.mem_univ j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h2 : D.lam y (fun x => ∑ j ∈ (∅ : Finset (Fin ι)), F j x)
        (reg_sum ∅ hF)
        = D.lam y (fun _ : Fin m → L => (0 : k)) (reg_const 0) := by
      congr 2
      funext x
      simp
    rw [h2, D.lam_const hf]
  | insert a s ha ih =>
    have heq : (fun x => ∑ j ∈ insert a s, F j x)
        = F a + (fun x => ∑ j ∈ s, F j x) := by
      funext x
      rw [Finset.sum_insert ha]
      rfl
    have h2 : D.lam y (fun x => ∑ j ∈ insert a s, F j x)
        (reg_sum (insert a s) hF)
        = D.lam y (F a + (fun x => ∑ j ∈ s, F j x))
            (reg_add (hF a (Finset.mem_insert_self a s))
              (reg_sum s fun j hj => hF j (Finset.mem_insert_of_mem hj))) := by
      congr 2
      exact heq
    rw [h2, D.lam_add hf, ih (fun j hj => hF j (Finset.mem_insert_of_mem hj)),
      Finset.sum_insert ha]

/-- An excursion datum yields the proper-ideal conclusion of
cuspidal-excursion-proper-ideal for the torus points `t`. -/
theorem proper :
    Cuspidal.Proper (τ := τ) (W := W) (gm := gm) inertia fr t (D.tr) := by
  refine ⟨?_, ?_, ?_⟩
  · -- continuity on `gm` from local constancy of the trace operators
    intro a ha x hx
    obtain ⟨Uset, hopen, hxU, hconst⟩ := D.cont_ax a ha x hx
    apply Filter.Tendsto.congr' _ continuousWithinAt_const
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hxU),
      self_mem_nhdsWithin] with x' hx'U hx'gm
    show D.tr (x * a) = D.tr (x' * a)
    exact (D.lam_eq_of_op_eq hf (hconst x' ⟨hx'U, hx'gm⟩)).symm
  · -- inertia invariance
    intro v g hg a ha
    show D.tr (g * a) = D.tr a
    exact D.lam_eq_of_op_eq hf (D.inertia_ax v g hg a ha)
  · -- proper ideal: bad discrepancies have scalar `0`, `1` has scalar `1`
    intro m y hy s Db A hbad hregA hsum
    have hDbreg : ∀ j, Cuspidal.reg τ y (Db j) := by
      intro j
      rcases hbad j with ⟨w, _, hw⟩ | ⟨i, v, _, F, hF, hDb⟩
      · have heq : Db j = wordFn (τ := τ) (L := L) y w - (fun _ : Fin m → L => D.tr ((w.map y).prod)) := by
          funext x
          rw [hw x]
          simp [wordFn, Pi.sub_apply]
        rw [heq]
        exact reg_sub (reg_word (τ := τ) (L := L) y w) (reg_const _)
      · have heq : Db j
            = (fun x => F (fun _ => x i)) - (fun _ : Fin m → L => F (fun _ => t v)) := by
          funext x
          rw [hDb x]
          simp [Pi.sub_apply]
        rw [heq]
        exact reg_sub (reg_proj i hF) (reg_const _)
    have hDblam : ∀ j, D.lam y (Db j) (hDbreg j) = 0 := by
      intro j
      rcases hbad j with ⟨w, _, hw⟩ | ⟨i, v, hiv, F, hF, hDb⟩
      · have heq : Db j = wordFn (τ := τ) (L := L) y w - (fun _ : Fin m → L => D.tr ((w.map y).prod)) := by
          funext x
          rw [hw x]
          simp [wordFn, Pi.sub_apply]
        have h2 : D.lam y (Db j) (hDbreg j)
            = D.lam y (wordFn (τ := τ) (L := L) y w - (fun _ : Fin m → L => D.tr ((w.map y).prod)))
                (reg_sub (reg_word (τ := τ) (L := L) y w) (reg_const _)) := by
          congr 2
          exact heq
        rw [h2, D.lam_sub hf (reg_word (τ := τ) (L := L) y w) (reg_const _),
          D.word_ax y hy w, D.lam_const hf]
        exact sub_self _
      · have heq : Db j
            = (fun x => F (fun _ => x i)) - (fun _ : Fin m → L => F (fun _ => t v)) := by
          funext x
          rw [hDb x]
          simp [Pi.sub_apply]
        have h2 : D.lam y (Db j) (hDbreg j)
            = D.lam y ((fun x => F (fun _ => x i))
                - (fun _ : Fin m → L => F (fun _ => t v)))
                (reg_sub (reg_proj i hF) (reg_const _)) := by
          congr 2
          exact heq
        rw [h2, D.lam_sub hf (reg_proj i hF) (reg_const _),
          D.fr_ax y i v hiv F hF, D.lam_const hf]
        exact sub_self _
    have hfun : (fun x => ∑ j : Fin s, A j x * Db j x) = (fun _ : Fin m → L => 1) := by
      funext x
      exact hsum x
    have hlam := D.lam_sum hf Finset.univ
      (F := fun j => A j * Db j)
      (fun j _ => reg_mul (hregA j) (hDbreg j))
    have hzero : (∑ j : Fin s,
        D.lam y (A j * Db j) (reg_mul (hregA j) (hDbreg j))) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [D.lam_mul hf (hregA j) (hDbreg j), hDblam j, mul_zero]
    rw [hzero] at hlam
    have h2 : D.lam y (fun x => ∑ j : Fin s, A j x * Db j x)
        (reg_sum Finset.univ
          (fun j _ => reg_mul (hregA j) (hDbreg j)))
        = D.lam y (fun _ : Fin m → L => (1 : k)) (reg_const 1) := by
      congr 2
      exact hfun
    rw [hlam, D.lam_one hf] at h2
    exact one_ne_zero h2.symm

end Datum

/-- Datum plus torus points give the excursion conclusion shape:
`∃ t tr, t v = T u (z v) ∧ Proper …`. -/
theorem proper_of_datum {r : ℕ} {U : Type} {inertia fr : U → Set Γ}
    {u : Fin n → Fin r → ℤ} {z : U → Fin r → kˣ} {t : U → L}
    (ht : ∀ v, (t v).val.val = LangNext.Tmat u (z v))
    {V A : Type} [AddCommGroup V] [Module k V] [Group A]
    {actA : A → Module.End k V} {f : V}
    (D : Datum t actA f) (hf : f ≠ 0) :
    ∃ (t' : U → L) (tr : Γ → k),
      (∀ v, (t' v).val.val = LangNext.Tmat u (z v)) ∧
      Cuspidal.Proper (τ := τ) (W := W) (gm := gm) inertia fr t' tr :=
  ⟨t, D.tr, ht, D.proper hf⟩

end

end Excursion2
