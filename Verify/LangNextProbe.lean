import Mathlib

/- T3 langlands next line probe (adelic-torus-character-weil-traces).
   Reduction: a central Weil cocycle `η` with the properties exported by
   `V4WTDU.construct_central_weil_cocycle` (centrality, cocycle, trivial on
   the geometric subgroup, Frobenius conjugacy with shift `z⁻¹`) yields the
   full windows conclusion of the adelic torus task: torus points `t v`,
   a Weil trace `tr`, continuity on the geometric subgroup, inertia
   invariance, short-word traces and the regular-function condition.
   Proof code only. -/

namespace LangNext

open Filter Topology

noncomputable section

variable {n r : ℕ} {k Γ : Type} [Field k] [TopologicalSpace k] [ContinuousAdd k] [ContinuousMul k] [Group Γ] [TopologicalSpace Γ]
  {L : Subgroup (Matrix (Fin n) (Fin n) k)ˣ}
  {τ : Γ →* Equiv.Perm (Fin n)} {W gm : Set Γ}

/-- Evaluation of a torus point on a cocharacter, as in the frozen statement. -/
def ev (t : Fin r → kˣ) (x : Fin r → ℤ) : kˣ := ∏ i, t i ^ x i

/-- Torus matrix `T u t` of the frozen statement. -/
def Tmat (u : Fin n → Fin r → ℤ) (t : Fin r → kˣ) : Matrix (Fin n) (Fin n) k :=
  Matrix.diagonal fun i => (ev t (u i)).val

/-- Permutation action `act g` of the frozen statement. -/
def act (τ : Γ →* Equiv.Perm (Fin n)) (g : Γ) (a : Matrix (Fin n) (Fin n) k) : Matrix (Fin n) (Fin n) k :=
  Matrix.of fun i j => a (τ g⁻¹ i) (τ g⁻¹ j)

/-- Permutation matrix `perm g` of the frozen statement. -/
def perm (k : Type) [Field k] (τ : Γ →* Equiv.Perm (Fin n)) (g : Γ) : Matrix (Fin n) (Fin n) k :=
  Matrix.of fun i j => if i = τ g j then 1 else 0

lemma perm_mul (g a : Γ) : perm k τ (g * a) = perm k τ g * perm k τ a := by
  ext i j
  simp only [perm, Matrix.of_apply, Matrix.mul_apply, map_mul, Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (τ a j)]
  · simp
  · intro l _ hl
    simp [hl]
  · simp

lemma perm_one : perm k τ (1 : Γ) = 1 := by
  ext i j
  simp [perm, Matrix.one_apply, eq_comm]

lemma perm_mul_perm_inv (g : Γ) : perm k τ g * perm k τ g⁻¹ = 1 := by
  rw [← perm_mul, mul_inv_cancel, perm_one]

lemma perm_inv_mul_perm (g : Γ) : perm k τ g⁻¹ * perm k τ g = 1 := by
  rw [← perm_mul, inv_mul_cancel, perm_one]

lemma perm_mul_apply (g : Γ) (M : Matrix (Fin n) (Fin n) k) (i j : Fin n) :
    (perm k τ g * M) i j = M ((τ g)⁻¹ i) j := by
  simp only [perm, Matrix.of_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single ((τ g)⁻¹ i)]
  · simp
  · intro l _ hl
    have hne : ¬ i = τ g l := by
      intro h
      apply hl
      have h' : τ g l = i := h.symm
      rw [← h']
      simp
    simp [hne]
  · simp

lemma mul_perm_apply (g : Γ) (M : Matrix (Fin n) (Fin n) k) (i j : Fin n) :
    (M * perm k τ g) i j = M i (τ g j) := by
  simp only [perm, Matrix.of_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single (τ g j)]
  · simp
  · intro l _ hl
    simp [hl]
  · simp

lemma act_eq (g : Γ) (M : Matrix (Fin n) (Fin n) k) :
    act τ g M = perm k τ g * M * perm k τ g⁻¹ := by
  ext i j
  rw [mul_perm_apply, perm_mul_apply]
  simp [act, map_inv]

lemma act_mul_perm (g : Γ) (M : Matrix (Fin n) (Fin n) k) :
    act τ g M * perm k τ g = perm k τ g * M := by
  rw [act_eq, Matrix.mul_assoc (perm k τ g * M) (perm k τ g⁻¹) (perm k τ g),
    perm_inv_mul_perm, Matrix.mul_one]

lemma act_mul (g : Γ) (M N : Matrix (Fin n) (Fin n) k) :
    act τ g (M * N) = act τ g M * act τ g N := by
  rw [act_eq, act_eq, act_eq]
  calc perm k τ g * (M * N) * perm k τ g⁻¹
      = perm k τ g * M * (perm k τ g⁻¹ * perm k τ g) * N * perm k τ g⁻¹ := by
        rw [perm_inv_mul_perm]; noncomm_ring
    _ = (perm k τ g * M * perm k τ g⁻¹) * (perm k τ g * N * perm k τ g⁻¹) := by noncomm_ring

lemma act_one (g : Γ) : act τ g (1 : Matrix (Fin n) (Fin n) k) = 1 := by
  rw [act_eq, Matrix.mul_one, perm_mul_perm_inv]

lemma act_of_tau_eq_one {g : Γ} (hg : τ g = 1) (M : Matrix (Fin n) (Fin n) k) :
    act τ g M = M := by
  ext i j
  simp [act, hg]

lemma perm_of_tau_eq_one {g : Γ} (hg : τ g = 1) :
    perm k τ g = 1 := by
  ext i j
  simp [perm, hg, Matrix.one_apply, eq_comm]

/-- Regular functions, as in the frozen statement (`reg 1`). -/
def reg1 (τ : Γ →* Equiv.Perm (Fin n)) (g : Γ) (f : (Fin 1 → L) → k) : Prop :=
  (∃ p : MvPolynomial (Fin 1 × (Bool × Fin n × Fin n)) k,
    ∀ x : Fin 1 → L,
      f x = MvPolynomial.eval
        (fun a => if a.2.1 then (x a.1).val.val a.2.2.1 a.2.2.2
          else (x a.1).val.inv a.2.2.1 a.2.2.2) p) ∧
  ∀ (a : L) (x b : Fin 1 → L),
    (∀ i, (b i).val.val = a.val.val * (x i).val.val * act τ g a.val.inv) →
    f b = f x

lemma continuous_sum_finset {X R ι : Type*} [DecidableEq ι] [TopologicalSpace X]
    [AddCommMonoid R] [TopologicalSpace R] [ContinuousAdd R]
    (t : Finset ι) (f : ι → X → R) (hf : ∀ i ∈ t, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ t, f i x) := by
  induction t using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    have heq : (fun x => ∑ i ∈ insert a t, f i x)
        = (fun x => f a x + ∑ i ∈ t, f i x) := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Windows conclusion from a cocycle `b` trivial on the geometric subgroup. -/
theorem windows_of_cocycle
    {U : Type} {z : U → Fin r → kˣ} {inertia fr : U → Set Γ}
    {u : Fin n → Fin r → ℤ} {t : U → L}
    (ht : ∀ v, (t v).val.val = Tmat u (z v))
    (hWmul : ∀ g ∈ W, ∀ a ∈ W, g * a ∈ W)
    (hgmW : gm ⊆ W) (h1gm : (1 : Γ) ∈ gm)
    (hτlc : IsLocallyConstant τ)
    (b : Γ → L)
    (hb_coc : ∀ g ∈ W, ∀ a ∈ W,
      (b (g * a)).val.val = (b g).val.val * act τ g (b a).val.val)
    (hb_gm : ∀ g ∈ gm, b g = 1)
    (h_inertia : ∀ v, ∀ g ∈ inertia v, g ∈ gm ∧ τ g = 1)
    (h_fr : ∀ v, ∀ g ∈ fr v, ∃ a : L,
      (b g).val.val = a.val.val * Tmat u (z v) * act τ g a.val.inv) :
    ∃ tr : Γ → k,
      (∀ a ∈ W, ContinuousOn (fun x => tr (x * a)) gm) ∧
      (∀ v, ∀ g ∈ inertia v, ∀ a ∈ W, tr (g * a) = tr a) ∧
      ∀ m, ∀ y : Fin m → Γ, (∀ i, y i ∈ W) →
        ∃ x : Fin m → L,
          (∀ w : List (Fin m), w.length ≤ n ^ 2 + 2 →
            Matrix.trace ((w.map fun i => (x i).val.val * perm k τ (y i)).prod)
              = tr ((w.map y).prod)) ∧
          ∀ i v, y i ∈ fr v → ∀ f, reg1 τ (y i) f →
            f (fun _ => x i) = f (fun _ => t v) := by
  classical
  refine ⟨fun g => Matrix.trace ((b g).val.val * perm k τ g), ?_, ?_, ?_⟩
  · -- Continuity on the geometric subgroup.
    intro a ha
    have hperm_cont : ∀ i j, Continuous fun x : Γ => perm k τ x i j := by
      intro i j
      letI : TopologicalSpace (Equiv.Perm (Fin n)) := ⊥
      letI : DiscreteTopology (Equiv.Perm (Fin n)) := ⟨rfl⟩
      have h1 : Continuous τ := hτlc.continuous
      have h2 : Continuous fun σ : Equiv.Perm (Fin n) =>
          (if i = σ j then (1 : k) else 0) := continuous_of_discreteTopology
      exact h2.comp h1
    have htrace_cont : Continuous fun x : Γ =>
        Matrix.trace (perm k τ x * ((b a).val.val * perm k τ a)) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine continuous_sum_finset Finset.univ
        (fun i x => ∑ l, perm k τ x i l
          * ((b a).val.val * perm k τ a) l i) fun i _ => ?_
      exact continuous_sum_finset Finset.univ
        (fun l x => perm k τ x i l * ((b a).val.val * perm k τ a) l i)
        fun l _ => (hperm_cont i l).mul continuous_const
    apply htrace_cont.continuousOn.congr
    intro x hx
    have hxW : x ∈ W := hgmW hx
    have hbx : (b x).val.val = 1 := by rw [hb_gm x hx]; rfl
    show Matrix.trace ((b (x * a)).val.val * perm k τ (x * a))
        = Matrix.trace (perm k τ x * ((b a).val.val * perm k τ a))
    calc Matrix.trace ((b (x * a)).val.val * perm k τ (x * a))
        = Matrix.trace (act τ x (b a).val.val * perm k τ (x * a)) := by
          rw [hb_coc x hxW a ha, hbx, Matrix.one_mul]
      _ = Matrix.trace (perm k τ x * ((b a).val.val * perm k τ a)) := by
          rw [perm_mul, ← Matrix.mul_assoc, act_mul_perm, Matrix.mul_assoc]
  · -- Inertia invariance.
    intro v g hg a ha
    obtain ⟨hgm, hτg⟩ := h_inertia v g hg
    have hgW : g ∈ W := hgmW hgm
    have hbg : (b g).val.val = 1 := by rw [hb_gm g hgm]; rfl
    have h1 : (b (g * a)).val.val = (b a).val.val := by
      rw [hb_coc g hgW a ha, hbg, Matrix.one_mul, act_of_tau_eq_one hτg]
    have h2 : perm k τ (g * a) = perm k τ a := by
      rw [perm_mul, perm_of_tau_eq_one hτg, Matrix.one_mul]
    simp only [h1, h2]
  · -- Word traces and the regular condition, with `x i = b (y i)`.
    intro m y hy
    refine ⟨fun i => b (y i), ?_, ?_⟩
    · intro w _
      have key : ∀ w : List (Fin m),
          (w.map y).prod ∈ W ∧
          (w.map fun i => (b (y i)).val.val * perm k τ (y i)).prod
            = (b ((w.map y).prod)).val.val * perm k τ ((w.map y).prod) := by
        intro w
        induction w with
        | nil =>
          refine ⟨hgmW h1gm, ?_⟩
          simp [hb_gm 1 h1gm, perm_one]
        | cons i w ih =>
          obtain ⟨hprodW, hprod⟩ := ih
          have hyi : y i ∈ W := hy i
          refine ⟨hWmul _ hyi _ hprodW, ?_⟩
          simp only [List.map_cons, List.prod_cons]
          rw [hprod, hb_coc _ hyi _ hprodW, perm_mul]
          calc ((b (y i)).val.val * perm k τ (y i))
                * ((b ((w.map y).prod)).val.val * perm k τ ((w.map y).prod))
              = (b (y i)).val.val
                  * (perm k τ (y i) * (b ((w.map y).prod)).val.val)
                  * perm k τ ((w.map y).prod) := by noncomm_ring
            _ = (b (y i)).val.val
                  * (act τ (y i) (b ((w.map y).prod)).val.val
                    * perm k τ (y i))
                  * perm k τ ((w.map y).prod) := by rw [act_mul_perm]
            _ = ((b (y i)).val.val
                  * act τ (y i) (b ((w.map y).prod)).val.val)
                  * (perm k τ (y i) * perm k τ ((w.map y).prod)) := by
                noncomm_ring
      rw [(key w).2]
    · intro i v hfr f hf
      obtain ⟨a, ha⟩ := h_fr v (y i) hfr
      have hreg := hf.2 a⁻¹ (fun _ => b (y i)) (fun _ => t v) (by
        intro _
        have h1 : (a⁻¹).val.val * (b (y i)).val.val
            * act τ (y i) (a⁻¹).val.inv = Tmat u (z v) := by
          rw [ha]
          have hact : act τ (y i) (a⁻¹).val.inv
              = act τ (y i) a.val.val := rfl
          rw [hact]
          have hinv : a.val.inv * a.val.val = 1 := a.val.inv_mul
          have h2 : (a⁻¹).val.val * a.val.val = 1 := by
            show (a.val⁻¹).val * a.val.val = 1
            rw [Units.inv_mul]
          calc (a⁻¹).val.val * (a.val.val * Tmat u (z v)
                  * act τ (y i) a.val.inv)
                  * act τ (y i) a.val.val
              = ((a⁻¹).val.val * a.val.val) * Tmat u (z v)
                  * (act τ (y i) a.val.inv
                    * act τ (y i) a.val.val) := by noncomm_ring
            _ = Tmat u (z v) := by
                rw [h2, ← act_mul, hinv, act_one]
                noncomm_ring
        rw [ht v]
        exact h1.symm)
      exact hreg.symm

lemma Tmat_one (u : Fin n → Fin r → ℤ) :
    Tmat u (1 : Fin r → kˣ) = 1 := by
  ext i j
  simp [Tmat, ev, Matrix.diagonal, Matrix.one_apply]

lemma Tmat_inv_mul (u : Fin n → Fin r → ℤ) (z : Fin r → kˣ) :
    Tmat u (z⁻¹ * z) = 1 := by
  rw [inv_mul_cancel, Tmat_one]

/-- Windows conclusion from a central Weil cocycle `η` as exported by
`V4WTDU.construct_central_weil_cocycle`, with shift `z⁻¹`. -/
theorem windows_of_eta
    {U : Type} {z : U → Fin r → kˣ} {inertia fr : U → Set Γ}
    {u : Fin n → Fin r → ℤ}
    (hLtor : ∀ t : Fin r → kˣ, ∃ g ∈ L, g.val = Tmat u t)
    (hWmul : ∀ g ∈ W, ∀ a ∈ W, g * a ∈ W)
    (hgmW : gm ⊆ W) (h1gm : (1 : Γ) ∈ gm)
    (hτlc : IsLocallyConstant τ)
    (hactL : ∀ (g : Γ) (x : L), ∃ y : L, y.val.val = act τ g x.val.val)
    (η : Γ → L)
    (hη_cent : ∀ g ∈ W, ∀ x : L, η g * x = x * η g)
    (hη_coc : ∀ g ∈ W, ∀ a ∈ W,
      (η (g * a)).val.val = (η g).val.val * act τ g (η a).val.val)
    (hη_gm : ∀ g ∈ gm, η g = 1)
    (h_inertia : ∀ v, ∀ g ∈ inertia v, g ∈ gm ∧ τ g = 1)
    (h_fr : ∀ v, ∀ g ∈ fr v, ∀ t' t : L,
      t'.val.val = Tmat u ((z v)⁻¹ * z v) → t.val.val = Tmat u (z v) →
      ∃ a : L, ((η g)⁻¹ * t').val.val
        = a.val.val * t.val.val * act τ g a.val.inv) :
    ∃ (t : U → L) (tr : Γ → k),
      (∀ v, (t v).val.val = Tmat u (z v)) ∧
      (∀ a ∈ W, ContinuousOn (fun x => tr (x * a)) gm) ∧
      (∀ v, ∀ g ∈ inertia v, ∀ a ∈ W, tr (g * a) = tr a) ∧
      ∀ m, ∀ y : Fin m → Γ, (∀ i, y i ∈ W) →
        ∃ x : Fin m → L,
          (∀ w : List (Fin m), w.length ≤ n ^ 2 + 2 →
            Matrix.trace ((w.map fun i => (x i).val.val * perm k τ (y i)).prod)
              = tr ((w.map y).prod)) ∧
          ∀ i v, y i ∈ fr v → ∀ f, reg1 τ (y i) f →
            f (fun _ => x i) = f (fun _ => t v) := by
  classical
  choose t0 ht0L ht0 using fun v => hLtor (z v)
  let t : U → L := fun v => ⟨t0 v, ht0L v⟩
  have ht' : ∀ v, (t v).val.val = Tmat u (z v) :=
    fun v => ht0 v
  -- The cocycle `b = η⁻¹`.
  set b : Γ → L := fun g => (η g)⁻¹ with hb_def
  have hb_coc : ∀ g ∈ W, ∀ a ∈ W,
      (b (g * a)).val.val = (b g).val.val * act τ g (b a).val.val := by
    intro g hg a ha
    obtain ⟨y, hy⟩ := hactL g (b a)
    have hcomm : (b g).val.val * act τ g (b a).val.val
        = act τ g (b a).val.val * (b g).val.val := by
      rw [← hy]
      have h1 : η g * y = y * η g := hη_cent g hg y
      have h2 : (η g)⁻¹ * y = y * (η g)⁻¹ := Commute.inv_left h1
      have h3 := congrArg (fun x : L => x.val.val) h2
      simpa [b] using h3
    rw [hcomm]
    -- `(b (g*a)).val.val = act g (b a).val.val * (b g).val.val` by inverting
    -- the cocycle identity for `η`.
    obtain ⟨y', hy'⟩ := hactL g (η a)
    have hunits : (η (g * a)).val = (η g).val * y'.val := by
      apply Units.ext
      rw [Units.val_mul, hη_coc g hg a ha, hy']
    have hval : (b (g * a)).val.val = y'.val.inv * (η g).val.inv := by
      show ((η (g * a))⁻¹).val.val = _
      rw [show ((η (g * a))⁻¹).val = ((η (g * a)).val)⁻¹ from rfl, hunits]
      rfl
    rw [hval]
    have hy'inv : y'.val.inv = act τ g (η a).val.inv := by
      have hunit : y'.val = ⟨act τ g (η a).val.val,
          act τ g (η a).val.inv, by
            rw [← act_mul,
              show (η a).val.val * (η a).val.inv = 1 from (η a).val.mul_inv,
              act_one],
          by rw [← act_mul,
              show (η a).val.inv * (η a).val.val = 1 from (η a).val.inv_mul,
              act_one]⟩ := by
        apply Units.ext
        exact hy'
      rw [hunit]
    rw [hy'inv]
    rfl
  have hb_gm : ∀ g ∈ gm, b g = 1 := by
    intro g hg
    simp [b, hη_gm g hg]
  have h_fr_b : ∀ v, ∀ g ∈ fr v, ∃ a : L,
      (b g).val.val = a.val.val * Tmat u (z v) * act τ g a.val.inv := by
    intro v g hg
    obtain ⟨a, ha⟩ := h_fr v g hg 1 (t v) (by
      show (1 : L).val.val = Tmat u ((z v)⁻¹ * z v)
      rw [Tmat_inv_mul]
      rfl) (ht' v)
    refine ⟨a, ?_⟩
    have h1 : ((η g)⁻¹ * (1 : L)).val.val = (b g).val.val := by simp [b]
    rw [h1] at ha
    rw [ha, ht' v]
  obtain ⟨tr, hcont, hinert, hword⟩ :=
    windows_of_cocycle ht' hWmul hgmW h1gm hτlc b hb_coc hb_gm h_inertia h_fr_b
  exact ⟨t, tr, ht', hcont, hinert, hword⟩

end

end LangNext
