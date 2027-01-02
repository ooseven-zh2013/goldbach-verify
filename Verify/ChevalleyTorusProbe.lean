import Mathlib

namespace ChevalleyProbe

/-- Mirror of the frozen `pair` let-binding. -/
def pair {r : ℕ} (a b : Fin r → ℤ) : ℤ := ∑ i, a i * b i

/-- Mirror of the frozen `ev` let-binding. -/
def ev {r : ℕ} {B : Type} [Field B] (t : Fin r → Bˣ) (x : Fin r → ℤ) : Bˣ :=
  ∏ i, t i ^ x i

/-- Mirror of the frozen `T` let-binding. -/
def T {r : ℕ} {B : Type} [Field B] {s : ℕ} (w : Fin s → (Fin r → ℤ)) (t : Fin r → Bˣ) :
    Matrix (Fin s) (Fin s) B :=
  Matrix.diagonal fun i => (ev t (w i)).val

/-- Mirror of the frozen `coord` let-binding. -/
def coord {B : Type} {s : ℕ} (a b : Matrix (Fin s) (Fin s) B) (i : Bool × Fin s × Fin s) : B :=
  if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2

/-- Mirror of the frozen `pin` let-binding. -/
def pin {r : ℕ} {B : Type} [Field B] {s : ℕ} (H : Subgroup (Matrix (Fin s) (Fin s) B)ˣ)
    (m : Fin s → (Fin r → ℤ)) (a : Fin r → ℤ) (t : Matrix (Fin s) (Fin s) B) : Prop :=
  t ≠ 0 ∧
  (∀ i j, t i j ≠ 0 → m i - m j = a) ∧
  ∀ f : MvPolynomial (Bool × Fin s × Fin s) B,
    (∀ x ∈ H, MvPolynomial.eval (coord x.val x.inv) f = 0) →
    (MvPolynomial.eval₂ (Polynomial.C : B →+* Polynomial B)
      (fun i => Polynomial.C (coord (1 : Matrix (Fin s) (Fin s) B) 1 i) +
        (Polynomial.X : Polynomial B) * Polynomial.C (coord t (-t) i)) f).coeff 1 = 0

/-- Mirror of the frozen `model` let-binding (7 clauses). -/
def model {r : ℕ} {B : Type} [Field B] {s : ℕ}
    (G : Subgroup (Matrix (Fin s) (Fin s) B)ˣ) (w : Fin s → (Fin r → ℤ))
    (D : Finset ((Fin r → ℤ) × (Fin r → ℤ))) : Prop :=
  let van := fun f : MvPolynomial (Bool × Fin s × Fin s) B =>
    ∀ g ∈ G, MvPolynomial.eval (coord g.val g.inv) f = 0
  let root := fun a : Fin r → ℤ => a ≠ 0 ∧ ∃ A, pin G w a A
  (∀ f h, van (f * h) → van f ∨ van h) ∧
  (∀ g : (Matrix (Fin s) (Fin s) B)ˣ,
    (∀ f, van f → MvPolynomial.eval (coord g.val g.inv) f = 0) → g ∈ G) ∧
  (∀ N : Subgroup G, N.Normal → (∀ g ∈ N, (g.val.val - 1) ^ s = 0) → N = ⊥) ∧
  (∀ a : Fin r → ℤ, ∃ e : Fin s → ℤ, ∀ j, a j = ∑ i, e i * w i j) ∧
  (∀ t : Fin r → Bˣ, ∃ g ∈ G, g.val = T w t) ∧
  (∀ g ∈ G, (∀ t : Fin r → Bˣ, Commute g.val (T w t)) → ∃ t, g.val = T w t) ∧
  (∀ a b : Fin r → ℤ, (a, b) ∈ D ↔ (root a ∧ pair a b = 2 ∧
    ∃ g ∈ G, ∀ t : Fin r → Bˣ, g.val * T w t * g.inv =
      T w (fun i => t i / ev t a ^ b i)))

/-- Diagonal matrix unit attached to a torus point. -/
def diagUnit {r : ℕ} {B : Type} [Field B] (d : Fin r → Bˣ) :
    (Matrix (Fin r) (Fin r) B)ˣ where
  val := Matrix.diagonal fun i => (d i).val
  inv := Matrix.diagonal fun i => (d i).inv
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h; simp [Matrix.diagonal_apply, Units.mul_inv]
    · simp [Matrix.diagonal_apply, h, Matrix.one_apply_ne h]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h; simp [Matrix.diagonal_apply, Units.inv_mul]
    · simp [Matrix.diagonal_apply, h, Matrix.one_apply_ne h]

/-- The diagonal torus as a monoid hom. -/
def diagHom {r : ℕ} {B : Type} [Field B] :
    (Fin r → Bˣ) →* (Matrix (Fin r) (Fin r) B)ˣ where
  toFun := diagUnit
  map_one' := by
    apply Units.ext
    ext i j
    by_cases h : i = j
    · subst h; simp [diagUnit, Matrix.diagonal_apply]
    · simp [diagUnit, Matrix.diagonal_apply, h, Matrix.one_apply_ne h]
  map_mul' := by
    intro d e
    apply Units.ext
    ext i j
    by_cases h : i = j
    · subst h
      simp [diagUnit, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Units.val_mul]
    · simp [diagUnit, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, h]

lemma coord_diagUnit {r : ℕ} {B : Type} [Field B] (d : Fin r → Bˣ)
    (v : Bool × Fin r × Fin r) :
    coord (diagUnit d).val (diagUnit d).inv v =
      if v.1 then (if v.2.1 = v.2.2 then (d v.2.1).val else 0)
      else (if v.2.1 = v.2.2 then (d v.2.1).inv else 0) := by
  cases hb : v.1 <;> simp [coord, diagUnit, Matrix.diagonal_apply, hb]

lemma coord_diagHom {r : ℕ} {B : Type} [Field B] (d : Fin r → Bˣ)
    (v : Bool × Fin r × Fin r) :
    coord (diagHom d).val (diagHom d).inv v =
      if v.1 then (if v.2.1 = v.2.2 then (d v.2.1).val else 0)
      else (if v.2.1 = v.2.2 then (d v.2.1).inv else 0) :=
  coord_diagUnit d v

/-- Restriction to the diagonal torus, denominators cleared: every coordinate
polynomial restricts to `(∏ d)^k` times a genuine polynomial in `d`.
This is the L7-style computation the `D = ∅` case needs. -/
lemma exists_restriction {r : ℕ} {B : Type} [Field B]
    (f : MvPolynomial (Bool × Fin r × Fin r) B) :
    ∃ k : ℕ, ∃ P : MvPolynomial (Fin r) B, ∀ d : Fin r → Bˣ,
      MvPolynomial.eval (fun i => (d i).val) P =
        (∏ i, (d i).val) ^ k *
          MvPolynomial.eval (coord (diagUnit d).val (diagUnit d).inv) f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, MvPolynomial.C a, fun d => by simp⟩
  | add f g ihf ihg =>
    obtain ⟨kf, Pf, hf⟩ := ihf
    obtain ⟨kg, Pg, hg⟩ := ihg
    refine ⟨max kf kg,
      (∏ i, MvPolynomial.X i) ^ (max kf kg - kf) * Pf +
        (∏ i, MvPolynomial.X i) ^ (max kf kg - kg) * Pg, fun d => ?_⟩
    have hprod : MvPolynomial.eval (fun i => (d i).val) (∏ i, MvPolynomial.X i) =
        ∏ i, (d i).val := by simp [MvPolynomial.eval_prod]
    simp only [MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_pow, hprod,
      hf d, hg d]
    have h1 : (∏ i, (d i).val) ^ (max kf kg - kf) * (∏ i, (d i).val) ^ kf =
        (∏ i, (d i).val) ^ max kf kg := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_max_left kf kg)]
    have h2 : (∏ i, (d i).val) ^ (max kf kg - kg) * (∏ i, (d i).val) ^ kg =
        (∏ i, (d i).val) ^ max kf kg := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_max_right kf kg)]
    set F := MvPolynomial.eval (coord (diagUnit d).val (diagUnit d).inv) f with hF
    set Gv := MvPolynomial.eval (coord (diagUnit d).val (diagUnit d).inv) g with hGv
    linear_combination F * h1 + Gv * h2
  | mul_X f v ih =>
    obtain ⟨k, P, h⟩ := ih
    obtain ⟨b, i, j⟩ := v
    by_cases hij : i = j
    · subst hij
      cases b
      · refine ⟨k + 1, P * ∏ t ∈ Finset.univ.erase i, MvPolynomial.X t, fun d => ?_⟩
        have hprod : (d i).val * ∏ t ∈ Finset.univ.erase i, (d t).val = ∏ t, (d t).val :=
          Finset.mul_prod_erase Finset.univ (fun t => (d t).val) (Finset.mem_univ i)
        have hdi : (d i).val ≠ 0 := Units.ne_zero _
        simp only [MvPolynomial.eval_mul, MvPolynomial.eval_prod, MvPolynomial.eval_X, h d,
          coord_diagUnit]
        simp only [Bool.false_eq_true, ite_false, ite_true]
        have hinv : (∏ t, (d t).val) * (d i).inv =
            ∏ t ∈ Finset.univ.erase i, (d t).val := by
          rw [← hprod]
          calc ((d i).val * ∏ t ∈ Finset.univ.erase i, (d t).val) * (d i).inv
              = (∏ t ∈ Finset.univ.erase i, (d t).val) * ((d i).val * (d i).inv) := by ring
            _ = ∏ t ∈ Finset.univ.erase i, (d t).val := by
                rw [(d i).val_inv, mul_one]
        rw [pow_succ]
        linear_combination (-((∏ t, (d t).val) ^ k *
          MvPolynomial.eval (coord (diagUnit d).val (diagUnit d).inv) f)) * hinv
      · refine ⟨k, P * MvPolynomial.X i, fun d => ?_⟩
        simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X, h d, coord_diagUnit]
        simp only [ite_true]
        ring
    · refine ⟨0, 0, fun d => ?_⟩
      have hz : MvPolynomial.eval (fun i => (d i).val)
          (0 : MvPolynomial (Fin r) B) = 0 := by simp
      simp only [hz, pow_zero, one_mul, MvPolynomial.eval_mul,
        MvPolynomial.eval_X, coord_diagUnit, hij, ite_false]
      cases b <;> simp

/-- Clause 1 (vanishing ideal is prime) for the diagonal torus. -/
lemma van_prime {r : ℕ} {B : Type} [Field B] [Infinite B]
    (f h : MvPolynomial (Bool × Fin r × Fin r) B)
    (hfh : ∀ g ∈ diagHom.range,
      MvPolynomial.eval (coord g.val g.inv) (f * h) = 0) :
    (∀ g ∈ diagHom.range, MvPolynomial.eval (coord g.val g.inv) f = 0) ∨
    (∀ g ∈ diagHom.range, MvPolynomial.eval (coord g.val g.inv) h = 0) := by
  by_cases hf : ∀ g ∈ diagHom.range, MvPolynomial.eval (coord g.val g.inv) f = 0
  · exact Or.inl hf
  right
  by_contra hh
  obtain ⟨kf, Pf, hPf⟩ := exists_restriction f
  obtain ⟨kh, Ph, hPh⟩ := exists_restriction h
  have hPf0 : Pf ≠ 0 := by
    intro h0
    apply hf
    intro g hg
    obtain ⟨d, rfl⟩ := hg
    have := hPf d
    rw [h0] at this
    replace this : (0 : B) = (∏ i, (d i).val) ^ kf *
        MvPolynomial.eval (coord (diagUnit d).val (diagUnit d).inv) f := by
      simpa using this
    have hprod : (∏ i, (d i).val) ^ kf ≠ 0 :=
      pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => Units.ne_zero _)
    exact (mul_eq_zero.mp this.symm).resolve_left hprod
  have hPh0 : Ph ≠ 0 := by
    intro h0
    apply hh
    intro g hg
    obtain ⟨d, rfl⟩ := hg
    have := hPh d
    rw [h0] at this
    replace this : (0 : B) = (∏ i, (d i).val) ^ kh *
        MvPolynomial.eval (coord (diagUnit d).val (diagUnit d).inv) h := by
      simpa using this
    have hprod : (∏ i, (d i).val) ^ kh ≠ 0 :=
      pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => Units.ne_zero _)
    exact (mul_eq_zero.mp this.symm).resolve_left hprod
  have hne : Pf * Ph * (∏ i, MvPolynomial.X i) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hPf0 hPh0)
      (Finset.prod_ne_zero_iff.mpr fun i _ => MvPolynomial.X_ne_zero i)
  obtain ⟨x, hx⟩ : ∃ x : Fin r → B,
      MvPolynomial.eval x (Pf * Ph * (∏ i, MvPolynomial.X i)) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hne (MvPolynomial.funext fun x => by simpa using hcon x)
  simp only [MvPolynomial.eval_mul, MvPolynomial.eval_prod, MvPolynomial.eval_X] at hx
  have hxPf : MvPolynomial.eval x Pf ≠ 0 := fun h0 => hx (by rw [h0]; simp)
  have hxPh : MvPolynomial.eval x Ph ≠ 0 := fun h0 => hx (by rw [h0]; simp)
  have hxi : ∀ i, x i ≠ 0 := by
    intro i hi
    apply hx
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi]; simp
  set d : Fin r → Bˣ := fun i => Units.mk0 (x i) (hxi i) with hd
  have hdval : (fun i => (d i).val) = x := funext fun i => rfl
  have hfev : MvPolynomial.eval (coord (diagUnit d).val (diagUnit d).inv) f ≠ 0 := by
    intro h0
    apply hxPf
    have := hPf d
    rw [hdval, h0, mul_zero] at this
    exact this
  have hhev : MvPolynomial.eval (coord (diagUnit d).val (diagUnit d).inv) h ≠ 0 := by
    intro h0
    apply hxPh
    have := hPh d
    rw [hdval, h0, mul_zero] at this
    exact this
  have hmem : diagUnit d ∈ diagHom.range := ⟨d, rfl⟩
  have := hfh (diagUnit d) hmem
  rw [MvPolynomial.eval_mul] at this
  exact (mul_ne_zero hfev hhev) this

/-- A unit whose value is diagonal lies in the diagonal torus. -/
lemma mem_diagHom_range_of_diagonal {r : ℕ} {B : Type} [Field B]
    (g : (Matrix (Fin r) (Fin r) B)ˣ)
    (hg : ∀ i j, i ≠ j → g.val i j = 0) : g ∈ diagHom.range := by
  have hdiag : ∀ i, g.val i i ≠ 0 := by
    intro i hi
    have h1 : (g.val * g.inv) i i = 1 := by
      have := congrFun (congrFun g.val_inv i) i
      simpa [Matrix.one_apply_eq] using this
    rw [Matrix.mul_apply] at h1
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [hg i k (Ne.symm hk)]; simp)
      (fun h => absurd (Finset.mem_univ i) h)] at h1
    rw [hi, zero_mul] at h1
    exact one_ne_zero h1.symm
  refine ⟨fun i => Units.mk0 (g.val i i) (hdiag i), ?_⟩
  apply Units.ext
  ext i j
  by_cases h : i = j
  · subst h; simp [diagHom, diagUnit, Matrix.diagonal_apply]
  · simp [diagHom, diagUnit, Matrix.diagonal_apply, h, hg i j h]

/-- The `D = ∅` pure-torus model, positive rank. -/
theorem torus_model_pos {r : ℕ} (hr : 0 < r) (B : Type) [Field B] [IsAlgClosed B] :
    ∃ (w : Fin r → (Fin r → ℤ)) (G : Subgroup (Matrix (Fin r) (Fin r) B)ˣ)
      (S : Finset (MvPolynomial (Bool × Fin r × Fin r) ℤ)),
      model G w ∅ ∧ ∀ g : (Matrix (Fin r) (Fin r) B)ˣ,
        (g ∈ G ↔ ∀ f ∈ S,
          MvPolynomial.eval₂ (Int.castRingHom B) (coord g.val g.inv) f = 0) := by
  classical
  letI := Classical.decEq (MvPolynomial (Bool × Fin r × Fin r) ℤ)
  refine ⟨fun i => Pi.single i 1, diagHom.range,
    (Finset.univ.filter fun p : Fin r × Fin r => p.1 ≠ p.2).image
      (fun p => MvPolynomial.X (true, p.1, p.2)), ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro f h hfh
      exact van_prime f h hfh
    · intro g hg
      apply mem_diagHom_range_of_diagonal
      intro i j hij
      have hvan : ∀ x ∈ (diagHom (r := r) (B := B)).range,
          MvPolynomial.eval (coord x.val x.inv)
            (MvPolynomial.X (true, i, j) : MvPolynomial (Bool × Fin r × Fin r) B) = 0 := by
        intro x hx
        obtain ⟨d, rfl⟩ := hx
        simp only [MvPolynomial.eval_X, coord_diagHom, hij, ite_false, ite_true]
      have := hg _ hvan
      simpa [coord] using this
    · intro N _ hN
      rw [Subgroup.eq_bot_iff_forall]
      intro g hg
      obtain ⟨d, hd⟩ := g.property
      have hpow := hN g hg
      -- g.val.val = diagUnit d value; diagonal entries of the power vanish
      have hval : g.val.val = Matrix.diagonal fun i => (d i).val := by
        rw [← hd]; rfl
      apply Subtype.ext
      apply Units.ext
      ext i j
      by_cases h : i = j
      · subst h
        have hentry := congrFun (congrFun hpow i) i
        rw [hval] at hentry
        have hsub : (Matrix.diagonal (fun i => (d i).val) - 1) =
            Matrix.diagonal (fun i => (d i).val - 1) := by
          ext a b
          by_cases hab : a = b
          · subst hab; simp [Matrix.diagonal_apply, Matrix.sub_apply, Matrix.one_apply_eq]
          · simp [Matrix.diagonal_apply, hab, Matrix.sub_apply, Matrix.one_apply_ne hab]
        rw [hsub, Matrix.diagonal_pow] at hentry
        simp only [Matrix.diagonal_apply, ite_true, Matrix.zero_apply, Pi.pow_apply] at hentry
        have : (d i).val - 1 = 0 :=
          pow_eq_zero_iff (Nat.pos_iff_ne_zero.mp hr) |>.mp hentry
        have hd1 : (d i).val = 1 := by linear_combination this
        simp [hval, Matrix.diagonal_apply, hd1]
      · simp [hval, Matrix.diagonal_apply, h, Matrix.one_apply_ne h]
    · intro a
      refine ⟨a, fun j => ?_⟩
      have hsum : (∑ i, a i * (Pi.single i (1 : ℤ) : Fin r → ℤ) j) = a j := by
        rw [Finset.sum_eq_single j]
        · simp [Pi.single_apply]
        · intro i _ hij
          simp [Pi.single_apply, Ne.symm hij]
        · simp
      exact hsum.symm
    · intro t
      refine ⟨diagUnit t, ⟨t, rfl⟩, ?_⟩
      ext i j
      by_cases h : i = j
      · subst h
        simp [diagUnit, T, Matrix.diagonal_apply, ev, Pi.single_apply,
          Finset.prod_ite_eq, Finset.mem_univ]
      · simp [diagUnit, T, Matrix.diagonal_apply, h]
    · intro g hg _
      obtain ⟨d, rfl⟩ := hg
      refine ⟨d, ?_⟩
      ext i j
      by_cases h : i = j
      · subst h
        simp [diagHom, diagUnit, T, Matrix.diagonal_apply, ev, Pi.single_apply,
          Finset.prod_ite_eq, Finset.mem_univ]
      · simp [diagHom, diagUnit, T, Matrix.diagonal_apply, h]
    · intro a b
      simp only [Finset.notMem_empty, false_iff]
      rintro ⟨⟨ha, A, hAne, hAsupp, hAcoeff⟩, -, -⟩
      -- off-diagonal entries of A vanish via the pin coefficient condition
      have hoff : ∀ i j, i ≠ j → A i j = 0 := by
        intro i j hij
        have hvan : ∀ x ∈ (diagHom (r := r) (B := B)).range,
            MvPolynomial.eval (coord x.val x.inv)
              (MvPolynomial.X (true, i, j) : MvPolynomial (Bool × Fin r × Fin r) B) = 0 := by
          intro x hx
          obtain ⟨d, rfl⟩ := hx
          simp only [MvPolynomial.eval_X, coord_diagHom, hij, ite_false, ite_true]
        have hcoeff := hAcoeff _ hvan
        simp only [MvPolynomial.eval₂_X] at hcoeff
        have hcoord1 : coord (1 : Matrix (Fin r) (Fin r) B) 1 (true, i, j) = 0 := by
          simp [coord, Matrix.one_apply_ne hij]
        have hcoordA : coord A (-A) (true, i, j) = A i j := by simp [coord]
        rw [hcoord1, hcoordA] at hcoeff
        simpa using hcoeff
      obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        exact hAne (Matrix.ext hcon)
      have hijeq : i = j := by
        by_contra hne
        exact hij (hoff i j hne)
      subst hijeq
      have := hAsupp i i hij
      simp at this
      exact ha this.symm
  · intro g
    constructor
    · intro hg f hf
      obtain ⟨d, rfl⟩ := hg
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := hf
      simp only [MvPolynomial.eval₂_X, coord_diagHom, hij, ite_false, ite_true]
    · intro hg
      apply mem_diagHom_range_of_diagonal
      intro i j hij
      have hmem : (MvPolynomial.X (true, i, j) :
            MvPolynomial (Bool × Fin r × Fin r) ℤ) ∈
          (Finset.univ.filter fun p : Fin r × Fin r => p.1 ≠ p.2).image
            (fun p => (MvPolynomial.X (true, p.1, p.2) :
              MvPolynomial (Bool × Fin r × Fin r) ℤ)) := by
        apply Finset.mem_image.mpr
        exact ⟨(i, j), by simp [hij], rfl⟩
      have := hg _ hmem
      simpa [MvPolynomial.eval₂_X, coord] using this

/-- The `D = ∅` pure-torus model, rank zero. -/
theorem torus_model_zero (B : Type) [Field B] [IsAlgClosed B] :
    ∃ (w : Fin 1 → (Fin 0 → ℤ)) (G : Subgroup (Matrix (Fin 1) (Fin 1) B)ˣ)
      (S : Finset (MvPolynomial (Bool × Fin 1 × Fin 1) ℤ)),
      model G w ∅ ∧ ∀ g : (Matrix (Fin 1) (Fin 1) B)ˣ,
        (g ∈ G ↔ ∀ f ∈ S,
          MvPolynomial.eval₂ (Int.castRingHom B) (coord g.val g.inv) f = 0) := by
  refine ⟨fun _ => 0, ⊥, {MvPolynomial.X (true, 0, 0) - 1}, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro f h hfh
      have h1 : MvPolynomial.eval (coord (1 : (Matrix (Fin 1) (Fin 1) B)ˣ).val
          (1 : (Matrix (Fin 1) (Fin 1) B)ˣ).inv) (f * h) = 0 :=
        hfh 1 (Subgroup.mem_bot.mpr rfl)
      rw [MvPolynomial.eval_mul] at h1
      rcases mul_eq_zero.mp h1 with h0 | h0
      · left
        intro g hg
        rw [Subgroup.mem_bot] at hg
        rw [hg]; exact h0
      · right
        intro g hg
        rw [Subgroup.mem_bot] at hg
        rw [hg]; exact h0
    · intro g hg
      have hvan : ∀ x ∈ (⊥ : Subgroup (Matrix (Fin 1) (Fin 1) B)ˣ),
          MvPolynomial.eval (coord x.val x.inv) (MvPolynomial.X (true, 0, 0) - 1) = 0 := by
        intro x hx
        rw [Subgroup.mem_bot] at hx
        rw [hx]
        simp [coord]
      have := hg _ hvan
      simp only [MvPolynomial.eval_sub, MvPolynomial.eval_X] at this
      replace this : coord g.val g.inv (true, 0, 0) = 1 := by
        have h1 : MvPolynomial.eval (coord g.val g.inv)
            (1 : MvPolynomial (Bool × Fin 1 × Fin 1) B) = 1 := by simp
        rw [h1, sub_eq_zero] at this
        exact this
      rw [Subgroup.mem_bot]
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j
      simpa [coord] using this
    · intro N _ _
      rw [Subgroup.eq_bot_iff_forall]
      intro g _
      apply Subtype.ext
      exact Subgroup.mem_bot.mp g.property
    · intro a
      exact ⟨0, fun j => j.elim0⟩
    · intro t
      refine ⟨1, Subgroup.mem_bot.mpr rfl, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j
      simp [T, ev, Matrix.diagonal_apply]
    · intro g hg _
      rw [Subgroup.mem_bot] at hg
      refine ⟨fun j => j.elim0, ?_⟩
      rw [hg]
      ext i j
      fin_cases i <;> fin_cases j
      simp [T, ev, Matrix.diagonal_apply]
    · intro a b
      simp only [Finset.notMem_empty, false_iff]
      rintro ⟨⟨ha, A, hAne, hAsupp, -⟩, -, -⟩
      obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        exact hAne (Matrix.ext hcon)
      exact ha (funext fun j => j.elim0)
  · intro g
    constructor
    · intro hg f hf
      rw [Subgroup.mem_bot] at hg
      simp only [Finset.mem_singleton] at hf
      rw [hg, hf]
      simp [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, coord]
    · intro hg
      have hmem : MvPolynomial.X (true, 0, 0) - 1 ∈
          ({MvPolynomial.X (true, 0, 0) - 1} :
            Finset (MvPolynomial (Bool × Fin 1 × Fin 1) ℤ)) :=
        Finset.mem_singleton_self _
      have := hg _ hmem
      simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_one,
        Int.cast_one, sub_eq_zero] at this
      rw [Subgroup.mem_bot]
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j
      simpa [coord] using this

/-- `D = ∅` subcase of the Chevalley central-quotient reduction conclusion,
in the mirrored definitions. -/
theorem torus_model (r : ℕ) (B : Type) [Field B] [IsAlgClosed B] :
    ∃ n : ℕ, ∃ (w : Fin n → (Fin r → ℤ)) (G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ)
      (S : Finset (MvPolynomial (Bool × Fin n × Fin n) ℤ)),
      0 < n ∧ model G w ∅ ∧ ∀ g : (Matrix (Fin n) (Fin n) B)ˣ,
        (g ∈ G ↔ ∀ f ∈ S,
          MvPolynomial.eval₂ (Int.castRingHom B) (coord g.val g.inv) f = 0) := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    obtain ⟨w, G, S, hmodel, hS⟩ := torus_model_zero B
    exact ⟨1, w, G, S, one_pos, hmodel, hS⟩
  · obtain ⟨w, G, S, hmodel, hS⟩ := torus_model_pos hr B
    exact ⟨r, w, G, S, hr, hmodel, hS⟩


/-- The same `D = ∅` subcase stated with the frozen let-bound definitions
verbatim (conclusion half of the task statement, `D := ∅`, root axioms
dropped).  Proof by definitional unfolding to `torus_model`: this checks
that the mirrored `model`/`pin`/`coord`/`ev`/`T`/`pair` definitions above
really are the frozen ones. -/
theorem torus_model_frozen :
∀ (r:ℕ) (B:Type) [Field B] [IsAlgClosed B],
(∀ x:B, IsIntegral (⊥ : Subfield B) x) →
let J:=Fin r
let X:=J→ ℤ
let pair:=fun a b:X=>∑ i,a i * b i
∃ n:ℕ,
let M:=fun (R:Type) (s:ℕ)=>Matrix (Fin s) (Fin s) R
let Z:=fun s:ℕ=>Bool × Fin s × Fin s
let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i ^ x i
let T:=fun {R:Type} [Field R] {s:ℕ} (w:Fin s→ X) (t:J→ Rˣ) =>
  Matrix.diagonal fun i=>(ev t (w i)).val
let coord:=fun {R:Type} {s:ℕ} (a b:M R s) (i:Z s) =>
  if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
let pin:=fun {R:Type} [Field R] {s:ℕ} (H:Subgroup (M R s)ˣ) (m:Fin s→ X) a (t:M R s)=>t≠0 ∧
  (∀ i j,t i j≠0→ m i - m j=a) ∧
  ∀ f:MvPolynomial (Z s) R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0) →
    (MvPolynomial.eval₂ (Polynomial.C:R →+* Polynomial R)
      (fun i=>Polynomial.C (coord (1:M R s) 1 i) +
      (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
let model:=fun {R:Type} [Field R] {s:ℕ} (G:Subgroup (M R s)ˣ)
    (w:Fin s→ X) (D:Finset (X × X)) =>
  let van:=fun f:MvPolynomial (Z s) R =>
    ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
  let root:=fun a:X=>a≠0∧∃ A,pin G w a A
  (∀ f h,van (f*h)→ van f∨van h) ∧
  (∀ g:(M R s)ˣ,(∀ f,van f→ MvPolynomial.eval (coord g.val g.inv) f=0)→ g∈G) ∧
  (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^s=0)→ N=⊥) ∧
  (∀ a:X,∃ e:Fin s→ ℤ,∀ j,a j=∑ i,e i * w i j) ∧
  (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t) ∧
  (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t) ∧
  (∀ a b:X,(a,b)∈D↔(root a∧pair a b=2 ∧
    ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv =
      T w (fun i=>t i / ev t a ^ b i)))
∃ (w:Fin n→ X) (G:Subgroup (M B n)ˣ) (S:Finset (MvPolynomial (Z n) ℤ)),
0 < n ∧ model G w ∅ ∧ ∀ g:(M B n)ˣ,
  (g∈G ↔ ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom B) (coord g.val g.inv) f=0) := by
  intro r B _ _ _
  exact torus_model r B

end ChevalleyProbe
