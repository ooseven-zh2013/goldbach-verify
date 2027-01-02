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

-- Name / instance checks for the formalization route.
example (B : Type) [Field B] [IsAlgClosed B] : Infinite B := inferInstance
#check @MvPolynomial.induction_on
#check @Matrix.diagonal_apply
#check @Matrix.diagonal_mul_diagonal
#check @Matrix.diagonal_one
#check @Matrix.diagonal_pow
#check @MvPolynomial.eval_prod
#check @MvPolynomial.eval_X
#check @Subgroup.eq_bot_iff_forall
#check @Finset.mul_prod_erase
#check @Pi.single_apply
example (B : Type) [Field B] (c d : B) :
    (Polynomial.C c + Polynomial.X * Polynomial.C d).coeff 1 = d := by simp
example (r : ℕ) (B : Type) [Field B] (t : Fin r → Bˣ) (i : Fin r) :
    ev t (Pi.single i 1) = t i := by
  simp [ev, Pi.single_apply, Finset.prod_ite_eq, Finset.mem_univ]

end ChevalleyProbe
