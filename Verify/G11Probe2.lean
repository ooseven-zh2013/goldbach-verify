import Mathlib

-- hfactor with DecidableEq binder
example {S : Type} [Fintype S] [DecidableEq S] {Q : S → Type}
    [∀ s, Fintype (Q s)] (F : ∀ s, Q s → ℚ) :
    (∑ φ : ∀ s, Q s, ∏ s, F s (φ s)) = ∏ s, ∑ q, F s q := by
  rw [Finset.prod_sum]
  apply Finset.sum_bij (fun φ _ => φ)
  · intro φ _
    simp [Finset.mem_pi]
  · intro φ _ ψ _ h
    exact h
  · intro φ _
    exact ⟨φ, Finset.mem_univ φ, rfl⟩
  · intro φ _
    rfl

-- Equiv.sum_comp with letI DecidableEq
example {Y S : Type} [Fintype Y] [Fintype S] [DecidableEq S] {Q : S → Type}
    [∀ s, Fintype (Q s)] (e : Y ≃ ∀ s, Q s) (F : ∀ s, Q s → ℚ) :
    (∑ y, ∏ s, F s (e y s)) =
      ∑ φ : ∀ s, Q s, ∏ s, F s (φ s) := by
  letI : DecidableEq S := Classical.decEq S
  exact Equiv.sum_comp e (fun φ => ∏ s, F s (φ s))

-- div_le_div_left signature
example {n c C2 : ℕ} (hc : 0 < c) (h : 2 * c ≤ C2) :
    n / C2 ≤ n / (2 * c) :=
  Nat.div_le_div_left h (by omega : 0 < 2 * c)

-- pow / mul monotonicity names
example {a b n : ℕ} (h : a ≤ b) : a ^ n ≤ b ^ n :=
  Nat.pow_le_pow_left h n

example {a b k : ℕ} (h : a ≤ b) : a * k ≤ b * k :=
  Nat.mul_le_mul_right k h

-- single_le_sum
example {S : Type} [Fintype S] (f : S → ℕ) (s : S) :
    f s ≤ ∑ t, f t :=
  Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ s)

-- classical DecidableRel
example {Y : Type} (r : Y → Y → Prop) : True := by
  classical
  have : DecidableRel r := inferInstance
  trivial

-- Pi.fintype term
example {Y : Type} [Fintype Y] (n : ℕ) : Fintype (Fin n → Y) :=
  Pi.fintype

-- sum_prod_type symm
example {I J : Type} [Fintype I] [Fintype J] (z : I → ℚ) (w : J → ℚ) :
    (∑ i, ∑ j, z i * w j) = ∑ t : I × J, z t.1 * w t.2 :=
  (Fintype.sum_prod_type (fun t : I × J => z t.1 * w t.2)).symm

-- sum_mul_sum
example {I J : Type} [Fintype I] [Fintype J] (z : I → ℚ) (w : J → ℚ) :
    (∑ i, z i) * (∑ j, w j) = ∑ i, ∑ j, z i * w j :=
  Finset.sum_mul_sum

-- denominator calc (hsmall_sum second part)
example {ι : Type} [Fintype ι] (K q : ℕ) (w : ι → ℚ)
    (hw : ∀ i, ∃ a : ℤ, w i * (2 : ℚ) ^ K = a) :
    ∃ a : ℤ, (∑ i, w i) * (2 : ℚ) ^ (K + q) = a := by
  choose a ha using hw
  refine ⟨(∑ i, a i) * 2 ^ q, ?_⟩
  calc (∑ i, w i) * (2 : ℚ) ^ (K + q)
      = ∑ i, (w i * (2 : ℚ) ^ K) * (2 : ℚ) ^ q := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by
          rw [pow_add]; ring
    _ = ∑ i, (a i : ℚ) * (2 : ℚ) ^ q :=
        Finset.sum_congr rfl fun i _ => by rw [ha i]
    _ = (((∑ i, a i) * 2 ^ q : ℤ) : ℚ) := by
        push_cast
        rw [Finset.sum_mul]

-- quotient pow equiv abstract
example {Y : Type} [Fintype Y] (r : Y → Y → Prop) (hr : Equivalence r)
    [DecidableRel r] (n : ℕ)
    [DecidableRel (fun a b : Fin n → Y => ∀ i, r (a i) (b i))] :
    Fintype.card (Quotient ⟨fun a b : Fin n → Y => ∀ i, r (a i) (b i),
      ⟨fun a i => hr.refl (a i), fun h i => hr.symm (h i),
        fun h k i => hr.trans (h i) (k i)⟩⟩) ≤
      2 ^ (n * Fintype.card (Quotient ⟨r, hr⟩)) := by
  have hout : ∀ (y : Y),
      r (Quotient.out (⟦y⟧ : Quotient ⟨r, hr⟩)) y :=
    fun y => Quotient.eq.mp (Quotient.out_eq _)
  have e : Quotient ⟨fun a b : Fin n → Y => ∀ i, r (a i) (b i),
        ⟨fun a i => hr.refl (a i), fun h i => hr.symm (h i),
          fun h k i => hr.trans (h i) (k i)⟩⟩ ≃
      (Fin n → Quotient ⟨r, hr⟩) := {
    toFun := Quotient.lift (fun a i => ⟦a i⟧) (by
      intro a a' h
      funext i
      exact Quotient.eq.mpr (h i))
    invFun := fun φ => ⟦fun i => (φ i).out⟧
    left_inv := by
      intro a
      refine Quotient.inductionOn a fun a => ?_
      apply Quotient.eq.mpr
      intro i
      exact hout (a i)
    right_inv := by
      intro φ
      funext i
      exact Quotient.out_eq (φ i) }
  calc Fintype.card (Quotient ⟨fun a b : Fin n → Y => ∀ i, r (a i) (b i),
          ⟨fun a i => hr.refl (a i), fun h i => hr.symm (h i),
            fun h k i => hr.trans (h i) (k i)⟩⟩)
      = Fintype.card (Fin n → Quotient ⟨r, hr⟩) :=
        Fintype.card_congr e
    _ = (Fintype.card (Quotient ⟨r, hr⟩)) ^ n := by
        rw [Fintype.card_pi]
        simp [Finset.prod_const, Finset.card_univ]
    _ ≤ (2 ^ Fintype.card (Quotient ⟨r, hr⟩)) ^ n :=
        Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
    _ = 2 ^ (n * Fintype.card (Quotient ⟨r, hr⟩)) := by
        rw [← pow_mul, Nat.mul_comm]
