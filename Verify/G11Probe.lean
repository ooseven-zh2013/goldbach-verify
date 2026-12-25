import Mathlib

-- Probe 1: Quotient fintype instance + card
example {Y : Type} [Fintype Y] (r : Y → Y → Prop) (hr : Equivalence r)
    [DecidableRel r] : Fintype (Quotient ⟨r, hr⟩) := inferInstance

example {Y : Type} [Fintype Y] (r : Y → Y → Prop) (hr : Equivalence r)
    [DecidableRel r] : ℕ := Fintype.card (Quotient ⟨r, hr⟩)

-- Probe 2: factorization sum over pi type
example {S : Type} [Fintype S] {Q : S → Type} [∀ s, Fintype (Q s)]
    (F : ∀ s, Q s → ℚ) :
    (∑ φ : ∀ s, Q s, ∏ s, F s (φ s)) = ∏ s, ∑ q, F s q := by
  classical
  rw [Finset.prod_sum]
  apply Finset.sum_bij (fun φ _ => φ)
  · intro φ _
    simp [Finset.mem_pi]
  · intro φ _ ψ _ h
    exact h
  · intro φ hφ
    exact ⟨φ, Finset.mem_univ φ, rfl⟩
  · intro φ _
    rfl

-- Probe 3: Equiv.sum_comp direction
example {Y S : Type} [Fintype Y] [Fintype S] {Q : S → Type}
    [∀ s, Fintype (Q s)] (e : Y ≃ ∀ s, Q s) (F : ∀ s, Q s → ℚ) :
    (∑ y, ∏ s, F s (e y s)) = ∑ φ : ∀ s, Q s, ∏ s, F s (φ s) := by
  classical
  exact Equiv.sum_comp e (fun φ => ∏ s, F s (φ s))

-- Probe 4: Quotient out / eq lemmas
example {Y : Type} (r : Y → Y → Prop) (hr : Equivalence r) (y : Y) :
    r (Quotient.out (⟦y⟧ : Quotient ⟨r, hr⟩)) y := by
  have h : (⟦Quotient.out (⟦y⟧ : Quotient ⟨r, hr⟩)⟧ :
      Quotient ⟨r, hr⟩) = ⟦y⟧ := Quotient.out_eq _
  exact Quotient.eq.mp h

example {Y : Type} (r : Y → Y → Prop) (hr : Equivalence r) (y y' : Y)
    (h : r y y') : (⟦y⟧ : Quotient ⟨r, hr⟩) = ⟦y'⟧ :=
  Quotient.eq.mpr h

-- Probe 5: card of pi quotient equiv target
example {Y : Type} [Fintype Y] (r : Y → Y → Prop) (hr : Equivalence r)
    [DecidableRel r] (n : ℕ) :
    Fintype.card (Fin n → Quotient ⟨r, hr⟩) =
      (Fintype.card (Quotient ⟨r, hr⟩)) ^ n := by
  rw [Fintype.card_pi]
  simp [Finset.prod_const, Finset.card_univ]

-- Probe 6: div lemmas
example {n c C2 : ℕ} (hc : 0 < c) (h : 2 * c ≤ C2) :
    n / C2 ≤ n / (2 * c) := Nat.div_le_div_left h n

example {n c a : ℕ} (hc : 0 < c) (h : a * c ≤ n) : a ≤ n / c :=
  (Nat.le_div_iff_mul_le hc).mpr h

example (n c : ℕ) : n / c * c ≤ n := Nat.div_mul_le_self n c

-- Probe 7: abs sum bound
example {ι : Type} [Fintype ι] (w : ι → ℚ) :
    |∑ i, w i| ≤ ∑ i, |w i| := Finset.abs_sum_le_sum_abs w Finset.univ

-- Probe 8: finprod over fintype
example {S : Type} [Fintype S] (f : S → ℚ) : ∏ᶠ s, f s = ∏ s, f s :=
  finprod_eq_prod_of_fintype f

-- Probe 9: eventually combine
example {p q : ℕ → Prop} (hp : ∀ᶠ n : ℕ in Filter.atTop, p n)
    (hq : ∀ᶠ n : ℕ in Filter.atTop, q n) :
    ∀ᶠ n : ℕ in Filter.atTop, p n ∧ q n ∧ 1 ≤ n :=
  (hp.and (hq.and (Filter.eventually_ge_atTop 1))).mono
    fun n h => ⟨h.1, h.2.1, h.2.2⟩
