import Mathlib


theorem Conjectures.MolsTen.ProphetThresholdCertificate : ∀ (n : ℕ) (p x : Fin n → ℝ) (t : ℝ), 0 ≤ t → (∀ i, 0 ≤ p i) → ∑ i, p i ≤ 1 → ∑ i, p i * x i ≤ t + ∑ i, p i * max (x i - t) 0 := by
  intro n p x t ht hp hpsum
  have hterm : ∀ i, p i * x i ≤ p i * t + p i * max (x i - t) 0 := by
    intro i
    have hx : x i ≤ t + max (x i - t) 0 := by
      have h := le_max_left (x i - t) (0 : ℝ)
      linarith
    have h := mul_le_mul_of_nonneg_left hx (hp i)
    have heq : p i * (t + max (x i - t) 0) = p i * t + p i * max (x i - t) 0 := by ring
    rwa [heq] at h
  calc ∑ i, p i * x i
      ≤ ∑ i, (p i * t + p i * max (x i - t) 0) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = (∑ i, p i) * t + ∑ i, p i * max (x i - t) 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ t + ∑ i, p i * max (x i - t) 0 := by
        have h : (∑ i, p i) * t ≤ 1 * t :=
          mul_le_mul_of_nonneg_right hpsum ht
        linarith


theorem Conjectures.MolsTen.FarkasCertificateInequality : ∀ (m n : ℕ) (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ), (∀ j, 0 ≤ x j) → (∀ i, ∑ j, A i j * x j = b i) → (∀ j, 0 ≤ ∑ i, y i * A i j) → 0 ≤ ∑ i, y i * b i := by
  intro m n A b x y hx hAx hyA
  have heq : ∑ i, y i * b i = ∑ j, x j * (∑ i, y i * A i j) := by
    calc ∑ i, y i * b i = ∑ i, ∑ j, y i * (A i j * x j) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← hAx i, Finset.mul_sum]
      _ = ∑ j, x j * (∑ i, y i * A i j) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
  rw [heq]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hx j) (hyA j)


theorem Conjectures.MolsTen.EntropyChainRuleIdentity : ∀ (m n : ℕ) (p : Fin m → Fin n → ℝ), (∀ i j, 0 < p i j) → ∑ i, ∑ j, p i j = 1 → -(∑ i, ∑ j, p i j * Real.log (p i j)) = (-(∑ i, (∑ j, p i j) * Real.log (∑ j, p i j))) + -(∑ i, ∑ j, p i j * Real.log (p i j / ∑ k, p i k)) := by
  intro m n p hp hsum
  have hmarg : ∀ i, 0 < ∑ j, p i j := by
    intro i
    apply Finset.sum_pos
    · intro j _
      exact hp i j
    · by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h] at hsum
      simp at hsum
  have hterm : ∀ i j, p i j * Real.log (p i j / ∑ k, p i k)
      = p i j * Real.log (p i j) - p i j * Real.log (∑ k, p i k) := by
    intro i j
    rw [Real.log_div (hp i j).ne' (hmarg i).ne']
    ring
  have hcond : ∑ i, ∑ j, p i j * Real.log (p i j / ∑ k, p i k)
      = (∑ i, ∑ j, p i j * Real.log (p i j))
        - ∑ i, (∑ j, p i j) * Real.log (∑ j, p i j) := by
    calc ∑ i, ∑ j, p i j * Real.log (p i j / ∑ k, p i k)
        = ∑ i, ∑ j, (p i j * Real.log (p i j)
            - p i j * Real.log (∑ k, p i k)) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          exact hterm i j
      _ = (∑ i, ∑ j, p i j * Real.log (p i j))
          - ∑ i, ∑ j, p i j * Real.log (∑ k, p i k) := by
          simp only [Finset.sum_sub_distrib]
      _ = (∑ i, ∑ j, p i j * Real.log (p i j))
          - ∑ i, (∑ j, p i j) * Real.log (∑ j, p i j) := by
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_mul]
  rw [hcond]
  ring


theorem Conjectures.MolsTen.ErdosSzekeresPigeonholeCore : ∀ (n r s : ℕ) (a b : Fin n → ℕ), (∀ i, a i < r) → (∀ i, b i < s) → (∀ i j, a i = a j → b i = b j → i = j) → n ≤ r * s := by
  intro n r s a b ha hb hinj
  have hcard := Fintype.card_le_of_injective
    (fun i : Fin n => ((⟨a i, ha i⟩ : Fin r), (⟨b i, hb i⟩ : Fin s))) (by
      intro i j hij
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hij
      exact hinj i j hij.1 hij.2)
  simpa using hcard


theorem Conjectures.MolsTen.DecisionTreeSortingLowerBound : ∀ (n d : ℕ) (f : Equiv.Perm (Fin n) → (Fin d → Bool)), Function.Injective f → Nat.factorial n ≤ 2 ^ d := by
  intro n d f hf
  have h := Fintype.card_le_of_injective f hf
  have h2 : Fintype.card (Equiv.Perm (Fin n)) = Nat.factorial n := by
    simp [Fintype.card_perm]
  have h3 : Fintype.card (Fin d → Bool) = 2 ^ d := by simp
  rw [h2, h3] at h
  exact h


theorem Conjectures.MolsTen.LittleLawOccupancyCounting : ∀ (m T : ℕ) (a d : Fin m → ℕ), ∑ t ∈ Finset.range T, (Finset.univ.filter (fun i => a i ≤ t ∧ t < d i)).card = ∑ i, (Finset.range T |>.filter (fun t => a i ≤ t ∧ t < d i)).card := by
  intro m T a d
  calc ∑ t ∈ Finset.range T, (Finset.univ.filter (fun i => a i ≤ t ∧ t < d i)).card
      = ∑ t ∈ Finset.range T, ∑ i, (if a i ≤ t ∧ t < d i then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro t _
        exact (Finset.sum_boole (fun i => a i ≤ t ∧ t < d i) Finset.univ).symm
    _ = ∑ i, ∑ t ∈ Finset.range T, (if a i ≤ t ∧ t < d i then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ i, (Finset.range T |>.filter (fun t => a i ≤ t ∧ t < d i)).card := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_boole _ _
