import Mathlib


theorem Conjectures.MolsTen.LayernormNormalizationIdentity : ∀ (n : ℕ) (x : Fin n → ℝ) (mu sg : ℝ), sg ≠ 0 → mu = (∑ i, x i) / (n : ℝ) → sg ^ 2 = (∑ i, (x i - mu) ^ 2) / (n : ℝ) → ∑ i, (x i - mu) / sg = 0 ∧ ∑ i, ((x i - mu) / sg) ^ 2 = (n : ℝ) := by
  intro n x mu sg hsg hmu hvar
  have hn : (n : ℝ) ≠ 0 := by
    rintro h
    have hn0 : n = 0 := by exact_mod_cast h
    subst hn0
    simp at hvar
    exact hsg (by simpa using hvar)
  have hsumx : ∑ i, (x i - mu) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hmu, mul_div_cancel₀ _ hn, sub_self]
  have h1 : ∑ i, (x i - mu) / sg = 0 := by
    rw [← Finset.sum_div, hsumx, zero_div]
  have hvarsum : ∑ i, (x i - mu) ^ 2 = sg ^ 2 * (n : ℝ) := by
    rw [hvar, div_mul_cancel₀ _ hn]
  have h2 : ∑ i, ((x i - mu) / sg) ^ 2 = (n : ℝ) := by
    calc ∑ i, ((x i - mu) / sg) ^ 2
        = (∑ i, (x i - mu) ^ 2) / sg ^ 2 := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i _
          rw [div_pow]
      _ = (n : ℝ) := by
          rw [hvarsum, mul_div_cancel_left₀ _ (pow_ne_zero 2 hsg)]
  exact ⟨h1, h2⟩


theorem Conjectures.MolsTen.SteinhausDifferenceCoveringBound : ∀ (G : Type) [Fintype G] [AddGroup G] [DecidableEq G] (A : Finset G), Fintype.card G < 2 * A.card → ∀ x : G, ∃ a ∈ A, ∃ b ∈ A, a + b = x := by
  intro G _ _ _ A hA x
  by_cases h : ∃ a, a ∈ A ∧ a ∈ A.image (fun b => x - b)
  · obtain ⟨a, haA, haB⟩ := h
    obtain ⟨b, hbA, hb⟩ := Finset.mem_image.mp haB
    exact ⟨a, haA, b, hbA, by rw [← hb]; exact sub_add_cancel x b⟩
  · exfalso
    have hdisj : Disjoint A (A.image (fun b => x - b)) := by
      rw [Finset.disjoint_left]
      intro a haA haB
      exact h ⟨a, haA, haB⟩
    have hcard : (A ∪ A.image (fun b => x - b)).card
        = A.card + A.card := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn]
      intro b _ b' _ hb
      have h2 := congrArg (fun t => x - t) hb
      simpa using h2
    have hle := Finset.card_le_univ (A ∪ A.image (fun b => x - b))
    rw [Finset.card_univ, hcard] at hle
    omega


theorem Conjectures.MolsTen.FoolingSetRectangleBound : ∀ (a b n k : ℕ) (p : Fin n → Fin a × Fin b) (R : Fin k → Finset (Fin a) × Finset (Fin b)), (∀ i, ∃ r, (p i).1 ∈ (R r).1 ∧ (p i).2 ∈ (R r).2) → (∀ r i j, (p i).1 ∈ (R r).1 → (p i).2 ∈ (R r).2 → (p j).1 ∈ (R r).1 → (p j).2 ∈ (R r).2 → i = j) → n ≤ k := by
  intro a b n k p R hcover hatmost
  choose f hf using hcover
  have hinj : Function.Injective f := by
    intro i j hij
    exact hatmost (f i) i j (hf i).1 (hf i).2
      (hij ▸ (hf j).1) (hij ▸ (hf j).2)
  have h := Fintype.card_le_of_injective f hinj
  simpa using h


theorem Conjectures.MolsTen.SunflowerPetalCountingIdentity : ∀ (n m : ℕ) (C : Finset (Fin m)) (P : Fin n → Finset (Fin m)), (∀ i, Disjoint C (P i)) → (∀ i j, i ≠ j → Disjoint (P i) (P j)) → (C ∪ Finset.biUnion Finset.univ P).card = C.card + ∑ i, (P i).card := by
  intro n m C P hC hP
  have hdisj : Disjoint C (Finset.biUnion Finset.univ P) := by
    rw [Finset.disjoint_biUnion_right]
    intro i _
    exact hC i
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_biUnion]
  intro i _ j _ hij
  exact hP i j hij


theorem Conjectures.MolsTen.PrueferLeafCountingBound : ∀ (n : ℕ) (c : Fin n → ℕ), 2 ≤ n → ∑ i, c i = n - 2 → 2 ≤ (Finset.univ.filter (fun i => c i = 0)).card ∧ ∑ i, (1 + c i) = 2 * n - 2 := by
  intro n c hn hsum
  have hdeg : ∑ i, (1 + c i) = 2 * n - 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, hsum]
    omega
  refine ⟨?_, hdeg⟩
  have hnonzero : (Finset.univ.filter (fun i => ¬ c i = 0)).card
      ≤ ∑ i, c i := by
    calc (Finset.univ.filter (fun i => ¬ c i = 0)).card
        = ∑ _i ∈ Finset.univ.filter (fun i => ¬ c i = 0), 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ c i = 0), c i := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' : ¬ c i = 0 := (Finset.mem_filter.mp hi).2
          omega
      _ ≤ ∑ i, c i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i _ _ => Nat.zero_le _
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (p := fun i => c i = 0)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  omega


theorem Conjectures.MolsTen.ShapleyEfficiencyAveragingIdentity : ∀ (m n : ℕ) (v : Fin m → ℕ → ℝ) (A B : ℝ), (∀ k, v k 0 = A) → (∀ k, v k n = B) → ∑ k, ∑ i ∈ Finset.range n, (v k (i + 1) - v k i) = (m : ℝ) * (B - A) := by
  intro m n v A B hA hB
  calc ∑ k, ∑ i ∈ Finset.range n, (v k (i + 1) - v k i)
      = ∑ _k : Fin m, (B - A) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_range_sub (fun i => v k i) n, hB k, hA k]
    _ = (m : ℝ) * (B - A) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
