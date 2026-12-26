import Mathlib

theorem Conjectures.MolsTen.MacWilliamsCharacterOrthogonality : ∀ (n : ℕ) (a : Fin n → ZMod 2), a ≠ 0 → ∑ x : Fin n → ZMod 2, (if ∑ i, a i * x i = 0 then (1 : ℝ) else -1) = 0 := by
  intro n a ha
  obtain ⟨i0, hi0⟩ : ∃ i, a i ≠ 0 := by
    by_contra h
    push_neg at h
    exact ha (funext h)
  have hai0 : a i0 = 1 := by
    have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h (a i0) with h0 | h1
    · exact absurd h0 hi0
    · exact h1
  apply Finset.sum_involution (fun x _ => Function.update x i0 (x i0 + 1))
  · intro x _
    have hdot : ∑ i, a i * Function.update x i0 (x i0 + 1) i
        = (∑ i, a i * x i) + 1 := by
      rw [← Finset.add_sum_erase Finset.univ (fun i => a i * x i)
          (Finset.mem_univ i0),
        ← Finset.add_sum_erase Finset.univ
          (fun i => a i * Function.update x i0 (x i0 + 1) i)
          (Finset.mem_univ i0)]
      have herase : ∑ i ∈ Finset.univ.erase i0,
            a i * Function.update x i0 (x i0 + 1) i
          = ∑ i ∈ Finset.univ.erase i0, a i * x i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_erase] at hi
        rw [Function.update_of_ne hi.1]
      rw [herase, Function.update_self, hai0]
      ring
    rw [hdot]
    by_cases h0 : ∑ i, a i * x i = 0
    · rw [if_pos h0, h0]
      norm_num
    · rw [if_neg h0]
      have h1 : (∑ i, a i * x i) + 1 = 0 := by
        have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        rcases h (∑ i, a i * x i) with hz | hz
        · exact absurd hz h0
        · rw [hz]
          decide
      rw [if_pos h1]
      norm_num
  · intro x _ _
    intro hcon
    have hi := congrFun hcon i0
    rw [Function.update_self] at hi
    have h : ∀ z : ZMod 2, z + 1 ≠ z := by decide
    exact h (x i0) hi
  · intro x _
    funext i
    by_cases hi : i = i0
    · subst hi
      rw [Function.update_self, Function.update_self]
      have h : ∀ z : ZMod 2, z + 1 + 1 = z := by decide
      exact h (x i0)
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]
  · intro x _
    exact Finset.mem_univ _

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

theorem Conjectures.MolsTen.ErdosSzekeresPigeonholeCore : ∀ (n r s : ℕ) (a b : Fin n → ℕ), (∀ i, a i < r) → (∀ i, b i < s) → (∀ i j, a i = a j → b i = b j → i = j) → n ≤ r * s := by
  intro n r s a b ha hb hinj
  have hcard := Fintype.card_le_of_injective
    (fun i : Fin n => ((⟨a i, ha i⟩ : Fin r), (⟨b i, hb i⟩ : Fin s))) (by
      intro i j hij
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hij
      exact hinj i j hij.1 hij.2)
  simpa using hcard

theorem Conjectures.MolsTen.SortingNetworkZeroOnePrinciple : ∀ (n : ℕ) (net : List (Fin n × Fin n)) (x : Fin n → ℝ), (∀ y : Fin n → ℝ, (∀ i, y i = 0 ∨ y i = 1) → ∀ i j, i ≤ j → List.foldl (fun v c => Function.update (Function.update v c.1 (min (v c.1) (v c.2))) c.2 (max (v c.1) (v c.2))) y net i ≤ List.foldl (fun v c => Function.update (Function.update v c.1 (min (v c.1) (v c.2))) c.2 (max (v c.1) (v c.2))) y net j) → ∀ i j, i ≤ j → List.foldl (fun v c => Function.update (Function.update v c.1 (min (v c.1) (v c.2))) c.2 (max (v c.1) (v c.2))) x net i ≤ List.foldl (fun v c => Function.update (Function.update v c.1 (min (v c.1) (v c.2))) c.2 (max (v c.1) (v c.2))) x net j := by
  intro n net x hbin i j hij
  set step : (Fin n → ℝ) → Fin n × Fin n → Fin n → ℝ :=
    fun v c => Function.update (Function.update v c.1 (min (v c.1) (v c.2)))
      c.2 (max (v c.1) (v c.2)) with hstep
  have hthresh_step : ∀ (v : Fin n → ℝ) (c : Fin n × Fin n) (t : ℝ),
      (fun i => if t < step v c i then (1 : ℝ) else 0)
        = step (fun i => if t < v i then (1 : ℝ) else 0) c := by
    intro v c t
    funext i
    by_cases hi2 : i = c.2
    · subst hi2
      simp only [hstep, Function.update_self, lt_max_iff]
      by_cases h1 : t < v c.1 <;> by_cases h2 : t < v c.2 <;>
        simp [h1, h2]
    · by_cases hi1 : i = c.1
      · subst hi1
        simp only [hstep, Function.update_of_ne hi2, Function.update_self, lt_min_iff]
        by_cases h1 : t < v c.1 <;> by_cases h2 : t < v c.2 <;>
          simp [h1, h2]
      · simp only [hstep, Function.update_of_ne hi2, Function.update_of_ne hi1]
  have hthresh : ∀ (net : List (Fin n × Fin n)) (v : Fin n → ℝ) (t : ℝ),
      (fun i => if t < List.foldl step v net i then (1 : ℝ) else 0)
        = List.foldl step (fun i => if t < v i then (1 : ℝ) else 0) net := by
    intro net
    induction net with
    | nil => intro v t; rfl
    | cons c net ih =>
      intro v t
      calc (fun i => if t < List.foldl step v (c :: net) i then (1 : ℝ) else 0)
          = (fun i => if t < List.foldl step (step v c) net i then (1 : ℝ) else 0) := rfl
        _ = List.foldl step (fun i => if t < step v c i then (1 : ℝ) else 0) net :=
            ih (step v c) t
        _ = List.foldl step (step (fun i => if t < v i then (1 : ℝ) else 0) c) net := by
            rw [hthresh_step v c t]
        _ = List.foldl step (fun i => if t < v i then (1 : ℝ) else 0) (c :: net) := rfl
  by_contra hcon
  push_neg at hcon
  set out := List.foldl step x net with hout
  have hsorted := hbin (fun i => if out j < x i then (1 : ℝ) else 0)
    (fun i => if h : out j < x i then Or.inr (by rw [if_pos h]) else Or.inl (by rw [if_neg h])) i j hij
  have hcomm := hthresh net x (out j)
  have hi1 : List.foldl step (fun i => if out j < x i then (1 : ℝ) else 0) net i = 1 := by
    rw [← hcomm]
    show (if out j < List.foldl step x net i then (1 : ℝ) else 0) = 1
    rw [← hout]
    simp [hcon]
  have hj0 : List.foldl step (fun i => if out j < x i then (1 : ℝ) else 0) net j = 0 := by
    rw [← hcomm]
    show (if out j < List.foldl step x net j then (1 : ℝ) else 0) = 0
    rw [← hout]
    simp
  rw [hi1, hj0] at hsorted
  norm_num at hsorted

