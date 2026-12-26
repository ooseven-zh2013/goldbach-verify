import Mathlib

theorem Conjectures.MolsTen.EffectiveResistanceEnergyIdentity : ∀ (n : ℕ) (w : Fin n → Fin n → ℝ) (φ : Fin n → ℝ), (∀ i j, w i j = w j i) → ∑ i, φ i * (∑ j, w i j * (φ i - φ j)) = (1 / 2) * ∑ i, ∑ j, w i j * (φ i - φ j) ^ 2 := by
  intro n w φ hw
  set S := ∑ i, ∑ j, w i j * (φ i - φ j) ^ 2 with hS
  have hL : ∑ i, φ i * (∑ j, w i j * (φ i - φ j))
      = ∑ i, ∑ j, w i j * (φ i * (φ i - φ j)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hswap : ∑ i, ∑ j, w i j * (φ i * (φ i - φ j))
      = ∑ i, ∑ j, w i j * (φ j * (φ j - φ i)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    rw [hw j i]
  have hsum : (∑ i, ∑ j, w i j * (φ i * (φ i - φ j)))
      + (∑ i, ∑ j, w i j * (φ j * (φ j - φ i))) = S := by
    rw [hS, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hL]
  linarith [hswap, hsum]

theorem Conjectures.MolsTen.WaterFillingKktOptimality : ∀ (n : ℕ) (a x y : Fin n → ℝ) (lam : ℝ), (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) → ∑ i, x i = ∑ i, y i → (∀ i, x i = 0 → a i ≤ lam) → (∀ i, 0 < x i → a i - x i = lam) → ∑ i, (a i * y i - y i ^ 2 / 2) ≤ ∑ i, (a i * x i - x i ^ 2 / 2) := by
  intro n a x y lam hx hy hsum hzero hpos
  have hpoint : ∀ i, (a i * y i - y i ^ 2 / 2) - (a i * x i - x i ^ 2 / 2)
      ≤ lam * (y i - x i) := by
    intro i
    rcases (hx i).eq_or_lt with h | h
    · have hx0 : x i = 0 := h.symm
      have hai := hzero i hx0
      nlinarith [sq_nonneg (y i), mul_le_mul_of_nonneg_right hai (hy i)]
    · have hai := hpos i h
      nlinarith [sq_nonneg (y i - x i)]
  have htot : ∑ i, ((a i * y i - y i ^ 2 / 2) - (a i * x i - x i ^ 2 / 2))
      ≤ ∑ i, lam * (y i - x i) :=
    Finset.sum_le_sum fun i _ => hpoint i
  have eL : ∑ i, ((a i * y i - y i ^ 2 / 2) - (a i * x i - x i ^ 2 / 2))
      = (∑ i, (a i * y i - y i ^ 2 / 2)) - ∑ i, (a i * x i - x i ^ 2 / 2) :=
    Finset.sum_sub_distrib _ _
  have eR : ∑ i, lam * (y i - x i) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← hsum, sub_self, mul_zero]
  rw [eL, eR] at htot
  linarith

theorem Conjectures.MolsTen.AzumaMartingaleVarianceIdentity : ∀ (n m : ℕ) (p : Fin m → ℝ) (d : Fin n → Fin m → ℝ), (∀ i j, i ≠ j → ∑ x, p x * d i x * d j x = 0) → ∑ x, p x * (∑ i, d i x) ^ 2 = ∑ i, ∑ x, p x * (d i x) ^ 2 := by
  intro n m p d horth
  have hexp : ∀ x, p x * (∑ i, d i x) ^ 2
      = ∑ i, ∑ j, p x * (d i x * d j x) := by
    intro x
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  calc ∑ x, p x * (∑ i, d i x) ^ 2
      = ∑ i, ∑ j, ∑ x, p x * (d i x * d j x) := by
        rw [Finset.sum_congr rfl (fun x _ => hexp x), Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
    _ = ∑ i, ∑ x, p x * (d i x * d i x) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_eq_single i
        · intro j _ hji
          have h := horth i j (Ne.symm hji)
          rw [← h]
          apply Finset.sum_congr rfl
          intro x _
          ring
        · intro hcon
          exact absurd (Finset.mem_univ i) hcon
    _ = ∑ i, ∑ x, p x * (d i x) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro x _
        ring

theorem Conjectures.MolsTen.HilbertDoubleSumBound : ∀ (m n : ℕ) (a : Fin m → ℝ) (b : Fin n → ℝ), ∑ i, ∑ j, |a i| * |b j| / ((i : ℝ) + (j : ℝ) + 2) ≤ (1 / 4) * ((∑ i, |a i| / ((i : ℝ) + 1)) * (∑ j, |b j|) + (∑ i, |a i|) * (∑ j, |b j| / ((j : ℝ) + 1))) := by
  intro m n a b
  have hpoint : ∀ i j, |a i| * |b j| / ((i : ℝ) + (j : ℝ) + 2)
      ≤ (1 / 4) * (|a i| * |b j| / ((i : ℝ) + 1) + |a i| * |b j| / ((j : ℝ) + 1)) := by
    intro i j
    set X : ℝ := (i : ℝ) + 1 with hX
    set Y : ℝ := (j : ℝ) + 1 with hY
    have hXpos : 0 < X := by positivity
    have hYpos : 0 < Y := by positivity
    have hfrac : 1 / (X + Y) ≤ (1 / 4) * (1 / X + 1 / Y) := by
      have heq : (1 / 4) * (1 / X + 1 / Y) - 1 / (X + Y)
          = (X - Y) ^ 2 / (4 * X * Y * (X + Y)) := by
        field_simp
        ring
      have hnonneg : 0 ≤ (X - Y) ^ 2 / (4 * X * Y * (X + Y)) := by positivity
      linarith [heq ▸ hnonneg]
    have hden : (i : ℝ) + (j : ℝ) + 2 = X + Y := by rw [hX, hY]; ring
    rw [hden]
    have hmul := mul_le_mul_of_nonneg_left hfrac
      (mul_nonneg (abs_nonneg (a i)) (abs_nonneg (b j)))
    have e1 : |a i| * |b j| / (X + Y) = |a i| * |b j| * (1 / (X + Y)) := by ring
    have e2 : (1 / 4) * (|a i| * |b j| / X + |a i| * |b j| / Y)
        = |a i| * |b j| * ((1 / 4) * (1 / X + 1 / Y)) := by
      field_simp
    rw [e1, e2]
    exact hmul
  calc ∑ i, ∑ j, |a i| * |b j| / ((i : ℝ) + (j : ℝ) + 2)
      ≤ ∑ i, ∑ j, (1 / 4) * (|a i| * |b j| / ((i : ℝ) + 1)
          + |a i| * |b j| / ((j : ℝ) + 1)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpoint i j
    _ = (1 / 4) * ((∑ i, |a i| / ((i : ℝ) + 1)) * (∑ j, |b j|)
          + (∑ i, |a i|) * (∑ j, |b j| / ((j : ℝ) + 1))) := by
        rw [Finset.sum_mul_sum, Finset.sum_mul_sum, mul_add, Finset.mul_sum,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring

theorem Conjectures.MolsTen.SetCoverFractionalPackingDual : ∀ (m n : ℕ) (A : Fin m → Fin n → ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ), (∀ i, 0 ≤ x i) → (∀ j, 0 ≤ y j) → (∀ j, 1 ≤ ∑ i, A i j * x i) → (∀ i, ∑ j, A i j * y j ≤ 1) → ∑ j, y j ≤ ∑ i, x i := by
  intro m n A x y hx hy hcover hpack
  calc ∑ j, y j ≤ ∑ j, y j * (∑ i, A i j * x i) := by
        apply Finset.sum_le_sum
        intro j _
        have h := mul_le_mul_of_nonneg_left (hcover j) (hy j)
        simpa using h
    _ = ∑ i, x i * (∑ j, A i j * y j) := by
        have step1 : ∀ j, y j * (∑ i, A i j * x i)
            = ∑ i, y j * (A i j * x i) := fun j => Finset.mul_sum _ _ _
        rw [Finset.sum_congr rfl (fun j _ => step1 j), Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ ≤ ∑ i, x i := by
        apply Finset.sum_le_sum
        intro i _
        have h := mul_le_mul_of_nonneg_left (hpack i) (hx i)
        simpa using h

theorem Conjectures.MolsTen.ViterbiDpOptimalityCertificate : ∀ (n m : ℕ) (a : Fin m → ℝ) (w : ℕ → Fin m → Fin m → ℝ) (V : ℕ → Fin m → ℝ) (x : ℕ → Fin m), (∀ s, a s ≤ V 0 s) → (∀ k u v, V k u + w k u v ≤ V (k + 1) v) → a (x 0) + ∑ k ∈ Finset.range n, w k (x k) (x (k + 1)) ≤ V n (x n) := by
  intro n m a w V x ha hstep
  induction n with
  | zero => simpa using ha (x 0)
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := hstep n (x n) (x (n + 1))
    linarith [ih, h]

theorem Conjectures.MolsTen.HellyBoxIntersection : ∀ (n d : ℕ), 0 < n → ∀ (l r : Fin n → Fin d → ℝ), (∀ i j k, l i k ≤ r j k) → ∃ x : Fin d → ℝ, ∀ i k, l i k ≤ x k ∧ x k ≤ r i k := by
  intro n d hn l r h
  refine ⟨fun k => Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => l i k), ?_⟩
  intro i k
  constructor
  · exact Finset.le_sup' (fun i => l i k) (Finset.mem_univ i)
  · apply Finset.sup'_le
    intro j _
    exact h j i k

theorem Conjectures.MolsTen.DilworthAntichainChainBound : ∀ (α : Type) [PartialOrder α] [DecidableEq α] (k : ℕ) (A : Finset α) (c : α → Fin k), (∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ a ≤ b) → (∀ a b, c a = c b → a ≤ b ∨ b ≤ a) → A.card ≤ k := by
  intro α _ _ k A c hanti hchain
  calc A.card ≤ Finset.univ.card := by
        apply Finset.card_le_card_of_injOn c
        · intro a _
          exact Finset.mem_univ (c a)
        · intro a ha b hb hcab
          by_contra hne
          rcases hchain a b hcab with h | h
          · exact hanti a ha b hb hne h
          · exact hanti b hb a ha (fun hba => hne hba.symm) h
    _ = k := by simp

theorem Conjectures.MolsTen.SiegelKernelPigeonhole : ∀ (p m n : ℕ), 2 ≤ p → m < n → ∀ A : Fin m → Fin n → ZMod p, ∃ x : Fin n → ZMod p, x ≠ 0 ∧ ∀ i, ∑ j, A i j * x j = 0 := by
  intro p m n hp hmn A
  haveI : NeZero p := ⟨by omega⟩
  have hcard : Fintype.card (Fin m → ZMod p) < Fintype.card (Fin n → ZMod p) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card p]
    exact Nat.pow_lt_pow_right (by omega) hmn
  obtain ⟨x, y, hxy, hF⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun x : Fin n → ZMod p => fun i => ∑ j, A i j * x j) hcard
  refine ⟨x - y, sub_ne_zero.mpr hxy, fun i => ?_⟩
  have hi := congrFun hF i
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [hi, sub_self]

