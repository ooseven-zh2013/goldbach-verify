import Mathlib


theorem Conjectures.MolsTen.SelbergSieveWeightCertificate : ∀ (A D : Finset ℕ) (lam : ℕ → ℝ), (∀ a ∈ A, 1 ≤ (∑ d ∈ D.filter (fun d => d ∣ a), lam d) ^ 2) → (A.card : ℝ) ≤ ∑ d ∈ D, ∑ e ∈ D, lam d * lam e * ((A.filter (fun a => d ∣ a ∧ e ∣ a)).card : ℝ) := by
  intro A D lam hcert
  have hexpand : ∀ a : ℕ, (∑ d ∈ D.filter (fun d => d ∣ a), lam d) ^ 2
      = ∑ d ∈ D, ∑ e ∈ D, (if d ∣ a ∧ e ∣ a then lam d * lam e else 0) := by
    intro a
    calc (∑ d ∈ D.filter (fun d => d ∣ a), lam d) ^ 2
        = ∑ d ∈ D.filter (fun d => d ∣ a), ∑ e ∈ D.filter (fun e => e ∣ a), lam d * lam e := by
          rw [sq, Finset.sum_mul_sum]
      _ = ∑ d ∈ D, ∑ e ∈ D, (if d ∣ a ∧ e ∣ a then lam d * lam e else 0) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro d _
          rw [Finset.sum_filter]
          by_cases hd : d ∣ a
          · rw [if_pos hd]
            apply Finset.sum_congr rfl
            intro e _
            by_cases he : e ∣ a
            · rw [if_pos he, if_pos ⟨hd, he⟩]
            · rw [if_neg he, if_neg (fun h => he h.2)]
          · rw [if_neg hd]
            symm
            apply Finset.sum_eq_zero
            intro e _
            rw [if_neg (fun h => hd h.1)]
  have hswap : ∑ a ∈ A, (∑ d ∈ D.filter (fun d => d ∣ a), lam d) ^ 2
      = ∑ d ∈ D, ∑ e ∈ D, lam d * lam e * ((A.filter (fun a => d ∣ a ∧ e ∣ a)).card : ℝ) := by
    calc ∑ a ∈ A, (∑ d ∈ D.filter (fun d => d ∣ a), lam d) ^ 2
        = ∑ a ∈ A, ∑ d ∈ D, ∑ e ∈ D, (if d ∣ a ∧ e ∣ a then lam d * lam e else 0) := by
          apply Finset.sum_congr rfl
          intro a _
          exact hexpand a
      _ = ∑ d ∈ D, ∑ a ∈ A, ∑ e ∈ D, (if d ∣ a ∧ e ∣ a then lam d * lam e else 0) :=
          Finset.sum_comm
      _ = ∑ d ∈ D, ∑ e ∈ D, ∑ a ∈ A, (if d ∣ a ∧ e ∣ a then lam d * lam e else 0) := by
          apply Finset.sum_congr rfl
          intro d _
          exact Finset.sum_comm
      _ = ∑ d ∈ D, ∑ e ∈ D, lam d * lam e * ((A.filter (fun a => d ∣ a ∧ e ∣ a)).card : ℝ) := by
          apply Finset.sum_congr rfl
          intro d _
          apply Finset.sum_congr rfl
          intro e _
          rw [← Finset.sum_filter]
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  calc (A.card : ℝ) = ∑ a ∈ A, (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ a ∈ A, (∑ d ∈ D.filter (fun d => d ∣ a), lam d) ^ 2 := by
        apply Finset.sum_le_sum
        intro a ha
        exact hcert a ha
    _ = ∑ d ∈ D, ∑ e ∈ D, lam d * lam e * ((A.filter (fun a => d ∣ a ∧ e ∣ a)).card : ℝ) :=
        hswap


theorem Conjectures.MolsTen.ChungErdosUnionBound : ∀ (m n : ℕ) (w : Fin m → ℝ) (e : Fin n → Fin m → ℝ), (∀ ω, 0 ≤ w ω) → (∀ i ω, e i ω = 0 ∨ e i ω = 1) → (∑ i, ∑ ω, w ω * e i ω) ^ 2 ≤ (∑ ω ∈ Finset.univ.filter (fun ω => ∃ i, e i ω = 1), w ω) * (∑ i, ∑ j, ∑ ω, w ω * (e i ω * e j ω)) := by
  intro m n w e hw he
  set S : Fin m → ℝ := fun ω => ∑ i, e i ω with hS
  have hS_nonneg : ∀ ω, 0 ≤ S ω := by
    intro ω
    apply Finset.sum_nonneg
    intro i _
    rcases he i ω with h | h <;> rw [h] <;> norm_num
  have hLHS : ∑ i, ∑ ω, w ω * e i ω = ∑ ω, w ω * S ω := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ω _
    rw [Finset.mul_sum]
  have hsupport : ∑ ω ∈ Finset.univ.filter (fun ω => ∃ i, e i ω = 1), w ω * S ω
      = ∑ ω, w ω * S ω := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro ω _ hω
    have hnot : ¬ ∃ i, e i ω = 1 := fun hex =>
      hω (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hex⟩)
    have hzero : S ω = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rcases he i ω with h | h
      · exact h
      · exact absurd h (fun hh => hnot ⟨i, hh⟩)
    rw [hzero, mul_zero]
  have hCS : (∑ ω, w ω * S ω) ^ 2
      ≤ (∑ ω ∈ Finset.univ.filter (fun ω => ∃ i, e i ω = 1), w ω)
        * ∑ ω ∈ Finset.univ.filter (fun ω => ∃ i, e i ω = 1), w ω * (S ω) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ.filter (fun ω => ∃ i, e i ω = 1))
      (fun ω => Real.sqrt (w ω)) (fun ω => Real.sqrt (w ω) * S ω)
    have hfg : ∀ ω, Real.sqrt (w ω) * (Real.sqrt (w ω) * S ω) = w ω * S ω := by
      intro ω
      have hsq : Real.sqrt (w ω) * Real.sqrt (w ω) = w ω :=
        Real.mul_self_sqrt (hw ω)
      calc Real.sqrt (w ω) * (Real.sqrt (w ω) * S ω)
          = (Real.sqrt (w ω) * Real.sqrt (w ω)) * S ω := by ring
        _ = w ω * S ω := by rw [hsq]
    have hf : ∀ ω, (Real.sqrt (w ω)) ^ 2 = w ω := by
      intro ω
      exact Real.sq_sqrt (hw ω)
    have hg : ∀ ω, (Real.sqrt (w ω) * S ω) ^ 2 = w ω * (S ω) ^ 2 := by
      intro ω
      rw [mul_pow, Real.sq_sqrt (hw ω)]
    rw [Finset.sum_congr rfl (fun ω _ => hfg ω),
      Finset.sum_congr rfl (fun ω _ => hf ω),
      Finset.sum_congr rfl (fun ω _ => hg ω), hsupport] at h
    exact h
  have hquad_le : ∑ ω ∈ Finset.univ.filter (fun ω => ∃ i, e i ω = 1), w ω * (S ω) ^ 2
      ≤ ∑ i, ∑ j, ∑ ω, w ω * (e i ω * e j ω) := by
    have hsub : ∑ ω ∈ Finset.univ.filter (fun ω => ∃ i, e i ω = 1), w ω * (S ω) ^ 2
        ≤ ∑ ω, w ω * (S ω) ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro ω _ _
      exact mul_nonneg (hw ω) (sq_nonneg _)
    have heq : ∑ ω, w ω * (S ω) ^ 2
        = ∑ i, ∑ j, ∑ ω, w ω * (e i ω * e j ω) := by
      calc ∑ ω, w ω * (S ω) ^ 2
          = ∑ ω, ∑ i, ∑ j, w ω * (e i ω * e j ω) := by
            apply Finset.sum_congr rfl
            intro ω _
            rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
        _ = ∑ i, ∑ ω, ∑ j, w ω * (e i ω * e j ω) := Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ ω, w ω * (e i ω * e j ω) := by
            apply Finset.sum_congr rfl
            intro i _
            exact Finset.sum_comm
    rw [heq] at hsub
    exact hsub
  have hW_nonneg : 0 ≤ ∑ ω ∈ Finset.univ.filter (fun ω => ∃ i, e i ω = 1), w ω :=
    Finset.sum_nonneg fun ω _ => hw ω
  rw [hLHS]
  exact le_trans hCS (mul_le_mul_of_nonneg_left hquad_le hW_nonneg)


theorem Conjectures.MolsTen.QuasirandomCycleCountingBound : ∀ (n : ℕ) (A : Fin n → Fin n → ℝ), (∀ i j, 0 ≤ A i j) → (∀ i j, A i j = A j i) → (∑ i, ∑ j, A i j) ^ 4 ≤ (n : ℝ) ^ 4 * ∑ i, ∑ j, ∑ k, ∑ l, A i j * A j k * A k l * A l i := by
  intro n A hA hsym
  set B : Fin n → Fin n → ℝ := fun i k => ∑ j, A i j * A k j with hB
  have hB_nonneg : ∀ i k, 0 ≤ B i k := by
    intro i k
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (hA i j) (hA k j)
  have hT_nonneg : 0 ≤ ∑ i, ∑ j, A i j := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact hA i j
  have hCS1 : (∑ i, ∑ j, A i j) ^ 2 ≤ (n : ℝ) * ∑ i, ∑ k, B i k := by
    have hBsum : ∑ i, ∑ k, B i k = ∑ j, (∑ i, A i j) ^ 2 := by
      calc ∑ i, ∑ k, B i k
          = ∑ i, ∑ k, ∑ j, A i j * A k j := rfl
        _ = ∑ i, ∑ j, ∑ k, A i j * A k j := by
            apply Finset.sum_congr rfl
            intro i _
            exact Finset.sum_comm
        _ = ∑ j, ∑ i, ∑ k, A i j * A k j := Finset.sum_comm
        _ = ∑ j, (∑ i, A i j) ^ 2 := by
            apply Finset.sum_congr rfl
            intro j _
            rw [sq, Finset.sum_mul_sum]
    have hcol : ∑ j, ∑ i, A i j = ∑ i, ∑ j, A i j := Finset.sum_comm
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin n => (1 : ℝ)) (fun j => ∑ i, A i j)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    rw [hcol] at h
    rw [hBsum]
    linarith [h]
  have hCS2 : (∑ i, ∑ k, B i k) ^ 2
      ≤ (n : ℝ) ^ 2 * ∑ i, ∑ k, (B i k) ^ 2 := by
    have hrow : ∀ i, (∑ k, B i k) ^ 2 ≤ (n : ℝ) * ∑ k, (B i k) ^ 2 := by
      intro i
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin n => (1 : ℝ)) (fun k => B i k)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one] at h
      linarith [h]
    have houter := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin n => (1 : ℝ)) (fun i => ∑ k, B i k)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at houter
    have hsum_row : ∑ i, (∑ k, B i k) ^ 2
        ≤ (n : ℝ) * ∑ i, ∑ k, (B i k) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hrow i
    have hn_nonneg : (0 : ℝ) ≤ n := by positivity
    have hB2_nonneg : 0 ≤ ∑ i, ∑ k, (B i k) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _
    nlinarith [houter, hsum_row, hn_nonneg, hB2_nonneg]
  have hC4 : ∑ i, ∑ k, (B i k) ^ 2
      = ∑ i, ∑ j, ∑ k, ∑ l, A i j * A j k * A k l * A l i := by
    calc ∑ i, ∑ k, (B i k) ^ 2
        = ∑ i, ∑ k, ∑ j, ∑ l, (A i j * A k j) * (A i l * A k l) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro k _
          rw [sq, Finset.sum_mul_sum]
      _ = ∑ i, ∑ j, ∑ k, ∑ l, (A i j * A k j) * (A i l * A k l) := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ k, ∑ l, A i j * A j k * A k l * A l i := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro l _
          rw [hsym k j, hsym i l]
          ring
  have hBsum_nonneg : 0 ≤ ∑ i, ∑ k, B i k := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro k _
    exact hB_nonneg i k
  have hn_nonneg : (0 : ℝ) ≤ n := by positivity
  have hstep : ((∑ i, ∑ j, A i j) ^ 2) ^ 2
      ≤ ((n : ℝ) * ∑ i, ∑ k, B i k) ^ 2 := by
    apply pow_le_pow_left₀ (sq_nonneg _) hCS1
  have hstep2 : ((n : ℝ) * ∑ i, ∑ k, B i k) ^ 2
      ≤ (n : ℝ) ^ 4 * ∑ i, ∑ j, ∑ k, ∑ l, A i j * A j k * A k l * A l i := by
    rw [mul_pow, ← hC4]
    have h := mul_le_mul_of_nonneg_left hCS2 (sq_nonneg (n : ℝ))
    nlinarith [h]
  have heq : (∑ i, ∑ j, A i j) ^ 4 = ((∑ i, ∑ j, A i j) ^ 2) ^ 2 := by ring
  rw [heq]
  exact le_trans hstep hstep2


theorem Conjectures.MolsTen.SumOfSquaresGramCertificate : ∀ (n m : ℕ) (L : Fin n → Fin m → ℝ) (x : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, (∑ k, L i k * L j k) * x i * x j := by
  intro n m L x
  have heq : ∑ i, ∑ j, (∑ k, L i k * L j k) * x i * x j
      = ∑ k, (∑ i, L i k * x i) ^ 2 := by
    calc ∑ i, ∑ j, (∑ k, L i k * L j k) * x i * x j
        = ∑ i, ∑ j, ∑ k, (L i k * x i) * (L j k * x j) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro k _
          ring
      _ = ∑ i, ∑ k, ∑ j, (L i k * x i) * (L j k * x j) := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, (L i k * x i) * (L j k * x j) := Finset.sum_comm
      _ = ∑ k, (∑ i, L i k * x i) ^ 2 := by
          apply Finset.sum_congr rfl
          intro k _
          rw [sq, Finset.sum_mul_sum]
  rw [heq]
  exact Finset.sum_nonneg fun k _ => sq_nonneg _


theorem Conjectures.MolsTen.MatroidGreedyLayerCakeCertificate : ∀ (n : ℕ) (w : Fin n → ℕ) (B I : Finset (Fin n)), (∀ t : ℕ, (I.filter (fun i => t < w i)).card ≤ (B.filter (fun i => t < w i)).card) → ∑ i ∈ I, w i ≤ ∑ i ∈ B, w i := by
  intro n w B I hthresh
  set M : ℕ := (Finset.univ.sup w) + 1 with hM
  have hw_le : ∀ i, w i ≤ M := by
    intro i
    have h := Finset.le_sup (f := w) (Finset.mem_univ i)
    omega
  have hlayer : ∀ F : Finset (Fin n),
      ∑ i ∈ F, w i = ∑ t ∈ Finset.range M, (F.filter (fun i => t < w i)).card := by
    intro F
    calc ∑ i ∈ F, w i
        = ∑ i ∈ F, ∑ t ∈ Finset.range M, (if t < w i then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          have hfilter : (Finset.range M).filter (fun t => t < w i)
              = Finset.range (w i) := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_range]
            constructor
            · intro h
              exact h.2
            · intro h
              exact ⟨lt_of_lt_of_le h (hw_le i), h⟩
          simp only [Finset.sum_boole, hfilter, Finset.card_range, Nat.cast_id]
      _ = ∑ t ∈ Finset.range M, ∑ i ∈ F, (if t < w i then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ t ∈ Finset.range M, (F.filter (fun i => t < w i)).card := by
          apply Finset.sum_congr rfl
          intro t _
          exact Finset.sum_boole _ _
  rw [hlayer I, hlayer B]
  exact Finset.sum_le_sum fun t _ => hthresh t
