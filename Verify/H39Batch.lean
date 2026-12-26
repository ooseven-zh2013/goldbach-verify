import Mathlib


theorem Conjectures.MolsTen.WeierstrassProductInequality : ∀ (ι : Type) (s : Finset ι) (a : ι → ℝ), (∀ i ∈ s, 0 ≤ a i) → (∀ i ∈ s, a i ≤ 1) → 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  intro ι s a ha0 ha1
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    have hax0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hax1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
    have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, a i ≤ 1 := fun i hi => ha1 i (Finset.mem_insert_of_mem hi)
    have hih := ih hs0 hs1
    have hprod_nonneg : 0 ≤ ∏ i ∈ s, (1 - a i) :=
      Finset.prod_nonneg fun i hi => by linarith [hs1 i hi]
    have hprod_le : ∏ i ∈ s, (1 - a i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi => by linarith [hs1 i hi]) (fun i hi => by linarith [hs0 i hi])
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hmul : a x * (∏ i ∈ s, (1 - a i)) ≤ a x := by
      have h := mul_le_mul_of_nonneg_left hprod_le hax0
      simpa using h
    nlinarith [hih, hmul, hprod_nonneg, hax0, hax1]


theorem Conjectures.MolsTen.TituEngelInequality : ∀ (ι : Type) (s : Finset ι) (a b : ι → ℝ), s.Nonempty → (∀ i ∈ s, 0 < b i) → (∑ i ∈ s, a i) ^ 2 / (∑ i ∈ s, b i) ≤ ∑ i ∈ s, a i ^ 2 / b i := by
  intro ι s a b hs hb
  have hbsum : 0 < ∑ i ∈ s, b i := Finset.sum_pos hb hs
  have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => a i / Real.sqrt (b i)) (fun i => Real.sqrt (b i))
  have hfg : ∑ i ∈ s, (a i / Real.sqrt (b i)) * Real.sqrt (b i) = ∑ i ∈ s, a i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact div_mul_cancel₀ (a i) (Real.sqrt_ne_zero'.mpr (hb i hi))
  have hf2 : ∑ i ∈ s, (a i / Real.sqrt (b i)) ^ 2 = ∑ i ∈ s, a i ^ 2 / b i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [div_pow, Real.sq_sqrt (hb i hi).le]
  have hg2 : ∑ i ∈ s, (Real.sqrt (b i)) ^ 2 = ∑ i ∈ s, b i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Real.sq_sqrt (hb i hi).le]
  rw [hfg, hf2, hg2] at hcauchy
  rw [div_le_iff₀ hbsum]
  calc (∑ i ∈ s, a i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2 / b i) * (∑ i ∈ s, b i) := hcauchy
    _ = (∑ i ∈ s, a i ^ 2 / b i) * (∑ i ∈ s, b i) := rfl


theorem Conjectures.MolsTen.ThueLemma : ∀ (p a m : ℕ), Nat.Prime p → ¬ p ∣ a → p < (m + 1) ^ 2 → m < p → ∃ u v : ℤ, u ≠ 0 ∧ v ≠ 0 ∧ |u| ≤ (m : ℤ) ∧ |v| ≤ (m : ℤ) ∧ (u : ZMod p) = (a : ZMod p) * (v : ZMod p) := by
  intro p a m hp ha hcard hm
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.pos.ne'⟩
  have hppos : 0 < p := hp.pos
  set s : Finset (ℕ × ℕ) := (Finset.range (m + 1)) ×ˢ (Finset.range (m + 1)) with hs
  have hscard : s.card = (m + 1) ^ 2 := by
    rw [hs, Finset.card_product, Finset.card_range, sq]
  have hlt : (Finset.univ : Finset (ZMod p)).card < s.card := by
    rw [Finset.card_univ, ZMod.card p, hscard]
    exact hcard
  obtain ⟨x, hx, y, hy, hxy, hcoll⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
      (f := fun q : ℕ × ℕ => (q.1 : ZMod p) + (a : ZMod p) * (q.2 : ZMod p))
      (fun q _ => Finset.mem_univ _)
  rw [hs, Finset.mem_product] at hx hy
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  rw [Finset.mem_range] at hx1 hx2 hy1 hy2
  refine ⟨(x.1 : ℤ) - (y.1 : ℤ), (y.2 : ℤ) - (x.2 : ℤ), ?_, ?_, ?_, ?_, ?_⟩
  · intro hu
    have hx1y1 : x.1 = y.1 := by
      have h : (x.1 : ℤ) = (y.1 : ℤ) := by linarith [hu]
      exact_mod_cast h
    have heq : (a : ZMod p) * (x.2 : ZMod p) = (a : ZMod p) * (y.2 : ZMod p) := by
      have h1 : (x.1 : ZMod p) = (y.1 : ZMod p) := by rw [hx1y1]
      have h2 := hcoll
      rw [h1] at h2
      exact add_left_cancel h2
    have ha0 : (a : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact ha
    have hx2y2 : (x.2 : ZMod p) = (y.2 : ZMod p) := mul_left_cancel₀ ha0 heq
    have hdvd : (p : ℤ) ∣ (x.2 : ℤ) - (y.2 : ℤ) := by
      have h : (((x.2 : ℤ) - (y.2 : ℤ)) : ZMod p) = 0 := by
        simp only [Int.cast_sub, Int.cast_natCast]
        rw [hx2y2, sub_self]
      have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((x.2 : ℤ) - (y.2 : ℤ)) p).mp h
      exact h2
    have hbound : |(x.2 : ℤ) - (y.2 : ℤ)| < (p : ℤ) := by
      have h1 : (x.2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.le_of_lt_succ hx2
      have h2 : (y.2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.le_of_lt_succ hy2
      have h3 : (m : ℤ) < (p : ℤ) := by exact_mod_cast hm
      rw [abs_sub_lt_iff]
      constructor <;> linarith [Int.natCast_nonneg x.2, Int.natCast_nonneg y.2]
    have hzero : (x.2 : ℤ) - (y.2 : ℤ) = 0 := by
      obtain ⟨k, hk⟩ := hdvd
      by_contra hne
      have hk0 : k ≠ 0 := by
        intro hk0
        apply hne
        rw [hk, hk0, mul_zero]
      have hge : (p : ℤ) ≤ |(x.2 : ℤ) - (y.2 : ℤ)| := by
        rw [hk, abs_mul]
        have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
        have h2 : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
        nlinarith [h1, h2, abs_nonneg (p : ℤ)]
      linarith
    have hx2y2' : x.2 = y.2 := by
      have h : (x.2 : ℤ) = (y.2 : ℤ) := by linarith [hzero]
      exact_mod_cast h
    exact hxy (Prod.ext hx1y1 hx2y2')
  · intro hv
    have hy2x2 : y.2 = x.2 := by
      have h : (y.2 : ℤ) = (x.2 : ℤ) := by linarith [hv]
      exact_mod_cast h
    have heq : (x.1 : ZMod p) = (y.1 : ZMod p) := by
      have h1 : (y.2 : ZMod p) = (x.2 : ZMod p) := by rw [hy2x2]
      have h2 := hcoll
      rw [← h1] at h2
      exact add_right_cancel h2
    have hdvd : (p : ℤ) ∣ (x.1 : ℤ) - (y.1 : ℤ) := by
      have h : (((x.1 : ℤ) - (y.1 : ℤ)) : ZMod p) = 0 := by
        simp only [Int.cast_sub, Int.cast_natCast]
        rw [heq, sub_self]
      have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((x.1 : ℤ) - (y.1 : ℤ)) p).mp h
      exact h2
    have hbound : |(x.1 : ℤ) - (y.1 : ℤ)| < (p : ℤ) := by
      have h1 : (x.1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.le_of_lt_succ hx1
      have h2 : (y.1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.le_of_lt_succ hy1
      have h3 : (m : ℤ) < (p : ℤ) := by exact_mod_cast hm
      rw [abs_sub_lt_iff]
      constructor <;> linarith [Int.natCast_nonneg x.1, Int.natCast_nonneg y.1]
    have hzero : (x.1 : ℤ) - (y.1 : ℤ) = 0 := by
      obtain ⟨k, hk⟩ := hdvd
      by_contra hne
      have hk0 : k ≠ 0 := by
        intro hk0
        apply hne
        rw [hk, hk0, mul_zero]
      have hge : (p : ℤ) ≤ |(x.1 : ℤ) - (y.1 : ℤ)| := by
        rw [hk, abs_mul]
        have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
        have h2 : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
        nlinarith [h1, h2, abs_nonneg (p : ℤ)]
      linarith
    have hx1y1 : x.1 = y.1 := by
      have h : (x.1 : ℤ) = (y.1 : ℤ) := by linarith [hzero]
      exact_mod_cast h
    exact hxy (Prod.ext hx1y1 hy2x2.symm)
  · have h1 : (x.1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.le_of_lt_succ hx1
    have h2 : (y.1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.le_of_lt_succ hy1
    rw [abs_sub_le_iff]
    constructor <;> linarith [Int.natCast_nonneg x.1, Int.natCast_nonneg y.1]
  · have h1 : (x.2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.le_of_lt_succ hx2
    have h2 : (y.2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.le_of_lt_succ hy2
    rw [abs_sub_le_iff]
    constructor <;> linarith [Int.natCast_nonneg x.2, Int.natCast_nonneg y.2]
  · have h2 := hcoll
    simp only at h2
    push_cast
    linear_combination h2


open Matrix

theorem Conjectures.MolsTen.MarkovStationaryDistribution : ∀ (n : ℕ), 0 < n → ∀ P : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ P i j) → (∀ i, ∑ j, P i j = 1) → ∃ π : Fin n → ℝ, (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 ∧ ∀ j, π j = ∑ i, π i * P i j := by
  intro n hn P hPnn hPsum
  classical
  set M : Matrix (Fin n) (Fin n) ℝ := Matrix.of P with hM
  have hMones : M *ᵥ (fun _ => (1 : ℝ)) = (fun _ => (1 : ℝ)) := by
    funext i
    simp [Matrix.mulVec, dotProduct, hM, hPsum i]
  have hones : (M - 1) *ᵥ (fun _ => (1 : ℝ)) = 0 := by
    rw [Matrix.sub_mulVec, hMones, Matrix.one_mulVec, sub_self]
  have hones_ne : (fun _ : Fin n => (1 : ℝ)) ≠ 0 := by
    intro h
    have h0 := congrFun h ⟨0, hn⟩
    change (1 : ℝ) = 0 at h0
    exact one_ne_zero h0
  have hdet : (M - 1).det = 0 := by
    by_contra hne
    exact hones_ne (Matrix.eq_zero_of_mulVec_eq_zero hne hones)
  have hdetT : (Mᵀ - 1).det = 0 := by
    have h : Mᵀ - 1 = (M - 1)ᵀ := by
      rw [Matrix.transpose_sub, Matrix.transpose_one]
    rw [h, Matrix.det_transpose]
    exact hdet
  obtain ⟨x, hx0, hx⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdetT
  have hTx : Mᵀ *ᵥ x = x := by
    have h := hx
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h
    exact h
  have hxeq : ∀ j, x j = ∑ i, x i * P i j := by
    intro j
    have h := congrFun hTx j
    simp only [Matrix.mulVec, Matrix.transpose_apply, hM, Matrix.of_apply, dotProduct] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    ring
  set y : Fin n → ℝ := fun i => |x i| with hy
  have hyle : ∀ j, y j ≤ ∑ i, y i * P i j := by
    intro j
    rw [hy]
    simp only
    rw [hxeq j]
    calc |∑ i, x i * P i j| ≤ ∑ i, |x i * P i j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |x i| * P i j := by
        apply Finset.sum_congr rfl
        intro i _
        rw [abs_mul, abs_of_nonneg (hPnn i j)]
  have hsum_eq : ∑ j, y j = ∑ j, ∑ i, y i * P i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, hPsum i, mul_one]
  have hyeq : ∀ j, y j = ∑ i, y i * P i j := by
    have h := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (f := y) (g := fun j => ∑ i, y i * P i j)
      (fun j _ => hyle j)).mp hsum_eq
    intro j
    exact h j (Finset.mem_univ j)
  have hysum_pos : 0 < ∑ i, y i := by
    apply Finset.sum_pos' (fun i _ => abs_nonneg (x i))
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hx0 (funext h)
    exact ⟨i, Finset.mem_univ i, abs_pos.mpr hi⟩
  refine ⟨fun i => y i / ∑ k, y k, fun i => div_nonneg (abs_nonneg (x i)) hysum_pos.le, ?_, ?_⟩
  · rw [← Finset.sum_div, div_self hysum_pos.ne']
  · intro j
    show y j / (∑ k, y k) = ∑ i, (y i / (∑ k, y k)) * P i j
    rw [hyeq j, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring


theorem Conjectures.MolsTen.BonferroniSecondInequality : ∀ (ι α : Type) [Fintype ι] [DecidableEq ι] [DecidableEq α] (A : ι → Finset α), 2 * (∑ i, (A i).card : ℤ) - ∑ i, ∑ j ∈ Finset.univ.erase i, ((A i ∩ A j).card : ℤ) ≤ 2 * ((Finset.univ.biUnion A).card : ℤ) := by
  intro ι α _ _ _ A
  classical
  set U : Finset α := Finset.univ.biUnion A with hU
  set ind : α → ι → ℤ := fun x i => if x ∈ A i then 1 else 0 with hind
  have hcard : ∀ i, ((A i).card : ℤ) = ∑ x ∈ U, ind x i := by
    intro i
    have hsub : A i ⊆ U := by
      intro x hx
      rw [hU, Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ i, hx⟩
    rw [hind]
    simp only
    rw [← Finset.sum_filter]
    have hfilter : U.filter (fun x => x ∈ A i) = A i := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨hsub h, h⟩
    rw [hfilter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard_inter : ∀ i j, ((A i ∩ A j).card : ℤ) = ∑ x ∈ U, ind x i * ind x j := by
    intro i j
    have hsub : A i ∩ A j ⊆ U := by
      intro x hx
      rw [Finset.mem_inter] at hx
      rw [hU, Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ i, hx.1⟩
    have heq : ∀ x ∈ U, ind x i * ind x j = if x ∈ A i ∩ A j then 1 else 0 := by
      intro x _
      rw [hind]
      simp only
      by_cases hi : x ∈ A i <;> by_cases hj : x ∈ A j <;> simp [hi, hj]
    rw [Finset.sum_congr rfl heq, ← Finset.sum_filter]
    have hfilter : U.filter (fun x => x ∈ A i ∩ A j) = A i ∩ A j := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨hsub h, h⟩
    rw [hfilter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum1 : (∑ i, (A i).card : ℤ) = ∑ x ∈ U, ∑ i, ind x i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [hcard i]
  have hsum2 : (∑ i, ∑ j ∈ Finset.univ.erase i, ((A i ∩ A j).card : ℤ))
      = ∑ x ∈ U, ((∑ i, ind x i) * (∑ i, ind x i) - ∑ i, ind x i) := by
    have herase : ∀ i, (∑ j ∈ Finset.univ.erase i, ((A i ∩ A j).card : ℤ))
        = ∑ j, (if j ≠ i then ∑ x ∈ U, ind x i * ind x j else 0) := by
      intro i
      rw [← Finset.sum_filter]
      have hfilter : Finset.univ.filter (fun j => ¬ j = i) = Finset.univ.erase i := by
        ext j
        simp [Finset.mem_erase, eq_comm]
      rw [hfilter]
      apply Finset.sum_congr rfl
      intro j _
      rw [hcard_inter i j]
    have step1 : (∑ i, ∑ j ∈ Finset.univ.erase i, ((A i ∩ A j).card : ℤ))
        = ∑ x ∈ U, ∑ i, ∑ j, (if j ≠ i then ind x i * ind x j else 0) := by
      have e0 : (∑ i, ∑ j ∈ Finset.univ.erase i, ((A i ∩ A j).card : ℤ))
          = ∑ i, ∑ j, ∑ x ∈ U, (if j ≠ i then ind x i * ind x j else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [herase i]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hji : j = i <;> simp [hji]
      have e1 : (∑ i, ∑ j, ∑ x ∈ U, (if j ≠ i then ind x i * ind x j else 0))
          = ∑ i, ∑ x ∈ U, ∑ j, (if j ≠ i then ind x i * ind x j else 0) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      have e2 : (∑ i, ∑ x ∈ U, ∑ j, (if j ≠ i then ind x i * ind x j else 0))
          = ∑ x ∈ U, ∑ i, ∑ j, (if j ≠ i then ind x i * ind x j else 0) :=
        Finset.sum_comm
      rw [e0, e1, e2]
    rw [step1]
    apply Finset.sum_congr rfl
    intro x _
    have hdiag : ∀ i, ind x i * ind x i = ind x i := by
      intro i
      rw [hind]
      simp only
      by_cases hi : x ∈ A i <;> simp [hi]
    have hprod : (∑ i, ind x i) * (∑ i, ind x i)
        = (∑ i, ∑ j, (if j ≠ i then ind x i * ind x j else 0)) + ∑ i, ind x i := by
      rw [Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hsplit : (∑ j, ind x i * ind x j)
          = (∑ j, (if j ≠ i then ind x i * ind x j else 0)) + ind x i := by
        have h := Finset.sum_erase_add Finset.univ (fun j => ind x i * ind x j) (Finset.mem_univ i)
        rw [hdiag i] at h
        have herase2 : (∑ j ∈ Finset.univ.erase i, ind x i * ind x j)
            = ∑ j, (if j ≠ i then ind x i * ind x j else 0) := by
          rw [← Finset.sum_filter]
          have hfilter : Finset.univ.filter (fun j => ¬ j = i) = Finset.univ.erase i := by
            ext j
            simp [Finset.mem_erase, eq_comm]
          rw [hfilter]
        rw [herase2] at h
        linarith [h]
      exact hsplit
    linarith [hprod]
  have hUcard : (U.card : ℤ) = ∑ x ∈ U, (1 : ℤ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum1, hsum2, hUcard, Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro x hx
  set m : ℤ := ∑ i, ind x i with hm
  have hm1 : 1 ≤ m := by
    rw [hU, Finset.mem_biUnion] at hx
    obtain ⟨i, _, hi⟩ := hx
    have hterm : ind x i = 1 := by
      rw [hind]
      simp only
      rw [if_pos hi]
    have hle : ind x i ≤ m := by
      apply Finset.single_le_sum (fun j _ => by
        rw [hind]
        simp only
        split <;> norm_num) (Finset.mem_univ i)
    rw [hterm] at hle
    exact hle
  have hnonneg : 0 ≤ (m - 1) * (m - 2) := by
    rcases eq_or_lt_of_le hm1 with h | h
    · have : m = 1 := h.symm
      rw [this]
      norm_num
    · have h2 : 2 ≤ m := h
      exact mul_nonneg (by linarith) (by linarith)
  nlinarith [hnonneg]


open scoped Pointwise

theorem Conjectures.MolsTen.SumsetIntegerLowerBound : ∀ A B : Finset ℤ, A.Nonempty → B.Nonempty → A.card + B.card - 1 ≤ (A + B).card := by
  intro A B hA hB
  obtain ⟨amax, hamax_mem, hamax⟩ := Finset.exists_max_image A id hA
  obtain ⟨bmin, hbmin_mem, hbmin⟩ := Finset.exists_min_image B id hB
  simp only [id] at hamax hbmin
  set S1 : Finset ℤ := A.image (fun a => a + bmin) with hS1
  set S2 : Finset ℤ := B.image (fun b => amax + b) with hS2
  have hS1card : S1.card = A.card := by
    rw [hS1, Finset.card_image_of_injective]
    intro a a' h
    simp only at h
    linarith [h]
  have hS2card : S2.card = B.card := by
    rw [hS2, Finset.card_image_of_injective]
    intro b b' h
    simp only at h
    linarith [h]
  have hunion_sub : S1 ∪ S2 ⊆ A + B := by
    intro x hx
    rw [Finset.mem_union] at hx
    rw [Finset.mem_add]
    rcases hx with hx | hx
    · rw [hS1, Finset.mem_image] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨a, ha, bmin, hbmin_mem, rfl⟩
    · rw [hS2, Finset.mem_image] at hx
      obtain ⟨b, hb, rfl⟩ := hx
      exact ⟨amax, hamax_mem, b, hb, rfl⟩
  have hinter : S1 ∩ S2 = {amax + bmin} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · intro hx
      obtain ⟨hx1, hx2⟩ := hx
      rw [hS1, Finset.mem_image] at hx1
      rw [hS2, Finset.mem_image] at hx2
      obtain ⟨a, ha, ha_eq⟩ := hx1
      obtain ⟨b, hb, hb_eq⟩ := hx2
      have h1 : a ≤ amax := hamax a ha
      have h2 : bmin ≤ b := hbmin b hb
      have h3 : a + bmin = amax + b := by rw [ha_eq, hb_eq]
      have h4 : a = amax := by linarith
      rw [← ha_eq, h4]
    · intro hx
      rw [hx]
      constructor
      · rw [hS1, Finset.mem_image]
        exact ⟨amax, hamax_mem, rfl⟩
      · rw [hS2, Finset.mem_image]
        exact ⟨bmin, hbmin_mem, rfl⟩
  have hcard_union : (S1 ∪ S2).card + 1 = A.card + B.card := by
    have h := Finset.card_union_add_card_inter S1 S2
    rw [hinter, Finset.card_singleton, hS1card, hS2card] at h
    omega
  have hle : (S1 ∪ S2).card ≤ (A + B).card := Finset.card_le_card hunion_sub
  omega


theorem Conjectures.MolsTen.BellmanContraction : ∀ (S A : Type) [Fintype S] [Fintype A] [Nonempty A] (r : S → A → ℝ) (P : S → A → S → ℝ) (γ D : ℝ) (f g : S → ℝ), 0 ≤ γ → (∀ s a t, 0 ≤ P s a t) → (∀ s a, ∑ t, P s a t = 1) → (∀ t, |f t - g t| ≤ D) → ∀ s, |(Finset.univ.sup' Finset.univ_nonempty (fun a => r s a + γ * ∑ t, P s a t * f t)) - (Finset.univ.sup' Finset.univ_nonempty (fun a => r s a + γ * ∑ t, P s a t * g t))| ≤ γ * D := by
  intro S A _ _ _ r P γ D f g hγ hPnn hPsum hfg s
  have hD : 0 ≤ D := le_trans (abs_nonneg (f s - g s)) (hfg s)
  have hkey : ∀ (u v : S → ℝ), (∀ t, u t ≤ v t + D) →
      (Finset.univ.sup' Finset.univ_nonempty (fun a => r s a + γ * ∑ t, P s a t * u t))
        ≤ (Finset.univ.sup' Finset.univ_nonempty (fun a => r s a + γ * ∑ t, P s a t * v t)) + γ * D := by
    intro u v huv
    apply Finset.sup'_le
    intro a _
    have hsum_le : ∑ t, P s a t * u t ≤ ∑ t, P s a t * v t + D := by
      calc ∑ t, P s a t * u t ≤ ∑ t, P s a t * (v t + D) := by
            apply Finset.sum_le_sum
            intro t _
            exact mul_le_mul_of_nonneg_left (huv t) (hPnn s a t)
        _ = (∑ t, P s a t * v t) + (∑ t, P s a t * D) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro t _
            ring
        _ = ∑ t, P s a t * v t + D := by
            rw [← Finset.sum_mul, hPsum s a, one_mul]
    have hle_sup : r s a + γ * ∑ t, P s a t * v t
        ≤ Finset.univ.sup' Finset.univ_nonempty (fun a => r s a + γ * ∑ t, P s a t * v t) :=
      Finset.le_sup' (fun a => r s a + γ * ∑ t, P s a t * v t) (Finset.mem_univ a)
    have hγmul : γ * (∑ t, P s a t * u t) ≤ γ * (∑ t, P s a t * v t) + γ * D := by
      have h := mul_le_mul_of_nonneg_left hsum_le hγ
      rw [mul_add] at h
      exact h
    linarith [hle_sup, hγmul]
  have h1 := hkey f g (fun t => by
    have h := abs_le.mp (hfg t)
    linarith [h.2])
  have h2 := hkey g f (fun t => by
    have h := abs_le.mp (hfg t)
    linarith [h.1])
  rw [abs_le]
  constructor <;> linarith [h1, h2]


theorem Conjectures.MolsTen.DirichletApproximation : ∀ (α : ℝ) (N : ℕ), 0 < N → ∃ q : ℕ, ∃ p : ℤ, 1 ≤ q ∧ q ≤ N ∧ |(q : ℝ) * α - (p : ℝ)| < 1 / (N : ℝ) := by
  intro α N hN
  have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlt : (Finset.range N).card < (Finset.range (N + 1)).card := by
    rw [Finset.card_range, Finset.card_range]
    omega
  obtain ⟨i, hi, j, hj, hij, hcoll⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
      (f := fun k : ℕ => ⌊(N : ℝ) * Int.fract ((k : ℝ) * α)⌋₊)
      (by
        intro k _
        show ⌊(N : ℝ) * Int.fract ((k : ℝ) * α)⌋₊ ∈ Finset.range N
        rw [Finset.mem_range, Nat.floor_lt (by positivity)]
        have h1 : Int.fract ((k : ℝ) * α) < 1 := Int.fract_lt_one _
        have h2 : (0 : ℝ) ≤ (N : ℝ) := hNreal.le
        calc (N : ℝ) * Int.fract ((k : ℝ) * α) < (N : ℝ) * 1 :=
              mul_lt_mul_of_pos_left h1 hNreal
          _ = (N : ℝ) := mul_one _)
  rw [Finset.mem_range] at hi hj
  have key : ∀ i j : ℕ, i < j → j ≤ N →
      ⌊(N : ℝ) * Int.fract ((i : ℝ) * α)⌋₊ = ⌊(N : ℝ) * Int.fract ((j : ℝ) * α)⌋₊ →
      ∃ q : ℕ, ∃ p : ℤ, 1 ≤ q ∧ q ≤ N ∧ |(q : ℝ) * α - (p : ℝ)| < 1 / (N : ℝ) := by
    intro i j hlt_ij hj hcoll
    refine ⟨j - i, ⌊(j : ℝ) * α⌋ - ⌊(i : ℝ) * α⌋, by omega, by omega, ?_⟩
    have hbucket : ⌊(N : ℝ) * Int.fract ((i : ℝ) * α)⌋₊
        = ⌊(N : ℝ) * Int.fract ((j : ℝ) * α)⌋₊ := hcoll
    have hfi_nonneg : 0 ≤ (N : ℝ) * Int.fract ((i : ℝ) * α) :=
      mul_nonneg hNreal.le (Int.fract_nonneg _)
    have hfj_nonneg : 0 ≤ (N : ℝ) * Int.fract ((j : ℝ) * α) :=
      mul_nonneg hNreal.le (Int.fract_nonneg _)
    have hi_lo : (⌊(N : ℝ) * Int.fract ((i : ℝ) * α)⌋₊ : ℝ)
        ≤ (N : ℝ) * Int.fract ((i : ℝ) * α) := Nat.floor_le hfi_nonneg
    have hi_hi : (N : ℝ) * Int.fract ((i : ℝ) * α)
        < (⌊(N : ℝ) * Int.fract ((i : ℝ) * α)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hj_lo : (⌊(N : ℝ) * Int.fract ((j : ℝ) * α)⌋₊ : ℝ)
        ≤ (N : ℝ) * Int.fract ((j : ℝ) * α) := Nat.floor_le hfj_nonneg
    have hj_hi : (N : ℝ) * Int.fract ((j : ℝ) * α)
        < (⌊(N : ℝ) * Int.fract ((j : ℝ) * α)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hbucket] at hi_lo hi_hi
    have hdiff : |(N : ℝ) * (Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α))| < 1 := by
      rw [mul_sub, abs_lt]
      constructor <;> linarith [hi_lo, hi_hi, hj_lo, hj_hi]
    have hfrac_diff : |Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α)| < 1 / (N : ℝ) := by
      rw [abs_mul, abs_of_pos hNreal] at hdiff
      rw [lt_div_iff₀ hNreal]
      calc |Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α)| * (N : ℝ)
          = (N : ℝ) * |Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α)| := by ring
        _ < 1 := hdiff
    have heq : ((j - i : ℕ) : ℝ) * α - ((⌊(j : ℝ) * α⌋ - ⌊(i : ℝ) * α⌋ : ℤ) : ℝ)
        = Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α) := by
      have hcast : ((j - i : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) := by
        rw [Nat.cast_sub hlt_ij.le]
      rw [hcast]
      push_cast
      have h1 : (j : ℝ) * α = Int.fract ((j : ℝ) * α) + (⌊(j : ℝ) * α⌋ : ℝ) := by
        rw [Int.fract_add_floor]
      have h2 : (i : ℝ) * α = Int.fract ((i : ℝ) * α) + (⌊(i : ℝ) * α⌋ : ℝ) := by
        rw [Int.fract_add_floor]
      linarith [h1, h2]
    rw [heq]
    exact hfrac_diff
  rcases lt_trichotomy i j with h | h | h
  · exact key i j h (by omega) hcoll
  · exact absurd h hij
  · exact key j i h (by omega) hcoll.symm
