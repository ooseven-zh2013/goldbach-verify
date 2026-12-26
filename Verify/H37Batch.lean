import Mathlib


theorem Conjectures.MolsTen.BollobasSkewSetPairsBound : ∀ (n m : ℕ) (A B : Fin m → Finset (Fin n)), (∀ i : Fin m, A i ∩ B i = ∅) → (∀ i j : Fin m, i ≠ j → (A i ∩ B j).Nonempty) → m ≤ 2 ^ n := by
  intro n m A B hself hcross
  have hinj : Function.Injective A := by
    intro i j hij
    by_contra hne
    obtain ⟨x, hx⟩ := hcross i j hne
    rw [hij, hself j] at hx
    exact Finset.notMem_empty x hx
  calc m = Fintype.card (Fin m) := (Fintype.card_fin m).symm
    _ ≤ Fintype.card (Finset (Fin n)) := Fintype.card_le_of_injective A hinj
    _ = 2 ^ n := by simp [Fintype.card_finset, Fintype.card_fin]


theorem Conjectures.MolsTen.EquidistantPointsSimplexBound : ∀ (n m : ℕ) (x : Fin m → Fin n → ℝ) (d : ℝ), 0 < d → (∀ i j : Fin m, i ≠ j → ∑ t : Fin n, (x i t - x j t) ^ 2 = d) → m ≤ n + 1 := by
  intro n m x d hd hpair
  rcases m with _ | m'
  · simp
  set v : Fin m' → Fin n → ℝ := fun i t => x i.succ t - x 0 t with hv
  have hnorm : ∀ i : Fin m', ∑ t : Fin n, v i t ^ 2 = d := by
    intro i
    have h := hpair i.succ 0 (Fin.succ_ne_zero i)
    exact h
  have hinner : ∀ i j : Fin m', ∑ t : Fin n, v i t * v j t = if i = j then d else d / 2 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      rw [← hnorm i]
      apply Finset.sum_congr rfl
      intro t _
      ring
    · rw [if_neg hij]
      have hne : i.succ ≠ j.succ := fun h => hij (Fin.succ_inj.mp h)
      have h := hpair i.succ j.succ hne
      have hexp : ∑ t : Fin n, (x i.succ t - x j.succ t) ^ 2
          = d + d - 2 * ∑ t : Fin n, v i t * v j t := by
        have hterm : ∀ t : Fin n, (x i.succ t - x j.succ t) ^ 2
            = v i t ^ 2 + v j t ^ 2 - 2 * (v i t * v j t) := by
          intro t
          simp only [hv]
          ring
        rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_sub_distrib,
          Finset.sum_add_distrib, ← Finset.mul_sum, hnorm i, hnorm j]
      rw [hexp] at h
      linarith [h]
  have hli : LinearIndependent ℝ v := by
    rw [linearIndependent_iff']
    intro s g hg j hj
    set G := ∑ i ∈ s, g i with hG
    have heq : ∀ j ∈ s, g j + G = 0 := by
      intro j hj
      have h1 : ∑ i ∈ s, g i * (∑ t : Fin n, v j t * v i t) = 0 := by
        have hpoint : ∀ t : Fin n, ∑ i ∈ s, g i * v i t = 0 := by
          intro t
          have h := congrFun hg t
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
          exact h
        have h0 : ∑ t : Fin n, v j t * (∑ i ∈ s, g i * v i t) = 0 := by
          simp [hpoint]
        have hswap : ∑ t : Fin n, v j t * (∑ i ∈ s, g i * v i t)
            = ∑ i ∈ s, g i * (∑ t : Fin n, v j t * v i t) := by
          rw [Finset.sum_congr rfl (g := fun t => ∑ i ∈ s, v j t * (g i * v i t))
            (fun t _ => Finset.mul_sum s _ _)]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t _
          ring
        rw [hswap] at h0
        exact h0
      have h2 : ∑ i ∈ s, g i * (if j = i then d else d / 2) = 0 := by
        rw [← h1]
        apply Finset.sum_congr rfl
        intro i _
        rw [hinner j i]
      have h3 : (∑ i ∈ s, g i * (if j = i then d else d / 2))
          = (d / 2) * (g j + G) := by
        have hsplit : g j * d + ∑ i ∈ s.erase j,
              g i * (if j = i then d else d / 2)
            = ∑ i ∈ s, g i * (if j = i then d else d / 2) := by
          have h := Finset.add_sum_erase s
            (fun i => g i * (if j = i then d else d / 2)) hj
          simpa using h
        have hdiff : ∑ i ∈ s.erase j, g i * (if j = i then d else d / 2)
            = (d / 2) * ∑ i ∈ s.erase j, g i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          simp only [Finset.mem_erase] at hi
          rw [if_neg (Ne.symm hi.1)]
          ring
        have hG' : G = g j + ∑ i ∈ s.erase j, g i := by
          rw [hG]
          exact (Finset.add_sum_erase s g hj).symm
        calc (∑ i ∈ s, g i * (if j = i then d else d / 2))
            = g j * d + ∑ i ∈ s.erase j,
              g i * (if j = i then d else d / 2) := hsplit.symm
          _ = (d / 2) * (g j + G) := by
              rw [hdiff, hG']
              ring
      rw [h3] at h2
      have hd2 : d / 2 ≠ 0 := by linarith [hd]
      exact (mul_eq_zero.mp h2).resolve_left hd2
    have hG0 : G = 0 := by
      have hsum : ∑ j ∈ s, (g j + G) = 0 := by
        rw [Finset.sum_congr rfl heq]
        simp
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
      have hcard : (0 : ℝ) < s.card + 1 := by
        have : 0 ≤ (s.card : ℝ) := by exact_mod_cast Nat.zero_le _
        linarith
      have hcoeff : ((s.card : ℝ) + 1) * G = 0 := by
        rw [hG] at hsum ⊢
        linarith [hsum]
      exact (mul_eq_zero.mp hcoeff).resolve_left (ne_of_gt hcard)
    have hj0 := heq j hj
    rw [hG0] at hj0
    simpa using hj0
  have hle := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hle
  have hfin : Module.finrank ℝ (Fin n → ℝ) = n := by
    simp [Module.finrank_pi_fintype]
  rw [hfin] at hle
  omega


theorem Conjectures.MolsTen.ZeroSumConsecutiveSubsequence : ∀ (n : ℕ) (a : ℕ → ℤ), 0 < n → ∃ i j : ℕ, i < j ∧ j ≤ n ∧ (n : ℤ) ∣ ∑ k ∈ Finset.Ico i j, a k := by
  intro n a hn
  haveI : NeZero n := ⟨ne_of_gt hn⟩
  set S : ℕ → ℤ := fun t => ∑ k ∈ Finset.range t, a k with hS
  set f : Fin (n + 1) → ZMod n := fun t => (S t.val : ZMod n) with hf
  have hcard : Fintype.card (ZMod n) < Fintype.card (Fin (n + 1)) := by
    simp [ZMod.card n]
  obtain ⟨u, v, hne, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hval : u.val ≠ v.val := fun h => hne (Fin.ext h)
  have key : ∀ i j : ℕ, i < j → j ≤ n → (S i : ZMod n) = (S j : ZMod n) →
      ∃ i' j' : ℕ, i' < j' ∧ j' ≤ n ∧ (n : ℤ) ∣ ∑ k ∈ Finset.Ico i' j', a k := by
    intro i j hij hjn hEq'
    refine ⟨i, j, hij, hjn, ?_⟩
    have hsum : ∑ k ∈ Finset.Ico i j, a k = S j - S i := by
      rw [hS]
      exact Finset.sum_Ico_eq_sub a (le_of_lt hij)
    rw [hsum]
    have hzero : ((S j - S i : ℤ) : ZMod n) = 0 := by
      rw [Int.cast_sub, ← hEq']
      simp
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (S j - S i) n).mp hzero
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · exact key u.val v.val hlt (Nat.le_of_lt_succ v.isLt) hEq
  · exact key v.val u.val hgt (Nat.le_of_lt_succ u.isLt) hEq.symm


theorem Conjectures.MolsTen.ChebyshevSumInequality : ∀ (n : ℕ) (a b : Fin n → ℝ), Monotone a → Monotone b → (∑ i : Fin n, a i) * (∑ i : Fin n, b i) ≤ (n : ℝ) * ∑ i : Fin n, a i * b i := by
  intro n a b ha hb
  have hterm : ∀ i j : Fin n, 0 ≤ (a i - a j) * (b i - b j) := by
    intro i j
    rcases le_total i j with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ha h)) (sub_nonpos.mpr (hb h))
    · exact mul_nonneg (sub_nonneg.mpr (ha h)) (sub_nonneg.mpr (hb h))
  have hsum : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (a i - a j) * (b i - b j) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hterm i j))
  have h1 : ∑ i : Fin n, ∑ j : Fin n, a i * b i = (n : ℝ) * ∑ i : Fin n, a i * b i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : ∑ i : Fin n, ∑ j : Fin n, a i * b j
      = (∑ i : Fin n, a i) * (∑ j : Fin n, b j) :=
    (Finset.sum_mul_sum Finset.univ Finset.univ a b).symm
  have h3 : ∑ i : Fin n, ∑ j : Fin n, a j * b i
      = (∑ i : Fin n, a i) * (∑ j : Fin n, b j) := by
    rw [Finset.sum_comm]
    rw [mul_comm]
    exact (Finset.sum_mul_sum Finset.univ Finset.univ b a).symm
  have h4 : ∑ i : Fin n, ∑ j : Fin n, a j * b j = (n : ℝ) * ∑ j : Fin n, a j * b j := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hexp : ∑ i : Fin n, ∑ j : Fin n, (a i - a j) * (b i - b j)
      = 2 * ((n : ℝ) * ∑ i : Fin n, a i * b i
        - (∑ i : Fin n, a i) * (∑ i : Fin n, b i)) := by
    have hterm' : ∀ i j : Fin n, (a i - a j) * (b i - b j)
        = a i * b i - a i * b j - a j * b i + a j * b j := by
      intro i j
      ring
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hterm' i j))]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [h1, h2, h3, h4]
    ring
  rw [hexp] at hsum
  linarith [hsum]


theorem Conjectures.MolsTen.GershgorinDiscTheorem : ∀ (n : ℕ) (A : Fin n → Fin n → ℂ) (v : Fin n → ℂ) (lam : ℂ), v ≠ 0 → (∀ i : Fin n, ∑ j : Fin n, A i j * v j = lam * v i) → ∃ i : Fin n, ‖lam - A i i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ := by
  intro n A v lam hv heig
  obtain ⟨i0, hi0⟩ : ∃ i : Fin n, v i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hv (funext h)
  obtain ⟨i, _, himax⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖)
    ⟨i0, Finset.mem_univ i0⟩
  have hvi : v i ≠ 0 := by
    intro hzero
    have hnorm0 : ‖v i‖ = 0 := by rw [hzero]; simp
    have hall : ∀ j : Fin n, v j = 0 := by
      intro j
      have hle := himax j (Finset.mem_univ j)
      rw [hnorm0] at hle
      have : ‖v j‖ = 0 := le_antisymm hle (norm_nonneg _)
      exact norm_eq_zero.mp this
    exact hv (funext hall)
  have hpos : 0 < ‖v i‖ := norm_pos_iff.mpr hvi
  refine ⟨i, ?_⟩
  have hEq : (lam - A i i) * v i = ∑ j ∈ Finset.univ.erase i, A i j * v j := by
    have hsplit : A i i * v i + ∑ j ∈ Finset.univ.erase i, A i j * v j
        = ∑ j : Fin n, A i j * v j :=
      Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)
    rw [heig i] at hsplit
    linear_combination hsplit
  have hnorm : ‖lam - A i i‖ * ‖v i‖
      ≤ (∑ j ∈ Finset.univ.erase i, ‖A i j‖) * ‖v i‖ := by
    calc ‖lam - A i i‖ * ‖v i‖ = ‖(lam - A i i) * v i‖ := (norm_mul _ _).symm
      _ = ‖∑ j ∈ Finset.univ.erase i, A i j * v j‖ := by rw [hEq]
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j * v j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ := by
          apply Finset.sum_congr rfl
          intro j _
          rw [norm_mul]
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v i‖ := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_left (himax j (Finset.mem_univ j)) (norm_nonneg _)
      _ = (∑ j ∈ Finset.univ.erase i, ‖A i j‖) * ‖v i‖ := (Finset.sum_mul _ _ _).symm
  exact le_of_mul_le_mul_right hnorm hpos


theorem Conjectures.MolsTen.TsirelsonChshBound : ∀ (n : ℕ) (a0 a1 b0 b1 : Fin n → ℝ), (∑ t : Fin n, a0 t ^ 2 = 1) → (∑ t : Fin n, a1 t ^ 2 = 1) → (∑ t : Fin n, b0 t ^ 2 = 1) → (∑ t : Fin n, b1 t ^ 2 = 1) → |∑ t : Fin n, (a0 t * b0 t + a0 t * b1 t + a1 t * b0 t - a1 t * b1 t)| ≤ 2 * Real.sqrt 2 := by
  intro n a0 a1 b0 b1 ha0 ha1 hb0 hb1
  set u : Fin n → ℝ := fun t => b0 t + b1 t with hu
  set w : Fin n → ℝ := fun t => b0 t - b1 t with hw
  set p : ℝ := ∑ t : Fin n, u t ^ 2 with hp
  set q : ℝ := ∑ t : Fin n, w t ^ 2 with hq
  have hp0 : 0 ≤ p := Finset.sum_nonneg (fun t _ => sq_nonneg _)
  have hq0 : 0 ≤ q := Finset.sum_nonneg (fun t _ => sq_nonneg _)
  have hpq : p + q = 4 := by
    have hterm : ∀ t : Fin n, u t ^ 2 + w t ^ 2 = 2 * (b0 t ^ 2 + b1 t ^ 2) := by
      intro t
      simp only [hu, hw]
      ring
    have hsum : p + q = ∑ t : Fin n, (u t ^ 2 + w t ^ 2) := by
      rw [hp, hq, Finset.sum_add_distrib]
    rw [hsum, Finset.sum_congr rfl (fun t _ => hterm t), ← Finset.mul_sum,
      Finset.sum_add_distrib, hb0, hb1]
    norm_num
  have hS : (∑ t : Fin n, (a0 t * b0 t + a0 t * b1 t + a1 t * b0 t - a1 t * b1 t))
      = (∑ t : Fin n, a0 t * u t) + ∑ t : Fin n, a1 t * w t := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    simp only [hu, hw]
    ring
  have hc1 : (∑ t : Fin n, a0 t * u t) ^ 2 ≤ p := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a0 u
    rw [ha0] at h
    simpa [hp] using h
  have hc2 : (∑ t : Fin n, a1 t * w t) ^ 2 ≤ q := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a1 w
    rw [ha1] at h
    simpa [hq] using h
  have habs1 : |∑ t : Fin n, a0 t * u t| ≤ Real.sqrt p := by
    calc |∑ t : Fin n, a0 t * u t| = Real.sqrt ((∑ t : Fin n, a0 t * u t) ^ 2) :=
          (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt p := Real.sqrt_le_sqrt hc1
  have habs2 : |∑ t : Fin n, a1 t * w t| ≤ Real.sqrt q := by
    calc |∑ t : Fin n, a1 t * w t| = Real.sqrt ((∑ t : Fin n, a1 t * w t) ^ 2) :=
          (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt q := Real.sqrt_le_sqrt hc2
  have hle : |∑ t : Fin n, (a0 t * b0 t + a0 t * b1 t + a1 t * b0 t - a1 t * b1 t)|
      ≤ Real.sqrt p + Real.sqrt q := by
    rw [hS]
    exact le_trans (abs_add _ _) (by linarith [habs1, habs2])
  have hsqrt_sq : (Real.sqrt p + Real.sqrt q) ^ 2 ≤ 8 := by
    have h2 : 2 * (Real.sqrt p * Real.sqrt q) ≤ p + q := by
      have h := two_mul_le_add_sq (Real.sqrt p) (Real.sqrt q)
      rw [Real.sq_sqrt hp0, Real.sq_sqrt hq0] at h
      exact h
    have hexp : (Real.sqrt p + Real.sqrt q) ^ 2
        = p + q + 2 * (Real.sqrt p * Real.sqrt q) := by
      rw [Real.sq_sqrt hp0, Real.sq_sqrt hq0]
      ring
    rw [hexp]
    linarith [h2, hpq]
  have hnn : 0 ≤ Real.sqrt p + Real.sqrt q :=
    by positivity
  have hsq : |∑ t : Fin n, (a0 t * b0 t + a0 t * b1 t + a1 t * b0 t - a1 t * b1 t)| ^ 2
      ≤ (2 * Real.sqrt 2) ^ 2 := by
    have htarget : (2 * Real.sqrt 2) ^ 2 = 8 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [htarget]
    have hmul := mul_le_mul hle hle (abs_nonneg _) hnn
    nlinarith [hmul, hsqrt_sq]
  exact abs_le_of_sq_le_sq hsq (by positivity)


theorem Conjectures.MolsTen.QuasiSymmetricSecondMoment : ∀ (v b k lam : ℕ) (B : Fin b → Finset (Fin v)) (t : Fin b), (∀ i : Fin b, (B i).card = k) → (∀ p q : Fin v, p ≠ q → (Finset.univ.filter (fun i => p ∈ B i ∧ q ∈ B i)).card = lam) → 1 ≤ lam → ∑ i ∈ Finset.univ.erase t, (B i ∩ B t).card * ((B i ∩ B t).card - 1) = k * (k - 1) * (lam - 1) := by
  intro v b k lam B t hcard hpair hlam
  classical
  set T : Finset (Σ _ : Fin b, Fin v × Fin v) :=
    (Finset.univ.erase t).sigma (fun i =>
      ((B i ∩ B t).sigma (fun p => (B i ∩ B t).erase p)).image
        (fun pq => (pq.1, pq.2))) with hT
  set U : Finset (Σ _ : Fin v, Fin v × Fin b) :=
    (B t).sigma (fun p =>
      (((B t).erase p).sigma (fun q =>
        (Finset.univ.filter (fun i => p ∈ B i ∧ q ∈ B i)).erase t)).image
        (fun qi => (qi.1, qi.2))) with hU
  have hTcard : T.card
      = ∑ i ∈ Finset.univ.erase t, (B i ∩ B t).card * ((B i ∩ B t).card - 1) := by
    rw [hT, Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_sigma]
      have hterm : ∀ p ∈ B i ∩ B t, ((B i ∩ B t).erase p).card
          = (B i ∩ B t).card - 1 := by
        intro p hp
        rw [Finset.card_erase_of_mem hp]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    · intro x y hxy
      simp only [Prod.mk.injEq] at hxy
      exact Sigma.ext hxy.1 (by simp [hxy.2])
  have hUcard : U.card = k * (k - 1) * (lam - 1) := by
    rw [hU, Finset.card_sigma]
    have hinner : ∀ p ∈ B t,
        ((((B t).erase p).sigma (fun q =>
          (Finset.univ.filter (fun i => p ∈ B i ∧ q ∈ B i)).erase t)).image
          (fun qi => (qi.1, qi.2))).card = (k - 1) * (lam - 1) := by
      intro p hp
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_sigma]
        have hterm : ∀ q ∈ (B t).erase p,
            ((Finset.univ.filter (fun i => p ∈ B i ∧ q ∈ B i)).erase t).card
            = lam - 1 := by
          intro q hq
          simp only [Finset.mem_erase] at hq
          have htmem : t ∈ Finset.univ.filter (fun i => p ∈ B i ∧ q ∈ B i) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hp, hq.2⟩
          rw [Finset.card_erase_of_mem htmem, hpair p q (Ne.symm hq.1)]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem hp, hcard t]
      · intro x y hxy
        simp only [Prod.mk.injEq] at hxy
        exact Sigma.ext hxy.1 (by simp [hxy.2])
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, hcard t]
    ring
  have hbij : T.card = U.card := by
    apply Finset.card_bij (fun x _ => (⟨x.2.1, x.2.2, x.1⟩ : Σ _ : Fin v, Fin v × Fin b))
    · intro x hx
      obtain ⟨i, p, q⟩ := x
      simp only [hT, Finset.mem_sigma, Finset.mem_erase, Finset.mem_univ,
        Finset.mem_image, and_true] at hx
      obtain ⟨hit, ⟨p', q'⟩, hpq, hpqEq⟩ := hx
      simp only [Finset.mem_sigma, Finset.mem_erase] at hpq
      simp only [Prod.mk.injEq] at hpqEq
      obtain ⟨rfl, rfl⟩ := hpqEq
      obtain ⟨hp, hq⟩ := hpq
      simp only [Finset.mem_inter] at hp hq
      simp only [hU, Finset.mem_sigma, Finset.mem_image]
      refine ⟨hp.2, ⟨q, i⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_erase, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨⟨hq.1, hp.2, hq.2⟩, hit, hp.1, hq.1⟩
    · intro x hx y hy hxy
      obtain ⟨i, p, q⟩ := x
      obtain ⟨i', p', q'⟩ := y
      simp only [Sigma.mk.inj_iff, Prod.mk.injEq] at hxy
      obtain ⟨rfl, rfl, rfl⟩ := hxy
      rfl
    · intro y hy
      obtain ⟨p, q, i⟩ := y
      simp only [hU, Finset.mem_sigma, Finset.mem_image] at hy
      obtain ⟨hp, ⟨q', i'⟩, hqi, hqiEq⟩ := hy
      simp only [Finset.mem_sigma, Finset.mem_erase, Finset.mem_filter,
        Finset.mem_univ, true_and] at hqi
      simp only [Prod.mk.injEq] at hqiEq
      obtain ⟨rfl, rfl⟩ := hqiEq
      obtain ⟨⟨hqne, hq⟩, hit, hpi, hqi'⟩ := hqi
      refine ⟨⟨i, p, q⟩, ?_, rfl⟩
      simp only [hT, Finset.mem_sigma, Finset.mem_erase, Finset.mem_univ,
        Finset.mem_image, and_true]
      refine ⟨hit, ⟨p, q⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_erase, Finset.mem_inter]
      exact ⟨⟨hpi, hp⟩, hqne, hqi', hq⟩
  rw [hTcard, hUcard] at hbij
  exact hbij


theorem Conjectures.MolsTen.GeneralizedQuadranglePointCount : ∀ (v b s t : ℕ) (L : Fin b → Finset (Fin v)), 0 < b → (∀ l : Fin b, (L l).card = s + 1) → (∀ p : Fin v, (Finset.univ.filter (fun l => p ∈ L l)).card = t + 1) → (∀ l l' : Fin b, ∀ p q : Fin v, p ≠ q → p ∈ L l → q ∈ L l → p ∈ L l' → q ∈ L l' → l = l') → (∀ l : Fin b, ∀ p : Fin v, p ∉ L l → ∃! q : Fin v, q ∈ L l ∧ ∃ l' : Fin b, p ∈ L l' ∧ q ∈ L l') → v = (s + 1) * (s * t + 1) := by
  intro v b s t L hb hline hpoint htwo hax
  classical
  set l0 : Fin b := ⟨0, hb⟩ with hl0
  set P : Finset (Σ _ : Fin v, Fin b) :=
    (L l0).sigma (fun p => (Finset.univ.filter (fun l => p ∈ L l)).erase l0) with hP
  set W : Finset (Fin v) := P.biUnion (fun x => (L x.2).erase x.1) with hW
  have hPcard : P.card = (s + 1) * t := by
    rw [hP, Finset.card_sigma]
    have hterm : ∀ p ∈ L l0,
        ((Finset.univ.filter (fun l => p ∈ L l)).erase l0).card = t := by
      intro p hp
      have hmem : l0 ∈ Finset.univ.filter (fun l => p ∈ L l) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hp
      rw [Finset.card_erase_of_mem hmem, hpoint p]
      simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hline l0]
  have hdisjP : ∀ x ∈ P, ∀ y ∈ P, x ≠ y →
      Disjoint ((L x.2).erase x.1) ((L y.2).erase y.1) := by
    intro x hx y hy hxy
    obtain ⟨px, lx⟩ := x
    obtain ⟨py, ly⟩ := y
    simp only [hP, Finset.mem_sigma, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx hy
    obtain ⟨hpx0, hlxne, hpxlx⟩ := hx
    obtain ⟨hpy0, hlyne, hpyly⟩ := hy
    rw [Finset.disjoint_left]
    intro q hqx hqy
    simp only [Finset.mem_erase] at hqx hqy
    have hq0 : q ∉ L l0 := by
      intro hq0
      exact hlxne (htwo l0 lx q px hqx.1 hq0 hpx0 hqx.2 hpxlx).symm
    have hpxeq : px = py := by
      obtain ⟨r, hr, huniq⟩ := hax l0 q hq0
      have h1 : px = r := huniq px ⟨hpx0, lx, hqx.2, hpxlx⟩
      have h2 : py = r := huniq py ⟨hpy0, ly, hqy.2, hpyly⟩
      rw [h1, h2]
    have hlxeq : lx = ly := by
      apply htwo lx ly px q (Ne.symm hqx.1) hpxlx hqx.2
      · rw [hpxeq]; exact hpyly
      · exact hqy.2
    exact hxy (by simp [hpxeq, hlxeq])
  have hWcard : W.card = (s + 1) * t * s := by
    rw [hW, Finset.card_biUnion hdisjP]
    have hterm : ∀ x ∈ P, ((L x.2).erase x.1).card = s := by
      intro x hx
      obtain ⟨px, lx⟩ := x
      simp only [hP, Finset.mem_sigma, Finset.mem_erase, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx
      rw [Finset.card_erase_of_mem hx.2.2, hline lx]
      simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hPcard]
  have hcover : Finset.univ ⊆ L l0 ∪ W := by
    intro q _
    by_cases hq : q ∈ L l0
    · exact Finset.mem_union_left W hq
    · obtain ⟨r, ⟨hr0, l', hql', hrl'⟩, -⟩ := hax l0 q hq
      have hl'ne : l' ≠ l0 := by
        intro h
        rw [h] at hql'
        exact hq hql'
      have hqr : q ≠ r := by
        intro h
        rw [h] at hq
        exact hq hr0
      apply Finset.mem_union_right
      rw [hW, Finset.mem_biUnion]
      refine ⟨⟨r, l'⟩, ?_, ?_⟩
      · simp only [hP, Finset.mem_sigma, Finset.mem_erase, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨hr0, hl'ne, hrl'⟩
      · simp only [Finset.mem_erase]
        exact ⟨hqr, hql'⟩
  have hdisj : Disjoint (L l0) W := by
    rw [Finset.disjoint_left]
    intro q hq0 hqW
    rw [hW, Finset.mem_biUnion] at hqW
    obtain ⟨⟨r, l'⟩, hmem, hq⟩ := hqW
    simp only [hP, Finset.mem_sigma, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_univ, true_and] at hmem
    simp only [Finset.mem_erase] at hq
    exact hmem.2.1 (htwo l0 l' q r hq.1 hq0 hmem.1 hq.2 hmem.2.2).symm
  have hunion : L l0 ∪ W = Finset.univ :=
    Finset.eq_univ_of_forall (fun q => hcover (Finset.mem_univ q))
  have hv : v = (L l0).card + W.card := by
    have h := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  rw [hline l0, hWcard] at hv
  rw [hv]
  ring
