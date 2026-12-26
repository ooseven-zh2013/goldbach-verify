import Mathlib

theorem Conjectures.MolsTen.WhistPartnerRoundCount : ∀ (v r : ℕ), 0 < v → 0 < r → ∀ p : Fin r → Fin v → Fin v, (∀ t : Fin r, ∀ a : Fin v, p t a ≠ a) → (∀ t : Fin r, ∀ a : Fin v, p t (p t a) = a) → (∀ a b : Fin v, a ≠ b → ∃! t : Fin r, p t a = b) → r + 1 = v ∧ Even v := by
  intro v r hv hr p hne hinv huniq
  classical
  set a0 : Fin v := ⟨0, hv⟩ with ha0
  -- rounds correspond bijectively to the other players via partners of a0
  have hinj : Function.Injective (fun t : Fin r => (⟨p t a0, hne t a0⟩ : {b : Fin v // b ≠ a0})) := by
    intro t s hts
    have h : p t a0 = p s a0 := congrArg Subtype.val hts
    obtain ⟨u, hu, huniq_u⟩ := huniq a0 (p t a0) (Ne.symm (hne t a0))
    have ht : t = u := huniq_u t rfl
    have hs : s = u := huniq_u s h.symm
    rw [ht, hs]
  have hsurj : Function.Surjective (fun t : Fin r => (⟨p t a0, hne t a0⟩ : {b : Fin v // b ≠ a0})) := by
    intro ⟨b, hb⟩
    obtain ⟨t, ht, -⟩ := huniq a0 b (Ne.symm hb)
    exact ⟨t, Subtype.ext ht⟩
  have hcard_sub : Fintype.card {b : Fin v // b ≠ a0} = v - 1 := by
    rw [Fintype.card_subtype]
    have : (Finset.univ.filter (fun b : Fin v => b ≠ a0)) = Finset.univ.erase a0 := by
      ext b
      simp [Finset.mem_erase, eq_comm]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ a0),
      Finset.card_univ, Fintype.card_fin]
  have hr_eq : r = v - 1 := by
    have h := Fintype.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩)
    rw [Fintype.card_fin, hcard_sub] at h
    exact h
  have hv1 : 1 < v := by
    by_contra h
    interval_cases v
    exact hne ⟨0, hr⟩ a0 (Subsingleton.elim _ _)
  refine ⟨by omega, ?_⟩
  -- one round is a fixed-point-free involution, so v is even
  set f : Fin v → Fin v := p ⟨0, hr⟩ with hf
  have hfinv : ∀ x : Fin v, f (f x) = x := fun x => hinv ⟨0, hr⟩ x
  have hfne : ∀ x : Fin v, f x ≠ x := fun x => hne ⟨0, hr⟩ x
  set A := Finset.univ.filter (fun x : Fin v => x.val < (f x).val) with hA
  set B := Finset.univ.filter (fun x : Fin v => (f x).val < x.val) with hB
  have hcardAB : A.card = B.card := by
    apply Finset.card_bij (fun x _ => f x)
    · intro x hx
      rw [hA] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [hB]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hfinv x]
      exact hx
    · intro x _ y _ hxy
      have := congrArg f hxy
      rwa [hfinv x, hfinv y] at this
    · intro y hy
      rw [hB] at hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨f y, ?_, hfinv y⟩
      rw [hA]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hfinv y]
      exact hy
  have hunion : (Finset.univ : Finset (Fin v)) = A ∪ B := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_union, true_iff]
    have hne' : x.val ≠ (f x).val := by
      intro hval
      exact hfne x (Fin.ext hval.symm)
    rcases lt_or_gt_of_ne hne' with h | h
    · left
      rw [hA]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h
    · right
      rw [hB]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rw [hA] at hxA
    rw [hB] at hxB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
    omega
  have hcard : v = 2 * A.card := by
    have h := congrArg Finset.card hunion
    rw [Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hdisj, ← hcardAB] at h
    omega
  exact ⟨A.card, by omega⟩

theorem Conjectures.MolsTen.BentFunctionEvenDimension : ∀ (m : ℕ) (f : (Fin m → Bool) → Bool), 0 < m → (∑ x : Fin m → Bool, if f x then (-1 : ℤ) else 1) ^ 2 = 2 ^ m → Even m := by
  intro m f hm h
  set W : ℤ := ∑ x : Fin m → Bool, if f x then (-1 : ℤ) else 1 with hW
  have hWne : W ≠ 0 := by
    intro h0
    rw [h0] at h
    have hpos : (0 : ℤ) < 2 ^ m := pow_pos (by norm_num) m
    omega
  have hnat : W.natAbs ^ 2 = 2 ^ m := by
    have h2 := congrArg Int.natAbs h
    simpa [Int.natAbs_pow] using h2
  have hfact := congrArg (fun n : ℕ => n.factorization 2) hnat
  rw [Nat.factorization_pow, Nat.factorization_pow,
    Nat.Prime.factorization Nat.prime_two] at hfact
  simp at hfact
  exact ⟨W.natAbs.factorization 2, by omega⟩

theorem Conjectures.MolsTen.BinaryLinearCodeTotalWeight : ∀ (n : ℕ) (C : Finset (Fin n → ZMod 2)), (∀ x ∈ C, ∀ y ∈ C, x + y ∈ C) → (∀ i : Fin n, ∃ x ∈ C, x i = 1) → 2 * (∑ x ∈ C, (Finset.univ.filter (fun i : Fin n => x i = 1)).card) = n * C.card := by
  intro n C hclosed hcoord
  classical
  have hzmod : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hzz : ∀ z : ZMod 2, z + z = 0 := by decide
  have hcoord_card : ∀ i : Fin n,
      2 * (C.filter (fun x : Fin n → ZMod 2 => x i = 1)).card = C.card := by
    intro i
    obtain ⟨c, hcC, hci⟩ := hcoord i
    have hbij : (C.filter (fun x : Fin n → ZMod 2 => x i = 1)).card
        = (C.filter (fun x : Fin n → ZMod 2 => x i = 0)).card := by
      apply Finset.card_bij (fun x _ => x + c)
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨hclosed x hx.1 c hcC, ?_⟩
        show (x + c) i = 0
        rw [Pi.add_apply, hx.2, hci]
        decide
      · intro x _ y _ hxy
        exact add_right_cancel hxy
      · intro y hy
        rw [Finset.mem_filter] at hy
        refine ⟨y + c, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨hclosed y hy.1 c hcC, ?_⟩
          show (y + c) i = 1
          rw [Pi.add_apply, hy.2, hci, zero_add]
        · have hcc : c + c = 0 := by
            funext j
            show (c + c) j = (0 : Fin n → ZMod 2) j
            rw [Pi.add_apply, Pi.zero_apply]
            exact hzz (c j)
          calc y + c + c = y + (c + c) := by rw [add_assoc]
            _ = y := by rw [hcc, add_zero]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := C) (p := fun x : Fin n → ZMod 2 => x i = 1)
    have hnot : C.filter (fun x : Fin n → ZMod 2 => ¬ x i = 1)
        = C.filter (fun x : Fin n → ZMod 2 => x i = 0) := by
      apply Finset.filter_congr
      intro x _
      constructor
      · intro h
        rcases hzmod (x i) with h0 | h1
        · exact h0
        · exact absurd h1 h
      · intro h0 h1
        rw [h0] at h1
        exact one_ne_zero h1.symm
    rw [hnot, ← hbij] at hsplit
    omega
  have hcount : (∑ x ∈ C, (Finset.univ.filter (fun i : Fin n => x i = 1)).card)
      = ∑ i : Fin n, (C.filter (fun x : Fin n → ZMod 2 => x i = 1)).card := by
    calc (∑ x ∈ C, (Finset.univ.filter (fun i : Fin n => x i = 1)).card)
        = ∑ x ∈ C, ∑ i : Fin n, (if x i = 1 then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.card_filter]
      _ = ∑ i : Fin n, ∑ x ∈ C, (if x i = 1 then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ i : Fin n, (C.filter (fun x : Fin n → ZMod 2 => x i = 1)).card := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.card_filter]
  rw [hcount, Finset.mul_sum]
  calc ∑ i : Fin n, 2 * (C.filter (fun x : Fin n → ZMod 2 => x i = 1)).card
      = ∑ _i : Fin n, C.card := by
        apply Finset.sum_congr rfl
        intro i _
        exact hcoord_card i
    _ = n * C.card := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem Conjectures.MolsTen.FisherGramBound : ∀ (v b : ℕ) (x : Fin b → Fin v → ℝ) (k lam : ℝ), 0 ≤ lam → lam < k → (∀ i : Fin b, ∑ t : Fin v, x i t * x i t = k) → (∀ i j : Fin b, i ≠ j → ∑ t : Fin v, x i t * x j t = lam) → b ≤ v := by
  intro v b x k lam hlam hlk hdiag hoff
  classical
  have hli : LinearIndependent ℝ x := by
    rw [linearIndependent_iff']
    intro s g hsum j hj
    -- dot the vanishing combination with x j
    have hcoord : ∀ t : Fin v, ∑ i ∈ s, g i * x i t = 0 := by
      intro t
      have h := congrFun hsum t
      simpa [Finset.sum_apply] using h
    have hdot : ∀ j' : Fin b,
        ∑ i ∈ s, g i * (∑ t : Fin v, x j' t * x i t) = 0 := by
      intro j'
      calc ∑ i ∈ s, g i * (∑ t : Fin v, x j' t * x i t)
          = ∑ i ∈ s, ∑ t : Fin v, x j' t * (g i * x i t) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro t _
            ring
        _ = ∑ t : Fin v, ∑ i ∈ s, x j' t * (g i * x i t) := Finset.sum_comm
        _ = ∑ t : Fin v, x j' t * (∑ i ∈ s, g i * x i t) := by
            apply Finset.sum_congr rfl
            intro t _
            rw [Finset.mul_sum]
        _ = 0 := by
            apply Finset.sum_eq_zero
            intro t _
            rw [hcoord t, mul_zero]
    set Sg := ∑ i ∈ s, g i with hSg
    have heq : ∀ j' ∈ s, lam * Sg + (k - lam) * g j' = 0 := by
      intro j' hj'
      have hterm : ∀ i ∈ s,
          g i * (∑ t : Fin v, x j' t * x i t)
            = lam * g i + (if i = j' then (k - lam) * g i else 0) := by
        intro i _
        by_cases hij : i = j'
        · subst hij
          rw [hdiag i]
          simp
          ring
        · rw [hoff j' i (Ne.symm hij)]
          simp [hij]
          ring
      have h := hdot j'
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_ite_eq' s j' (fun i => (k - lam) * g i)] at h
      rw [if_pos hj'] at h
      rw [← hSg] at h
      exact h
    -- summing over j' forces Sg = 0
    have hsum_eq : (s.card : ℝ) * (lam * Sg) + (k - lam) * Sg = 0 := by
      have h : ∑ j' ∈ s, (lam * Sg + (k - lam) * g j') = 0 :=
        Finset.sum_eq_zero heq
      rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
        ← hSg, nsmul_eq_mul] at h
      exact h
    have hcoeff : (0 : ℝ) < (k - lam) + s.card * lam := by
      have h1 : (0 : ℝ) < k - lam := by linarith
      have h2 : (0 : ℝ) ≤ s.card * lam :=
        mul_nonneg (Nat.cast_nonneg _) hlam
      linarith
    have hSg0 : Sg = 0 := by
      have hfact : Sg * ((k - lam) + s.card * lam) = 0 := by
        have h := hsum_eq
        ring_nf at h ⊢
        linarith [h]
      rcases mul_eq_zero.mp hfact with h | h
      · exact h
      · linarith [hcoeff]
    have hj_eq := heq j hj
    rw [hSg0, mul_zero, zero_add] at hj_eq
    rcases mul_eq_zero.mp hj_eq with h | h
    · linarith
    · exact h
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hle
  exact hle

theorem Conjectures.MolsTen.CoveringDesignCount : ∀ (v k t b : ℕ) (B : Fin b → Finset (Fin v)), (∀ i : Fin b, (B i).card = k) → (∀ T : Finset (Fin v), T.card = t → ∃ i : Fin b, T ⊆ B i) → Nat.choose v t ≤ b * Nat.choose k t := by
  intro v k t b B hcard hcover
  classical
  have hsub : (Finset.univ : Finset (Fin v)).powersetCard t
      ⊆ Finset.univ.biUnion (fun i : Fin b => (B i).powersetCard t) := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    obtain ⟨i, hi⟩ := hcover T hT.2
    rw [Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i, by
      rw [Finset.mem_powersetCard]
      exact ⟨hi, hT.2⟩⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin b)))
    (t := fun i : Fin b => (B i).powersetCard t)
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h1
  refine le_trans h1 (le_trans h2 ?_)
  have hsum : ∑ i : Fin b, ((B i).powersetCard t).card
      = b * Nat.choose k t := by
    calc ∑ i : Fin b, ((B i).powersetCard t).card
        = ∑ _i : Fin b, Nat.choose k t := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.card_powersetCard, hcard i]
      _ = b * Nat.choose k t := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact hsum.le

theorem Conjectures.MolsTen.TournamentSubsetScoreBound : ∀ (n : ℕ) (r : Fin n → Fin n → Bool), (∀ i : Fin n, r i i = false) → (∀ i j : Fin n, i ≠ j → r i j = !(r j i)) → ∀ S : Finset (Fin n), Nat.choose S.card 2 ≤ ∑ i ∈ S, (Finset.univ.filter (fun j : Fin n => r i j = true)).card ∧ (∑ i ∈ S, (Finset.univ.filter (fun j : Fin n => r i j = true)).card) ≤ Nat.choose S.card 2 + S.card * (n - S.card) := by
  intro n r hdiag hanti S
  classical
  set m := S.card with hm
  set I := ∑ i ∈ S, (S.filter (fun j : Fin n => r i j = true)).card with hI
  -- internal wins count ordered winning pairs inside S
  have hIcard : I = ((S ×ˢ S).filter (fun p : Fin n × Fin n => r p.1 p.2 = true)).card := by
    rw [hI, Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.card_filter]
  -- swapping coordinates bijects winning pairs with losing off-diagonal pairs
  have hswap : ((S ×ˢ S).filter (fun p : Fin n × Fin n => r p.1 p.2 = true)).card
      = ((S ×ˢ S).filter (fun p : Fin n × Fin n => r p.1 p.2 = false ∧ p.1 ≠ p.2)).card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      rw [Finset.mem_product] at hp ⊢
      refine ⟨⟨hp.1.2, hp.1.1⟩, ?_, ?_⟩
      · have hne : p.2 ≠ p.1 := by
          intro h
          have hd : r p.1 p.2 = false := by
            rw [← h.symm]
            exact hdiag p.1
          rw [hd] at hp
          exact Bool.false_ne_true hp.2
        have h := hanti p.2 p.1 hne
        rw [hp.2] at h
        simpa using h
      · intro h
        have hdiag' : r p.1 p.2 = false := by
          have h' : p.2 = p.1 := h
          rw [← h'.symm]
          exact hdiag p.1
        rw [hdiag'] at hp
        exact Bool.false_ne_true hp.2
    · intro p _ q _ hpq
      have h1 : p.2 = q.2 := congrArg Prod.fst hpq
      have h2 : p.1 = q.1 := congrArg Prod.snd hpq
      exact Prod.ext h2 h1
    · intro q hq
      rw [Finset.mem_filter] at hq
      rw [Finset.mem_product] at hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hq.1.2, hq.1.1⟩, ?_⟩
      have h := hanti q.2 q.1 (Ne.symm hq.2.2)
      rw [hq.2.1] at h
      simpa using h
  have hdiagcard : ((S ×ˢ S).filter (fun p : Fin n × Fin n => p.1 = p.2)).card = m := by
    have h : S.card = ((S ×ˢ S).filter (fun p : Fin n × Fin n => p.1 = p.2)).card := by
      apply Finset.card_bij (fun i _ => (i, i))
      · intro i hi
        rw [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hi, hi⟩, rfl⟩
      · intro i _ j _ hij
        exact congrArg Prod.fst hij
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨p.1, hp.1.1, Prod.ext rfl hp.2⟩
    rw [← h, hm]
  have hpartition : m * m = 2 * I + m := by
    have hsum : ∑ p ∈ S ×ˢ S, (1 : ℕ)
        = ∑ p ∈ S ×ˢ S, ((if r p.1 p.2 = true then 1 else 0)
          + (if r p.1 p.2 = false ∧ p.1 ≠ p.2 then 1 else 0)
          + (if p.1 = p.2 then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases h1 : r p.1 p.2 = true
      · have hne : p.1 ≠ p.2 := by
          intro h
          have hd : r p.1 p.2 = false := by
            rw [← h]
            exact hdiag p.1
          rw [hd] at h1
          exact Bool.false_ne_true h1
        simp [h1, hne]
      · have hfalse : r p.1 p.2 = false := by
          cases h : r p.1 p.2 with
          | false => rfl
          | true => exact absurd h h1
        by_cases h2 : p.1 = p.2
        · simp [h1, hfalse, h2, hdiag]
        · simp [h1, hfalse, h2]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.card_filter, ← Finset.card_filter, ← Finset.card_filter,
      ← hswap, ← hIcard, hdiagcard] at hsum
    have hcardP : ∑ p ∈ S ×ˢ S, (1 : ℕ) = m * m := by
      simp [Finset.sum_const, Finset.card_product, hm]
    omega
  have hchoose : 2 * Nat.choose m 2 = 2 * I := by
    rw [Nat.choose_two_right]
    have heven : Even (m * (m - 1)) := by
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · simp [h0]
      · obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [hk]
        have h := Nat.even_mul_succ_self k
        have heq : (k + 1) * (k + 1 - 1) = k * (k + 1) := by
          rw [Nat.add_sub_cancel]; ring
        rw [heq]
        exact h
    obtain ⟨t, ht⟩ := heven
    have hmul : m * (m - 1) = m * m - m := by
      rw [Nat.mul_sub, mul_one]
    omega
  have hIeq : Nat.choose m 2 = I := by omega
  constructor
  · calc Nat.choose S.card 2 = I := hIeq
      _ ≤ ∑ i ∈ S, (Finset.univ.filter (fun j : Fin n => r i j = true)).card := by
          rw [hI]
          apply Finset.sum_le_sum
          intro i _
          apply Finset.card_le_card
          intro j hj
          rw [Finset.mem_filter] at hj ⊢
          exact ⟨Finset.mem_univ j, hj.2⟩
  · have hper : ∀ i ∈ S,
        (Finset.univ.filter (fun j : Fin n => r i j = true)).card
          ≤ (S.filter (fun j : Fin n => r i j = true)).card + (n - m) := by
      intro i _
      have hunion : (Finset.univ.filter (fun j : Fin n => r i j = true))
          = (S.filter (fun j : Fin n => r i j = true))
            ∪ ((Finset.univ \ S).filter (fun j : Fin n => r i j = true)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_sdiff]
        constructor
        · intro hj
          by_cases hjS : j ∈ S
          · exact Or.inl ⟨hjS, hj⟩
          · exact Or.inr ⟨hjS, hj⟩
        · intro hj
          rcases hj with ⟨-, hj⟩ | ⟨-, hj⟩ <;> exact hj
      calc (Finset.univ.filter (fun j : Fin n => r i j = true)).card
          ≤ (S.filter (fun j : Fin n => r i j = true)).card
            + ((Finset.univ \ S).filter (fun j : Fin n => r i j = true)).card := by
            rw [hunion]
            exact Finset.card_union_le _ _
        _ ≤ (S.filter (fun j : Fin n => r i j = true)).card + (n - m) := by
            apply Nat.add_le_add_left
            calc ((Finset.univ \ S).filter (fun j : Fin n => r i j = true)).card
                ≤ (Finset.univ \ S).card := Finset.card_filter_le _ _
              _ = n - m := by
                  rw [Finset.card_sdiff, Finset.inter_univ,
                    Finset.card_univ, Fintype.card_fin, hm]
    calc (∑ i ∈ S, (Finset.univ.filter (fun j : Fin n => r i j = true)).card)
        ≤ ∑ i ∈ S, ((S.filter (fun j : Fin n => r i j = true)).card + (n - m)) :=
          Finset.sum_le_sum hper
      _ = I + m * (n - m) := by
          rw [Finset.sum_add_distrib, hI, Finset.sum_const, smul_eq_mul, hm]
      _ = Nat.choose S.card 2 + S.card * (n - S.card) := by
          rw [← hIeq, hm]

theorem Conjectures.MolsTen.SpreadPartitionCount : ∀ (α : Type) [Fintype α] [DecidableEq α] (z : α) (b s : ℕ) (B : Fin b → Finset α), (∀ i : Fin b, (B i).card = s) → (∀ i : Fin b, z ∈ B i) → (∀ i j : Fin b, i ≠ j → ∀ x : α, x ∈ B i → x ∈ B j → x = z) → (∀ x : α, ∃ i : Fin b, x ∈ B i) → b * (s - 1) = Fintype.card α - 1 := by
  intro α _ _ z b s B hcard hz hinter hcover
  classical
  set S := Finset.univ.biUnion (fun i : Fin b => (B i).erase z) with hS
  have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin b)),
      ∀ j ∈ (Finset.univ : Finset (Fin b)), i ≠ j →
      Disjoint ((B i).erase z) ((B j).erase z) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rw [Finset.mem_erase] at hxi hxj
    exact hxi.1 (hinter i j hij x hxi.2 hxj.2)
  have hScard : S.card = b * (s - 1) := by
    rw [hS, Finset.card_biUnion hdisj]
    calc ∑ i : Fin b, ((B i).erase z).card
        = ∑ _i : Fin b, (s - 1) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.card_erase_of_mem (hz i), hcard i]
      _ = b * (s - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hSeq : S = Finset.univ.erase z := by
    ext x
    constructor
    · intro hx
      rw [hS] at hx
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
      obtain ⟨i, hi⟩ := hx
      rw [Finset.mem_erase] at hi ⊢
      exact ⟨hi.1, Finset.mem_univ x⟩
    · intro hx
      rw [Finset.mem_erase] at hx
      obtain ⟨i, hi⟩ := hcover x
      rw [hS]
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, Finset.mem_erase.mpr ⟨hx.1, hi⟩⟩
  rw [hSeq, Finset.card_erase_of_mem (Finset.mem_univ z),
    Finset.card_univ] at hScard
  exact hScard.symm

