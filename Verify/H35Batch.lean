import Mathlib


theorem Conjectures.MolsTen.GriesmerDimensionTwo : ∀ (n d : ℕ) (u v : Fin n → Bool), d ≤ (Finset.univ.filter (fun i => u i = true)).card → d ≤ (Finset.univ.filter (fun i => v i = true)).card → d ≤ (Finset.univ.filter (fun i => (u i != v i) = true)).card → d + (d + 1) / 2 ≤ n := by
  intro n d u v hu hv hxor
  classical
  have hwt : ∀ w : Fin n → Bool,
      (Finset.univ.filter (fun i => w i = true)).card
        = ∑ i : Fin n, (if w i = true then 1 else 0) := by
    intro w
    rw [Finset.card_filter]
  have hpoint : ∀ i : Fin n,
      (if u i = true then 1 else 0) + (if v i = true then 1 else 0)
        + (if (u i != v i) = true then 1 else 0) ≤ 2 := by
    intro i
    cases hu' : u i <;> cases hv' : v i <;> simp [hu', hv']
  have hsum : (Finset.univ.filter (fun i => u i = true)).card
      + (Finset.univ.filter (fun i => v i = true)).card
      + (Finset.univ.filter (fun i => (u i != v i) = true)).card ≤ 2 * n := by
    rw [hwt u, hwt v, hwt (fun i => u i != v i)]
    calc (∑ i : Fin n, (if u i = true then 1 else 0))
          + (∑ i : Fin n, (if v i = true then 1 else 0))
          + (∑ i : Fin n, (if (u i != v i) = true then 1 else 0))
        = ∑ i : Fin n, ((if u i = true then 1 else 0)
            + (if v i = true then 1 else 0)
            + (if (u i != v i) = true then 1 else 0)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ ∑ _i : Fin n, 2 := Finset.sum_le_sum (fun i _ => hpoint i)
      _ = 2 * n := by simp [Finset.sum_const, Finset.card_univ, mul_comm]
  omega


theorem Conjectures.MolsTen.FourCycleFreePairCount : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool), (∀ x y : Fin n, adj x y = adj y x) → (∀ x : Fin n, adj x x = false) → (∀ x y : Fin n, x ≠ y → (Finset.univ.filter (fun z => adj x z = true ∧ adj y z = true)).card ≤ 1) → (∑ x : Fin n, (Finset.univ.filter (fun y => adj x y = true)).card * ((Finset.univ.filter (fun y => adj x y = true)).card - 1)) ≤ n * (n - 1) := by
  intro n adj _hsymm _hirr hcommon
  classical
  -- Expand each term as a count of ordered pairs of distinct neighbours.
  have hexpand : ∀ x : Fin n,
      (Finset.univ.filter (fun y => adj x y = true)).card
          * ((Finset.univ.filter (fun y => adj x y = true)).card - 1)
        = ∑ y : Fin n, ∑ z : Fin n,
            (if y ≠ z ∧ adj x y = true ∧ adj x z = true then 1 else 0) := by
    intro x
    set N := Finset.univ.filter (fun y => adj x y = true) with hN
    have hinner : ∀ y : Fin n,
        (∑ z : Fin n, (if y ≠ z ∧ adj x y = true ∧ adj x z = true then 1 else 0))
          = if adj x y = true then N.card - 1 else 0 := by
      intro y
      by_cases hy : adj x y = true
      · rw [if_pos hy]
        have hcong : ∀ z : Fin n,
            (if y ≠ z ∧ adj x y = true ∧ adj x z = true then 1 else 0)
              = if z ∈ N.erase y then 1 else 0 := by
          intro z
          by_cases hz : z ∈ N.erase y
          · rw [Finset.mem_erase] at hz
            have hzN : adj x z = true := by
              have := hz.2
              rw [hN] at this
              exact (Finset.mem_filter.mp this).2
            simp [hz, Ne.symm hz.1, hy, hzN]
          · have hnot : ¬ (y ≠ z ∧ adj x y = true ∧ adj x z = true) := by
              intro h
              apply hz
              rw [Finset.mem_erase]
              exact ⟨Ne.symm h.1, by
                rw [hN]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, h.2.2⟩⟩
            simp [hz, hnot]
        rw [Finset.sum_congr rfl (fun z _ => hcong z), Finset.sum_boole]
        have hyN : y ∈ N := by
          rw [hN]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.card_erase_of_mem hyN, Nat.cast_id]
      · rw [if_neg hy]
        apply Finset.sum_eq_zero
        intro z _
        simp [hy]
    rw [Finset.sum_congr rfl (fun y _ => hinner y)]
    rw [← Finset.sum_filter]
    have hfilter : Finset.univ.filter (fun y => adj x y = true) = N := rfl
    rw [hfilter, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl (fun x _ => hexpand x)]
  -- Swap the order of counting: group by the ordered pair (y, z).
  have hswap : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
        (if y ≠ z ∧ adj x y = true ∧ adj x z = true then 1 else 0))
      = ∑ y : Fin n, ∑ z : Fin n, ∑ x : Fin n,
          (if y ≠ z ∧ adj x y = true ∧ adj x z = true then 1 else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    exact Finset.sum_comm
  rw [hswap]
  have hbound : ∀ y z : Fin n,
      (∑ x : Fin n, (if y ≠ z ∧ adj x y = true ∧ adj x z = true then 1 else 0))
        ≤ if y ≠ z then 1 else 0 := by
    intro y z
    by_cases hyz : y ≠ z
    · rw [if_pos hyz]
      have hcong : ∀ x : Fin n,
          (if y ≠ z ∧ adj x y = true ∧ adj x z = true then 1 else 0)
            = if x ∈ Finset.univ.filter
                (fun w => adj y w = true ∧ adj z w = true) then 1 else 0 := by
        intro x
        by_cases hx : adj x y = true ∧ adj x z = true
        · have hmem : x ∈ Finset.univ.filter
              (fun w => adj y w = true ∧ adj z w = true) := by
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ x, by rw [_hsymm y x]; exact hx.1,
              by rw [_hsymm z x]; exact hx.2⟩
          simp [hyz, hx, hmem]
        · have hnotmem : x ∉ Finset.univ.filter
              (fun w => adj y w = true ∧ adj z w = true) := by
            rw [Finset.mem_filter]
            push_neg
            intro _
            by_contra hcon
            push_neg at hcon
            apply hx
            exact ⟨by rw [← _hsymm y x]; exact hcon.1,
              by rw [← _hsymm z x]; exact hcon.2⟩
          simp [hx, hnotmem]
      rw [Finset.sum_congr rfl (fun x _ => hcong x), Finset.sum_boole,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact hcommon y z hyz
    · rw [if_neg hyz]
      have hzero : (∑ x : Fin n,
          (if y ≠ z ∧ adj x y = true ∧ adj x z = true then 1 else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        simp [hyz]
      omega
  calc (∑ y : Fin n, ∑ z : Fin n, ∑ x : Fin n,
          (if y ≠ z ∧ adj x y = true ∧ adj x z = true then 1 else 0))
      ≤ ∑ y : Fin n, ∑ z : Fin n, (if y ≠ z then 1 else 0) :=
        Finset.sum_le_sum (fun y _ =>
          Finset.sum_le_sum (fun z _ => hbound y z))
    _ = n * (n - 1) := by
        have hrow : ∀ y : Fin n,
            (∑ z : Fin n, (if y ≠ z then 1 else 0)) = n - 1 := by
          intro y
          rw [Finset.sum_boole]
          have hset : Finset.univ.filter (fun z => y ≠ z)
              = Finset.univ.erase y := by
            ext z
            simp [Finset.mem_erase, ne_comm]
          rw [hset, Finset.card_erase_of_mem (Finset.mem_univ y),
            Finset.card_univ, Fintype.card_fin, Nat.cast_id]
        rw [Finset.sum_congr rfl (fun y _ => hrow y), Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul]


theorem Conjectures.MolsTen.DistanceRegularShellEquation : ∀ (m n b c : ℕ) (adj : Fin m → Fin n → Bool), (∀ x : Fin m, (Finset.univ.filter (fun y => adj x y = true)).card = b) → (∀ y : Fin n, (Finset.univ.filter (fun x => adj x y = true)).card = c) → m * b = n * c := by
  intro m n b c adj hb hc
  classical
  have hleft : (∑ x : Fin m, ∑ y : Fin n, (if adj x y = true then 1 else 0))
      = m * b := by
    have hterm : ∀ x : Fin m,
        (∑ y : Fin n, (if adj x y = true then 1 else 0)) = b := by
      intro x
      rw [← Finset.card_filter, hb x]
    rw [Finset.sum_congr rfl (fun x _ => hterm x)]
    simp [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hright : (∑ y : Fin n, ∑ x : Fin m, (if adj x y = true then 1 else 0))
      = n * c := by
    have hterm : ∀ y : Fin n,
        (∑ x : Fin m, (if adj x y = true then 1 else 0)) = c := by
      intro y
      rw [← Finset.card_filter, hc y]
    rw [Finset.sum_congr rfl (fun y _ => hterm y)]
    simp [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← hleft, ← hright, Finset.sum_comm]


theorem Conjectures.MolsTen.ErdosGallaiSubsetInequality : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)), (∀ x y : Fin n, adj x y = adj y x) → (∀ x : Fin n, adj x x = false) → (∑ i ∈ S, (Finset.univ.filter (fun j => adj i j = true)).card) ≤ S.card * (S.card - 1) + ∑ j ∈ Finset.univ \ S, min (Finset.univ.filter (fun i => adj j i = true)).card S.card := by
  intro n adj S hsymm hirr
  classical
  set deg : Fin n → ℕ :=
    fun i => (Finset.univ.filter (fun j => adj i j = true)).card with hdeg
  have hsplit : ∀ i : Fin n,
      deg i = (S.filter (fun j => adj i j = true)).card
        + ((Finset.univ \ S).filter (fun j => adj i j = true)).card := by
    intro i
    rw [hdeg]
    simp only []
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (p := fun j => j ∈ S)
    -- Partition the neighbour set according to membership in S.
    have hpart : Finset.univ.filter (fun j => adj i j = true)
        = (S.filter (fun j => adj i j = true))
          ∪ ((Finset.univ \ S).filter (fun j => adj i j = true)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro hj
        by_cases hjS : j ∈ S
        · exact Or.inl ⟨hjS, hj⟩
        · exact Or.inr ⟨hjS, hj⟩
      · rintro (⟨-, hj⟩ | ⟨-, hj⟩) <;> exact hj
    have hdisj : Disjoint (S.filter (fun j => adj i j = true))
        ((Finset.univ \ S).filter (fun j => adj i j = true)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have hjS : j ∈ S := (Finset.mem_filter.mp hj1).1
      have hjnot : j ∉ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj2).1).2
      exact hjnot hjS
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hinside : ∀ i ∈ S,
      (S.filter (fun j => adj i j = true)).card ≤ S.card - 1 := by
    intro i hi
    have hsub : S.filter (fun j => adj i j = true) ⊆ S.erase i := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_erase]
      refine ⟨?_, hj.1⟩
      intro hji
      subst hji
      rw [hirr j] at hj
      exact absurd hj.2 (by simp)
    calc (S.filter (fun j => adj i j = true)).card
        ≤ (S.erase i).card := Finset.card_le_card hsub
      _ = S.card - 1 := Finset.card_erase_of_mem hi
  have hcross : (∑ i ∈ S, ((Finset.univ \ S).filter
        (fun j => adj i j = true)).card)
      ≤ ∑ j ∈ Finset.univ \ S, min (deg j) S.card := by
    have hexpand : ∀ i : Fin n,
        ((Finset.univ \ S).filter (fun j => adj i j = true)).card
          = ∑ j ∈ Finset.univ \ S, (if adj i j = true then 1 else 0) := by
      intro i
      rw [Finset.card_filter]
    rw [Finset.sum_congr rfl (fun i _ => hexpand i), Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j _
    have hcount : (∑ i ∈ S, (if adj i j = true then 1 else 0))
        = (S.filter (fun i => adj i j = true)).card := by
      rw [Finset.card_filter]
    rw [hcount]
    apply le_min
    · -- Neighbours of j inside S are neighbours of j.
      have hsub : S.filter (fun i => adj i j = true)
          ⊆ Finset.univ.filter (fun i => adj j i = true) := by
        intro i hi
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨Finset.mem_univ i, by rw [hsymm j i]; exact hi.2⟩
      calc (S.filter (fun i => adj i j = true)).card
          ≤ (Finset.univ.filter (fun i => adj j i = true)).card :=
            Finset.card_le_card hsub
        _ = deg j := rfl
    · exact Finset.card_filter_le S _
  calc (∑ i ∈ S, deg i)
      = (∑ i ∈ S, (S.filter (fun j => adj i j = true)).card)
        + ∑ i ∈ S, ((Finset.univ \ S).filter
            (fun j => adj i j = true)).card := by
        rw [Finset.sum_congr rfl (fun i _ => hsplit i),
          Finset.sum_add_distrib]
    _ ≤ S.card * (S.card - 1)
        + ∑ j ∈ Finset.univ \ S, min (deg j) S.card := by
        apply Nat.add_le_add _ hcross
        calc (∑ i ∈ S, (S.filter (fun j => adj i j = true)).card)
            ≤ ∑ _i ∈ S, (S.card - 1) :=
              Finset.sum_le_sum (fun i hi => hinside i hi)
          _ = S.card * (S.card - 1) := by
              rw [Finset.sum_const, smul_eq_mul]


theorem Conjectures.MolsTen.FrobeniusCoinProblem : ∀ (a b : ℕ), 0 < a → 0 < b → Nat.Coprime a b → ∀ m : ℕ, a * b - a - b < m → ∃ x y : ℕ, m = a * x + b * y := by
  intro a b ha hb hcop m hm
  classical
  by_cases ha1 : a = 1
  · exact ⟨m, 0, by simp [ha1]⟩
  by_cases hb1 : b = 1
  · exact ⟨0, m, by simp [hb1]⟩
  have ha2 : 2 ≤ a := by omega
  have hb2 : 2 ≤ b := by omega
  have hle_int : (a : ℤ) + b ≤ a * b := by
    have h : (0 : ℤ) ≤ ((a : ℤ) - 1) * (b - 1) - 1 := by
      have h1 : (1 : ℤ) ≤ ((a : ℤ) - 1) * (b - 1) :=
        one_le_mul_of_one_le_of_one_le (by omega) (by omega)
      omega
    nlinarith
  have hle : a + b ≤ a * b := by exact_mod_cast hle_int
  -- Multiplication by b permutes the residues modulo a.
  set f : Fin a → Fin a := fun y => ⟨(b * y.val) % a, Nat.mod_lt _ ha⟩ with hf
  have hfinj : Function.Injective f := by
    intro y1 y2 h
    have hmod : b * y1.val ≡ b * y2.val [MOD a] := by
      have hval : (b * y1.val) % a = (b * y2.val) % a := by
        have := congrArg Fin.val h
        simpa [hf] using this
      exact hval
    have hcancel : y1.val ≡ y2.val [MOD a] :=
      Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hcop.gcd_eq_one) hmod
    apply Fin.ext
    have h1 : y1.val % a = y1.val := Nat.mod_eq_of_lt y1.isLt
    have h2 : y2.val % a = y2.val := Nat.mod_eq_of_lt y2.isLt
    rw [← h1, ← h2]
    exact hcancel
  have hfsurj : Function.Surjective f :=
    Finite.injective_iff_surjective.mp hfinj
  obtain ⟨y, hy⟩ := hfsurj ⟨m % a, Nat.mod_lt _ ha⟩
  have hmod : b * y.val ≡ m [MOD a] := by
    have hval : (b * y.val) % a = m % a := by
      have := congrArg Fin.val hy
      simpa [hf] using this
    exact hval
  have hdvd : (a : ℤ) ∣ (m : ℤ) - b * y.val := by
    have h2 : ((b * y.val : ℕ) : ℤ) ≡ (m : ℤ) [ZMOD a] := by
      exact_mod_cast hmod
    rw [Nat.cast_mul] at h2
    exact Int.modEq_iff_dvd.mp h2
  obtain ⟨x, hx⟩ := hdvd
  have hm' : (a : ℤ) * b - a - b + 1 ≤ m := by
    have hnat : a * b - a - b + 1 ≤ m := hm
    have hcast : ((a * b - a - b + 1 : ℕ) : ℤ) ≤ m := by
      exact_mod_cast hnat
    have hsub : ((a * b - a - b + 1 : ℕ) : ℤ)
        = (a : ℤ) * b - a - b + 1 := by
      rw [Nat.cast_add, Nat.cast_one,
        Nat.cast_sub (by omega : b ≤ a * b - a),
        Nat.cast_sub (by nlinarith [hle] : a ≤ a * b)]
      push_cast
      ring
    omega
  have hby : (b : ℤ) * y.val ≤ b * (a - 1) := by
    apply mul_le_mul_of_nonneg_left _ (by omega : (0 : ℤ) ≤ b)
    have : y.val ≤ a - 1 := by omega
    omega
  have hxnonneg : 0 ≤ x := by
    by_contra hneg
    push_neg at hneg
    have hle2 : (a : ℤ) * x ≤ a * (-1) :=
      mul_le_mul_of_nonneg_left (by omega : x ≤ -1) (by omega)
    nlinarith
  refine ⟨x.toNat, y.val, ?_⟩
  have hcast : ((a * x.toNat + b * y.val : ℕ) : ℤ) = m := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      Int.toNat_of_nonneg hxnonneg]
    omega
  exact_mod_cast hcast.symm


theorem Conjectures.MolsTen.MaioranaMcFarlandBent : ∀ (m : ℕ) (π : Equiv.Perm (Fin m → Bool)) (g : (Fin m → Bool) → Bool) (a b : Fin m → Bool), |(∑ x : Fin m → Bool, ∑ y : Fin m → Bool, (∏ i : Fin m, (if (π y) i = true ∧ x i = true then (-1 : ℤ) else 1)) * (if g y = true then (-1 : ℤ) else 1) * (∏ i : Fin m, (if a i = true ∧ x i = true then (-1 : ℤ) else 1)) * (∏ i : Fin m, (if b i = true ∧ y i = true then (-1 : ℤ) else 1)))| = 2 ^ m := by
  intro m π g a b
  classical
  set χ : (Fin m → Bool) → (Fin m → Bool) → ℤ :=
    fun u x => ∏ i : Fin m, (if u i = true ∧ x i = true then (-1 : ℤ) else 1)
    with hχ
  have hχsq : ∀ u x : Fin m → Bool, χ u x = 1 ∨ χ u x = -1 := by
    intro u x
    have h2 : (χ u x) ^ 2 = 1 := by
      rw [hχ]
      simp only []
      rw [sq, ← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro i _
      by_cases hc : u i = true ∧ x i = true <;> simp [hc]
    exact sq_eq_one_iff.mp h2
  have hχabs : ∀ u x : Fin m → Bool, |χ u x| = 1 := by
    intro u x
    rcases hχsq u x with h | h <;> rw [h] <;> simp
  -- Orthogonality of characters in the x variable.
  have horth : ∀ u : Fin m → Bool,
      (∑ x : Fin m → Bool, χ u x * χ a x)
        = if u = a then (2 : ℤ) ^ m else 0 := by
    intro u
    by_cases hua : u = a
    · subst hua
      rw [if_pos rfl]
      have hterm : ∀ x : Fin m → Bool, χ u x * χ u x = 1 := by
        intro x
        rcases hχsq u x with h | h <;> rw [h] <;> norm_num
      rw [Finset.sum_congr rfl (fun x _ => hterm x)]
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, smul_eq_mul]
    · rw [if_neg hua]
      obtain ⟨i, hi⟩ : ∃ i, u i ≠ a i := by
        by_contra hcon
        push_neg at hcon
        exact hua (funext hcon)
      -- Flipping coordinate i negates the summand.
      set flip : (Fin m → Bool) → (Fin m → Bool) :=
        fun x => Function.update x i (!(x i)) with hflip
      have hflip_invol : Function.Involutive flip := by
        intro x
        funext j
        by_cases hji : j = i
        · subst hji
          simp [hflip, Function.update_self]
        · simp [hflip, Function.update_of_ne hji]
      have hneg : ∀ x : Fin m → Bool,
          χ u (flip x) * χ a (flip x) = -(χ u x * χ a x) := by
        intro x
        have hfactor : ∀ w : Fin m → Bool,
            χ w (flip x)
              = (if w i = true ∧ (!(x i)) = true then (-1 : ℤ) else 1)
                * ∏ j ∈ Finset.univ.erase i,
                    (if w j = true ∧ x j = true then (-1 : ℤ) else 1) := by
          intro w
          rw [hχ]
          simp only []
          rw [← Finset.mul_prod_erase Finset.univ
            (fun j => if w j = true ∧ flip x j = true then (-1 : ℤ) else 1)
            (Finset.mem_univ i)]
          congr 1
          · simp [hflip, Function.update_self]
          · apply Finset.prod_congr rfl
            intro j hj
            rw [Finset.mem_erase] at hj
            simp [hflip, Function.update_of_ne hj.1]
        have hfactorx : ∀ w : Fin m → Bool,
            χ w x
              = (if w i = true ∧ x i = true then (-1 : ℤ) else 1)
                * ∏ j ∈ Finset.univ.erase i,
                    (if w j = true ∧ x j = true then (-1 : ℤ) else 1) := by
          intro w
          rw [hχ]
          simp only []
          rw [← Finset.mul_prod_erase Finset.univ
            (fun j => if w j = true ∧ x j = true then (-1 : ℤ) else 1)
            (Finset.mem_univ i)]
        rw [hfactor u, hfactor a, hfactorx u, hfactorx a]
        cases hui : u i <;> cases hai : a i <;> cases hxi : x i <;>
          simp_all <;> ring
      have hsum_flip : (∑ x : Fin m → Bool, χ u (flip x) * χ a (flip x))
          = ∑ x : Fin m → Bool, χ u x * χ a x := by
        have hcomp := Equiv.sum_comp (hflip_invol.toPerm)
          (fun x => χ u x * χ a x)
        simpa [Function.Involutive.toPerm] using hcomp
      rw [Finset.sum_congr rfl (fun x _ => hneg x),
        Finset.sum_neg_distrib] at hsum_flip
      omega
  -- Swap sums and evaluate the inner character sum.
  have hswap : (∑ x : Fin m → Bool, ∑ y : Fin m → Bool,
        χ (π y) x * (if g y = true then (-1 : ℤ) else 1)
          * χ a x * χ b y)
      = ∑ y : Fin m → Bool, (if g y = true then (-1 : ℤ) else 1)
          * χ b y * (∑ x : Fin m → Bool, χ (π y) x * χ a x) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hgoal_eq : (∑ x : Fin m → Bool, ∑ y : Fin m → Bool,
        (∏ i : Fin m, (if (π y) i = true ∧ x i = true then (-1 : ℤ) else 1))
          * (if g y = true then (-1 : ℤ) else 1)
          * (∏ i : Fin m, (if a i = true ∧ x i = true then (-1 : ℤ) else 1))
          * (∏ i : Fin m, (if b i = true ∧ y i = true then (-1 : ℤ) else 1)))
      = (if g (π.symm a) = true then (-1 : ℤ) else 1)
          * χ b (π.symm a) * (2 : ℤ) ^ m := by
    rw [show (∑ x : Fin m → Bool, ∑ y : Fin m → Bool,
          (∏ i : Fin m, (if (π y) i = true ∧ x i = true then (-1 : ℤ) else 1))
            * (if g y = true then (-1 : ℤ) else 1)
            * (∏ i : Fin m, (if a i = true ∧ x i = true then (-1 : ℤ) else 1))
            * (∏ i : Fin m, (if b i = true ∧ y i = true then (-1 : ℤ) else 1)))
        = ∑ x : Fin m → Bool, ∑ y : Fin m → Bool,
            χ (π y) x * (if g y = true then (-1 : ℤ) else 1)
              * χ a x * χ b y from rfl]
    rw [hswap]
    rw [Finset.sum_eq_single (π.symm a)]
    · rw [horth (π (π.symm a))]
      simp
    · intro y _ hy
      rw [horth (π y)]
      have hne : π y ≠ a := by
        intro h
        apply hy
        have : y = π.symm a := by
          rw [← h]
          simp
        exact this
      rw [if_neg hne]
      simp
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hgoal_eq]
  have hsign : |(if g (π.symm a) = true then (-1 : ℤ) else 1)| = 1 := by
    by_cases h : g (π.symm a) = true <;> simp [h]
  rw [abs_mul, abs_mul, hsign, hχabs]
  simp [abs_pow]


theorem Conjectures.MolsTen.JohnsonAveragingBound : ∀ (n : ℕ) (C : Finset (Fin n → Bool)) (w : ℕ), 0 < n → (∀ c ∈ C, (Finset.univ.filter (fun i => c i = true)).card = w) → ∃ i : Fin n, C.card * w ≤ n * (C.filter (fun c => c i = true)).card := by
  intro n C w hn hw
  classical
  have hdouble : (∑ i : Fin n, (C.filter (fun c => c i = true)).card)
      = C.card * w := by
    have hexpand : ∀ i : Fin n,
        (C.filter (fun c => c i = true)).card
          = ∑ c ∈ C, (if c i = true then 1 else 0) := by
      intro i
      rw [Finset.card_filter]
    rw [Finset.sum_congr rfl (fun i _ => hexpand i), Finset.sum_comm]
    have hterm : ∀ c ∈ C,
        (∑ i : Fin n, (if c i = true then 1 else 0)) = w := by
      intro c hc
      rw [← Finset.card_filter, hw c hc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  by_contra hcon
  push_neg at hcon
  have hsum_lt : (∑ i : Fin n, n * (C.filter (fun c => c i = true)).card)
      < ∑ _i : Fin n, C.card * w :=
    Finset.sum_lt_sum (fun i _ => le_of_lt (hcon i))
      ⟨⟨0, hn⟩, Finset.mem_univ _, hcon ⟨0, hn⟩⟩
  rw [← Finset.mul_sum, hdouble, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hsum_lt
  exact lt_irrefl _ hsum_lt


theorem Conjectures.MolsTen.EventownBound : ∀ (n : ℕ) (F : Finset (Finset (Fin n))), (∀ A ∈ F, Even A.card) → (∀ A ∈ F, ∀ B ∈ F, Even (A ∩ B).card) → F.card ≤ 2 ^ (n / 2) := by
  intro n F hEven hInter
  classical
  set v : Finset (Fin n) → (Fin n → ZMod 2) :=
    fun A t => if t ∈ A then 1 else 0 with hv
  set W : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    Submodule.span (ZMod 2) (v '' ↑F) with hW
  have hdot_gen : ∀ A ∈ F, ∀ B ∈ F,
      (∑ t : Fin n, v A t * v B t) = 0 := by
    intro A hA B hB
    have hcong : ∀ t : Fin n,
        v A t * v B t = if t ∈ A ∩ B then (1 : ZMod 2) else 0 := by
      intro t
      rw [hv]
      simp only []
      by_cases htA : t ∈ A <;> by_cases htB : t ∈ B <;>
        simp [htA, htB, Finset.mem_inter]
    rw [Finset.sum_congr rfl (fun t _ => hcong t), Finset.sum_boole]
    have hfilter : Finset.univ.filter (fun t => t ∈ A ∩ B) = A ∩ B := by
      ext t
      simp
    rw [hfilter]
    obtain ⟨k, hk⟩ := hInter A hA B hB
    rw [hk]
    exact (CharP.cast_eq_zero_iff (ZMod 2) 2 _).mpr ⟨k, by ring⟩
  have hdot : ∀ w ∈ W, ∀ u ∈ W, (∑ t : Fin n, w t * u t) = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨A, hA, rfl⟩ := hw
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨B, hB, rfl⟩ := hu
        exact hdot_gen A (by exact hA) B (by exact hB)
      | zero => simp
      | add u1 u2 _ _ ih1 ih2 =>
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ih1, ih2,
          add_zero]
      | smul c u _ ih =>
        have : (∑ t : Fin n, v A t * (c • u) t)
            = c * ∑ t : Fin n, v A t * u t := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t _
          simp [Pi.smul_apply, smul_eq_mul]
          ring
        rw [this, ih, mul_zero]
    | zero =>
      intro u _
      simp
    | add w1 w2 _ _ ih1 ih2 =>
      intro u hu
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib,
        ih1 u hu, ih2 u hu, add_zero]
    | smul c w _ ih =>
      intro u hu
      have : (∑ t : Fin n, (c • w) t * u t)
          = c * ∑ t : Fin n, w t * u t := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        simp [Pi.smul_apply, smul_eq_mul]
        ring
      rw [this, ih u hu, mul_zero]
  -- The dot-product identification of V with its dual.
  set Φ : (Fin n → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) (Fin n → ZMod 2) :=
    { toFun := fun x =>
        { toFun := fun y => ∑ t : Fin n, x t * y t
          map_add' := by
            intro y1 y2
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := by
            intro c y
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro t _
            ring }
      map_add' := by
        intro x1 x2
        refine LinearMap.ext fun y => ?_
        show (∑ t : Fin n, (x1 + x2) t * y t)
          = (∑ t : Fin n, x1 t * y t) + ∑ t : Fin n, x2 t * y t
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        refine LinearMap.ext fun y => ?_
        show (∑ t : Fin n, (c • x) t * y t)
          = c * ∑ t : Fin n, x t * y t
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        simp [Pi.smul_apply, smul_eq_mul]
        ring } with hΦ
  have hΦinj : Function.Injective Φ := by
    intro x1 x2 h
    funext i
    have hi := LinearMap.congr_fun h ((Pi.single i (1 : ZMod 2) : Fin n → ZMod 2))
    have hcoord : ∀ x : Fin n → ZMod 2,
        (∑ t : Fin n, x t * (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) t) = x i := by
      intro x
      rw [Finset.sum_eq_single i]
      · simp [Pi.single_eq_same]
      · intro j _ hji
        simp [Pi.single_apply, hji]
      · intro hmem
        exact absurd (Finset.mem_univ i) hmem
    have : x1 i = x2 i := by
      have h1 : Φ x1 ((Pi.single i (1 : ZMod 2) : Fin n → ZMod 2)) = x1 i := hcoord x1
      have h2 : Φ x2 ((Pi.single i (1 : ZMod 2) : Fin n → ZMod 2)) = x2 i := hcoord x2
      rw [h1, h2] at hi
      exact hi
    exact this
  -- W maps injectively into its dual annihilator.
  set ψ : W →ₗ[ZMod 2] W.dualAnnihilator :=
    (Φ.comp W.subtype).codRestrict W.dualAnnihilator (by
      intro w
      rw [Submodule.mem_dualAnnihilator]
      intro u hu
      simp only [LinearMap.comp_apply, Submodule.subtype_apply]
      show (∑ t : Fin n, w.val t * u t) = 0
      exact hdot w.val w.property u hu) with hψ
  have hψinj : Function.Injective ψ := by
    intro w1 w2 h
    apply Subtype.ext
    apply hΦinj
    have hval := congrArg Subtype.val h
    exact hval
  have hfinrank_le : Module.finrank (ZMod 2) W
      ≤ Module.finrank (ZMod 2) W.dualAnnihilator :=
    LinearMap.finrank_le_finrank_of_injective hψinj
  have hfinrank_sum : Module.finrank (ZMod 2) W
      + Module.finrank (ZMod 2) W.dualAnnihilator = n := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq W
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  have hfinrank_half : Module.finrank (ZMod 2) W ≤ n / 2 := by omega
  -- The family injects into W, and |W| = 2 ^ finrank W.
  have hcard_le : F.card ≤ Nat.card W := by
    have hinj : Function.Injective
        (fun A : {A // A ∈ F} =>
          (⟨v A.val, Submodule.subset_span ⟨A.val, A.property, rfl⟩⟩ : W)) := by
      intro A B h
      apply Subtype.ext
      ext t
      have hval := congrArg Subtype.val h
      have ht := congrFun hval t
      change v A.val t = v B.val t at ht
      by_cases htA : t ∈ A.val <;> by_cases htB : t ∈ B.val
      · simp [htA, htB]
      · exfalso
        have : v A.val t = 1 := by simp [hv, htA]
        have : v B.val t = 0 := by simp [hv, htB]
        rw [this] at ht
        simp [hv, htA] at ht
      · exfalso
        simp [hv, htA, htB] at ht
      · simp [htA, htB]
    calc F.card = Fintype.card {A // A ∈ F} := by
          rw [Fintype.card_coe]
      _ ≤ Fintype.card W := Fintype.card_le_of_injective _ hinj
      _ = Nat.card W := (Nat.card_eq_fintype_card).symm
  have hcardW : Nat.card W = 2 ^ Module.finrank (ZMod 2) W := by
    let b := Module.Free.chooseBasis (ZMod 2) W
    have hfin : Module.finrank (ZMod 2) W
        = Fintype.card (Module.Free.ChooseBasisIndex (ZMod 2) W) :=
      Module.finrank_eq_card_basis b
    rw [hfin]
    calc Nat.card W
        = Nat.card (Module.Free.ChooseBasisIndex (ZMod 2) W → ZMod 2) :=
          Nat.card_congr b.equivFun.toEquiv
      _ = 2 ^ Fintype.card (Module.Free.ChooseBasisIndex (ZMod 2) W) := by
          rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card 2]
  calc F.card ≤ 2 ^ Module.finrank (ZMod 2) W := by
        rw [← hcardW]; exact hcard_le
    _ ≤ 2 ^ (n / 2) := Nat.pow_le_pow_right (by norm_num) hfinrank_half
