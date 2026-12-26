import Mathlib


theorem Conjectures.MolsTen.SkolemSequenceParity : ∀ (n : ℕ) (a b : Fin n → Fin (2 * n)), (∀ i : Fin n, (b i).val = (a i).val + i.val + 1) → Function.Injective (Sum.elim a b) → n % 4 = 0 ∨ n % 4 = 1 := by
  intro n a b hdist hinj
  classical
  -- the 2n positions are exactly the values of a and b
  have hbij : Function.Bijective (Sum.elim a b) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨hinj, ?_⟩
    simp
  -- count of odd positions among 0, ..., m-1
  have hrange : ∀ m : ℕ, ∑ i ∈ Finset.range m, i % 2 = m / 2 := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      omega
  have hoddpos : ∑ x : Fin (2 * n), x.val % 2 = n := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i % 2) (2 * n), hrange]
    omega
  have hoddval : ∑ i : Fin n, (i.val + 1) % 2 = (n + 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i + 1) % 2) n]
    have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, (i + 1) % 2 = (m + 1) / 2 := by
      intro m
      induction m with
      | zero => rfl
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        omega
    exact h n
  -- sum of position parities over a-values and b-values
  have hsum : (∑ i : Fin n, ((a i).val % 2 + (b i).val % 2)) = n := by
    have h1 : ∑ x : Fin (2 * n), x.val % 2
        = ∑ y : Fin n ⊕ Fin n, (Sum.elim a b y).val % 2 :=
      (Fintype.sum_bijective (Sum.elim a b) hbij
        (fun y => (Sum.elim a b y).val % 2) (fun x => x.val % 2)
        (fun y => rfl)).symm
    rw [hoddpos] at h1
    rw [Fintype.sum_sum_type] at h1
    simp only [Sum.elim_inl, Sum.elim_inr] at h1
    rw [← Finset.sum_add_distrib] at h1
    exact h1.symm
  -- mod 2, each pair contributes the parity of i+1
  have hmod : n % 2 = ((n + 1) / 2) % 2 := by
    have hcast : ((n : ℕ) : ZMod 2) = (((n + 1) / 2 : ℕ) : ZMod 2) := by
      calc ((n : ℕ) : ZMod 2)
          = ((∑ i : Fin n, ((a i).val % 2 + (b i).val % 2) : ℕ) : ZMod 2) := by
            rw [hsum]
        _ = ∑ i : Fin n, ((i.val + 1 : ℕ) : ZMod 2) := by
            push_cast
            apply Finset.sum_congr rfl
            intro i _
            have hb : ((b i).val : ZMod 2)
                = ((a i).val : ZMod 2) + i.val + 1 := by
              rw [hdist i]
              push_cast
              ring
            rw [ZMod.natCast_mod, ZMod.natCast_mod, hb]
            push_cast
            have h2 : (2 : ZMod 2) = 0 := by decide
            linear_combination ((a i).val : ZMod 2) * h2
        _ = (((n + 1) / 2 : ℕ) : ZMod 2) := by
            rw [← hoddval]
            push_cast
            rfl
    have := (ZMod.natCast_eq_natCast_iff n ((n + 1) / 2) 2).mp hcast
    exact this
  omega


theorem Conjectures.MolsTen.PlotkinCodeBound : ∀ (n : ℕ) (C : Finset (Fin n → Bool)) (d : ℕ), (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ (Finset.univ.filter (fun i => x i ≠ y i)).card) → (C.card : ℤ) * (2 * d - n) ≤ 2 * d := by
  intro n C d hd
  classical
  set M := C.card with hM
  by_cases hM0 : M = 0
  · simp [hM0]
  -- S = sum over ordered pairs of Hamming distance
  set S : ℤ := ∑ x ∈ C, ∑ y ∈ C,
    ((Finset.univ.filter (fun i => x i ≠ y i)).card : ℤ) with hS
  -- lower bound: each row contributes at least (M-1) * d
  have hlower : (M : ℤ) * (M - 1) * d ≤ S := by
    rw [hS]
    have hrow : ∀ x ∈ C, ((M : ℤ) - 1) * d ≤
        ∑ y ∈ C, ((Finset.univ.filter (fun i => x i ≠ y i)).card : ℤ) := by
      intro x hx
      have hsplit := Finset.add_sum_erase C
        (fun y => ((Finset.univ.filter (fun i => x i ≠ y i)).card : ℤ)) hx
      have hxx : (Finset.univ.filter (fun i => x i ≠ x i)).card = 0 := by
        simp
      rw [hxx] at hsplit
      simp only [Nat.cast_zero, zero_add] at hsplit
      rw [← hsplit]
      have hcard : (C.erase x).card = M - 1 := by
        rw [Finset.card_erase_of_mem hx, hM]
      have hge : ∑ _y ∈ C.erase x, (d : ℤ) ≤
          ∑ y ∈ C.erase x,
            ((Finset.univ.filter (fun i => x i ≠ y i)).card : ℤ) := by
        apply Finset.sum_le_sum
        intro y hy
        rw [Finset.mem_erase] at hy
        exact_mod_cast hd x hx y hy.2 (Ne.symm hy.1)
      rw [Finset.sum_const, hcard, nsmul_eq_mul] at hge
      have hMpos : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM0
      have hcast : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := by
        rw [Nat.cast_sub hMpos, Nat.cast_one]
      rw [hcast] at hge
      exact hge
    calc (M : ℤ) * (M - 1) * d
        = ∑ _x ∈ C, ((M : ℤ) - 1) * d := by
          rw [Finset.sum_const, hM, nsmul_eq_mul]
          ring
      _ ≤ ∑ x ∈ C, ∑ y ∈ C,
            ((Finset.univ.filter (fun i => x i ≠ y i)).card : ℤ) :=
          Finset.sum_le_sum hrow
  -- upper bound: per coordinate at most M^2 / 2 differing ordered pairs
  have hupper : 2 * S ≤ n * (M : ℤ) ^ 2 := by
    have hcoord : ∀ i : Fin n,
        ∑ x ∈ C, ∑ y ∈ C, (if x i ≠ y i then (1 : ℤ) else 0)
          = 2 * (C.filter (fun x => x i = true)).card *
              (C.filter (fun x => ¬ x i = true)).card := by
      intro i
      set A := C.filter (fun x => x i = true) with hA
      set B := C.filter (fun x => ¬ x i = true) with hB
      have hinner : ∀ x ∈ C, ∑ y ∈ C, (if x i ≠ y i then (1 : ℤ) else 0)
          = if x i = true then (B.card : ℤ) else (A.card : ℤ) := by
        intro x _
        by_cases hx : x i = true
        · rw [if_pos hx]
          rw [← Finset.sum_filter]
          have : C.filter (fun y => x i ≠ y i) = B := by
            ext y
            simp only [Finset.mem_filter, hB]
            constructor
            · rintro ⟨hyC, hne⟩
              refine ⟨hyC, ?_⟩
              intro hytrue
              exact hne (by rw [hx, hytrue])
            · rintro ⟨hyC, hynot⟩
              refine ⟨hyC, ?_⟩
              rw [hx]
              exact fun h => hynot h.symm
          rw [this]
          simp
        · rw [if_neg hx]
          rw [← Finset.sum_filter]
          have : C.filter (fun y => x i ≠ y i) = A := by
            ext y
            simp only [Finset.mem_filter, hA]
            constructor
            · rintro ⟨hyC, hne⟩
              refine ⟨hyC, ?_⟩
              cases hyi : y i with
              | false =>
                exfalso
                apply hne
                cases hxi : x i with
                | false => rfl
                | true => exact absurd hxi hx
              | true => rfl
            · rintro ⟨hyC, hytrue⟩
              refine ⟨hyC, ?_⟩
              rw [hytrue]
              exact hx
          rw [this]
          simp
      rw [Finset.sum_congr rfl hinner]
      rw [← Finset.sum_filter_add_sum_filter_not C (fun x => x i = true)
        (fun x => if x i = true then (B.card : ℤ) else (A.card : ℤ))]
      have hA' : ∑ x ∈ A, (if x i = true then (B.card : ℤ) else (A.card : ℤ))
          = A.card * B.card := by
        rw [Finset.sum_congr rfl (g := fun _ => (B.card : ℤ))]
        · simp [Finset.sum_const, nsmul_eq_mul]
        · intro x hx
          rw [hA, Finset.mem_filter] at hx
          rw [if_pos hx.2]
      have hB' : ∑ x ∈ B, (if x i = true then (B.card : ℤ) else (A.card : ℤ))
          = B.card * A.card := by
        rw [Finset.sum_congr rfl (g := fun _ => (A.card : ℤ))]
        · simp [Finset.sum_const, nsmul_eq_mul]
        · intro x hx
          rw [hB, Finset.mem_filter] at hx
          rw [if_neg hx.2]
      rw [hA, hB] at hA' hB' ⊢
      rw [hA', hB']
      push_cast
      ring
    have hSeq : S = ∑ i : Fin n, ∑ x ∈ C, ∑ y ∈ C,
        (if x i ≠ y i then (1 : ℤ) else 0) := by
      rw [hS]
      have hexpand : (∑ x ∈ C, ∑ y ∈ C,
            ((Finset.univ.filter (fun i => x i ≠ y i)).card : ℤ))
          = ∑ x ∈ C, ∑ y ∈ C, ∑ i : Fin n,
            (if x i ≠ y i then (1 : ℤ) else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.card_filter]
        push_cast
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : x i ≠ y i <;> simp [h]
      rw [hexpand]
      have hswap1 : (∑ x ∈ C, ∑ y ∈ C, ∑ i : Fin n,
            (if x i ≠ y i then (1 : ℤ) else 0))
          = ∑ x ∈ C, ∑ i : Fin n, ∑ y ∈ C,
            (if x i ≠ y i then (1 : ℤ) else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_comm
      rw [hswap1]
      exact Finset.sum_comm
    rw [hSeq]
    calc 2 * ∑ i : Fin n, ∑ x ∈ C, ∑ y ∈ C,
            (if x i ≠ y i then (1 : ℤ) else 0)
        = ∑ i : Fin n, 2 * (∑ x ∈ C, ∑ y ∈ C,
            (if x i ≠ y i then (1 : ℤ) else 0)) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ _i : Fin n, (M : ℤ) ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          rw [hcoord i]
          set t := (C.filter (fun x => x i = true)).card with ht
          set s := (C.filter (fun x => ¬ x i = true)).card with hs
          have hts : t + s = M := by
            rw [ht, hs, hM, Finset.card_filter_add_card_filter_not]
          have hcast : (t : ℤ) + s = M := by exact_mod_cast hts
          nlinarith [sq_nonneg ((t : ℤ) - s)]
      _ = n * (M : ℤ) ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- combine and cancel M
  have hMpos : (0 : ℤ) < M := by
    exact_mod_cast Nat.pos_of_ne_zero hM0
  have key : (M : ℤ) * (M * (2 * d - n)) ≤ M * (2 * d) := by
    push_cast
    nlinarith [hlower, hupper]
  have := le_of_mul_le_mul_left key hMpos
  push_cast
  push_cast at this
  convert this using 1
  ring


theorem Conjectures.MolsTen.PlotkinConstructionDistance : ∀ (α : Type) [Fintype α] [DecidableEq α] (u u' v v' : α → Bool) (d1 d2 : ℕ), (u ≠ u' → d1 ≤ (Finset.univ.filter (fun i => u i ≠ u' i)).card) → (v ≠ v' → d2 ≤ (Finset.univ.filter (fun i => v i ≠ v' i)).card) → u ≠ u' ∨ v ≠ v' → min (2 * d1) d2 ≤ (Finset.univ.filter (fun i : α ⊕ α => Sum.elim u (fun j => u j != v j) i ≠ Sum.elim u' (fun j => u' j != v' j) i)).card := by
  intro α _ _ u u' v v' d1 d2 hd1 hd2 hne
  classical
  -- distance as indicator sum, split over the two halves
  have hsplit : (Finset.univ.filter (fun i : α ⊕ α =>
        Sum.elim u (fun j => u j != v j) i ≠
        Sum.elim u' (fun j => u' j != v' j) i)).card
      = (Finset.univ.filter (fun i => u i ≠ u' i)).card +
        (Finset.univ.filter (fun i => (u i != v i) ≠ (u' i != v' i))).card := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
      Fintype.sum_sum_type]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> rfl
  rw [hsplit]
  by_cases hvv : v = v'
  · -- second half distance equals first half distance
    have huu : u ≠ u' := by
      rcases hne with h | h
      · exact h
      · exact absurd hvv h
    have hsecond : (Finset.univ.filter (fun i => (u i != v i) ≠ (u' i != v' i))).card
        = (Finset.univ.filter (fun i => u i ≠ u' i)).card := by
      apply Finset.card_congr (fun i _ => i)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        subst hvv
        cases hu : u i <;> cases hu' : u' i <;> cases hv : v i <;>
          simp_all
      · intro i _ j _ h
        exact h
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨i, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          subst hvv
          cases hu : u i <;> cases hu' : u' i <;> cases hv : v i <;>
            simp_all, rfl⟩
    rw [hsecond]
    have h := hd1 huu
    omega
  · -- pointwise: v i ≠ v' i forces a difference in one of the halves
    have hpoint : ∀ i : α, (if v i ≠ v' i then 1 else 0) ≤
        (if u i ≠ u' i then 1 else 0) +
        (if (u i != v i) ≠ (u' i != v' i) then 1 else 0) := by
      intro i
      cases hu : u i <;> cases hu' : u' i <;> cases hv : v i <;>
        cases hv' : v' i <;> simp_all
    have hsum : (Finset.univ.filter (fun i => v i ≠ v' i)).card ≤
        (Finset.univ.filter (fun i => u i ≠ u' i)).card +
        (Finset.univ.filter (fun i => (u i != v i) ≠ (u' i != v' i))).card := by
      rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
        ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun i _ => hpoint i)
    have h := hd2 hvv
    omega


theorem Conjectures.MolsTen.ExtendedParityCodeEvenWeight : ∀ (n : ℕ) (x : Fin n → Bool), Even (Finset.univ.filter (fun i : Option (Fin n) => (match i with | none => decide (Odd (Finset.univ.filter (fun j => x j = true)).card) | some j => x j) = true)).card := by
  intro n x
  classical
  set w := (Finset.univ.filter (fun j => x j = true)).card with hw
  have hsplit : (Finset.univ.filter (fun i : Option (Fin n) =>
        (match i with
         | none => decide (Odd w)
         | some j => x j) = true)).card
      = (if Odd w then 1 else 0) + w := by
    rw [Finset.card_filter, Finset.card_filter]
    rw [Finset.sum_option]
    congr 1
    · by_cases h : Odd w <;> simp [h]
    · apply Finset.sum_congr rfl
      intro j _
      rfl
  rw [hsplit]
  rcases Nat.even_or_odd w with hev | hodd
  · rw [if_neg (Nat.not_odd_iff_even.mpr hev)]
    simpa using hev
  · rw [if_pos hodd]
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k + 1, by omega⟩


theorem Conjectures.MolsTen.RegularTournamentOrder : ∀ (α : Type) [Fintype α] [DecidableEq α] (R : α → α → Prop) [DecidableRel R] (s : ℕ), Nonempty α → (∀ x : α, ¬ R x x) → (∀ x y : α, x ≠ y → (R x y ∧ ¬ R y x) ∨ (R y x ∧ ¬ R x y)) → (∀ x : α, (Finset.univ.filter (R x)).card = s) → Fintype.card α = 2 * s + 1 := by
  intro α _ _ R _ s hne hirr hpair hreg
  classical
  have hpoint : ∀ x : α, (Finset.univ.filter (R x)).card +
      (Finset.univ.filter (fun y => R y x)).card = Fintype.card α - 1 := by
    intro x
    have hunion : Finset.univ.filter (R x) ∪ Finset.univ.filter (fun y => R y x)
        = Finset.univ.erase x := by
      ext y
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, ne_eq]
      constructor
      · rintro (h | h)
        · exact ⟨fun hyx => hirr x (hyx ▸ h), trivial⟩
        · exact ⟨fun hyx => hirr x (hyx ▸ h), trivial⟩
      · rintro ⟨hyx, -⟩
        rcases hpair x y (Ne.symm hyx) with ⟨h, -⟩ | ⟨h, -⟩
        · exact Or.inl h
        · exact Or.inr h
    have hdisj : Disjoint (Finset.univ.filter (R x))
        (Finset.univ.filter (fun y => R y x)) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
      by_cases hyx : y = x
      · subst hyx; exact hirr _ hy1
      · rcases hpair x y (Ne.symm hyx) with ⟨-, h⟩ | ⟨-, h⟩
        · exact h hy2
        · exact h hy1
    have h := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem
      (Finset.mem_univ x), Finset.card_univ] at h
    exact h
  have hswap : ∑ x : α, (Finset.univ.filter (fun y => R y x)).card
      = ∑ x : α, (Finset.univ.filter (R x)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  obtain ⟨x0⟩ := hne
  have hsle : s ≤ Fintype.card α - 1 := by
    have h := hpoint x0
    rw [hreg x0] at h
    omega
  have hindeg : ∀ x : α, (Finset.univ.filter (fun y => R y x)).card
      = Fintype.card α - 1 - s := by
    intro x
    have h := hpoint x
    rw [hreg x] at h
    omega
  have hsumout : ∑ x : α, (Finset.univ.filter (R x)).card
      = Fintype.card α * s := by
    simp_rw [hreg]
    simp [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hsumin : ∑ x : α, (Finset.univ.filter (fun y => R y x)).card
      = Fintype.card α * (Fintype.card α - 1 - s) := by
    simp_rw [hindeg]
    simp [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [hsumin, hsumout] at hswap
  have hcard : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨x0⟩
  have hcancel : Fintype.card α - 1 - s = s :=
    Nat.eq_of_mul_eq_mul_left hcard hswap
  omega


theorem Conjectures.MolsTen.GddPairCount : ∀ (α : Type) [Fintype α] [DecidableEq α] (groups blocks : Finset (Finset α)), (∀ x y : α, x ≠ y → (∃ G ∈ groups, x ∈ G ∧ y ∈ G) ∨ ∃! B : Finset α, B ∈ blocks ∧ x ∈ B ∧ y ∈ B) → (∀ x y : α, x ≠ y → ∀ G ∈ groups, ∀ H ∈ groups, x ∈ G → y ∈ G → x ∈ H → y ∈ H → G = H) → (∀ B ∈ blocks, ∀ G ∈ groups, ∀ x y : α, x ≠ y → x ∈ B → y ∈ B → x ∈ G → y ∈ G → False) → (∑ B ∈ blocks, B.card.choose 2) + (∑ G ∈ groups, G.card.choose 2) = (Fintype.card α).choose 2 := by
  intro α _ _ groups blocks hpair hgroupuniq hdisjBG
  classical
  -- pairs contained in a block / in a group
  set A := blocks.biUnion (Finset.powersetCard 2) with hA
  set Gp := groups.biUnion (Finset.powersetCard 2) with hGp
  have hmem : ∀ (S : Finset (Finset α)) (x y : α), x ≠ y →
      ({x, y} : Finset α) ∈ S.biUnion (Finset.powersetCard 2) ↔
      ∃ T ∈ S, x ∈ T ∧ y ∈ T := by
    intro S x y hxy
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard]
    constructor
    · rintro ⟨T, hT, hsub, -⟩
      exact ⟨T, hT, hsub (by simp), hsub (by simp)⟩
    · rintro ⟨T, hT, hx, hy⟩
      refine ⟨T, hT, ?_, Finset.card_pair hxy⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hy
  have hunion : A ∪ Gp = Finset.powersetCard 2 (Finset.univ : Finset α) := by
    ext P
    simp only [Finset.mem_union, Finset.mem_powersetCard]
    constructor
    · rintro (h | h)
      · rw [hA, Finset.mem_biUnion] at h
        obtain ⟨B, -, -, hcard⟩ := h
        exact ⟨Finset.subset_univ P, hcard⟩
      · rw [hGp, Finset.mem_biUnion] at h
        obtain ⟨G, -, -, hcard⟩ := h
        exact ⟨Finset.subset_univ P, hcard⟩
    · rintro ⟨-, hcard⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
      rcases hpair x y hxy with hgroup | hblock
      · right
        rw [hGp, hmem groups x y hxy]
        exact hgroup
      · left
        obtain ⟨B, ⟨hB, hxB, hyB⟩, -⟩ := hblock
        rw [hA, hmem blocks x y hxy]
        exact ⟨B, hB, hxB, hyB⟩
  have hdisjAG : Disjoint A Gp := by
    rw [Finset.disjoint_left]
    intro P hPA hPG
    rw [hA, Finset.mem_biUnion] at hPA
    rw [hGp, Finset.mem_biUnion] at hPG
    obtain ⟨B, hB, hsubB, hcard⟩ := hPA
    obtain ⟨G, hG, hsubG, -⟩ := hPG
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
    exact hdisjBG B hB G hG x y hxy
      (hsubB (by simp)) (hsubB (by simp)) (hsubG (by simp)) (hsubG (by simp))
  have hdisjBlocks : ∀ B ∈ blocks, ∀ C ∈ blocks, B ≠ C →
      Disjoint (Finset.powersetCard 2 B) (Finset.powersetCard 2 C) := by
    intro B hB C hC hne
    rw [Finset.disjoint_left]
    intro P hPB hPC
    simp only [Finset.mem_powersetCard] at hPB hPC
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hPB.2
    have hxB : x ∈ B := hPB.1 (by simp)
    have hyB : y ∈ B := hPB.1 (by simp)
    have hxC : x ∈ C := hPC.1 (by simp)
    have hyC : y ∈ C := hPC.1 (by simp)
    rcases hpair x y hxy with ⟨G, hG, hxG, hyG⟩ | ⟨D, -, huniq⟩
    · exact hdisjBG B hB G hG x y hxy hxB hyB hxG hyG
    · exact hne ((huniq B ⟨hB, hxB, hyB⟩).trans (huniq C ⟨hC, hxC, hyC⟩).symm)
  have hdisjGroups : ∀ G ∈ groups, ∀ H ∈ groups, G ≠ H →
      Disjoint (Finset.powersetCard 2 G) (Finset.powersetCard 2 H) := by
    intro G hG H hH hne
    rw [Finset.disjoint_left]
    intro P hPG hPH
    simp only [Finset.mem_powersetCard] at hPG hPH
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hPG.2
    exact hne (hgroupuniq x y hxy G hG H hH
      (hPG.1 (by simp)) (hPG.1 (by simp)) (hPH.1 (by simp)) (hPH.1 (by simp)))
  have hcardA : A.card = ∑ B ∈ blocks, B.card.choose 2 := by
    rw [hA, Finset.card_biUnion hdisjBlocks]
    apply Finset.sum_congr rfl
    intro B _
    rw [Finset.card_powersetCard]
  have hcardG : Gp.card = ∑ G ∈ groups, G.card.choose 2 := by
    rw [hGp, Finset.card_biUnion hdisjGroups]
    apply Finset.sum_congr rfl
    intro G _
    rw [Finset.card_powersetCard]
  have h := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisjAG, Finset.card_powersetCard,
    Finset.card_univ, hcardA, hcardG] at h
  exact h


theorem Conjectures.MolsTen.PerfectCodeBallCount : ∀ (n e : ℕ) (C : Finset (Fin n → Bool)), (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → Disjoint (Finset.univ.filter (fun y => (Finset.univ.filter (fun i => y i ≠ c i)).card ≤ e)) (Finset.univ.filter (fun y => (Finset.univ.filter (fun i => y i ≠ c' i)).card ≤ e))) → (∀ y : Fin n → Bool, ∃ c ∈ C, (Finset.univ.filter (fun i => y i ≠ c i)).card ≤ e) → C.card * (Finset.univ.filter (fun y : Fin n → Bool => (Finset.univ.filter (fun i => y i ≠ false)).card ≤ e)).card = 2 ^ n := by
  intro n e C hdisj hcover
  classical
  set ball : (Fin n → Bool) → Finset (Fin n → Bool) := fun c =>
    Finset.univ.filter (fun y => (Finset.univ.filter (fun i => y i ≠ c i)).card ≤ e)
    with hball
  set V := (Finset.univ.filter (fun y : Fin n → Bool =>
    (Finset.univ.filter (fun i => y i ≠ false)).card ≤ e)).card with hV
  -- translation by xor with c preserves distance to c as weight
  have hcardball : ∀ c : Fin n → Bool, (ball c).card = V := by
    intro c
    rw [hball, hV]
    apply Finset.card_bij (fun y _ => fun i => y i != c i)
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have hdist : (Finset.univ.filter (fun i => (y i != c i) ≠ false))
          = Finset.univ.filter (fun i => y i ≠ c i) := by
        apply Finset.filter_congr
        intro i _
        cases hyi : y i <;> cases hci : c i <;> simp_all
      rw [hdist]
      exact hy
    · intro y1 _ y2 _ h
      funext i
      have hi := congrFun h i
      cases h1 : y1 i <;> cases h2 : y2 i <;> cases hc : c i <;> simp_all
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨fun i => z i != c i, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hdist : (Finset.univ.filter (fun i => (z i != c i) ≠ c i))
            = Finset.univ.filter (fun i => z i ≠ false) := by
          apply Finset.filter_congr
          intro i _
          cases hzi : z i <;> cases hci : c i <;> simp_all
        rw [hdist]
        exact hz
      · funext i
        cases hzi : z i <;> cases hci : c i <;> simp_all
  have hunion : C.biUnion ball = Finset.univ := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    obtain ⟨c, hcC, hc⟩ := hcover y
    exact ⟨c, hcC, by
      rw [hball]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hc⟩
  have h := congrArg Finset.card hunion
  rw [Finset.card_biUnion, Finset.card_univ] at h
  · rw [Finset.sum_congr rfl (fun c _ => hcardball c)] at h
    simp only [Finset.sum_const, smul_eq_mul] at h
    rw [h]
    simp
  · intro c hcC c' hc'C hne
    exact hdisj c hcC c' hc'C hne
