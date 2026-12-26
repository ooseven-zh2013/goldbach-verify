import Mathlib


theorem Conjectures.MolsTen.LangfordSequenceParity : ∀ (n : ℕ) (a b : Fin n → Fin (2 * n)), (∀ i : Fin n, (b i).val = (a i).val + i.val + 2) → Function.Injective (Sum.elim a b) → n % 4 = 0 ∨ n % 4 = 3 := by
  intro n a b hdist hinj
  classical
  have hbij : Function.Bijective (Sum.elim a b) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨hinj, ?_⟩
    simp [two_mul]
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
  have hoddval : ∑ i : Fin n, i.val % 2 = n / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i % 2) n, hrange]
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
  have hmod : n % 2 = (n / 2) % 2 := by
    have hcast : ((n : ℕ) : ZMod 2) = ((n / 2 : ℕ) : ZMod 2) := by
      calc ((n : ℕ) : ZMod 2)
          = ((∑ i : Fin n, ((a i).val % 2 + (b i).val % 2) : ℕ) : ZMod 2) := by
            rw [hsum]
        _ = ∑ i : Fin n, (i.val : ZMod 2) := by
            push_cast
            apply Finset.sum_congr rfl
            intro i _
            have hb : ((b i).val : ZMod 2)
                = ((a i).val : ZMod 2) + i.val + 2 := by
              rw [hdist i]
              push_cast
              ring
            rw [ZMod.natCast_mod, ZMod.natCast_mod, hb]
            push_cast
            have h2 : (2 : ZMod 2) = 0 := by decide
            linear_combination (((a i).val : ZMod 2) + 1) * h2
        _ = ((n / 2 : ℕ) : ZMod 2) := by
            rw [← hoddval]
            push_cast
            apply Finset.sum_congr rfl
            intro i _
            exact_mod_cast (ZMod.natCast_mod i.val 2).symm
    exact (ZMod.natCast_eq_natCast_iff n (n / 2) 2).mp hcast
  have e1 : n = 2 * (n / 2) + n % 2 := by omega
  have e2 : n / 2 = 2 * ((n / 2) / 2) + (n / 2) % 2 := by omega
  have hc1 : n % 2 = 0 ∨ n % 2 = 1 := by omega
  have hc2 : (n / 2) % 2 = 0 ∨ (n / 2) % 2 = 1 := by omega
  rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2
  · left
    have hn : n = 4 * ((n / 2) / 2) := by omega
    omega
  · rw [h1, h2] at hmod
    norm_num at hmod
  · rw [h1, h2] at hmod
    norm_num at hmod
  · right
    have hn : n = 4 * ((n / 2) / 2) + 3 := by omega
    omega


theorem Conjectures.MolsTen.JohnsonConstantWeightCount : ∀ (n : ℕ) (C : Finset (Fin n → Bool)) (w B : ℕ), (∀ x ∈ C, (Finset.univ.filter (fun i : Fin n => x i = true)).card = w) → (∀ i : Fin n, (C.filter (fun x : Fin n → Bool => x i = true)).card ≤ B) → C.card * w ≤ n * B := by
  intro n C w B hweight hcoord
  classical
  have hcount : C.card * w
      = ∑ i : Fin n, (C.filter (fun x : Fin n → Bool => x i = true)).card := by
    calc C.card * w = ∑ x ∈ C, w := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ x ∈ C, (Finset.univ.filter (fun i : Fin n => x i = true)).card := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [hweight x hx]
      _ = ∑ x ∈ C, ∑ i : Fin n, (if x i = true then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.card_filter]
      _ = ∑ i : Fin n, ∑ x ∈ C, (if x i = true then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ i : Fin n, (C.filter (fun x : Fin n → Bool => x i = true)).card := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.card_filter]
  rw [hcount]
  calc ∑ i : Fin n, (C.filter (fun x : Fin n → Bool => x i = true)).card
      ≤ ∑ _i : Fin n, B := Finset.sum_le_sum (fun i _ => hcoord i)
    _ = n * B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]


theorem Conjectures.MolsTen.NetDegreeBound : ∀ (α : Type) [Fintype α] [DecidableEq α] (n r : ℕ) (p : α) (L : Fin r → Finset α), Fintype.card α = n * n → 2 ≤ n → (∀ i : Fin r, (L i).card = n) → (∀ i : Fin r, p ∈ L i) → (∀ i j : Fin r, ∀ x : α, x ∈ L i → x ∈ L j → i = j ∨ x = p) → r ≤ n + 1 := by
  intro α _ _ n r p L hcard hn hLcard hp hinter
  classical
  set S := Finset.univ.biUnion (fun i : Fin r => (L i).erase p) with hS
  have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin r)),
      ∀ j ∈ (Finset.univ : Finset (Fin r)), i ≠ j →
      Disjoint ((L i).erase p) ((L j).erase p) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rw [Finset.mem_erase] at hxi hxj
    rcases hinter i j x hxi.2 hxj.2 with h | h
    · exact hij h
    · exact hxi.1 h
  have hScard : S.card = r * (n - 1) := by
    rw [hS, Finset.card_biUnion hdisj]
    calc ∑ i : Fin r, ((L i).erase p).card
        = ∑ _i : Fin r, (n - 1) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.card_erase_of_mem (hp i), hLcard i]
      _ = r * (n - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hSsub : S ⊆ Finset.univ.erase p := by
    intro x hx
    rw [hS] at hx
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    obtain ⟨i, hi⟩ := hx
    rw [Finset.mem_erase] at hi ⊢
    exact ⟨hi.1, Finset.mem_univ x⟩
  have hle : r * (n - 1) ≤ n * n - 1 := by
    have h := Finset.card_le_card hSsub
    rw [hScard, Finset.card_erase_of_mem (Finset.mem_univ p),
      Finset.card_univ, hcard] at h
    exact h
  have hfact : n * n - 1 = (n + 1) * (n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have : (m + 2) * (m + 2) - 1 = (m + 3) * (m + 1) := by
      rw [Nat.sub_eq_iff_eq_add (by
        have hpos := Nat.mul_pos (m := m + 2) (n := m + 2) (by omega) (by omega)
        omega : 1 ≤ (m + 2) * (m + 2))]
      ring
    simpa using this
  rw [hfact] at hle
  exact Nat.le_of_mul_le_mul_right hle (by omega : 0 < n - 1)


theorem Conjectures.MolsTen.ProjectiveArcBound : ∀ (α : Type) [Fintype α] [DecidableEq α] (lines : Finset (Finset α)) (A : Finset α) (p : α) (q : ℕ), p ∈ A → (lines.filter (fun ℓ : Finset α => p ∈ ℓ)).card = q + 1 → (∀ x ∈ A, x ≠ p → ∃ ℓ ∈ lines, p ∈ ℓ ∧ x ∈ ℓ) → (∀ ℓ ∈ lines, (A ∩ ℓ).card ≤ 2) → A.card ≤ q + 2 := by
  intro α _ _ lines A p q hpA hlines hjoin harc
  classical
  have hex : ∀ x ∈ A.erase p, ∃ ℓ : Finset α,
      ℓ ∈ lines.filter (fun ℓ : Finset α => p ∈ ℓ) ∧ x ∈ ℓ := by
    intro x hx
    rw [Finset.mem_erase] at hx
    obtain ⟨ℓ, hℓ, hpℓ, hxℓ⟩ := hjoin x hx.2 hx.1
    exact ⟨ℓ, Finset.mem_filter.mpr ⟨hℓ, hpℓ⟩, hxℓ⟩
  choose! f hf using hex
  have hcardle : (A.erase p).card ≤ q + 1 := by
    rw [← hlines]
    apply Finset.card_le_card_of_injOn f
    · intro x hx
      exact (hf x hx).1
    · intro x hx y hy hxy
      by_contra hne
      have hxA : x ∈ A := (Finset.mem_erase.mp hx).2
      have hyA : y ∈ A := (Finset.mem_erase.mp hy).2
      have hxp : x ≠ p := (Finset.mem_erase.mp hx).1
      have hyp : y ≠ p := (Finset.mem_erase.mp hy).1
      have hℓlines : f x ∈ lines := (Finset.mem_filter.mp (hf x hx).1).1
      have hpℓ : p ∈ f x := (Finset.mem_filter.mp (hf x hx).1).2
      have hxℓ : x ∈ f x := (hf x hx).2
      have hyℓ : y ∈ f x := hxy ▸ (hf y hy).2
      have hsub : ({p, x, y} : Finset α) ⊆ A ∩ f x := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [Finset.mem_inter]
        rcases hz with rfl | rfl | rfl
        · exact ⟨hpA, hpℓ⟩
        · exact ⟨hxA, hxℓ⟩
        · exact ⟨hyA, hyℓ⟩
      have h3 : ({p, x, y} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hxp h.symm, fun h => hyp h.symm⟩
      have hle := Finset.card_le_card hsub
      rw [h3] at hle
      have := harc (f x) hℓlines
      omega
  rw [Finset.card_erase_of_mem hpA] at hcardle
  have hApos : 1 ≤ A.card := Finset.card_pos.mpr ⟨p, hpA⟩
  omega


theorem Conjectures.MolsTen.GilbertVarshamovCoveringCount : ∀ (n d : ℕ) (C : Finset (Fin n → Bool)), (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card) → (∀ x : Fin n → Bool, x ∉ C → ∃ c ∈ C, (Finset.univ.filter (fun i : Fin n => x i ≠ c i)).card < d) → 2 ^ n ≤ C.card * (Finset.univ.filter (fun y : Fin n → Bool => (Finset.univ.filter (fun i : Fin n => y i ≠ false)).card ≤ d - 1)).card := by
  intro n d C _hdist hmax
  classical
  set ball : (Fin n → Bool) → Finset (Fin n → Bool) := fun c =>
    Finset.univ.filter (fun y =>
      (Finset.univ.filter (fun i => y i ≠ c i)).card ≤ d - 1) with hball
  set V := (Finset.univ.filter (fun y : Fin n → Bool =>
    (Finset.univ.filter (fun i => y i ≠ false)).card ≤ d - 1)).card with hV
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
  have hcover : (Finset.univ : Finset (Fin n → Bool)) ⊆ C.biUnion ball := by
    intro y _
    by_cases hyC : y ∈ C
    · rw [Finset.mem_biUnion]
      refine ⟨y, hyC, ?_⟩
      rw [hball]
      simp
    · obtain ⟨c, hcC, hc⟩ := hmax y hyC
      rw [Finset.mem_biUnion]
      refine ⟨c, hcC, ?_⟩
      rw [hball]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  calc 2 ^ n = (Finset.univ : Finset (Fin n → Bool)).card := by simp
    _ ≤ (C.biUnion ball).card := Finset.card_le_card hcover
    _ ≤ ∑ c ∈ C, (ball c).card := Finset.card_biUnion_le
    _ = C.card * V := by
        rw [Finset.sum_congr rfl (fun c _ => hcardball c),
          Finset.sum_const, smul_eq_mul]


theorem Conjectures.MolsTen.ParityCheckSyndromeInjective : ∀ (r n : ℕ) (h : Fin n → (Fin r → Bool)), Function.Injective (Sum.elim (fun _ : Unit => fun _ : Fin r => false) h) ↔ (∀ i : Fin n, h i ≠ fun _ : Fin r => false) ∧ Function.Injective h := by
  intro r n h
  constructor
  · intro hinj
    constructor
    · intro i hi
      have heq : Sum.elim (fun _ : Unit => fun _ : Fin r => false) h (Sum.inr i)
          = Sum.elim (fun _ : Unit => fun _ : Fin r => false) h (Sum.inl ()) := by
        simp [hi]
      have := hinj heq
      cases this
    · intro i j hij
      have heq : Sum.elim (fun _ : Unit => fun _ : Fin r => false) h (Sum.inr i)
          = Sum.elim (fun _ : Unit => fun _ : Fin r => false) h (Sum.inr j) := by
        simp [hij]
      have := hinj heq
      exact Sum.inr.inj this
  · rintro ⟨hnz, hinj⟩ a b hab
    cases a with
    | inl u =>
      cases b with
      | inl v => cases u; cases v; rfl
      | inr j =>
        simp only [Sum.elim_inl, Sum.elim_inr] at hab
        exact absurd hab.symm (hnz j)
    | inr i =>
      cases b with
      | inl v =>
        simp only [Sum.elim_inl, Sum.elim_inr] at hab
        exact absurd hab (hnz i)
      | inr j =>
        simp only [Sum.elim_inr] at hab
        exact congrArg Sum.inr (hinj hab)


theorem Conjectures.MolsTen.SteinerQuasigroupOddOrder : ∀ (n : ℕ), 0 < n → ∀ op : Fin n → Fin n → Fin n, (∀ x : Fin n, op x x = x) → (∀ x y : Fin n, op x y = op y x) → (∀ x y : Fin n, op x (op x y) = y) → Odd n := by
  intro n hn op hidem hcomm hstein
  classical
  set a : Fin n := ⟨0, hn⟩ with ha
  set f : Fin n → Fin n := op a with hf
  have hfinv : ∀ x : Fin n, f (f x) = x := fun x => hstein a x
  have hfa : f a = a := hidem a
  have hfixed : ∀ x : Fin n, f x = x → x = a := by
    intro x hx
    have h1 : op x (op x a) = a := hstein x a
    rw [hcomm x a] at h1
    -- op a x is f x, which equals x
    have h2 : op a x = x := hx
    rw [h2, hidem x] at h1
    exact h1
  set A := Finset.univ.filter (fun x : Fin n => x ≠ a ∧ x.val < (f x).val) with hA
  set B := Finset.univ.filter (fun x : Fin n => x ≠ a ∧ (f x).val < x.val) with hB
  have hcardAB : A.card = B.card := by
    apply Finset.card_bij (fun x _ => f x)
    · intro x hx
      rw [hA] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [hB]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hfxa
        apply hx.1
        have := congrArg f hfxa
        rw [hfinv x, hfa] at this
        exact this
      · rw [hfinv x]
        exact hx.2
    · intro x _ y _ hxy
      have := congrArg f hxy
      rwa [hfinv x, hfinv y] at this
    · intro y hy
      rw [hB] at hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨f y, ?_, hfinv y⟩
      rw [hA]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hfya
        apply hy.1
        have := congrArg f hfya
        rw [hfinv y, hfa] at this
        exact this
      · rw [hfinv y]
        exact hy.2
  have hunion : (Finset.univ : Finset (Fin n)) = insert a (A ∪ B) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, true_iff]
    by_cases hxa : x = a
    · exact Or.inl hxa
    · right
      have hne : x.val ≠ (f x).val := by
        intro hv
        apply hxa
        apply hfixed x
        exact Fin.ext hv.symm
      rcases lt_or_gt_of_ne hne with h | h
      · left
        rw [hA]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hxa, h⟩
      · right
        rw [hB]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hxa, h⟩
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rw [hA] at hxA
    rw [hB] at hxB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
    omega
  have haNot : a ∉ A ∪ B := by
    intro h
    rcases Finset.mem_union.mp h with h | h <;> simp [hA, hB] at h
  have hcard : n = 1 + 2 * A.card := by
    have h := congrArg Finset.card hunion
    rw [Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem haNot,
      Finset.card_union_of_disjoint hdisjAB, ← hcardAB] at h
    omega
  exact ⟨A.card, by omega⟩
