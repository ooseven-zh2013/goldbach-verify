import Mathlib


theorem Conjectures.MolsTen.SidonDifferenceBound : ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (A : Finset G), (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a ≠ b → c ≠ d → a - b = c - d → a = c ∧ b = d) → A.card * (A.card - 1) ≤ Fintype.card G - 1 := by
  intro G _ _ _ A hA
  classical
  set P := (A ×ˢ A).filter (fun p => p.1 ≠ p.2) with hP
  have hPcard : P.card = A.card * (A.card - 1) := by
    have hdiag : ((A ×ˢ A).filter (fun p => p.1 = p.2)).card = A.card := by
      apply Finset.card_bij (fun p _ => p.1)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        exact hp.1.1
      · intro p hp q hq h
        simp only [Finset.mem_filter, Finset.mem_product] at hp hq
        exact Prod.ext h (by rw [← hp.2, ← hq.2, h])
      · intro a ha
        exact ⟨(a, a), by simp [ha], rfl⟩
    have hsplit : ((A ×ˢ A).filter (fun p => p.1 = p.2)).card
        + ((A ×ˢ A).filter (fun p => ¬p.1 = p.2)).card
        = (A ×ˢ A).card :=
      Finset.card_filter_add_card_filter_not _
    have hP' : (A ×ˢ A).filter (fun p => ¬p.1 = p.2) = P := rfl
    rw [hP', hdiag, Finset.card_product] at hsplit
    rcases Nat.eq_zero_or_pos A.card with hm | hm
    · simp [hm] at hsplit ⊢
      omega
    · have hmul : A.card * A.card = A.card * (A.card - 1) + A.card := by
        obtain ⟨m, hm'⟩ : ∃ m, A.card = m + 1 := ⟨A.card - 1, by omega⟩
        rw [hm', Nat.add_sub_cancel]
        ring
      omega
  have hinj : Set.InjOn (fun p : G × G => p.1 - p.2) P := by
    intro p hp q hq h
    simp only [hP, Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hp hq
    obtain ⟨⟨hp1, hp2⟩, hpne⟩ := hp
    obtain ⟨⟨hq1, hq2⟩, hqne⟩ := hq
    simp only at h
    obtain ⟨h1, h2⟩ := hA p.1 hp1 p.2 hp2 q.1 hq1 q.2 hq2 hpne hqne h
    exact Prod.ext h1 h2
  have hsub : P.image (fun p : G × G => p.1 - p.2) ⊆ Finset.univ.erase 0 := by
    intro z hz
    simp only [Finset.mem_image] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    simp only [hP, Finset.mem_filter, Finset.mem_product] at hp
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact sub_ne_zero.mpr hp.2
  have h1 : P.card = (P.image (fun p : G × G => p.1 - p.2)).card :=
    (Finset.card_image_of_injOn hinj).symm
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : G)),
    Finset.card_univ] at h2
  omega


theorem Conjectures.MolsTen.BibdIncidenceEquation : ∀ (α : Type) [Fintype α] [DecidableEq α] (B : Finset (Finset α)) (k r : ℕ), (∀ b ∈ B, b.card = k) → (∀ x : α, (B.filter (fun b => x ∈ b)).card = r) → B.card * k = Fintype.card α * r := by
  intro α _ _ B k r hk hr
  classical
  have hleft : (B.sigma (fun b => b)).card = B.card * k := by
    rw [Finset.card_sigma]
    rw [Finset.sum_congr rfl (g := fun _ => k) ?_]
    · simp [Finset.sum_const, nsmul_eq_mul]
    · intro b hb
      exact hk b hb
  have hright : (Finset.univ.sigma
      (fun x => B.filter (fun b => x ∈ b))).card
      = Fintype.card α * r := by
    rw [Finset.card_sigma]
    rw [Finset.sum_congr rfl (g := fun _ => r) ?_]
    · rw [Finset.sum_const, Finset.card_univ]
      simp [nsmul_eq_mul]
    · intro x _
      exact hr x
  have hbij : (B.sigma (fun b => b)).card
      = (Finset.univ.sigma
        (fun x => B.filter (fun b => x ∈ b))).card := by
    apply Finset.card_nbij' (fun p => (⟨p.2, p.1⟩ :
      Σ x : α, Finset α)) (fun q => (⟨q.2, q.1⟩ :
      Σ b : Finset α, α))
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
      apply Finset.mem_sigma.mpr
      simp only [Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨hp1, hp2⟩
    · intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_sigma.mp hq
      simp only [Finset.mem_filter] at hq2
      apply Finset.mem_sigma.mpr
      exact ⟨hq2.1, hq2.2⟩
    · intro p _
      cases p with
      | mk b x => rfl
    · intro q _
      cases q with
      | mk x b => rfl
  rw [hleft, hright] at hbij
  exact hbij


theorem Conjectures.MolsTen.HammingDistanceTriangle : ∀ (α : Type) [DecidableEq α] (n : ℕ) (x y z : Fin n → α), (Finset.univ.filter (fun i => x i ≠ z i)).card ≤ (Finset.univ.filter (fun i => x i ≠ y i)).card + (Finset.univ.filter (fun i => y i ≠ z i)).card := by
  intro α _ n x y z
  classical
  have hsub : Finset.univ.filter (fun i => x i ≠ z i)
      ⊆ (Finset.univ.filter (fun i => x i ≠ y i))
        ∪ (Finset.univ.filter (fun i => y i ≠ z i)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_contra h
    push_neg at h
    exact hi (h.1.trans h.2)
  calc (Finset.univ.filter (fun i => x i ≠ z i)).card
      ≤ ((Finset.univ.filter (fun i => x i ≠ y i))
        ∪ (Finset.univ.filter (fun i => y i ≠ z i))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter (fun i => x i ≠ y i)).card
        + (Finset.univ.filter (fun i => y i ≠ z i)).card :=
        Finset.card_union_le _ _


theorem Conjectures.MolsTen.OrthogonalArrayProjectionCount : ∀ (α : Type) [Fintype α] [DecidableEq α] (n : ℕ) (s : Finset (Fin n)) (C : Finset (Fin n → α)) (m : ℕ), (∀ p : s → α, (C.filter (fun x => ∀ i : s, x i.val = p i)).card = m) → C.card = m * Fintype.card α ^ s.card := by
  intro α _ _ n s C m hm
  classical
  set proj : (Fin n → α) → (s → α) := fun x i => x i.val with hproj
  have hfiber : ∀ p : s → α,
      (C.filter (fun x => proj x = p)).card = m := by
    intro p
    have hcong : C.filter (fun x => proj x = p)
        = C.filter (fun x => ∀ i : s, x i.val = p i) := by
      apply Finset.filter_congr
      intro x _
      constructor
      · intro h i
        have := congrFun h i
        simpa [hproj] using this
      · intro h
        funext i
        simpa [hproj] using h i
    rw [hcong]
    exact hm p
  have hsum : C.card
      = ∑ p : s → α, (C.filter (fun x => proj x = p)).card :=
    Finset.card_eq_sum_card_fiberwise
      (fun x _ => Finset.mem_univ (proj x))
  rw [hsum]
  rw [Finset.sum_congr rfl (g := fun _ => m)
    (fun p _ => hfiber p)]
  rw [Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card (s → α)
      = Fintype.card α ^ s.card := by
    rw [Fintype.card_pi]
    simp [Finset.prod_const, Fintype.card_coe]
  rw [hcard]
  simp [nsmul_eq_mul, mul_comm]


theorem Conjectures.MolsTen.ApnDerivativeImageHalf : ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (f : G → G) (a : G), a ≠ 0 → (∀ x : G, x + x = 0) → (Finset.univ.image (fun x => f (x + a) + f x)).card * 2 ≤ Fintype.card G := by
  intro G _ _ _ f a ha hexp
  classical
  set D : G → G := fun x => f (x + a) + f x with hD
  have hpair : ∀ x : G, D (x + a) = D x := by
    intro x
    have hxx : x + a + a = x := by
      have h := hexp a
      calc x + a + a = x + (a + a) := by rw [add_assoc]
        _ = x := by rw [h, add_zero]
    simp only [hD]
    rw [hxx, add_comm]
  have hchoice : ∀ y : G, ∃ x : G,
      y ∈ Finset.univ.image D → D x = y := by
    intro y
    by_cases hy : y ∈ Finset.univ.image D
    · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
      obtain ⟨x, hx⟩ := hy
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose g hg using hchoice
  set φ : G × Bool → G := fun p => if p.2 then g p.1 + a else g p.1
    with hφ
  have hDφ : ∀ p : G × Bool,
      p.1 ∈ Finset.univ.image D → D (φ p) = p.1 := by
    intro p hp
    cases hb : p.2 with
    | false =>
      simp only [hφ, hb, Bool.false_eq_true, if_false]
      exact hg p.1 hp
    | true =>
      simp only [hφ, hb, if_true]
      rw [hpair]
      exact hg p.1 hp
  have hinj : Set.InjOn φ
      ((Finset.univ.image D) ×ˢ (Finset.univ : Finset Bool)) := by
    intro p hp q hq h
    simp only [Finset.coe_product, Finset.coe_univ, Set.mem_prod,
      Set.mem_univ, and_true] at hp hq
    have hy : p.1 = q.1 := by
      have h1 := hDφ p hp
      have h2 := hDφ q hq
      rw [h] at h1
      rw [h1] at h2
      exact h2.symm
    have hb : p.2 = q.2 := by
      by_contra hne
      cases hp2 : p.2 <;> cases hq2 : q.2
      · rw [hp2, hq2] at hne
        exact hne rfl
      · simp only [hφ, hp2, hq2, Bool.false_eq_true, if_false,
          if_true, hy] at h
        apply ha
        have : g q.1 + a = g q.1 + 0 := by
          rw [add_zero]
          exact h.symm
        exact add_left_cancel this
      · simp only [hφ, hp2, hq2, if_true, Bool.false_eq_true,
          if_false, hy] at h
        apply ha
        have : g q.1 + a = g q.1 + 0 := by
          rw [add_zero]
          exact h
        exact add_left_cancel this
      · rw [hp2, hq2] at hne
        exact hne rfl
    exact Prod.ext hy hb
  have hcard : ((Finset.univ.image D)
      ×ˢ (Finset.univ : Finset Bool)).card
      ≤ Fintype.card G := by
    calc ((Finset.univ.image D)
          ×ˢ (Finset.univ : Finset Bool)).card
        = (((Finset.univ.image D)
          ×ˢ (Finset.univ : Finset Bool)).image φ).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ Finset.univ.card := Finset.card_le_univ _
      _ = Fintype.card G := Finset.card_univ
  rw [Finset.card_product, Finset.card_univ] at hcard
  simp only [Fintype.card_bool] at hcard
  exact hcard


theorem Conjectures.MolsTen.ComplementDesignPairCount : ∀ (α : Type) [DecidableEq α] (B : Finset (Finset α)) (x y : α) (r lam : ℕ), x ≠ y → (B.filter (fun b => x ∈ b)).card = r → (B.filter (fun b => y ∈ b)).card = r → (B.filter (fun b => x ∈ b ∧ y ∈ b)).card = lam → (B.filter (fun b => x ∉ b ∧ y ∉ b)).card + (r + r) = B.card + lam := by
  intro α _ B x y r lam _hxy hrx hry hlam
  classical
  set P := B.filter (fun b => x ∈ b) with hP
  set Q := B.filter (fun b => y ∈ b) with hQ
  have hunion : (P ∪ Q).card + lam = r + r := by
    have h := Finset.card_union_add_card_inter P Q
    have hinter : P ∩ Q
        = B.filter (fun b => x ∈ b ∧ y ∈ b) := by
      ext b
      simp only [hP, hQ, Finset.mem_inter, Finset.mem_filter]
      tauto
    rw [hinter, hlam] at h
    rw [hrx, hry] at h
    omega
  have hneither : (B.filter (fun b => x ∉ b ∧ y ∉ b)).card
      + (P ∪ Q).card = B.card := by
    have hsub : P ∪ Q ⊆ B := by
      intro b hb
      simp only [Finset.mem_union, hP, hQ, Finset.mem_filter] at hb
      cases hb with
      | inl h => exact h.1
      | inr h => exact h.1
    have heq : B.filter (fun b => x ∉ b ∧ y ∉ b)
        = B \ (P ∪ Q) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_union, hP, hQ]
      constructor
      · rintro ⟨hb, hx, hy⟩
        refine ⟨hb, ?_⟩
        push_neg
        exact ⟨fun h => hx h.2, fun h => hy h.2⟩
      · rintro ⟨hb, hnot⟩
        push_neg at hnot
        exact ⟨hb, fun hx => hnot.1 ⟨hb, hx⟩,
          fun hy => hnot.2 ⟨hb, hy⟩⟩
    rw [heq]
    exact Finset.card_sdiff_add_card hsub
  omega


theorem Conjectures.MolsTen.TakasakiQuandleIdentities : ∀ (G : Type) [AddCommGroup G], (∀ x : G, 2 • x - x = x) ∧ (∀ y : G, Function.Bijective (fun x : G => 2 • y - x)) ∧ (∀ x y z : G, 2 • z - (2 • y - x) = 2 • (2 • z - y) - (2 • z - x)) ∧ (∀ x y : G, 2 • y - (2 • y - x) = x) := by
  intro G _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    simp [two_smul]
  · intro y
    have hinv : Function.Involutive (fun x : G => 2 • y - x) := by
      intro x
      simp only []
      rw [two_smul, two_smul]
      abel
    exact hinv.bijective
  · intro x y z
    rw [two_smul, two_smul, two_smul, two_smul]
    abel
  · intro x y
    rw [two_smul, two_smul]
    abel


theorem Conjectures.MolsTen.BinarySpherePackingRadiusOne : ∀ (n : ℕ) (C : Finset (Fin n → Bool)), (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 3 ≤ (Finset.univ.filter (fun i => x i ≠ y i)).card) → C.card * (n + 1) ≤ 2 ^ n := by
  intro n C hC
  classical
  set flip : (Fin n → Bool) → Option (Fin n) → (Fin n → Bool) :=
    fun c o => match o with
      | none => c
      | some i => fun k => if k = i then !(c k) else c k with hflip
  have hflip_apply : ∀ (c : Fin n → Bool) (o : Option (Fin n))
      (k : Fin n), k ∉ o.toFinset → flip c o k = c k := by
    intro c o k hk
    cases o with
    | none => rfl
    | some i =>
      simp only [Option.toFinset_some, Finset.mem_singleton] at hk
      simp only [hflip]
      rw [if_neg hk]
  have hinj : Set.InjOn (fun p : (Fin n → Bool) × Option (Fin n) =>
      flip p.1 p.2) (C ×ˢ (Finset.univ : Finset (Option (Fin n)))) := by
    intro p hp q hq h
    simp only [Finset.coe_product, Finset.coe_univ, Set.mem_prod,
      Set.mem_univ, and_true] at hp hq
    simp only at h
    have hcc : p.1 = q.1 := by
      by_contra hne
      have hdist := hC p.1 hp q.1 hq hne
      have hsub : Finset.univ.filter (fun i => p.1 i ≠ q.1 i)
          ⊆ p.2.toFinset ∪ q.2.toFinset := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        by_contra hnot
        simp only [Finset.mem_union, not_or] at hnot
        have e1 := hflip_apply p.1 p.2 k hnot.1
        have e2 := hflip_apply q.1 q.2 k hnot.2
        have e3 : flip p.1 p.2 k = flip q.1 q.2 k := by
          rw [h]
        rw [e1, e2] at e3
        exact hk e3
      have hcard := Finset.card_le_card hsub
      have h1 : p.2.toFinset.card ≤ 1 := by
        cases p.2 with
        | none => simp
        | some i => simp
      have h2 : q.2.toFinset.card ≤ 1 := by
        cases q.2 with
        | none => simp
        | some i => simp
      have h3 := Finset.card_union_le p.2.toFinset q.2.toFinset
      omega
    have hoo : p.2 = q.2 := by
      cases hp2 : p.2 with
      | none =>
        cases hq2 : q.2 with
        | none => rfl
        | some j =>
          exfalso
          have e := congrFun h j
          simp only [hflip, hp2, hq2] at e
          rw [if_pos rfl, ← hcc] at e
          cases hj : p.1 j <;> simp [hj] at e
      | some i =>
        cases hq2 : q.2 with
        | none =>
          exfalso
          have e := congrFun h i
          simp only [hflip, hp2, hq2] at e
          rw [if_pos rfl, hcc] at e
          cases hi : q.1 i <;> simp [hi] at e
        | some j =>
          by_cases hij : i = j
          · rw [hp2, hq2, hij]
          · exfalso
            have e := congrFun h i
            simp only [hflip, hp2, hq2] at e
            rw [if_pos rfl, if_neg hij, ← hcc] at e
            cases hi : p.1 i <;> simp [hi] at e
    exact Prod.ext hcc hoo
  have hcard : (C ×ˢ (Finset.univ
      : Finset (Option (Fin n)))).card ≤ 2 ^ n := by
    calc (C ×ˢ (Finset.univ : Finset (Option (Fin n)))).card
        = ((C ×ˢ (Finset.univ
          : Finset (Option (Fin n)))).image
          (fun p => flip p.1 p.2)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ Finset.univ.card := Finset.card_le_univ _
      _ = 2 ^ n := by
          rw [Finset.card_univ, Fintype.card_pi]
          simp [Finset.prod_const]
  rw [Finset.card_product, Finset.card_univ] at hcard
  simp only [Fintype.card_option, Fintype.card_fin] at hcard
  exact hcard
