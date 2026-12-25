import Mathlib


theorem Conjectures.MolsTen.SteinerTripleBlockCount : ∀ (α : Type) [Fintype α] [DecidableEq α] (B : Finset (Finset α)), (∀ b ∈ B, b.card = 3) → (∀ x y : α, x ≠ y → (B.filter (fun b => x ∈ b ∧ y ∈ b)).card = 1) → 6 * B.card = Fintype.card α * (Fintype.card α - 1) := by
  intro α _ _ B hB hpair
  classical
  have hdiag : ∀ s : Finset α, ((s ×ˢ s).filter (fun p => p.1 ≠ p.2)).card
      = s.card * (s.card - 1) := by
    intro s
    have hd : ((s ×ˢ s).filter (fun p => p.1 = p.2)).card = s.card := by
      apply Finset.card_bij (fun p _ => p.1)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        exact hp.1.1
      · intro p hp q hq h
        simp only [Finset.mem_filter, Finset.mem_product] at hp hq
        exact Prod.ext h (by rw [← hp.2, ← hq.2, h])
      · intro a ha
        exact ⟨(a, a), by simp [ha], rfl⟩
    have hsplit : ((s ×ˢ s).filter (fun p => p.1 = p.2)).card
        + ((s ×ˢ s).filter (fun p => ¬p.1 = p.2)).card
        = (s ×ˢ s).card :=
      Finset.card_filter_add_card_filter_not _
    have hP' : (s ×ˢ s).filter (fun p => ¬p.1 = p.2)
        = (s ×ˢ s).filter (fun p => p.1 ≠ p.2) := rfl
    rw [hP', hd, Finset.card_product] at hsplit
    rcases Nat.eq_zero_or_pos s.card with hm | hm
    · simp [hm] at hsplit ⊢
      omega
    · have hmul : s.card * s.card = s.card * (s.card - 1) + s.card := by
        obtain ⟨m, hm'⟩ : ∃ m, s.card = m + 1 := ⟨s.card - 1, by omega⟩
        rw [hm', Nat.add_sub_cancel]
        ring
      omega
  have hleft : (B.sigma (fun b =>
      (b ×ˢ b).filter (fun p => p.1 ≠ p.2))).card = B.card * 6 := by
    rw [Finset.card_sigma]
    rw [Finset.sum_congr rfl (g := fun _ => 6) ?_]
    · simp [Finset.sum_const, nsmul_eq_mul]
    · intro b hb
      rw [hdiag b, hB b hb]
  set P := (Finset.univ ×ˢ Finset.univ).filter
    (fun p : α × α => p.1 ≠ p.2) with hP
  have hright : (P.sigma (fun p =>
      B.filter (fun b => p.1 ∈ b ∧ p.2 ∈ b))).card
      = Fintype.card α * (Fintype.card α - 1) := by
    rw [Finset.card_sigma]
    rw [Finset.sum_congr rfl (g := fun _ => 1) ?_]
    · simp only [Finset.sum_const, smul_eq_mul, mul_one]
      rw [hP, hdiag, Finset.card_univ]
    · intro p hp
      simp only [hP, Finset.mem_filter] at hp
      exact hpair p.1 p.2 hp.2
  have hbij : (B.sigma (fun b =>
        (b ×ˢ b).filter (fun p => p.1 ≠ p.2))).card
      = (P.sigma (fun p =>
        B.filter (fun b => p.1 ∈ b ∧ p.2 ∈ b))).card := by
    apply Finset.card_nbij' (fun q => (⟨q.2, q.1⟩ : Σ _ : α × α, Finset α))
      (fun q => (⟨q.2, q.1⟩ : Σ _ : Finset α, α × α))
    · intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_sigma.mp hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq2
      apply Finset.mem_sigma.mpr
      constructor
      · simp only [hP, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and]
        exact hq2.2
      · simp only [Finset.mem_filter]
        exact ⟨hq1, hq2.1.1, hq2.1.2⟩
    · intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_sigma.mp hq
      simp only [Finset.mem_filter] at hq2
      simp only [hP, Finset.mem_filter] at hq1
      apply Finset.mem_sigma.mpr
      constructor
      · exact hq2.1
      · simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hq2.2.1, hq2.2.2⟩, hq1.2⟩
    · intro q _
      cases q with
      | mk b p => rfl
    · intro q _
      cases q with
      | mk p b => rfl
  rw [hleft, hright] at hbij
  omega


theorem Conjectures.MolsTen.AlexanderQuandleIdentities : ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (t : R), IsUnit (1 - t) → (∀ x : M, (1 - t) • x + t • x = x) ∧ (∀ y : M, Function.Bijective (fun x : M => (1 - t) • x + t • y)) ∧ (∀ x y z : M, (1 - t) • ((1 - t) • x + t • y) + t • z = (1 - t) • ((1 - t) • x + t • z) + t • ((1 - t) • y + t • z)) := by
  intro R M _ _ _ t ht
  refine ⟨?_, ?_, ?_⟩
  · intro x
    module
  · intro y
    obtain ⟨u, hu⟩ := ht
    have hfun : (fun x : M => (1 - t) • x + t • y)
        = (fun x : M => (u : R) • x + t • y) := by
      funext x
      rw [← hu]
    rw [hfun]
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun z => ((u⁻¹ : Rˣ) : R) • (z - t • y), ?_, ?_⟩
    · intro x
      simp only [Function.LeftInverse]
      rw [add_sub_cancel_right, ← smul_assoc]
      simp
    · intro z
      have hu1 : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := by simp
      show (u : R) • (((u⁻¹ : Rˣ) : R) • (z - t • y)) + t • y = z
      rw [smul_sub, smul_sub, smul_smul, smul_smul, ← mul_assoc, hu1, one_mul,
        one_smul, sub_add_cancel]
  · intro x y z
    module


theorem Conjectures.MolsTen.MolsProductConstruction : ∀ (α β : Type) (L₁ M₁ : α → α → α) (L₂ M₂ : β → β → β), (∀ a, Function.Bijective (L₁ a)) → (∀ b, Function.Bijective (fun a => L₁ a b)) → (∀ a, Function.Bijective (M₁ a)) → (∀ b, Function.Bijective (fun a => M₁ a b)) → (∀ a, Function.Bijective (L₂ a)) → (∀ b, Function.Bijective (fun a => L₂ a b)) → (∀ a, Function.Bijective (M₂ a)) → (∀ b, Function.Bijective (fun a => M₂ a b)) → Function.Bijective (fun p : α × α => (L₁ p.1 p.2, M₁ p.1 p.2)) → Function.Bijective (fun p : β × β => (L₂ p.1 p.2, M₂ p.1 p.2)) → (∀ p : α × β, Function.Bijective (fun q : α × β => (L₁ p.1 q.1, L₂ p.2 q.2))) ∧ (∀ q : α × β, Function.Bijective (fun p : α × β => (L₁ p.1 q.1, L₂ p.2 q.2))) ∧ (∀ p : α × β, Function.Bijective (fun q : α × β => (M₁ p.1 q.1, M₂ p.2 q.2))) ∧ (∀ q : α × β, Function.Bijective (fun p : α × β => (M₁ p.1 q.1, M₂ p.2 q.2))) ∧ Function.Bijective (fun p : (α × β) × (α × β) => ((L₁ p.1.1 p.2.1, L₂ p.1.2 p.2.2), (M₁ p.1.1 p.2.1, M₂ p.1.2 p.2.2))) := by
  intro α β L₁ M₁ L₂ M₂ hL₁r hL₁c hM₁r hM₁c hL₂r hL₂c hM₂r hM₂c horth₁ horth₂
  have hprod : ∀ (f₁ : α → α) (f₂ : β → β),
      Function.Bijective f₁ → Function.Bijective f₂ →
      Function.Bijective (fun q : α × β => (f₁ q.1, f₂ q.2)) := by
    intro f₁ f₂ hf₁ hf₂
    have h : (fun q : α × β => (f₁ q.1, f₂ q.2)) = Prod.map f₁ f₂ := rfl
    rw [h]
    exact hf₁.prodMap hf₂
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p
    exact hprod _ _ (hL₁r p.1) (hL₂r p.2)
  · intro q
    exact hprod _ _ (hL₁c q.1) (hL₂c q.2)
  · intro p
    exact hprod _ _ (hM₁r p.1) (hM₂r p.2)
  · intro q
    exact hprod _ _ (hM₁c q.1) (hM₂c q.2)
  · constructor
    · intro p q h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨hL1, hL2⟩, hM1, hM2⟩ := h
      have e₁ : (p.1.1, p.2.1) = (q.1.1, q.2.1) :=
        horth₁.injective (Prod.ext hL1 hM1)
      have e₂ : (p.1.2, p.2.2) = (q.1.2, q.2.2) :=
        horth₂.injective (Prod.ext hL2 hM2)
      simp only [Prod.mk.injEq] at e₁ e₂
      exact Prod.ext (Prod.ext e₁.1 e₂.1) (Prod.ext e₁.2 e₂.2)
    · intro r
      obtain ⟨⟨a, c⟩, h₁⟩ := horth₁.surjective (r.1.1, r.2.1)
      obtain ⟨⟨b, d⟩, h₂⟩ := horth₂.surjective (r.1.2, r.2.2)
      simp only [Prod.mk.injEq] at h₁ h₂
      refine ⟨((a, b), (c, d)), ?_⟩
      exact Prod.ext (Prod.ext h₁.1 h₂.1) (Prod.ext h₁.2 h₂.2)


theorem Conjectures.MolsTen.ApnDerivativeImageExact : ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (f : G → G) (a : G), a ≠ 0 → (∀ x : G, x + x = 0) → (∀ x y : G, f (x + a) + f x = f (y + a) + f y → y = x ∨ y = x + a) → (Finset.univ.image (fun x => f (x + a) + f x)).card * 2 = Fintype.card G := by
  intro G _ _ _ f a ha hchar hapn
  classical
  set D : G → G := fun x => f (x + a) + f x with hD
  have hDpair : ∀ x : G, D (x + a) = D x := by
    intro x
    have haa : a + a = 0 := hchar a
    have e : x + a + a = x := by
      rw [add_assoc, haa, add_zero]
    simp only [hD]
    rw [e, add_comm]
  have hfiber : ∀ z ∈ Finset.univ.image D,
      (Finset.univ.filter (fun x => D x = z)).card = 2 := by
    intro z hz
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hz
    obtain ⟨x, rfl⟩ := hz
    have hset : Finset.univ.filter (fun y => D y = D x) = {x, x + a} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hy
        exact hapn x y hy.symm
      · intro hy
        rcases hy with rfl | rfl
        · rfl
        · exact hDpair x
    rw [hset]
    have hne : x ≠ x + a := by
      intro h
      apply ha
      have := congrArg (fun w => w - x) h
      simp only [add_sub_cancel_left, sub_self] at this
      exact this.symm
    simp [hne]
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset G)) (t := Finset.univ.image D)
    (f := D) (fun x _ => Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
  rw [Finset.sum_congr rfl hfiber] at hsum
  simp only [Finset.sum_const, smul_eq_mul, mul_comm] at hsum
  rw [Finset.card_univ] at hsum
  omega


theorem Conjectures.MolsTen.GolombRulerBound : ∀ (n : ℕ) (A : Finset ℕ), A ⊆ Finset.range (n + 1) → (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a ≠ b → c ≠ d → (a : ℤ) - b = c - d → a = c ∧ b = d) → A.card * (A.card - 1) ≤ 2 * n := by
  intro n A hA hdist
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
  have hinj : Set.InjOn (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2) P := by
    intro p hp q hq h
    simp only [hP, Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq]
      at hp hq
    obtain ⟨⟨hp1, hp2⟩, hpne⟩ := hp
    obtain ⟨⟨hq1, hq2⟩, hqne⟩ := hq
    simp only at h
    obtain ⟨h1, h2⟩ := hdist p.1 hp1 p.2 hp2 q.1 hq1 q.2 hq2 hpne hqne h
    exact Prod.ext h1 h2
  have hsub : P.image (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2)
      ⊆ (Finset.Icc (-(n : ℤ)) n).erase 0 := by
    intro z hz
    simp only [Finset.mem_image] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    simp only [hP, Finset.mem_filter, Finset.mem_product] at hp
    have hp1 : p.1 ≤ n := by
      have := hA hp.1.1
      simp only [Finset.mem_range] at this
      omega
    have hp2 : p.2 ≤ n := by
      have := hA hp.1.2
      simp only [Finset.mem_range] at this
      omega
    simp only [Finset.mem_erase, Finset.mem_Icc]
    refine ⟨?_, by omega, by omega⟩
    intro hzero
    apply hp.2
    have : (p.1 : ℤ) = p.2 := by linarith
    exact_mod_cast this
  have h1 : P.card = (P.image (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2)).card :=
    (Finset.card_image_of_injOn hinj).symm
  have h2 := Finset.card_le_card hsub
  have hcard : ((Finset.Icc (-(n : ℤ)) n).erase 0).card = 2 * n := by
    rw [Finset.card_erase_of_mem (by simp), Int.card_Icc]
    simp
    omega
  omega


theorem Conjectures.MolsTen.HadamardKroneckerProduct : ∀ (n m : ℕ) (H : Fin n → Fin n → ℤ) (K : Fin m → Fin m → ℤ), (∀ i j, H i j = 1 ∨ H i j = -1) → (∀ i j, K i j = 1 ∨ K i j = -1) → (∀ i i', i ≠ i' → ∑ j, H i j * H i' j = 0) → (∀ i i', i ≠ i' → ∑ j, K i j * K i' j = 0) → (∀ p q : Fin n × Fin m, H p.1 q.1 * K p.2 q.2 = 1 ∨ H p.1 q.1 * K p.2 q.2 = -1) ∧ (∀ p p' : Fin n × Fin m, p ≠ p' → ∑ q : Fin n × Fin m, (H p.1 q.1 * K p.2 q.2) * (H p'.1 q.1 * K p'.2 q.2) = 0) := by
  intro n m H K hH hK hHorth hKorth
  constructor
  · intro p q
    rcases hH p.1 q.1 with h1 | h1 <;> rcases hK p.2 q.2 with h2 | h2 <;>
      rw [h1, h2] <;> norm_num
  · intro p p' hp
    have hfactor : ∑ q : Fin n × Fin m,
        (H p.1 q.1 * K p.2 q.2) * (H p'.1 q.1 * K p'.2 q.2)
        = (∑ j, H p.1 j * H p'.1 j) * (∑ j, K p.2 j * K p'.2 j) := by
      rw [Finset.sum_mul_sum]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hfactor]
    by_cases h1 : p.1 = p'.1
    · have h2 : p.2 ≠ p'.2 := by
        intro h2
        exact hp (Prod.ext h1 h2)
      rw [hKorth p.2 p'.2 h2, mul_zero]
    · rw [hHorth p.1 p'.1 h1, zero_mul]


theorem Conjectures.MolsTen.LoopLeftNucleusInverse : ∀ (α : Type) (op : α → α → α) (e : α), (∀ x : α, op e x = x) → (∀ x : α, op x e = x) → (∀ a : α, Function.Bijective (op a)) → (∀ a : α, Function.Bijective (fun x => op x a)) → ∀ a a' : α, (∀ x y : α, op (op a x) y = op a (op x y)) → op a' a = e → ∀ x y : α, op (op a' x) y = op a' (op x y) := by
  intro α op e hleft hright hbijL hbijR a a' hnuc hinv x y
  have haa' : op a a' = e := by
    apply (hbijR a).injective
    show op (op a a') a = op e a
    rw [hnuc a' a, hinv, hright, hleft]
  have key : op a (op a' x) = x := by
    rw [← hnuc a' x, haa', hleft]
  apply (hbijL a).injective
  show op a (op (op a' x) y) = op a (op a' (op x y))
  rw [← hnuc (op a' x) y, key, ← hnuc a' (op x y), haa', hleft]


theorem Conjectures.MolsTen.CodePuncturingDistance : ∀ (α : Type) [DecidableEq α] (n : ℕ) (x y : Fin n → α) (i₀ : Fin n) (d : ℕ), d ≤ (Finset.univ.filter (fun i => x i ≠ y i)).card → d - 1 ≤ (Finset.univ.filter (fun i : {i // i ≠ i₀} => x i.val ≠ y i.val)).card := by
  intro α _ n x y i₀ d hd
  classical
  have hsub : Finset.univ.filter (fun i => x i ≠ y i)
      ⊆ insert i₀ ((Finset.univ.filter
        (fun i : {i // i ≠ i₀} => x i.val ≠ y i.val)).image Subtype.val) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases hii : i = i₀
    · rw [hii]
      exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨⟨i, hii⟩, hi, rfl⟩
  have hcard := Finset.card_le_card hsub
  have hinsert := Finset.card_insert_le i₀
    ((Finset.univ.filter
      (fun i : {i // i ≠ i₀} => x i.val ≠ y i.val)).image Subtype.val)
  have himage := Finset.card_image_le
    (s := Finset.univ.filter
      (fun i : {i // i ≠ i₀} => x i.val ≠ y i.val))
    (f := (Subtype.val : {i // i ≠ i₀} → Fin n))
  omega
