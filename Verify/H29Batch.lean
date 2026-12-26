import Mathlib

theorem Conjectures.MolsTen.DifferenceSetComplement : ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (D : Finset G) (lam : ℕ), (∀ g : G, g ≠ 0 → (Finset.univ.filter (fun a => a ∈ D ∧ a - g ∈ D)).card = lam) → ∀ g : G, g ≠ 0 → ((Finset.univ.filter (fun a => a ∉ D ∧ a - g ∉ D)).card : ℤ) = (Fintype.card G : ℤ) - 2 * (D.card : ℤ) + (lam : ℤ) := by
  intro G _ _ _ D lam hdiff g hg
  classical
  set A := (Finset.univ.filter (fun a => a ∈ D ∧ a - g ∈ D)).card with hA
  set B := (Finset.univ.filter (fun a => a ∈ D ∧ a - g ∉ D)).card with hB
  set C := (Finset.univ.filter (fun a => a ∉ D ∧ a - g ∈ D)).card with hC
  set E := (Finset.univ.filter (fun a => a ∉ D ∧ a - g ∉ D)).card with hE
  have hAlam : A = lam := hdiff g hg
  have hpart1 : A + B = D.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun a => a ∈ D)) (p := fun a => a - g ∈ D)
    have e1 : (Finset.univ.filter (fun a => a ∈ D)).filter (fun a => a - g ∈ D)
        = Finset.univ.filter (fun a => a ∈ D ∧ a - g ∈ D) := by
      ext a; simp [and_assoc]
    have e2 : (Finset.univ.filter (fun a => a ∈ D)).filter (fun a => ¬ a - g ∈ D)
        = Finset.univ.filter (fun a => a ∈ D ∧ a - g ∉ D) := by
      ext a; simp [and_assoc]
    have e3 : (Finset.univ.filter (fun a => a ∈ D)).card = D.card := by
      simp
    rw [e1, e2, e3] at h
    exact h
  have hpart2 : C + E = Fintype.card G - D.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun a => a ∉ D)) (p := fun a => a - g ∈ D)
    have e1 : (Finset.univ.filter (fun a => a ∉ D)).filter (fun a => a - g ∈ D)
        = Finset.univ.filter (fun a => a ∉ D ∧ a - g ∈ D) := by
      ext a; simp [and_assoc]
    have e2 : (Finset.univ.filter (fun a => a ∉ D)).filter (fun a => ¬ a - g ∈ D)
        = Finset.univ.filter (fun a => a ∉ D ∧ a - g ∉ D) := by
      ext a; simp [and_assoc]
    have e3 : (Finset.univ.filter (fun a => a ∉ D)).card
        = Fintype.card G - D.card := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset G)) (p := fun a => a ∈ D)
      have e : (Finset.univ.filter (fun a => a ∈ D)).card = D.card := by simp
      rw [Finset.card_univ] at h
      omega
    rw [e1, e2, e3] at h
    exact h
  have hshift : (Finset.univ.filter (fun a => a - g ∈ D)).card = D.card := by
    apply Finset.card_bij (fun a _ => a - g)
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact ha
    · intro a _ b _ hab
      have := congrArg (· + g) hab
      simpa using this
    · intro b hb
      exact ⟨b + g, by simp [hb], by simp⟩
  have hpart3 : A + C = D.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun a => a - g ∈ D)) (p := fun a => a ∈ D)
    have e1 : (Finset.univ.filter (fun a => a - g ∈ D)).filter (fun a => a ∈ D)
        = Finset.univ.filter (fun a => a ∈ D ∧ a - g ∈ D) := by
      ext a; simp [and_comm, and_assoc, and_left_comm]
    have e2 : (Finset.univ.filter (fun a => a - g ∈ D)).filter (fun a => ¬ a ∈ D)
        = Finset.univ.filter (fun a => a ∉ D ∧ a - g ∈ D) := by
      ext a; simp [and_comm, and_assoc, and_left_comm]
    rw [e1, e2, hshift] at h
    exact h
  have hDle : D.card ≤ Fintype.card G := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ D)
  have hEint : (E : ℤ) = (Fintype.card G : ℤ) - 2 * (D.card : ℤ) + (lam : ℤ) := by
    have h1 : (A : ℤ) + B = D.card := by exact_mod_cast hpart1
    have h2 : (C : ℤ) + E = (Fintype.card G : ℤ) - D.card := by
      have : ((Fintype.card G - D.card : ℕ) : ℤ)
          = (Fintype.card G : ℤ) - D.card := by
        rw [Nat.cast_sub hDle]; simp
      rw [← this]; exact_mod_cast hpart2
    have h3 : (A : ℤ) + C = D.card := by exact_mod_cast hpart3
    have h4 : (A : ℤ) = lam := by exact_mod_cast hAlam
    omega
  exact hEint

theorem Conjectures.MolsTen.HadamardColumnNegation : ∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℤ) (j : Fin n), (∀ i k : Fin n, H i k = 1 ∨ H i k = -1) → H * H.transpose = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) → (∀ i k : Fin n, (Matrix.of fun a b => if b = j then -H a b else H a b) i k = 1 ∨ (Matrix.of fun a b => if b = j then -H a b else H a b) i k = -1) ∧ (Matrix.of fun a b => if b = j then -H a b else H a b) * (Matrix.of fun a b => if b = j then -H a b else H a b).transpose = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  intro n H j hentry horth
  classical
  constructor
  · intro i k
    simp only [Matrix.of_apply]
    by_cases hk : k = j
    · rw [if_pos hk]
      rcases hentry i k with h | h <;> rw [h] <;> norm_num
    · rw [if_neg hk]; exact hentry i k
  · ext a b
    have hsum : (∑ k : Fin n, (if k = j then -H a k else H a k) *
        (if k = j then -H b k else H b k)) = ∑ k : Fin n, H a k * H b k := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k = j <;> simp [hk]
    have h1 : ((Matrix.of fun x y => if y = j then -H x y else H x y) *
        (Matrix.of fun x y => if y = j then -H x y else H x y).transpose) a b
        = ∑ k : Fin n, H a k * H b k := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      exact hsum
    have h2 : (H * H.transpose) a b = ∑ k : Fin n, H a k * H b k := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [h1, ← h2, horth]

theorem Conjectures.MolsTen.LatinSymbolCount : ∀ (n : ℕ) (L : Fin n → Fin n → Fin n), (∀ i : Fin n, Function.Bijective (L i)) → (∀ j : Fin n, Function.Bijective (fun i => L i j)) → ∀ s : Fin n, (Finset.univ.filter (fun p : Fin n × Fin n => L p.1 p.2 = s)).card = n := by
  intro n L hrow _ s
  classical
  have hfiber : ∀ i : Fin n,
      ((Finset.univ.filter (fun p : Fin n × Fin n => L p.1 p.2 = s)).filter
        (fun p => p.1 = i)).card = 1 := by
    intro i
    obtain ⟨c, hc⟩ := (hrow i).2 s
    rw [Finset.card_eq_one]
    refine ⟨(i, c), ?_⟩
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hpi⟩
      apply Prod.ext hpi
      apply (hrow i).1
      rw [hpi] at hp
      rw [hp, hc]
    · intro hp
      subst hp
      exact ⟨hc, rfl⟩
  have h := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter (fun p : Fin n × Fin n => L p.1 p.2 = s))
    (t := (Finset.univ : Finset (Fin n))) (f := Prod.fst)
    (fun p _ => Finset.mem_univ p.1)
  rw [h]
  simp [hfiber]

theorem Conjectures.MolsTen.MagicSquareConstant : ∀ (n : ℕ) (L : Fin n → Fin n → ℕ) (s : ℕ), 0 < n → (∀ i : Fin n, ∑ j : Fin n, L i j = s) → (∀ p q : Fin n × Fin n, L p.1 p.2 = L q.1 q.2 → p = q) → (∀ v : ℕ, 1 ≤ v → v ≤ n * n → ∃ p : Fin n × Fin n, L p.1 p.2 = v) → (∀ i j : Fin n, 1 ≤ L i j ∧ L i j ≤ n * n) → 2 * s = n * (n * n + 1) := by
  intro n L s hn hrow hinj hsurj hrange
  classical
  have htotal1 : ∑ p : Fin n × Fin n, L p.1 p.2 = n * s := by
    rw [Fintype.sum_prod_type]
    simp [hrow, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have himage : Finset.univ.image (fun p : Fin n × Fin n => L p.1 p.2)
      = Finset.Icc 1 (n * n) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · rintro ⟨p, hp⟩
      rw [← hp]
      exact hrange p.1 p.2
    · rintro ⟨h1, h2⟩
      exact hsurj v h1 h2
  have htotal2 : ∑ p : Fin n × Fin n, L p.1 p.2
      = ∑ v ∈ Finset.Icc 1 (n * n), v := by
    rw [← himage, Finset.sum_image]
    intro p _ q _ h
    exact hinj p q h
  have hgauss : 2 * ∑ v ∈ Finset.Icc 1 (n * n), v = (n * n) * (n * n + 1) := by
    have h := Finset.sum_range_id_mul_two (n * n + 1)
    have hset : Finset.range (n * n + 1) = insert 0 (Finset.Icc 1 (n * n)) := by
      ext v
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hIcc : ∑ v ∈ Finset.range (n * n + 1), v
        = ∑ v ∈ Finset.Icc 1 (n * n), v := by
      rw [hset, Finset.sum_insert (by simp)]
      simp
    rw [← hIcc]
    calc 2 * ∑ v ∈ Finset.range (n * n + 1), v
        = (∑ v ∈ Finset.range (n * n + 1), v) * 2 := by ring
      _ = (n * n + 1) * (n * n) := by simpa using h
      _ = (n * n) * (n * n + 1) := by ring
  have hkey : n * (2 * s) = n * (n * (n * n + 1)) := by
    have h1 : 2 * (n * s) = (n * n) * (n * n + 1) := by
      rw [← htotal1, htotal2]; exact hgauss
    nlinarith [h1]
  exact Nat.eq_of_mul_eq_mul_left hn hkey

theorem Conjectures.MolsTen.PairwiseBalancedPairCount : ∀ (α : Type) [Fintype α] [DecidableEq α] (blocks : Finset (Finset α)), (∀ x y : α, x ≠ y → ∃! B : Finset α, B ∈ blocks ∧ x ∈ B ∧ y ∈ B) → ∑ B ∈ blocks, B.card.choose 2 = (Fintype.card α).choose 2 := by
  intro α _ _ blocks hpair
  classical
  have hunion : blocks.biUnion (Finset.powersetCard 2)
      = Finset.powersetCard 2 (Finset.univ : Finset α) := by
    ext P
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard]
    constructor
    · rintro ⟨B, -, -, hcard⟩
      exact ⟨Finset.subset_univ P, hcard⟩
    · rintro ⟨-, hcard⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
      obtain ⟨B, ⟨hB, hxB, hyB⟩, -⟩ := hpair x y hxy
      refine ⟨B, hB, ?_, Finset.card_pair hxy⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hxB
      · exact hyB
  have hdisj : ∀ B ∈ blocks, ∀ C ∈ blocks, B ≠ C →
      Disjoint (Finset.powersetCard 2 B) (Finset.powersetCard 2 C) := by
    intro B hB C hC hne
    rw [Finset.disjoint_left]
    intro P hPB hPC
    simp only [Finset.mem_powersetCard] at hPB hPC
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hPB.2
    obtain ⟨D, -, huniq⟩ := hpair x y hxy
    have hxB : x ∈ B := hPB.1 (by simp)
    have hyB : y ∈ B := hPB.1 (by simp)
    have hxC : x ∈ C := hPC.1 (by simp)
    have hyC : y ∈ C := hPC.1 (by simp)
    exact hne ((huniq B ⟨hB, hxB, hyB⟩).trans (huniq C ⟨hC, hxC, hyC⟩).symm)
  have h := congrArg Finset.card hunion
  rw [Finset.card_biUnion hdisj, Finset.card_powersetCard, Finset.card_univ] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro B _
  rw [Finset.card_powersetCard]

theorem Conjectures.MolsTen.TournamentScoreSum : ∀ (α : Type) [Fintype α] [DecidableEq α] (R : α → α → Prop) [DecidableRel R], (∀ x : α, ¬ R x x) → (∀ x y : α, x ≠ y → (R x y ∧ ¬ R y x) ∨ (R y x ∧ ¬ R x y)) → 2 * ∑ x : α, (Finset.univ.filter (R x)).card = Fintype.card α * (Fintype.card α - 1) := by
  intro α _ _ R _ hirr hpair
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
        · refine ⟨fun hyx => hirr x ?_, trivial⟩
          rw [← hyx]; exact h
        · refine ⟨fun hyx => hirr x ?_, trivial⟩
          rw [← hyx]; exact h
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
      · subst hyx; exact hirr x hy1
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
  have hsum : ∑ x : α, ((Finset.univ.filter (R x)).card +
      (Finset.univ.filter (fun y => R y x)).card)
      = Fintype.card α * (Fintype.card α - 1) := by
    simp_rw [hpoint]
    simp [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Finset.sum_add_distrib, hswap] at hsum
  omega

theorem Conjectures.MolsTen.TransversalDesignBlockCount : ∀ (k : ℕ) (α : Type) [Fintype α] [DecidableEq α] (blocks : Finset (Fin k → α)) (i j : Fin k), i ≠ j → (∀ x y : α, ∃! b : Fin k → α, b ∈ blocks ∧ b i = x ∧ b j = y) → blocks.card = (Fintype.card α) ^ 2 := by
  intro k α _ _ blocks i j _ hpair
  classical
  have h := Finset.card_bij (s := blocks) (t := (Finset.univ : Finset (α × α)))
    (fun b _ => (b i, b j))
    (fun b _ => Finset.mem_univ _)
    (by
      intro b hb c hc hbc
      obtain ⟨d, _, huniq⟩ := hpair (b i) (b j)
      have hbd : b = d := huniq b ⟨hb, rfl, rfl⟩
      have hcd : c = d := huniq c ⟨hc, by
        have := congrArg Prod.fst hbc; simpa using this.symm, by
        have := congrArg Prod.snd hbc; simpa using this.symm⟩
      exact hbd.trans hcd.symm)
    (by
      rintro ⟨x, y⟩ _
      obtain ⟨b, ⟨hb, hbi, hbj⟩, _⟩ := hpair x y
      exact ⟨b, hb, by simp [hbi, hbj]⟩)
  rw [h]
  simp [Finset.card_univ, pow_two]

