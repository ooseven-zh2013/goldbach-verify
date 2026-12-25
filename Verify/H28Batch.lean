import Mathlib


theorem Conjectures.MolsTen.DifferenceSetTranslateIntersection : ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (D : Finset G) (lam : ℕ), (∀ g : G, g ≠ 0 → ((D ×ˢ D).filter (fun p => p.1 - p.2 = g)).card = lam) → ∀ g : G, g ≠ 0 → (D ∩ D.image (fun x => x + g)).card = lam := by
  intro G _ _ _ D lam hdiff g hg
  classical
  have hbij : (D ∩ D.image (fun x => x + g)).card
      = ((D ×ˢ D).filter (fun p => p.1 - p.2 = g)).card := by
    apply Finset.card_bij (fun a _ => (a, a - g))
    · intro a ha
      simp only [Finset.mem_inter, Finset.mem_image] at ha
      obtain ⟨haD, b, hbD, hab⟩ := ha
      have hag : a - g = b := by rw [← hab]; abel
      have hab2 : a - b = g := by rw [← hab]; abel
      simp [haD, hag, hbD, hab2]
    · intro a _ b _ hab
      exact congrArg Prod.fst hab
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨hp1, hp2⟩, hpdiff⟩ := hp
      refine ⟨p.1, ?_, ?_⟩
      · simp only [Finset.mem_inter, Finset.mem_image]
        refine ⟨hp1, p.2, hp2, ?_⟩
        have : p.1 = p.2 + g := by rw [← hpdiff]; abel
        exact this.symm
      · have h2 : p.1 - g = p.2 := by rw [← hpdiff]; abel
        ext <;> simp [h2]
  rw [hbij]
  exact hdiff g hg


theorem Conjectures.MolsTen.ResidualDerivedDesignParameters : ∀ (α : Type) [Fintype α] [DecidableEq α] (blocks : Finset (Finset α)) (B0 : Finset α) (v k lam : ℕ), Fintype.card α = v → B0 ∈ blocks → (∀ B ∈ blocks, B.card = k) → (∀ B ∈ blocks, B ≠ B0 → (B ∩ B0).card = lam) → (Finset.univ \ B0).card = v - k ∧ (blocks.erase B0).card = blocks.card - 1 ∧ ∀ B ∈ blocks, B ≠ B0 → (B \ B0).card = k - lam := by
  intro α _ _ blocks B0 v k lam hv hB0 hcard hinter
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (Finset.univ \ B0).card + B0.card = Fintype.card α := by
      have h2 := Finset.card_sdiff_add_card (s := (Finset.univ : Finset α)) (t := B0)
      simpa using h2
    rw [hcard B0 hB0, hv] at h1
    omega
  · exact Finset.card_erase_of_mem hB0
  · intro B hB hne
    have h1 : (B \ B0).card + (B ∩ B0).card = B.card :=
      Finset.card_sdiff_add_card_inter B B0
    rw [hinter B hB hne, hcard B hB] at h1
    omega


theorem Conjectures.MolsTen.SteinerTriplePointDegree : ∀ (α : Type) [Fintype α] [DecidableEq α] (blocks : Finset (Finset α)) (p : α), (∀ B ∈ blocks, B.card = 3) → (∀ x y : α, x ≠ y → ∃! B : Finset α, B ∈ blocks ∧ x ∈ B ∧ y ∈ B) → 2 * (blocks.filter (fun B => p ∈ B)).card + 1 = Fintype.card α := by
  intro α _ _ blocks p hcard hpair
  classical
  set S := blocks.filter (fun B => p ∈ B) with hS
  have hunion : S.biUnion (fun B => B.erase p) = Finset.univ.erase p := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ,
      true_and, hS, Finset.mem_filter]
    constructor
    · rintro ⟨B, ⟨hB, hpB⟩, hxne, hxB⟩
      exact ⟨hxne, trivial⟩
    · intro ⟨hxne, _⟩
      obtain ⟨B, ⟨hB, hpB, hxB⟩, _⟩ := hpair p x (Ne.symm hxne)
      exact ⟨B, ⟨hB, hpB⟩, hxne, hxB⟩
  have hdisj : ∀ B ∈ S, ∀ C ∈ S, B ≠ C →
      Disjoint (B.erase p) (C.erase p) := by
    intro B hB C hC hne
    simp only [hS, Finset.mem_filter] at hB hC
    rw [Finset.disjoint_left]
    intro x hxB hxC
    simp only [Finset.mem_erase] at hxB hxC
    obtain ⟨D, _, huniq⟩ := hpair p x (Ne.symm hxB.1)
    have hBD : B = D := huniq B ⟨hB.1, hB.2, hxB.2⟩
    have hCD : C = D := huniq C ⟨hC.1, hC.2, hxC.2⟩
    exact hne (hBD.trans hCD.symm)
  have hcount : (S.biUnion (fun B => B.erase p)).card
      = ∑ B ∈ S, (B.erase p).card := Finset.card_biUnion hdisj
  rw [hunion] at hcount
  have herase : ∀ B ∈ S, (B.erase p).card = 2 := by
    intro B hB
    simp only [hS, Finset.mem_filter] at hB
    rw [Finset.card_erase_of_mem hB.2, hcard B hB.1]
  rw [Finset.sum_congr rfl herase, Finset.sum_const, smul_eq_mul] at hcount
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨p⟩
  have huniv : (Finset.univ.erase p).card = Fintype.card α - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ]
  rw [huniv] at hcount
  omega


theorem Conjectures.MolsTen.MonomialPermutationFiniteField : ∀ (F : Type) [Field F] [Fintype F] (d e m : ℕ), 0 < d → 0 < e → d * e = 1 + m * (Fintype.card F - 1) → Function.Bijective (fun x : F => x ^ d) := by
  intro F _ _ d e m hd he hde
  have key : ∀ a b : ℕ, a * b = 1 + m * (Fintype.card F - 1) →
      ∀ x : F, (x ^ a) ^ b = x := by
    intro a b hab x
    by_cases hx : x = 0
    · subst hx
      have ha : a ≠ 0 := by
        rintro rfl
        simp only [zero_mul] at hab
        omega
      have hb : b ≠ 0 := by
        rintro rfl
        simp only [mul_zero] at hab
        omega
      simp [ha, hb]
    · rw [← pow_mul, hab, pow_add, pow_one, mul_comm m _, pow_mul,
        FiniteField.pow_card_sub_one_eq_one x hx, one_pow, mul_one]
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨fun x : F => x ^ e, ?_, ?_⟩
  · intro x
    exact key d e hde x
  · intro x
    apply key e d _ x
    rw [mul_comm]
    exact hde


theorem Conjectures.MolsTen.HadamardTransposeOrthogonal : ∀ (n : ℕ), 0 < n → ∀ H : Matrix (Fin n) (Fin n) ℚ, H * H.transpose = (n : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) → H.transpose * H = (n : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
  intro n hn H hH
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hleft : ((n : ℚ)⁻¹ • H) * H.transpose = 1 := by
    rw [Matrix.smul_mul, hH, smul_smul, inv_mul_cancel₀ hnq, one_smul]
  have hright : H.transpose * ((n : ℚ)⁻¹ • H) = 1 := by
    letI := Matrix.invertibleOfRightInverse ((n : ℚ)⁻¹ • H) H.transpose hleft
    have h2 := invOf_mul_self ((n : ℚ)⁻¹ • H)
    simpa [Matrix.invertibleOfRightInverse] using h2
  rw [Matrix.mul_smul] at hright
  have := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => (n : ℚ) • M) hright
  simp only [smul_smul, mul_inv_cancel₀ hnq, one_smul] at this
  exact this


theorem Conjectures.MolsTen.LatinAutotopismClosure : ∀ (Q : Type) (op : Q → Q → Q) (α β γ α' β' γ' : Q ≃ Q), (∀ x y : Q, γ (op x y) = op (α x) (β y)) → (∀ x y : Q, γ' (op x y) = op (α' x) (β' y)) → (∀ x y : Q, (γ.trans γ') (op x y) = op ((α.trans α') x) ((β.trans β') y)) ∧ (∀ x y : Q, γ.symm (op x y) = op (α.symm x) (β.symm y)) := by
  intro Q op α β γ α' β' γ' h h'
  constructor
  · intro x y
    simp only [Equiv.trans_apply]
    rw [h x y, h' (α x) (β y)]
  · intro x y
    have hγ : γ (op (α.symm x) (β.symm y)) = op x y := by
      rw [h (α.symm x) (β.symm y)]
      simp
    have := congrArg γ.symm hγ
    simpa using this.symm


theorem Conjectures.MolsTen.RoomSquareFilledCellCount : ∀ (n : ℕ) (α : Type) [Fintype α] [DecidableEq α], Fintype.card α = n + 1 → ∀ content : Fin n × Fin n → Finset α, (∀ c, content c = ∅ ∨ (content c).card = 2) → (∀ s : Finset α, s.card = 2 → ∃! c, content c = s) → (Finset.univ.filter (fun c => content c ≠ ∅)).card = (n + 1).choose 2 := by
  intro n α _ _ hα content hcell huniq
  classical
  have hbij : (Finset.univ.filter (fun c => content c ≠ ∅)).card
      = ((Finset.univ : Finset α).powersetCard 2).card := by
    apply Finset.card_bij (fun c _ => content c)
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rcases hcell c with h | h
      · exact absurd h hc
      · exact h
    · intro c hc d hd hcd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hd
      have hcard : (content c).card = 2 := by
        rcases hcell c with h | h
        · exact absurd h hc
        · exact h
      obtain ⟨c0, _, huniq'⟩ := huniq (content c) hcard
      have hc0 : c = c0 := huniq' c rfl
      have hd0 : d = c0 := huniq' d hcd.symm
      rw [hc0, hd0]
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨c, hc, _⟩ := huniq s hs.2
      refine ⟨c, ?_, hc⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hempty
      rw [hc] at hempty
      rw [hempty] at hs
      simp at hs
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, hα]
