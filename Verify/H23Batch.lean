import Mathlib


theorem Conjectures.MolsTen.SingletonCodeBound : ∀ (α : Type) [Fintype α] [DecidableEq α] (n : ℕ) (s : Finset (Fin n)) (C : Finset (Fin n → α)), (∀ x ∈ C, ∀ y ∈ C, x ≠ y → n - s.card < (Finset.univ.filter (fun i => x i ≠ y i)).card) → C.card ≤ Fintype.card α ^ s.card := by
  intro α _ _ n s C hC
  classical
  set proj : (Fin n → α) → (s → α) := fun x i => x i.val with hproj
  have hinj : Set.InjOn proj C := by
    intro x hx y hy hxy
    by_contra hne
    have hdist := hC x hx y hy hne
    have hsub : Finset.univ.filter (fun i => x i ≠ y i) ⊆ sᶜ := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_compl]
      intro his
      exact hi (by
        have h := congrFun hxy ⟨i, his⟩
        simpa [hproj] using h)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_compl, Fintype.card_fin] at hcard
    omega
  have h1 : C.card = (C.image proj).card :=
    (Finset.card_image_of_injOn hinj).symm
  have h2 : (C.image proj).card ≤ Fintype.card (s → α) := by
    calc (C.image proj).card ≤ Finset.univ.card := Finset.card_le_univ _
      _ = Fintype.card (s → α) := Finset.card_univ
  have h3 : Fintype.card (s → α) = Fintype.card α ^ s.card := by
    rw [Fintype.card_pi]
    simp [Finset.prod_const, Fintype.card_coe]
  omega


theorem Conjectures.MolsTen.InverseApnDerivative : ∀ (K : Type) [Field K] (a x y : K), a ≠ 0 → x ≠ 0 → x + a ≠ 0 → y ≠ 0 → y + a ≠ 0 → (x + a)⁻¹ - x⁻¹ = (y + a)⁻¹ - y⁻¹ → x = y ∨ x + y = -a := by
  intro K _ a x y ha hx hxa hy hya h
  have hform : ∀ u : K, u ≠ 0 → u + a ≠ 0 →
      (u + a)⁻¹ - u⁻¹ = -a * (u * (u + a))⁻¹ := by
    intro u hu hua
    field_simp
    ring
  rw [hform x hx hxa, hform y hy hya] at h
  have hinv : (x * (x + a))⁻¹ = (y * (y + a))⁻¹ := by
    exact mul_left_cancel₀ (neg_ne_zero.mpr ha) h
  have hprod : x * (x + a) = y * (y + a) := inv_inj.mp hinv
  have hfact : (x - y) * (x + y + a) = 0 := by
    linear_combination hprod
  rcases mul_eq_zero.mp hfact with h1 | h1
  · exact Or.inl (sub_eq_zero.mp h1)
  · right
    have : x + y = -a := eq_neg_of_add_eq_zero_left h1
    exact this


theorem Conjectures.MolsTen.SquaringBijectiveNoInvolution : ∀ (G : Type) [CommGroup G] [Fintype G], (∀ x : G, x * x = 1 → x = 1) → Function.Bijective (fun x : G => x * x) := by
  intro G _ _ hno
  have hinj : Function.Injective (fun x : G => x * x) := by
    intro x y hxy
    simp only at hxy
    have h1 : (x * y⁻¹) * (x * y⁻¹) = 1 := by
      have h2 : (x * y⁻¹) * (x * y⁻¹) = (x * x) * (y * y)⁻¹ := by
        rw [mul_inv_rev, mul_mul_mul_comm]
      rw [h2, hxy, mul_inv_cancel]
    have h3 : x * y⁻¹ = 1 := hno _ h1
    calc x = (x * y⁻¹) * y := by group
      _ = y := by rw [h3, one_mul]
  exact Finite.injective_iff_bijective.mp hinj


theorem Conjectures.MolsTen.MidpointMedialQuasigroup : ∀ (K : Type) [Field K], (2 : K) ≠ 0 → (∀ x : K, Function.Bijective (fun y => (x + y) / 2)) ∧ (∀ y : K, Function.Bijective (fun x => (x + y) / 2)) ∧ (∀ x y : K, (x + y) / 2 = (y + x) / 2) ∧ (∀ x : K, (x + x) / 2 = x) ∧ (∀ x y z w : K, (((x + y) / 2) + ((z + w) / 2)) / 2 = (((x + z) / 2) + ((y + w) / 2)) / 2) := by
  intro K _ h2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun z => 2 * z - x, ?_, ?_⟩
    · intro z
      show 2 * ((x + z) / 2) - x = z
      field_simp <;> ring
    · intro z
      show (x + (2 * z - x)) / 2 = z
      field_simp <;> ring
  · intro y
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun z => 2 * z - y, ?_, ?_⟩
    · intro z
      show 2 * ((z + y) / 2) - y = z
      field_simp <;> ring
    · intro z
      show ((2 * z - y) + y) / 2 = z
      field_simp <;> ring
  · intro x y
    rw [add_comm x y]
  · intro x
    field_simp <;> ring
  · intro x y z w
    field_simp <;> ring


theorem Conjectures.MolsTen.HadamardRowDistance : ∀ (n : ℕ) (u v : Fin n → ℤ), (∀ i, u i = 1 ∨ u i = -1) → (∀ i, v i = 1 ∨ v i = -1) → ∑ i, u i * v i = 0 → 2 * (Finset.univ.filter (fun i => u i ≠ v i)).card = n := by
  intro n u v hu hv hsum
  classical
  set D := Finset.univ.filter (fun i => u i ≠ v i) with hD
  set E := Finset.univ.filter (fun i => u i = v i) with hE
  have htermD : ∀ i ∈ D, u i * v i = -1 := by
    intro i hi
    simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hu i with h1 | h1 <;> rcases hv i with h2 | h2 <;>
      rw [h1, h2] at hi ⊢ <;> first
        | (exfalso; exact hi rfl)
        | norm_num
  have htermE : ∀ i ∈ E, u i * v i = 1 := by
    intro i hi
    simp only [hE, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hu i with h1 | h1 <;> rw [h1] at hi ⊢ <;> rw [← hi] <;> norm_num
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i => u i = v i) (fun i => u i * v i)
  have hD' : Finset.univ.filter (fun i => ¬u i = v i) = D := rfl
  rw [hD'] at hsplit
  have hsumE : ∑ i ∈ E, u i * v i = E.card := by
    rw [Finset.sum_congr rfl htermE]
    simp
  have hsumD : ∑ i ∈ D, u i * v i = -(D.card : ℤ) := by
    rw [Finset.sum_congr rfl htermD]
    simp
  have hcard : E.card + D.card = n := by
    have h : (Finset.univ.filter (fun i => u i = v i)).card
        + (Finset.univ.filter (fun i => ¬u i = v i)).card
        = Finset.univ.card :=
      Finset.card_filter_add_card_filter_not _
    rw [hD', Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hsum' : (E.card : ℤ) - D.card = 0 := by
    have := hsplit
    rw [hsum] at this
    rw [hsumE, hsumD] at this
    linarith
  have hDcard : (D.card : ℤ) * 2 = n := by
    have hc : (E.card : ℤ) + D.card = n := by exact_mod_cast hcard
    linarith
  have : D.card * 2 = n := by exact_mod_cast hDcard
  omega


theorem Conjectures.MolsTen.BibdReplicationEquation : ∀ (α : Type) [Fintype α] [DecidableEq α] (B : Finset (Finset α)) (k lam : ℕ) (x : α), (∀ b ∈ B, b.card = k) → (∀ y : α, y ≠ x → (B.filter (fun b => x ∈ b ∧ y ∈ b)).card = lam) → (B.filter (fun b => x ∈ b)).card * (k - 1) = lam * (Fintype.card α - 1) := by
  intro α _ _ B k lam x hk hlam
  classical
  set Bx := B.filter (fun b => x ∈ b) with hBx
  have hleft : (Bx.sigma (fun b => b.erase x)).card = Bx.card * (k - 1) := by
    rw [Finset.card_sigma]
    rw [Finset.sum_congr rfl (g := fun _ => k - 1) ?_]
    · simp [Finset.sum_const, nsmul_eq_mul]
    · intro b hb
      simp only [hBx, Finset.mem_filter] at hb
      rw [Finset.card_erase_of_mem hb.2, hk b hb.1]
  have hright : ((Finset.univ.erase x).sigma
      (fun y => B.filter (fun b => x ∈ b ∧ y ∈ b))).card
      = lam * (Fintype.card α - 1) := by
    rw [Finset.card_sigma]
    rw [Finset.sum_congr rfl (g := fun _ => lam) ?_]
    · rw [Finset.sum_const, Finset.card_erase_of_mem
        (Finset.mem_univ x), Finset.card_univ]
      simp [nsmul_eq_mul, mul_comm]
    · intro y hy
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy
      exact hlam y hy
  have hbij : (Bx.sigma (fun b => b.erase x)).card
      = ((Finset.univ.erase x).sigma
        (fun y => B.filter (fun b => x ∈ b ∧ y ∈ b))).card := by
    apply Finset.card_nbij' (fun p => (⟨p.2, p.1⟩ :
      Σ y : α, Finset α)) (fun q => (⟨q.2, q.1⟩ :
      Σ b : Finset α, α))
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
      simp only [hBx, Finset.mem_filter] at hp1
      simp only [Finset.mem_erase] at hp2
      apply Finset.mem_sigma.mpr
      simp only [Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_filter]
      exact ⟨hp2.1, hp1.1, hp1.2, hp2.2⟩
    · intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_sigma.mp hq
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hq1
      simp only [Finset.mem_filter] at hq2
      apply Finset.mem_sigma.mpr
      simp only [hBx, Finset.mem_filter, Finset.mem_erase]
      exact ⟨⟨hq2.1, hq2.2.1⟩, hq1, hq2.2.2⟩
    · intro p _
      cases p with
      | mk b y => rfl
    · intro q _
      cases q with
      | mk y b => rfl
  rw [hleft] at hbij
  rw [hright] at hbij
  exact hbij


theorem Conjectures.MolsTen.LoopLeftNucleusClosure : ∀ (α : Type) (op : α → α → α) (e : α), (∀ x : α, op e x = x) → (∀ x y : α, op (op e x) y = op e (op x y)) ∧ (∀ a b : α, (∀ x y : α, op (op a x) y = op a (op x y)) → (∀ x y : α, op (op b x) y = op b (op x y)) → ∀ x y : α, op (op (op a b) x) y = op (op a b) (op x y)) := by
  intro α op e he
  constructor
  · intro x y
    rw [he x, he (op x y)]
  · intro a b ha hb x y
    calc op (op (op a b) x) y = op (op a (op b x)) y := by rw [ha b x]
      _ = op a (op (op b x) y) := ha (op b x) y
      _ = op a (op b (op x y)) := by rw [hb x y]
      _ = op (op a b) (op x y) := (ha b (op x y)).symm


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
    · have : A.card * A.card = A.card * (A.card - 1) + A.card := by
        rw [← Nat.mul_sub_one, Nat.sub_add_cancel hm]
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
