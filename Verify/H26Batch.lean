import Mathlib


theorem Conjectures.MolsTen.ReedSolomonRootBound : ∀ (F : Type) [Field F] [DecidableEq F] (n k : ℕ) (x : Fin n → F), Function.Injective x → ∀ p : Polynomial F, p ≠ 0 → p.natDegree < k → (Finset.univ.filter (fun i => p.eval (x i) = 0)).card < k := by
  intro F _ _ n k x hx p hp hdeg
  classical
  have hsub : (Finset.univ.filter (fun i => p.eval (x i) = 0)).image x
      ⊆ p.roots.toFinset := by
    intro y hy
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    simp only [Multiset.mem_toFinset]
    exact Polynomial.mem_roots hp |>.mpr hi
  have hcard : (Finset.univ.filter (fun i => p.eval (x i) = 0)).card
      = ((Finset.univ.filter (fun i => p.eval (x i) = 0)).image x).card :=
    (Finset.card_image_of_injOn (fun i _ j _ h => hx h)).symm
  have hle := Finset.card_le_card hsub
  have hroots : p.roots.toFinset.card ≤ p.natDegree :=
    le_trans (Multiset.toFinset_card_le p.roots) (Polynomial.card_roots' p)
  omega


theorem Conjectures.MolsTen.LinearCodeMinWeightDistance : ∀ (F : Type) [Field F] [DecidableEq F] (n d : ℕ) (C : AddSubgroup (Fin n → F)), (∀ c ∈ C, c ≠ 0 → d ≤ (Finset.univ.filter (fun i => c i ≠ 0)).card) ↔ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ (Finset.univ.filter (fun i => x i ≠ y i)).card := by
  intro F _ _ n d C
  classical
  constructor
  · intro h x hx y hy hxy
    have hmem : x - y ∈ C := sub_mem hx hy
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hfilter : Finset.univ.filter (fun i => x i ≠ y i)
        = Finset.univ.filter (fun i => (x - y) i ≠ 0) := by
      apply Finset.filter_congr
      intro i _
      simp [Pi.sub_apply, sub_ne_zero]
    rw [hfilter]
    exact h (x - y) hmem hne
  · intro h c hc hc0
    have h0 : (0 : Fin n → F) ∈ C := zero_mem C
    have hfilter : Finset.univ.filter (fun i => c i ≠ 0)
        = Finset.univ.filter (fun i => c i ≠ (0 : Fin n → F) i) := by
      apply Finset.filter_congr
      intro i _
      simp
    rw [hfilter]
    exact h c hc 0 h0 hc0


theorem Conjectures.MolsTen.PlanarInvolutionObstruction : ∀ (G : Type) [AddCommGroup G] [Fintype G] (f : G → G) (a : G), a ≠ 0 → a + a = 0 → ¬ Function.Injective (fun x => f (x + a) - f x) := by
  intro G _ _ f a ha haa hinj
  have hbij : Function.Bijective (fun x => f (x + a) - f x) :=
    Finite.injective_iff_bijective.mp hinj
  obtain ⟨x₀, hx₀⟩ := hbij.surjective 0
  have hshift : f (x₀ + a + a) - f (x₀ + a) = 0 := by
    have e : x₀ + a + a = x₀ := by
      rw [add_assoc, haa, add_zero]
    rw [e]
    have h0 : f (x₀ + a) - f x₀ = 0 := hx₀
    have : f (x₀ + a) = f x₀ := sub_eq_zero.mp h0
    rw [this, sub_self]
  have heq : x₀ + a = x₀ := hinj (by show f (x₀ + a + a) - f (x₀ + a) = f (x₀ + a) - f x₀; rw [hshift]; exact (show f (x₀ + a) - f x₀ = 0 from hx₀).symm)
  apply ha
  have := congrArg (fun w => w - x₀) heq
  simpa using this


theorem Conjectures.MolsTen.OrthogonalArrayDerivedStrength : ∀ (ι α : Type) [DecidableEq ι] [DecidableEq α] (C : Finset (ι → α)) (t m : ℕ), (∀ S : Finset ι, S.card = t → ∀ p : ι → α, (C.filter (fun x => ∀ i ∈ S, x i = p i)).card = m) → ∀ (c₀ : ι) (a : α) (T : Finset ι), c₀ ∉ T → T.card + 1 = t → ∀ p : ι → α, (C.filter (fun x => x c₀ = a ∧ ∀ i ∈ T, x i = p i)).card = m := by
  intro ι α _ _ C t m h c₀ a T hc₀ hT p
  have hcard : (insert c₀ T).card = t := by
    rw [Finset.card_insert_of_notMem hc₀]
    omega
  have hmain := h (insert c₀ T) hcard (Function.update p c₀ a)
  have hfilter : C.filter (fun x => ∀ i ∈ insert c₀ T,
        x i = Function.update p c₀ a i)
      = C.filter (fun x => x c₀ = a ∧ ∀ i ∈ T, x i = p i) := by
    apply Finset.filter_congr
    intro x _
    constructor
    · intro hx
      constructor
      · have := hx c₀ (Finset.mem_insert_self c₀ T)
        rwa [Function.update_self] at this
      · intro i hi
        have hne : i ≠ c₀ := fun he => hc₀ (he ▸ hi)
        have := hx i (Finset.mem_insert_of_mem hi)
        rwa [Function.update_of_ne hne] at this
    · intro hx i hi
      rcases Finset.mem_insert.mp hi with rfl | hiT
      · rw [Function.update_self]
        exact hx.1
      · have hne : i ≠ c₀ := fun he => hc₀ (he ▸ hiT)
        rw [Function.update_of_ne hne]
        exact hx.2 i hiT
  rw [hfilter] at hmain
  exact hmain


theorem Conjectures.MolsTen.CodeShorteningDistance : ∀ (α : Type) [DecidableEq α] (n d : ℕ) (C : Finset (Fin n → α)), (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ (Finset.univ.filter (fun i => x i ≠ y i)).card) → ∀ (i₀ : Fin n) (a : α), ∀ u ∈ (C.filter (fun x => x i₀ = a)).image (fun (x : Fin n → α) (i : {i // i ≠ i₀}) => x i.val), ∀ v ∈ (C.filter (fun x => x i₀ = a)).image (fun (x : Fin n → α) (i : {i // i ≠ i₀}) => x i.val), u ≠ v → d ≤ (Finset.univ.filter (fun i : {i // i ≠ i₀} => u i ≠ v i)).card := by
  intro α _ n d C hdist i₀ a u hu v hv huv
  classical
  simp only [Finset.mem_image, Finset.mem_filter] at hu hv
  obtain ⟨x, ⟨hxC, hxi⟩, rfl⟩ := hu
  obtain ⟨y, ⟨hyC, hyi⟩, rfl⟩ := hv
  have hxy : x ≠ y := by
    intro h
    apply huv
    rw [h]
  have hcard : (Finset.univ.filter (fun i : {i // i ≠ i₀} => x i.val ≠ y i.val)).card
      = (Finset.univ.filter (fun i => x i ≠ y i)).card := by
    apply Finset.card_bij (fun i _ => i.val)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro i _ j _ h
      exact Subtype.ext h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hj0 : j ≠ i₀ := by
        intro h
        apply hj
        rw [h, hxi, hyi]
      exact ⟨⟨j, hj0⟩, by simp [hj], rfl⟩
  rw [hcard]
  exact hdist x hxC y hyC hxy


theorem Conjectures.MolsTen.ToyodaMedialQuasigroup : ∀ (G : Type) [AddCommGroup G] (φ ψ : G ≃+ G) (c : G), (∀ x : G, φ (ψ x) = ψ (φ x)) → (∀ x y u v : G, φ (φ x + ψ y + c) + ψ (φ u + ψ v + c) + c = φ (φ x + ψ u + c) + ψ (φ y + ψ v + c) + c) ∧ (∀ x : G, Function.Bijective (fun y => φ x + ψ y + c)) ∧ (∀ y : G, Function.Bijective (fun x => φ x + ψ y + c)) := by
  intro G _ φ ψ c hcomm
  refine ⟨?_, ?_, ?_⟩
  · intro x y u v
    simp only [map_add]
    rw [hcomm y, hcomm u]
    abel
  · intro x
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun z => ψ.symm (z - c - φ x), ?_, ?_⟩
    · intro y
      show ψ.symm (φ x + ψ y + c - c - φ x) = y
      have e : φ x + ψ y + c - c - φ x = ψ y := by abel
      rw [e]
      simp
    · intro z
      show φ x + ψ (ψ.symm (z - c - φ x)) + c = z
      simp only [AddEquiv.apply_symm_apply]
      abel
  · intro y
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun z => φ.symm (z - c - ψ y), ?_, ?_⟩
    · intro x
      show φ.symm (φ x + ψ y + c - c - ψ y) = x
      have e : φ x + ψ y + c - c - ψ y = φ x := by abel
      rw [e]
      simp
    · intro z
      show φ (φ.symm (z - c - ψ y)) + ψ y + c = z
      simp only [AddEquiv.apply_symm_apply]
      abel


theorem Conjectures.MolsTen.ProjectivePlanePointCount : ∀ (α : Type) [Fintype α] [DecidableEq α] (L : Finset (Finset α)) (q : ℕ) (x : α), (∀ l ∈ L, l.card = q + 1) → (∀ y : α, y ≠ x → (L.filter (fun l => x ∈ l ∧ y ∈ l)).card = 1) → (L.filter (fun l => x ∈ l)).card = q + 1 → Fintype.card α = q * q + q + 1 := by
  intro α _ _ L q x hline hpair hthrough
  classical
  have hleft : ((L.filter (fun l => x ∈ l)).sigma
      (fun l => l.erase x)).card = (q + 1) * q := by
    rw [Finset.card_sigma]
    rw [Finset.sum_congr rfl (g := fun _ => q) ?_]
    · simp [Finset.sum_const, nsmul_eq_mul, hthrough]
    · intro l hl
      simp only [Finset.mem_filter] at hl
      rw [Finset.card_erase_of_mem hl.2, hline l hl.1]
      omega
  have hright : ((Finset.univ.erase x).sigma
      (fun y => L.filter (fun l => x ∈ l ∧ y ∈ l))).card
      = Fintype.card α - 1 := by
    rw [Finset.card_sigma]
    rw [Finset.sum_congr rfl (g := fun _ => 1) ?_]
    · simp [Finset.card_erase_of_mem (Finset.mem_univ x)]
    · intro y hy
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy
      exact hpair y hy
  have hbij : ((L.filter (fun l => x ∈ l)).sigma
        (fun l => l.erase x)).card
      = ((Finset.univ.erase x).sigma
        (fun y => L.filter (fun l => x ∈ l ∧ y ∈ l))).card := by
    apply Finset.card_nbij' (fun q => (⟨q.2, q.1⟩ : Σ _ : α, Finset α))
      (fun q => (⟨q.2, q.1⟩ : Σ _ : Finset α, α))
    · intro s hs
      obtain ⟨hs1, hs2⟩ := Finset.mem_sigma.mp hs
      simp only [Finset.mem_filter] at hs1
      simp only [Finset.mem_erase] at hs2
      apply Finset.mem_sigma.mpr
      constructor
      · simp [hs2.1]
      · simp only [Finset.mem_filter]
        exact ⟨hs1.1, hs1.2, hs2.2⟩
    · intro s hs
      obtain ⟨hs1, hs2⟩ := Finset.mem_sigma.mp hs
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hs1
      simp only [Finset.mem_filter] at hs2
      apply Finset.mem_sigma.mpr
      constructor
      · simp only [Finset.mem_filter]
        exact ⟨hs2.1, hs2.2.1⟩
      · simp only [Finset.mem_erase]
        exact ⟨hs1, hs2.2.2⟩
    · intro s _
      cases s with
      | mk l y => rfl
    · intro s _
      cases s with
      | mk y l => rfl
  rw [hleft, hright] at hbij
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨x⟩
  have hmul : (q + 1) * q = q * q + q := by ring
  omega
