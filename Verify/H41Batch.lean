import Mathlib


theorem Conjectures.MolsTen.IntersectingFamilyBound : ∀ (n : ℕ) (F : Finset (Finset (Fin n))), (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) → 2 * F.card ≤ 2 ^ n := by
  intro n F hF
  classical
  set G := F.image (fun A => Aᶜ) with hG
  have hcardG : G.card = F.card := by
    apply Finset.card_image_of_injOn
    intro A _ B _ h
    have h2 := congrArg (fun A : Finset (Fin n) => Aᶜ) h
    simpa using h2
  have hdisj : Disjoint F G := by
    rw [Finset.disjoint_left]
    intro A hA hAG
    obtain ⟨B, hB, hBA⟩ := Finset.mem_image.mp hAG
    obtain ⟨x, hx⟩ := hF A hA B hB
    rw [Finset.mem_inter] at hx
    rw [← hBA] at hx
    simp at hx
  calc 2 * F.card = (F ∪ G).card := by
        rw [Finset.card_union_of_disjoint hdisj, hcardG]; ring
    _ ≤ ((Finset.univ : Finset (Fin n)).powerset).card := by
        apply Finset.card_le_card
        intro A _
        simp
    _ = 2 ^ n := by simp


theorem Conjectures.MolsTen.BhatiaDavisVarianceBound : ∀ (n : ℕ) (w x : Fin n → ℝ) (m M : ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i = 1) → (∀ i, m ≤ x i) → (∀ i, x i ≤ M) → (∑ i, w i * x i ^ 2) - (∑ i, w i * x i) ^ 2 ≤ (M - ∑ i, w i * x i) * ((∑ i, w i * x i) - m) := by
  intro n w x m M hw hwsum hm hM
  set μ := ∑ i, w i * x i with hμ
  have hnonneg : 0 ≤ ∑ i, w i * ((M - x i) * (x i - m)) := by
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (hw i)
    apply mul_nonneg (by linarith [hM i]) (by linarith [hm i])
  have hexp : (∑ i, w i * ((M - x i) * (x i - m)))
      = (M + m) * μ - M * m - ∑ i, w i * x i ^ 2 := by
    have hterm : ∀ i : Fin n, w i * ((M - x i) * (x i - m))
        = M * (w i * x i) + m * (w i * x i) - M * m * w i - w i * x i ^ 2 := by
      intro i; ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hwsum]
    ring
  have hrhs : (M - μ) * (μ - m) = (M + m) * μ - M * m - μ ^ 2 := by ring
  rw [hrhs]
  linarith [hnonneg, hexp]


theorem Conjectures.MolsTen.RuzsaTriangleInequality : ∀ A B C : Finset ℤ, A.Nonempty → A.card * ((B ×ˢ C).image (fun p : ℤ × ℤ => p.1 - p.2)).card ≤ ((A ×ˢ B).image (fun p : ℤ × ℤ => p.1 - p.2)).card * ((A ×ˢ C).image (fun p : ℤ × ℤ => p.1 - p.2)).card := by
  intro A B C _hA
  classical
  set D := (B ×ˢ C).image (fun p : ℤ × ℤ => p.1 - p.2) with hD
  have hchoice : ∀ d : ℤ, ∃ b c : ℤ, d ∈ D → b ∈ B ∧ c ∈ C ∧ d = b - c := by
    intro d
    by_cases hd : d ∈ D
    · obtain ⟨⟨b, c⟩, hbc, hbd⟩ := Finset.mem_image.mp hd
      rw [Finset.mem_product] at hbc
      exact ⟨b, c, fun _ => ⟨hbc.1, hbc.2, hbd.symm⟩⟩
    · exact ⟨0, 0, fun h => absurd h hd⟩
  choose b c hb using hchoice
  set f : ℤ × ℤ → ℤ × ℤ := fun p => (p.1 - b p.2, p.1 - c p.2) with hf
  have hmaps : ∀ p ∈ A ×ˢ D, f p ∈ ((A ×ˢ B).image (fun p : ℤ × ℤ => p.1 - p.2)) ×ˢ
      ((A ×ˢ C).image (fun p : ℤ × ℤ => p.1 - p.2)) := by
    intro p hp
    rw [Finset.mem_product] at hp
    obtain ⟨hbB, hcC, _⟩ := hb p.2 hp.2
    rw [Finset.mem_product]
    constructor
    · exact Finset.mem_image.mpr ⟨(p.1, b p.2), by
        rw [Finset.mem_product]; exact ⟨hp.1, hbB⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨(p.1, c p.2), by
        rw [Finset.mem_product]; exact ⟨hp.1, hcC⟩, rfl⟩
  have hinj : Set.InjOn f ↑(A ×ˢ D) := by
    intro p hp q hq h
    rw [Finset.mem_coe, Finset.mem_product] at hp hq
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [hf] at h1 h2
    obtain ⟨-, -, hpd⟩ := hb p.2 hp.2
    obtain ⟨-, -, hqd⟩ := hb q.2 hq.2
    have hd : p.2 = q.2 := by linarith
    have ha : p.1 = q.1 := by rw [hd] at h1; linarith
    exact Prod.ext ha hd
  calc A.card * D.card = (A ×ˢ D).card := (Finset.card_product A D).symm
    _ ≤ (((A ×ˢ B).image (fun p : ℤ × ℤ => p.1 - p.2)) ×ˢ
        ((A ×ˢ C).image (fun p : ℤ × ℤ => p.1 - p.2))).card :=
        Finset.card_le_card_of_injOn f hmaps hinj
    _ = ((A ×ˢ B).image (fun p : ℤ × ℤ => p.1 - p.2)).card *
        ((A ×ˢ C).image (fun p : ℤ × ℤ => p.1 - p.2)).card := Finset.card_product _ _


theorem Conjectures.MolsTen.PerceptronNovikoffBound : ∀ (d T : ℕ) (x : Fin T → Fin d → ℝ) (s : Fin T → ℝ) (u : Fin d → ℝ) (w : ℕ → Fin d → ℝ) (γ R : ℝ), 0 < γ → (∑ j, u j ^ 2 = 1) → (∀ t, s t ^ 2 = 1) → (∀ t, γ ≤ s t * ∑ j, u j * x t j) → (∀ t, ∑ j, (x t j) ^ 2 ≤ R ^ 2) → w 0 = 0 → (∀ (t : Fin T) (j : Fin d), w (t.val + 1) j = w t.val j + s t * x t j) → (∀ t, s t * ∑ j, w t.val j * x t j ≤ 0) → (T : ℝ) * γ ^ 2 ≤ R ^ 2 := by
  intro d T x s u w γ R hγ hu hsign hmargin hxbound hw0 hstep hmistake
  have key : ∀ k : ℕ, k ≤ T → (k : ℝ) * γ ≤ ∑ j, u j * w k j ∧
      ∑ j, (w k j) ^ 2 ≤ (k : ℝ) * R ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [hw0]
    | succ k ih =>
      intro hk
      obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hk)
      have hkT : k < T := hk
      set t : Fin T := ⟨k, hkT⟩ with ht
      have hst : ∀ j, w (k + 1) j = w k j + s t * x t j := fun j => hstep t j
      constructor
      · have hexp : ∑ j, u j * w (k + 1) j
            = (∑ j, u j * w k j) + s t * ∑ j, u j * x t j := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          rw [hst j]; ring
        rw [hexp]
        have hm := hmargin t
        push_cast
        linarith
      · have hexp : ∑ j, (w (k + 1) j) ^ 2
            = (∑ j, (w k j) ^ 2) + 2 * (s t * ∑ j, w k j * x t j)
              + ∑ j, (x t j) ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          rw [hst j]
          have hs := hsign t
          nlinarith [hs]
        rw [hexp]
        have hmist := hmistake t
        have hxb := hxbound t
        push_cast
        linarith
  obtain ⟨hA, hB⟩ := key T le_rfl
  by_cases hT : T = 0
  · subst hT
    simp [sq_nonneg]
  · have hTpos : (0 : ℝ) < T := by exact_mod_cast Nat.pos_of_ne_zero hT
    have hcauchy : (∑ j, u j * w T j) ^ 2
        ≤ (∑ j, u j ^ 2) * ∑ j, (w T j) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (w T)
    rw [hu, one_mul] at hcauchy
    have hTγ : (0 : ℝ) ≤ (T : ℝ) * γ := mul_nonneg hTpos.le hγ.le
    have hsq : ((T : ℝ) * γ) ^ 2 ≤ (∑ j, u j * w T j) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hA)
        (show (0 : ℝ) ≤ (∑ j, u j * w T j) + (T : ℝ) * γ by linarith)]
    have hmain : (T : ℝ) ^ 2 * γ ^ 2 ≤ (T : ℝ) * R ^ 2 := by
      nlinarith [hsq, hcauchy, hB]
    apply le_of_mul_le_mul_left _ hTpos
    calc (T : ℝ) * ((T : ℝ) * γ ^ 2) = (T : ℝ) ^ 2 * γ ^ 2 := by ring
      _ ≤ (T : ℝ) * R ^ 2 := hmain


theorem Conjectures.MolsTen.RyserPermanentFormula : ∀ (n : ℕ) (A : Fin n → Fin n → ℝ), (∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i)) = (-1) ^ n * ∑ S ∈ Finset.univ.powerset, (-1) ^ S.card * ∏ i, ∑ j ∈ S, A i j := by
  intro n A
  classical
  have hpow : ∀ s : Finset (Fin n),
      ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card = if s = ∅ then 1 else 0 := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.powerset_insert]
      have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro t ht ht2
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht2
        rw [Finset.mem_powerset] at ht
        exact ha (ht (Finset.mem_insert_self a u))
      rw [Finset.sum_union hdisj]
      have hinj : Set.InjOn (insert a) ((s.powerset : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
        intro u hu v hv h
        rw [Finset.mem_coe, Finset.mem_powerset] at hu hv
        ext x
        by_cases hx : x = a
        · subst hx
          exact ⟨fun h' => absurd (hu h') ha, fun h' => absurd (hv h') ha⟩
        · have h2 : x ∈ insert a u ↔ x ∈ insert a v := by rw [h]
          simp [hx] at h2
          exact h2
      rw [Finset.sum_image (fun u hu v hv h => hinj (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) h)]
      have hneg : ∑ t ∈ s.powerset, (-1 : ℝ) ^ (insert a t).card
          = -∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro t ht
        rw [Finset.mem_powerset] at ht
        rw [Finset.card_insert_of_notMem (fun h => ha (ht h)), pow_succ]
        ring
      rw [hneg, ih]
      by_cases hs : s = ∅
      · subst hs
        simp at ha ⊢
      · simp [hs, Finset.insert_ne_empty]
  have hinner : ∀ f : Fin n → Fin n,
      ∑ S ∈ Finset.univ.powerset,
          (-1 : ℝ) ^ S.card * ∏ i, (if f i ∈ S then A i (f i) else 0)
        = if Function.Bijective f then (-1 : ℝ) ^ n * ∏ i, A i (f i) else 0 := by
    intro f
    set R := Finset.univ.image f with hR
    have hprod : ∀ S : Finset (Fin n),
        (∏ i, (if f i ∈ S then A i (f i) else 0))
          = if R ⊆ S then ∏ i, A i (f i) else 0 := by
      intro S
      by_cases h : R ⊆ S
      · rw [if_pos h]
        apply Finset.prod_congr rfl
        intro i _
        rw [if_pos (h (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))]
      · rw [if_neg h]
        obtain ⟨y, hyR, hyS⟩ : ∃ y ∈ R, y ∉ S := by
          by_contra hc
          push_neg at hc
          exact h hc
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hyR
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hyS)
    have hfilter : ∑ S ∈ Finset.univ.powerset,
          (-1 : ℝ) ^ S.card * ∏ i, (if f i ∈ S then A i (f i) else 0)
        = (∑ S ∈ Finset.univ.powerset.filter (fun S => R ⊆ S),
            (-1 : ℝ) ^ S.card) * ∏ i, A i (f i) := by
      rw [Finset.sum_mul, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro S _
      rw [hprod S]
      by_cases h : R ⊆ S <;> simp [h]
    have himage : Finset.univ.powerset.filter (fun S => R ⊆ S)
        = (Rᶜ.powerset).image (fun T => R ∪ T) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
        true_and, Finset.mem_image]
      constructor
      · intro hRS
        exact ⟨S \ R, by
          intro x hx
          rw [Finset.mem_sdiff] at hx
          simp [hx.2], by
          rw [Finset.union_comm, Finset.sdiff_union_of_subset hRS]⟩
      · rintro ⟨T, -, rfl⟩
        exact Finset.subset_union_left
    have hsumfilter : ∑ S ∈ Finset.univ.powerset.filter (fun S => R ⊆ S),
          (-1 : ℝ) ^ S.card
        = if R = Finset.univ then (-1 : ℝ) ^ n else 0 := by
      rw [himage]
      have hinj : Set.InjOn (fun T => R ∪ T) ((Rᶜ.powerset : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
        intro T hT U hU h
        change R ∪ T = R ∪ U at h
        rw [Finset.mem_coe, Finset.mem_powerset] at hT hU
        ext x
        by_cases hx : x ∈ R
        · have hxT : x ∉ T := fun h' => by
            have := hT h'
            simp at this
            exact this hx
          have hxU : x ∉ U := fun h' => by
            have := hU h'
            simp at this
            exact this hx
          simp [hxT, hxU]
        · have h2 : x ∈ R ∪ T ↔ x ∈ R ∪ U := by rw [h]
          simp [hx] at h2
          exact h2
      rw [Finset.sum_image (fun T hT U hU h => hinj (Finset.mem_coe.mpr hT) (Finset.mem_coe.mpr hU) h)]
      have hterm : ∀ T ∈ Rᶜ.powerset,
          (-1 : ℝ) ^ (R ∪ T).card = (-1 : ℝ) ^ R.card * (-1 : ℝ) ^ T.card := by
        intro T hT
        rw [Finset.mem_powerset] at hT
        have hdisj : Disjoint R T := by
          rw [Finset.disjoint_left]
          intro x hxR hxT
          have := hT hxT
          simp at this
          exact this hxR
        rw [Finset.card_union_of_disjoint hdisj, pow_add]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hpow Rᶜ]
      by_cases hR' : R = Finset.univ
      · have hcompl : Rᶜ = ∅ := by rw [hR']; simp
        rw [if_pos hcompl, if_pos hR']
        have hcard : R.card = n := by rw [hR']; simp
        rw [hcard, mul_one]
      · have hcompl : Rᶜ ≠ ∅ := by
          intro hc
          apply hR'
          ext x
          by_cases hx : x ∈ R
          · simp [hx]
          · have : x ∈ Rᶜ := by simp [hx]
            rw [hc] at this
            simp at this
        rw [if_neg hcompl, if_neg hR', mul_zero]
    rw [hfilter, hsumfilter]
    by_cases hb : Function.Bijective f
    · have hR' : R = Finset.univ := by
        rw [hR]
        exact Finset.image_univ_of_surjective hb.surjective
      rw [if_pos hR', if_pos hb]
    · have hR' : R ≠ Finset.univ := by
        intro hR'
        apply hb
        have hsurj : Function.Surjective f := by
          intro y
          have hy : y ∈ R := by rw [hR']; exact Finset.mem_univ y
          obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hy
          exact ⟨i, hi⟩
        exact Function.Surjective.bijective_of_finite hsurj
      rw [if_neg hR', if_neg hb, zero_mul]
  have hperm : (∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i))
      = ∑ f : Fin n → Fin n,
          if Function.Bijective f then ∏ i, A i (f i) else 0 := by
    rw [← Finset.sum_filter]
    apply Finset.sum_bij (s := Finset.univ)
      (t := Finset.univ.filter Function.Bijective)
      (f := fun σ : Equiv.Perm (Fin n) => ∏ i, A i (σ i))
      (g := fun f : Fin n → Fin n => ∏ i, A i (f i))
      (fun σ _ => (σ : Fin n → Fin n))
    · intro σ _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, σ.bijective⟩
    · intro σ _ τ _ h
      exact Equiv.ext (fun i => by
        have := congrFun h i
        exact this)
    · intro f hf
      rw [Finset.mem_filter] at hf
      exact ⟨Equiv.ofBijective f hf.2, Finset.mem_univ _, rfl⟩
    · intro σ _
      rfl
  rw [hperm]
  have hprodsum : ∀ S : Finset (Fin n),
      (∏ i, ∑ j ∈ S, A i j)
        = ∑ f : Fin n → Fin n, ∏ i, (if f i ∈ S then A i (f i) else 0) := by
    intro S
    have h := Fintype.prod_sum (fun i j => if j ∈ S then A i j else 0)
    rw [← h]
    apply Finset.prod_congr rfl
    intro i _
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  calc (∑ f : Fin n → Fin n,
          if Function.Bijective f then ∏ i, A i (f i) else 0)
      = ∑ f : Fin n → Fin n, (-1 : ℝ) ^ n *
          ∑ S ∈ Finset.univ.powerset,
            (-1 : ℝ) ^ S.card * ∏ i, (if f i ∈ S then A i (f i) else 0) := by
        apply Finset.sum_congr rfl
        intro f _
        rw [hinner f]
        by_cases hb : Function.Bijective f
        · rw [if_pos hb, if_pos hb]
          have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
            rw [← mul_pow]; norm_num
          rw [← mul_assoc, hsign, one_mul]
        · rw [if_neg hb, if_neg hb, mul_zero]
    _ = (-1 : ℝ) ^ n * ∑ S ∈ Finset.univ.powerset,
          (-1 : ℝ) ^ S.card * ∏ i, ∑ j ∈ S, A i j := by
        rw [Finset.mul_sum]
        have hswap : (∑ f : Fin n → Fin n, (-1 : ℝ) ^ n *
              ∑ S ∈ Finset.univ.powerset,
                (-1 : ℝ) ^ S.card * ∏ i, (if f i ∈ S then A i (f i) else 0))
            = ∑ S ∈ Finset.univ.powerset, ∑ f : Fin n → Fin n,
                (-1 : ℝ) ^ n * ((-1 : ℝ) ^ S.card *
                  ∏ i, (if f i ∈ S then A i (f i) else 0)) := by
          calc (∑ f : Fin n → Fin n, (-1 : ℝ) ^ n *
                  ∑ S ∈ Finset.univ.powerset,
                    (-1 : ℝ) ^ S.card * ∏ i, (if f i ∈ S then A i (f i) else 0))
              = ∑ f : Fin n → Fin n, ∑ S ∈ Finset.univ.powerset,
                  (-1 : ℝ) ^ n * ((-1 : ℝ) ^ S.card *
                    ∏ i, (if f i ∈ S then A i (f i) else 0)) := by
                apply Finset.sum_congr rfl
                intro f _
                rw [Finset.mul_sum]
            _ = ∑ S ∈ Finset.univ.powerset, ∑ f : Fin n → Fin n,
                  (-1 : ℝ) ^ n * ((-1 : ℝ) ^ S.card *
                    ∏ i, (if f i ∈ S then A i (f i) else 0)) :=
                Finset.sum_comm
        rw [hswap]
        apply Finset.sum_congr rfl
        intro S _
        rw [hprodsum S, Finset.mul_sum, Finset.mul_sum]


theorem Conjectures.MolsTen.PotentialGameNashEquilibrium : ∀ (n m : ℕ), 0 < m → ∀ (u : Fin n → (Fin n → Fin m) → ℝ) (Φ : (Fin n → Fin m) → ℝ), (∀ (i : Fin n) (p : Fin n → Fin m) (a : Fin m), u i (Function.update p i a) - u i p = Φ (Function.update p i a) - Φ p) → ∃ p : Fin n → Fin m, ∀ (i : Fin n) (a : Fin m), u i (Function.update p i a) ≤ u i p := by
  intro n m hm u Φ hpot
  obtain ⟨p, -, hmax⟩ := Finset.exists_max_image Finset.univ Φ
    ⟨fun _ => ⟨0, hm⟩, Finset.mem_univ _⟩
  exact ⟨p, fun i a => by
    have h := hmax (Function.update p i a) (Finset.mem_univ _)
    have h2 := hpot i p a
    linarith⟩


theorem Conjectures.MolsTen.OnlineGradientDescentRegret : ∀ (d T : ℕ) (w : ℕ → Fin d → ℝ) (g : ℕ → Fin d → ℝ) (u : Fin d → ℝ) (η : ℝ), 0 < η → (∀ t, t < T → ∀ j, w (t + 1) j = w t j - η * g t j) → (∑ t ∈ Finset.range T, ∑ j, g t j * (w t j - u j)) ≤ (∑ j, (w 0 j - u j) ^ 2) / (2 * η) + η / 2 * ∑ t ∈ Finset.range T, ∑ j, (g t j) ^ 2 := by
  intro d T w g u η hη hstep
  have hstep_id : ∀ t : ℕ, t < T →
      ∑ j, g t j * (w t j - u j)
        = ((∑ j, (w t j - u j) ^ 2) - ∑ j, (w (t + 1) j - u j) ^ 2) / (2 * η)
          + η / 2 * ∑ j, (g t j) ^ 2 := by
    intro t ht
    have hid : ∑ j, (w (t + 1) j - u j) ^ 2
        = ((∑ j, (w t j - u j) ^ 2) + η ^ 2 * ∑ j, (g t j) ^ 2)
          - 2 * η * ∑ j, g t j * (w t j - u j) := by
      rw [Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [hstep t ht j]; ring
    have hη2 : (2 : ℝ) * η ≠ 0 := by positivity
    field_simp
    linarith [hid]
  have key : ∀ k : ℕ, k ≤ T →
      (∑ t ∈ Finset.range k, ∑ j, g t j * (w t j - u j))
        ≤ ((∑ j, (w 0 j - u j) ^ 2) - ∑ j, (w k j - u j) ^ 2) / (2 * η)
          + η / 2 * ∑ t ∈ Finset.range k, ∑ j, (g t j) ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have hkT : k < T := hk
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hstep_id k hkT]
      have hih := ih (Nat.le_of_succ_le hk)
      have hη2 : (0 : ℝ) < 2 * η := by linarith
      have hdiv : ((∑ j, (w 0 j - u j) ^ 2) - ∑ j, (w k j - u j) ^ 2) / (2 * η)
          + ((∑ j, (w k j - u j) ^ 2) - ∑ j, (w (k + 1) j - u j) ^ 2) / (2 * η)
          = ((∑ j, (w 0 j - u j) ^ 2) - ∑ j, (w (k + 1) j - u j) ^ 2) / (2 * η) := by
        rw [← add_div]; congr 1; ring
      linarith [hih, hdiv]
  have hmain := key T le_rfl
  have hdist : (0 : ℝ) ≤ ∑ j, (w T j - u j) ^ 2 :=
    Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hη2 : (0 : ℝ) < 2 * η := by linarith
  have hle : ((∑ j, (w 0 j - u j) ^ 2) - ∑ j, (w T j - u j) ^ 2) / (2 * η)
      ≤ (∑ j, (w 0 j - u j) ^ 2) / (2 * η) := by
    rw [div_le_iff₀ hη2, div_mul_cancel₀ _ hη2.ne']
    linarith
  linarith [hmain, hle]


theorem Conjectures.MolsTen.NoCloningTheorem : ∀ T : (ℂ × ℂ) → (ℂ × ℂ × ℂ × ℂ), (∀ x y : ℂ × ℂ, T (x + y) = T x + T y) → (∀ (c : ℂ) (x : ℂ × ℂ), T (c • x) = c • T x) → ¬ ∀ a b : ℂ, Complex.normSq a + Complex.normSq b = 1 → T (a, b) = (a * a, a * b, b * a, b * b) := by
  intro T hadd hsmul hclone
  have h1 := hclone 1 0 (by simp)
  have h2 := hclone 0 1 (by simp)
  set s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with hs
  have hs2 : s * s = 1 / 2 := by
    rw [hs]
    push_cast
    rw [← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hnorm : Complex.normSq s + Complex.normSq s = 1 := by
    have h : Complex.normSq s = 1 / 2 := by
      rw [hs]
      simp [Complex.normSq_ofReal]
    rw [h]; norm_num
  have h3 := hclone s s hnorm
  have hdecomp : (s, s) = s • (1, 0) + s • (0, 1) := by
    ext <;> simp
  rw [hdecomp, hadd, hsmul, hsmul, h1, h2] at h3
  have hcoord := congrArg (fun p : ℂ × ℂ × ℂ × ℂ => p.2.1) h3
  simp at hcoord
  have hsne : s ≠ 0 := by
    rw [hs]
    simp
  exact hsne hcoord
