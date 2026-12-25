import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1
theorem C15_framemeet :
    (∀ {a : ℕ}, 0 < a → ∀ b c : Conjectures.Bsd.MegaC14C15.Mix.Frame a, b.Valid → c.Valid → (⟨b.mark ∩ c.mark, b.slots ∩ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).Valid ∧ (⟨b.mark ∩ c.mark, b.slots ∩ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).axes ⊆ b.axes ∩ c.axes ∧ (⟨b.mark ∩ c.mark, b.slots ∩ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).aux.card = 4 * (b.slots ∩ c.slots).card ∧ (∀ d : Conjectures.Bsd.MegaC14C15.Mix.Frame a, d.Apart b → (⟨d.mark ∩ c.mark, d.slots ∩ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).Apart b) ∧ b ⊔ (⟨b.mark ∩ c.mark, b.slots ∩ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a) = b ∧ (⟨b.mark ∩ (b ⊔ c).mark, b.slots ∩ (b ⊔ c).slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a) = b) := by
  classical
  intro a ha b c hb hc
  have hmu : ∀ (l l' : Conjectures.Bsd.MegaC14C15.Mix.Lane a) (j j' : Fin 4),
      Conjectures.Bsd.MegaC14C15.Mix.mu l j =
        Conjectures.Bsd.MegaC14C15.Mix.mu l' j' → l = l' ∧ j = j' := by
    intro l l' j j' h
    have hjb := j.isLt
    have hjb' := j'.isLt
    have hl := l.1.isLt
    have hl' := l'.1.isLt
    unfold Conjectures.Bsd.MegaC14C15.Mix.mu at h
    have hA : a * l.2 + l.1.val = a * l'.2 + l'.1.val := by omega
    have hj : j.val = j'.val := by omega
    have hmod : l.1.val = l'.1.val := by
      have e1 : (a * l.2 + l.1.val) % a = l.1.val := by
        rw [Nat.add_comm (a * l.2) l.1.val, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hl]
      have e2 : (a * l'.2 + l'.1.val) % a = l'.1.val := by
        rw [Nat.add_comm (a * l'.2) l'.1.val, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hl']
      rw [hA] at e1
      exact e1.symm.trans e2
    have hdiv : l.2 = l'.2 := by
      have e1 : (a * l.2 + l.1.val) / a = l.2 := by
        rw [Nat.add_comm (a * l.2) l.1.val,
          Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt hl, zero_add]
      have e2 : (a * l'.2 + l'.1.val) / a = l'.2 := by
        rw [Nat.add_comm (a * l'.2) l'.1.val,
          Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt hl', zero_add]
      rw [hA] at e1
      exact e1.symm.trans e2
    exact ⟨Prod.ext (Fin.ext hmod) hdiv, Fin.ext hj⟩
  have hcard : ∀ s : Finset (Conjectures.Bsd.MegaC14C15.Mix.Lane a),
      (Conjectures.Bsd.MegaC14C15.Mix.muSupp s).card = 4 * s.card := by
    intro s
    unfold Conjectures.Bsd.MegaC14C15.Mix.muSupp
    rw [Finset.card_biUnion]
    · have hone : ∀ l ∈ s,
          (Finset.univ.image (Conjectures.Bsd.MegaC14C15.Mix.mu l)).card = 4 := by
        intro l _
        rw [Finset.card_image_of_injOn]
        · simp
        · intro j _ j' _ h
          exact (hmu l l j j' h).2
      rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro l _ l' _ hll
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp hx'
      exact hll (hmu l l' j j' hj'.symm).1
  have hmusub : ∀ {u v : Finset (Conjectures.Bsd.MegaC14C15.Mix.Lane a)},
      u ⊆ v → Conjectures.Bsd.MegaC14C15.Mix.muSupp u ⊆
        Conjectures.Bsd.MegaC14C15.Mix.muSupp v := by
    intro u v huv x hx
    obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨l, huv hl, hxl⟩
  have haxes_meet : ∀ u v : Conjectures.Bsd.MegaC14C15.Mix.Frame a,
      (⟨u.mark ∩ v.mark, u.slots ∩ v.slots⟩ :
        Conjectures.Bsd.MegaC14C15.Mix.Frame a).axes ⊆ u.axes := by
    intro u v x hx
    have hx' : x ∈ (u.mark ∩ v.mark) ∪
        Conjectures.Bsd.MegaC14C15.Mix.muSupp (u.slots ∩ v.slots) := hx
    have hx'' : x ∈ u.mark ∪ u.aux := by
      rcases Finset.mem_union.mp hx' with hx' | hx'
      · exact Finset.mem_union_left _ (Finset.mem_inter.mp hx').1
      · exact Finset.mem_union_right _
          (hmusub Finset.inter_subset_left hx')
    exact hx''
  refine ⟨⟨fun i hi => hb.color_mark i (Finset.mem_inter.mp hi).1, ?_⟩,
    Finset.subset_inter (haxes_meet b c) (by
      have h := haxes_meet c b
      rwa [Finset.inter_comm c.mark b.mark,
        Finset.inter_comm c.slots b.slots] at h),
    hcard (b.slots ∩ c.slots), fun d hd => ⟨?_⟩, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hxu
    have hxu' : x ∈ Conjectures.Bsd.MegaC14C15.Mix.muSupp
        (b.slots ∩ c.slots) := hxu
    exact Finset.disjoint_left.mp hb.disj
      (Finset.mem_inter.mp hx).1
      (hmusub Finset.inter_subset_left hxu')
  · rw [Finset.disjoint_left]
    intro x hx hxu
    exact Finset.disjoint_left.mp hd.disj (haxes_meet d c hx) hxu
  · cases b with
    | mk bm bs =>
      cases c with
      | mk cm cs =>
        show (⟨bm ∪ (bm ∩ cm), bs ∪ (bs ∩ cs)⟩ :
          Conjectures.Bsd.MegaC14C15.Mix.Frame a) = ⟨bm, bs⟩
        congr 1 <;> ext x <;> simp only [Finset.mem_union, Finset.mem_inter] <;>
          tauto
  · cases b with
    | mk bm bs =>
      cases c with
      | mk cm cs =>
        show (⟨bm ∩ (bm ∪ cm), bs ∩ (bs ∪ cs)⟩ :
          Conjectures.Bsd.MegaC14C15.Mix.Frame a) = ⟨bm, bs⟩
        congr 1 <;> ext x <;> simp only [Finset.mem_union, Finset.mem_inter] <;>
          tauto

theorem C15_quarter :
    (∀ {a : ℕ}, 0 < a → ∀ s : Finset (Conjectures.Bsd.MegaC14C15.Mix.Lane a), Conjectures.Bsd.MegaC14C15.Mix.muSupp s = Finset.univ.biUnion (fun j : Fin 4 => s.image (fun l => Conjectures.Bsd.MegaC14C15.Mix.mu l j)) ∧ (∀ j : Fin 4, (s.image (fun l => Conjectures.Bsd.MegaC14C15.Mix.mu l j)).card = s.card) ∧ (∀ j j' : Fin 4, j ≠ j' → Disjoint (s.image (fun l => Conjectures.Bsd.MegaC14C15.Mix.mu l j)) (s.image (fun l => Conjectures.Bsd.MegaC14C15.Mix.mu l j'))) ∧ (∀ x : ℕ, x ∈ Conjectures.Bsd.MegaC14C15.Mix.muSupp s → ∃! j : Fin 4, x ∈ s.image (fun l => Conjectures.Bsd.MegaC14C15.Mix.mu l j)) ∧ (∀ l : Conjectures.Bsd.MegaC14C15.Mix.Lane a, ∀ j : Fin 4, Conjectures.Bsd.MegaC14C15.Mix.mu l j % 8 = (2 * j.val + 2) % 8)) := by
  classical
  intro a ha s
  have hmu : ∀ (l l' : Conjectures.Bsd.MegaC14C15.Mix.Lane a) (j j' : Fin 4),
      Conjectures.Bsd.MegaC14C15.Mix.mu l j =
        Conjectures.Bsd.MegaC14C15.Mix.mu l' j' → l = l' ∧ j = j' := by
    intro l l' j j' h
    have hjb := j.isLt
    have hjb' := j'.isLt
    have hl := l.1.isLt
    have hl' := l'.1.isLt
    unfold Conjectures.Bsd.MegaC14C15.Mix.mu at h
    have hA : a * l.2 + l.1.val = a * l'.2 + l'.1.val := by omega
    have hj : j.val = j'.val := by omega
    have hmod : l.1.val = l'.1.val := by
      have e1 : (a * l.2 + l.1.val) % a = l.1.val := by
        rw [Nat.add_comm (a * l.2) l.1.val, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hl]
      have e2 : (a * l'.2 + l'.1.val) % a = l'.1.val := by
        rw [Nat.add_comm (a * l'.2) l'.1.val, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hl']
      rw [hA] at e1
      exact e1.symm.trans e2
    have hdiv : l.2 = l'.2 := by
      have e1 : (a * l.2 + l.1.val) / a = l.2 := by
        rw [Nat.add_comm (a * l.2) l.1.val,
          Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt hl, zero_add]
      have e2 : (a * l'.2 + l'.1.val) / a = l'.2 := by
        rw [Nat.add_comm (a * l'.2) l'.1.val,
          Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt hl', zero_add]
      rw [hA] at e1
      exact e1.symm.trans e2
    exact ⟨Prod.ext (Fin.ext hmod) hdiv, Fin.ext hj⟩
  have hmem : ∀ (u : Finset (Conjectures.Bsd.MegaC14C15.Mix.Lane a))
      (x : ℕ), x ∈ Conjectures.Bsd.MegaC14C15.Mix.muSupp u ↔
      ∃ l ∈ u, ∃ j : Fin 4, Conjectures.Bsd.MegaC14C15.Mix.mu l j = x := by
    intro u x
    unfold Conjectures.Bsd.MegaC14C15.Mix.muSupp
    simp [Finset.mem_biUnion, Finset.mem_image]
  refine ⟨?_, fun j => ?_, fun j j' hjj => ?_, fun x hx => ?_,
    fun l j => ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨l, hl, j, hj⟩ := (hmem s x).mp hx
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
        Finset.mem_image.mpr ⟨l, hl, hj⟩⟩
    · intro hx
      obtain ⟨j, -, hxj⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨l, hl, hj⟩ := Finset.mem_image.mp hxj
      exact (hmem s x).mpr ⟨l, hl, j, hj⟩
  · rw [Finset.card_image_of_injOn]
    intro l _ l' _ h
    exact (hmu l l' j j h).1
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨l, -, hj⟩ := Finset.mem_image.mp hx
    obtain ⟨l', -, hj'⟩ := Finset.mem_image.mp hx'
    exact hjj (hmu l l' j j' (hj.trans hj'.symm)).2
  · obtain ⟨l, hl, j, hj⟩ := (hmem s x).mp hx
    refine ⟨j, Finset.mem_image.mpr ⟨l, hl, hj⟩, fun j' hj' => ?_⟩
    obtain ⟨l', -, hj'⟩ := Finset.mem_image.mp hj'
    exact (hmu l' l j' j (hj'.trans hj.symm)).2
  · unfold Conjectures.Bsd.MegaC14C15.Mix.mu
    have hj := j.isLt
    omega

theorem C15_reconstruct :
    (∀ {a : ℕ}, 0 < a → ∀ b c : Conjectures.Bsd.MegaC14C15.Mix.Frame a, b.Valid → (b.mark = c.mark ∧ b.aux = c.aux → b = c) ∧ (∀ l : Conjectures.Bsd.MegaC14C15.Mix.Lane a, l ∈ b.slots ↔ Conjectures.Bsd.MegaC14C15.Mix.mu l 0 ∈ b.aux) ∧ b.mark = b.axes \ b.aux ∧ b.aux = b.axes \ b.mark ∧ (∀ d : Conjectures.Bsd.MegaC14C15.Mix.Frame a, d.mark ⊆ b.mark → d.slots ⊆ b.slots → d.Valid) ∧ (⟨∅, ∅⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).Valid ∧ b.Apart (⟨∅, ∅⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a)) := by
  classical
  intro a ha b c hb
  have hmu : ∀ (l l' : Conjectures.Bsd.MegaC14C15.Mix.Lane a) (j j' : Fin 4),
      Conjectures.Bsd.MegaC14C15.Mix.mu l j =
        Conjectures.Bsd.MegaC14C15.Mix.mu l' j' → l = l' ∧ j = j' := by
    intro l l' j j' h
    have hjb := j.isLt
    have hjb' := j'.isLt
    have hl := l.1.isLt
    have hl' := l'.1.isLt
    unfold Conjectures.Bsd.MegaC14C15.Mix.mu at h
    have hA : a * l.2 + l.1.val = a * l'.2 + l'.1.val := by omega
    have hj : j.val = j'.val := by omega
    have hmod : l.1.val = l'.1.val := by
      have e1 : (a * l.2 + l.1.val) % a = l.1.val := by
        rw [Nat.add_comm (a * l.2) l.1.val, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hl]
      have e2 : (a * l'.2 + l'.1.val) % a = l'.1.val := by
        rw [Nat.add_comm (a * l'.2) l'.1.val, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hl']
      rw [hA] at e1
      exact e1.symm.trans e2
    have hdiv : l.2 = l'.2 := by
      have e1 : (a * l.2 + l.1.val) / a = l.2 := by
        rw [Nat.add_comm (a * l.2) l.1.val,
          Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt hl, zero_add]
      have e2 : (a * l'.2 + l'.1.val) / a = l'.2 := by
        rw [Nat.add_comm (a * l'.2) l'.1.val,
          Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt hl', zero_add]
      rw [hA] at e1
      exact e1.symm.trans e2
    exact ⟨Prod.ext (Fin.ext hmod) hdiv, Fin.ext hj⟩
  have hcard : ∀ s : Finset (Conjectures.Bsd.MegaC14C15.Mix.Lane a),
      (Conjectures.Bsd.MegaC14C15.Mix.muSupp s).card = 4 * s.card := by
    intro s
    unfold Conjectures.Bsd.MegaC14C15.Mix.muSupp
    rw [Finset.card_biUnion]
    · have hone : ∀ l ∈ s,
          (Finset.univ.image (Conjectures.Bsd.MegaC14C15.Mix.mu l)).card = 4 := by
        intro l _
        rw [Finset.card_image_of_injOn]
        · simp
        · intro j _ j' _ h
          exact (hmu l l j j' h).2
      rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro l _ l' _ hll
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp hx'
      exact hll (hmu l l' j j' hj'.symm).1
  have hmusub : ∀ {u v : Finset (Conjectures.Bsd.MegaC14C15.Mix.Lane a)},
      u ⊆ v → Conjectures.Bsd.MegaC14C15.Mix.muSupp u ⊆
        Conjectures.Bsd.MegaC14C15.Mix.muSupp v := by
    intro u v huv x hx
    obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨l, huv hl, hxl⟩
  have hmem : ∀ (u : Finset (Conjectures.Bsd.MegaC14C15.Mix.Lane a))
      (x : ℕ), x ∈ Conjectures.Bsd.MegaC14C15.Mix.muSupp u ↔
      ∃ l ∈ u, ∃ j : Fin 4, Conjectures.Bsd.MegaC14C15.Mix.mu l j = x := by
    intro u x
    unfold Conjectures.Bsd.MegaC14C15.Mix.muSupp
    simp [Finset.mem_biUnion, Finset.mem_image]
  have hmem_mu : ∀ (u : Finset (Conjectures.Bsd.MegaC14C15.Mix.Lane a))
      (l : Conjectures.Bsd.MegaC14C15.Mix.Lane a) (j : Fin 4),
      (Conjectures.Bsd.MegaC14C15.Mix.mu l j ∈
        Conjectures.Bsd.MegaC14C15.Mix.muSupp u ↔ l ∈ u) := by
    intro u l j
    constructor
    · intro hx
      obtain ⟨l', hl', j', hj'⟩ := (hmem u _).mp hx
      exact (hmu l' l j' j hj').1 ▸ hl'
    · intro hl
      exact (hmem u _).mpr ⟨l, hl, j, rfl⟩
  have hinj : ∀ u v : Finset (Conjectures.Bsd.MegaC14C15.Mix.Lane a),
      Conjectures.Bsd.MegaC14C15.Mix.muSupp u =
        Conjectures.Bsd.MegaC14C15.Mix.muSupp v → u = v := by
    intro u v heq
    ext l
    constructor
    · intro hl
      have hx : Conjectures.Bsd.MegaC14C15.Mix.mu l 0 ∈
          Conjectures.Bsd.MegaC14C15.Mix.muSupp v := by
        rw [← heq]
        exact (hmem_mu u l 0).mpr hl
      exact (hmem_mu v l 0).mp hx
    · intro hl
      have hx : Conjectures.Bsd.MegaC14C15.Mix.mu l 0 ∈
          Conjectures.Bsd.MegaC14C15.Mix.muSupp u := by
        rw [heq]
        exact (hmem_mu v l 0).mpr hl
      exact (hmem_mu u l 0).mp hx
  refine ⟨fun hbc => ?_, fun l => (hmem_mu b.slots l 0).symm, ?_, ?_,
    fun d hdm hds => ⟨fun i hi => hb.color_mark i (hdm hi), ?_⟩,
    ⟨fun i hi => by simp at hi, ?_⟩, ⟨?_⟩⟩
  · obtain ⟨hmark, haux⟩ := hbc
    have hslots : b.slots = c.slots := hinj b.slots c.slots haux
    cases b with
    | mk bm bs =>
      cases c with
      | mk cm cs =>
        simp only [] at hmark hslots
        rw [hmark, hslots]
  · ext x
    show x ∈ b.mark ↔ x ∈ (b.mark ∪ b.aux) \ b.aux
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · intro hx
      exact ⟨Or.inl hx, fun hxu =>
        Finset.disjoint_left.mp hb.disj hx hxu⟩
    · rintro ⟨hx | hx, hxu⟩
      · exact hx
      · exact absurd hx hxu
  · ext x
    show x ∈ b.aux ↔ x ∈ (b.mark ∪ b.aux) \ b.mark
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · intro hx
      exact ⟨Or.inr hx, fun hxm =>
        Finset.disjoint_left.mp hb.disj hxm hx⟩
    · rintro ⟨hx | hx, hxm⟩
      · exact absurd hx hxm
      · exact hx
  · rw [Finset.disjoint_left]
    intro x hx hxu
    have hxu' : x ∈ Conjectures.Bsd.MegaC14C15.Mix.muSupp d.slots := hxu
    exact Finset.disjoint_left.mp hb.disj (hdm hx)
      (hmusub hds hxu')
  · show Disjoint (∅ : Finset ℕ)
      (Conjectures.Bsd.MegaC14C15.Mix.muSupp ∅)
    simp [Conjectures.Bsd.MegaC14C15.Mix.muSupp]
  · show Disjoint b.axes ((∅ : Finset ℕ) ∪
      Conjectures.Bsd.MegaC14C15.Mix.muSupp ∅)
    simp [Conjectures.Bsd.MegaC14C15.Mix.muSupp]
