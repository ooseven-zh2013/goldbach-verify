import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1
theorem C14_musunique :
    (∀ {a : ℕ}, 0 < a → ∀ s t : Finset (Conjectures.Bsd.MegaC14C15.Mix.Lane a), (∀ x : ℕ, x ∈ Conjectures.Bsd.MegaC14C15.Mix.muSupp s → ∃! p : Conjectures.Bsd.MegaC14C15.Mix.Lane a × Fin 4, p.1 ∈ s ∧ Conjectures.Bsd.MegaC14C15.Mix.mu p.1 p.2 = x) ∧ (Conjectures.Bsd.MegaC14C15.Mix.muSupp s = Conjectures.Bsd.MegaC14C15.Mix.muSupp t → s = t) ∧ (s ⊂ t → Conjectures.Bsd.MegaC14C15.Mix.muSupp s ⊂ Conjectures.Bsd.MegaC14C15.Mix.muSupp t) ∧ (Conjectures.Bsd.MegaC14C15.Mix.muSupp s = ∅ ↔ s = ∅) ∧ ((Conjectures.Bsd.MegaC14C15.Mix.muSupp s).card < (Conjectures.Bsd.MegaC14C15.Mix.muSupp t).card ↔ s.card < t.card)) := by
  classical
  intro a ha s t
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
  have hinj : Conjectures.Bsd.MegaC14C15.Mix.muSupp s =
      Conjectures.Bsd.MegaC14C15.Mix.muSupp t → s = t := by
    intro heq
    ext l
    constructor
    · intro hl
      have hx : Conjectures.Bsd.MegaC14C15.Mix.mu l 0 ∈
          Conjectures.Bsd.MegaC14C15.Mix.muSupp t := by
        rw [← heq]
        exact (hmem_mu s l 0).mpr hl
      exact (hmem_mu t l 0).mp hx
    · intro hl
      have hx : Conjectures.Bsd.MegaC14C15.Mix.mu l 0 ∈
          Conjectures.Bsd.MegaC14C15.Mix.muSupp s := by
        rw [heq]
        exact (hmem_mu t l 0).mpr hl
      exact (hmem_mu s l 0).mp hx
  refine ⟨fun x hx => ?_, hinj, fun hst => ?_, ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · obtain ⟨l, hl, j, hj⟩ := (hmem s x).mp hx
    refine ⟨(l, j), ⟨hl, hj⟩, ?_⟩
    rintro ⟨l', j'⟩ ⟨-, hj'⟩
    have hll := hmu l' l j' j (hj'.trans hj.symm)
    exact Prod.ext hll.1 hll.2
  · rw [Finset.ssubset_iff_subset_ne] at hst ⊢
    refine ⟨fun x hx => ?_, fun heq => hst.2 (hinj heq)⟩
    obtain ⟨l, hl, j, hj⟩ := (hmem s x).mp hx
    exact (hmem t x).mpr ⟨l, hst.1 hl, j, hj⟩
  · have hc : 4 * s.card = 0 := by
      rw [← hcard, h]
      exact Finset.card_empty
    exact Finset.card_eq_zero.mp (by omega)
  · rw [h]
    unfold Conjectures.Bsd.MegaC14C15.Mix.muSupp
    simp
  · rw [hcard, hcard]
    omega

theorem C14_supvalid :
    (∀ {a : ℕ}, 0 < a → ∀ b c : Conjectures.Bsd.MegaC14C15.Mix.Frame a, b.Valid → c.Valid → ((b ⊔ c).Valid ↔ Disjoint b.mark c.aux ∧ Disjoint c.mark b.aux) ∧ (b ⊔ c).mark.card + (b.mark ∩ c.mark).card = b.mark.card + c.mark.card ∧ (b ⊔ c).slots.card + (b.slots ∩ c.slots).card = b.slots.card + c.slots.card ∧ (b ⊔ c).aux.card = 4 * (b.slots ∪ c.slots).card ∧ (b ⊔ c).axes = b.axes ∪ c.axes ∧ (b ⊔ c).axes.card + (b.axes ∩ c.axes).card = b.axes.card + c.axes.card) := by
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
  have haux_sup : ∀ u v : Conjectures.Bsd.MegaC14C15.Mix.Frame a,
      (u ⊔ v).aux = u.aux ∪ v.aux := by
    intro u v
    ext x
    constructor
    · intro hx
      obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.mp hx
      rcases Finset.mem_union.mp hl with hl | hl
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨l, hl, hxl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l, hl, hxl⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.mp hx
        exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_union_left _ hl, hxl⟩
      · obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.mp hx
        exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_union_right _ hl, hxl⟩
  have haxes_sup : ∀ u v : Conjectures.Bsd.MegaC14C15.Mix.Frame a,
      (u ⊔ v).axes = u.axes ∪ v.axes := by
    intro u v
    show (u.mark ∪ v.mark) ∪ (u ⊔ v).aux =
      (u.mark ∪ u.aux) ∪ (v.mark ∪ v.aux)
    rw [haux_sup]
    ext x
    simp only [Finset.mem_union]
    tauto
  have hmark_sup : (b ⊔ c).mark = b.mark ∪ c.mark := rfl
  have hslots_sup : (b ⊔ c).slots = b.slots ∪ c.slots := rfl
  refine ⟨⟨fun hsup => ?_, fun hcross => ?_⟩, ?_, ?_, ?_, haxes_sup b c, ?_⟩
  · have hd := hsup.disj
    rw [hmark_sup, haux_sup] at hd
    constructor <;> rw [Finset.disjoint_left] at hd ⊢ <;> intro x hx hxu
    · exact hd (Finset.mem_union_left _ hx) (Finset.mem_union_right _ hxu)
    · exact hd (Finset.mem_union_right _ hx) (Finset.mem_union_left _ hxu)
  · refine ⟨fun i hi => ?_, ?_⟩
    · rw [hmark_sup] at hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact hb.color_mark i hi
      · exact hc.color_mark i hi
    · rw [hmark_sup, haux_sup, Finset.disjoint_left]
      intro x hx hxu
      rcases Finset.mem_union.mp hx with hx | hx <;>
        rcases Finset.mem_union.mp hxu with hxu | hxu
      · exact Finset.disjoint_left.mp hb.disj hx hxu
      · exact Finset.disjoint_left.mp hcross.1 hx hxu
      · exact Finset.disjoint_left.mp hcross.2 hx hxu
      · exact Finset.disjoint_left.mp hc.disj hx hxu
  · rw [hmark_sup]
    exact Finset.card_union_add_card_inter b.mark c.mark
  · rw [hslots_sup]
    exact Finset.card_union_add_card_inter b.slots c.slots
  · have hauxcard := hcard (b ⊔ c).slots
    rw [hslots_sup] at hauxcard
    exact hauxcard
  · rw [haxes_sup]
    exact Finset.card_union_add_card_inter b.axes c.axes

theorem C14_apartdecomp :
    (∀ {a : ℕ} (b c : Conjectures.Bsd.MegaC14C15.Mix.Frame a), (b.Apart c ↔ Disjoint b.mark c.mark ∧ Disjoint b.mark c.aux ∧ Disjoint b.aux c.mark ∧ Disjoint b.aux c.aux) ∧ (b.Apart c → Disjoint b.slots c.slots) ∧ (b.Apart c → b.axes ∩ c.axes = ∅) ∧ (b.Apart c → (b ⊔ c).axes.card = b.axes.card + c.axes.card)) := by
  classical
  intro a b c
  have haux_sup : ∀ u v : Conjectures.Bsd.MegaC14C15.Mix.Frame a,
      (u ⊔ v).aux = u.aux ∪ v.aux := by
    intro u v
    ext x
    constructor
    · intro hx
      obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.mp hx
      rcases Finset.mem_union.mp hl with hl | hl
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨l, hl, hxl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l, hl, hxl⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.mp hx
        exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_union_left _ hl, hxl⟩
      · obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.mp hx
        exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_union_right _ hl, hxl⟩
  have haxes_sup : ∀ u v : Conjectures.Bsd.MegaC14C15.Mix.Frame a,
      (u ⊔ v).axes = u.axes ∪ v.axes := by
    intro u v
    show (u.mark ∪ v.mark) ∪ (u ⊔ v).aux =
      (u.mark ∪ u.aux) ∪ (v.mark ∪ v.aux)
    rw [haux_sup]
    ext x
    simp only [Finset.mem_union]
    tauto
  have hdisj4 : ∀ {s t u v : Finset ℕ},
      (Disjoint (s ∪ t) (u ∪ v) ↔
        Disjoint s u ∧ Disjoint s v ∧ Disjoint t u ∧ Disjoint t v) := by
    intro s t u v
    constructor
    · intro hd
      rw [Finset.disjoint_left] at hd
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Finset.disjoint_left] <;> intro x hx hxu
      · exact hd (Finset.mem_union_left _ hx) (Finset.mem_union_left _ hxu)
      · exact hd (Finset.mem_union_left _ hx) (Finset.mem_union_right _ hxu)
      · exact hd (Finset.mem_union_right _ hx) (Finset.mem_union_left _ hxu)
      · exact hd (Finset.mem_union_right _ hx) (Finset.mem_union_right _ hxu)
    · rintro ⟨h1, h2, h3, h4⟩
      rw [Finset.disjoint_left]
      intro x hx hxu
      rcases Finset.mem_union.mp hx with hx | hx <;>
        rcases Finset.mem_union.mp hxu with hxu | hxu
      · exact Finset.disjoint_left.mp h1 hx hxu
      · exact Finset.disjoint_left.mp h2 hx hxu
      · exact Finset.disjoint_left.mp h3 hx hxu
      · exact Finset.disjoint_left.mp h4 hx hxu
  have hiff : b.Apart c ↔ Disjoint b.mark c.mark ∧ Disjoint b.mark c.aux ∧
      Disjoint b.aux c.mark ∧ Disjoint b.aux c.aux := by
    constructor
    · intro h
      have hd : Disjoint (b.mark ∪ b.aux) (c.mark ∪ c.aux) := h.disj
      exact hdisj4.mp hd
    · intro h
      refine ⟨?_⟩
      show Disjoint (b.mark ∪ b.aux) (c.mark ∪ c.aux)
      exact hdisj4.mpr h
  refine ⟨hiff, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [Finset.disjoint_left]
    intro l hl hl'
    have hmem : ∀ d : Conjectures.Bsd.MegaC14C15.Mix.Frame a,
        l ∈ d.slots →
        Conjectures.Bsd.MegaC14C15.Mix.mu l 0 ∈ d.aux := by
      intro d hd
      exact Finset.mem_biUnion.mpr
        ⟨l, hd, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩
    exact Finset.disjoint_left.mp h.disj
      (Finset.mem_union_right _ (hmem b hl))
      (Finset.mem_union_right _ (hmem c hl'))
  · exact Finset.disjoint_iff_inter_eq_empty.mp h.disj
  · rw [haxes_sup, Finset.card_union_of_disjoint h.disj]
