import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1
theorem C13_framecard :
    (∀ {a : ℕ}, 0 < a → ∀ b : Conjectures.Bsd.MegaC14C15.Mix.Frame a, b.Valid → b.axes.card = b.mark.card + 4 * b.slots.card ∧ b.aux.card = 4 * b.slots.card ∧ Disjoint b.mark b.aux ∧ (b.axes.card = b.mark.card ↔ b.slots = ∅) ∧ (b.slots.Nonempty → b.mark.card < b.axes.card)) := by
  classical
  intro a ha b hb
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
  have haux : b.aux.card = 4 * b.slots.card := hcard b.slots
  have haxes : b.axes.card = b.mark.card + 4 * b.slots.card := by
    show (b.mark ∪ b.aux).card = b.mark.card + 4 * b.slots.card
    rw [Finset.card_union_of_disjoint hb.disj, haux]
  refine ⟨haxes, haux, hb.disj, ?_, ?_⟩
  · constructor
    · intro heq
      have h0 : b.slots.card = 0 := by omega
      exact Finset.card_eq_zero.mp h0
    · intro hempty
      rw [hempty] at haxes
      simp at haxes
      exact haxes
  · intro hne
    have hpos : 0 < b.slots.card := Finset.card_pos.mpr hne
    omega

theorem C13_apartsup :
    (∀ {a : ℕ} (b c d : Conjectures.Bsd.MegaC14C15.Mix.Frame a), (b.Apart (c ⊔ d) ↔ b.Apart c ∧ b.Apart d) ∧ ((b ⊔ c).Apart d ↔ b.Apart d ∧ c.Apart d) ∧ (b.Apart c → c.Apart b) ∧ (b.Apart b ↔ b.axes = ∅) ∧ (c.axes = ∅ → b.Apart c)) := by
  classical
  intro a b c d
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
  have hdisj_union_right : ∀ {s t u : Finset ℕ},
      (Disjoint s (t ∪ u) ↔ Disjoint s t ∧ Disjoint s u) := by
    intro s t u
    constructor
    · intro hd
      constructor <;> rw [Finset.disjoint_left] at hd ⊢ <;>
        intro x hx hxu
      · exact hd hx (Finset.mem_union_left _ hxu)
      · exact hd hx (Finset.mem_union_right _ hxu)
    · intro hd
      rw [Finset.disjoint_left]
      intro x hx hxu
      rcases Finset.mem_union.mp hxu with hxu | hxu
      · exact Finset.disjoint_left.mp hd.1 hx hxu
      · exact Finset.disjoint_left.mp hd.2 hx hxu
  have hdisj_union_left : ∀ {s t u : Finset ℕ},
      (Disjoint (s ∪ t) u ↔ Disjoint s u ∧ Disjoint t u) := by
    intro s t u
    constructor
    · intro hd
      constructor <;> rw [Finset.disjoint_left] at hd ⊢ <;>
        intro x hx hxu
      · exact hd (Finset.mem_union_left _ hx) hxu
      · exact hd (Finset.mem_union_right _ hx) hxu
    · intro hd
      rw [Finset.disjoint_left]
      intro x hx hxu
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.disjoint_left.mp hd.1 hx hxu
      · exact Finset.disjoint_left.mp hd.2 hx hxu
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      have hd : Disjoint b.axes (c.axes ∪ d.axes) := by
        have hdisj := h.disj
        rwa [haxes_sup] at hdisj
      obtain ⟨h1, h2⟩ := hdisj_union_right.mp hd
      exact ⟨⟨h1⟩, ⟨h2⟩⟩
    · intro h
      refine ⟨?_⟩
      rw [haxes_sup]
      exact hdisj_union_right.mpr ⟨h.1.disj, h.2.disj⟩
  · constructor
    · intro h
      have hd : Disjoint (b.axes ∪ c.axes) d.axes := by
        have hdisj := h.disj
        rwa [haxes_sup] at hdisj
      obtain ⟨h1, h2⟩ := hdisj_union_left.mp hd
      exact ⟨⟨h1⟩, ⟨h2⟩⟩
    · intro h
      refine ⟨?_⟩
      rw [haxes_sup]
      exact hdisj_union_left.mpr ⟨h.1.disj, h.2.disj⟩
  · intro h
    exact ⟨h.disj.symm⟩
  · constructor
    · intro h
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      exact Finset.disjoint_left.mp h.disj hx hx
    · intro hempty
      refine ⟨?_⟩
      rw [hempty]
      exact Finset.disjoint_empty_left _
  · intro hempty
    refine ⟨?_⟩
    rw [hempty]
    exact Finset.disjoint_empty_right _

theorem C13_musdiff :
    (∀ {a : ℕ}, 0 < a → ∀ s t : Finset (Conjectures.Bsd.MegaC14C15.Mix.Lane a), Conjectures.Bsd.MegaC14C15.Mix.muSupp (s \ t) = Conjectures.Bsd.MegaC14C15.Mix.muSupp s \ Conjectures.Bsd.MegaC14C15.Mix.muSupp t ∧ Conjectures.Bsd.MegaC14C15.Mix.muSupp ((s \ t) ∪ (t \ s)) = (Conjectures.Bsd.MegaC14C15.Mix.muSupp s \ Conjectures.Bsd.MegaC14C15.Mix.muSupp t) ∪ (Conjectures.Bsd.MegaC14C15.Mix.muSupp t \ Conjectures.Bsd.MegaC14C15.Mix.muSupp s) ∧ (Conjectures.Bsd.MegaC14C15.Mix.muSupp (s \ t)).card = 4 * (s \ t).card ∧ (Conjectures.Bsd.MegaC14C15.Mix.muSupp s \ Conjectures.Bsd.MegaC14C15.Mix.muSupp t).card = 4 * s.card - 4 * (s ∩ t).card) := by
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
  have hsdiff : ∀ u v : Finset (Conjectures.Bsd.MegaC14C15.Mix.Lane a),
      Conjectures.Bsd.MegaC14C15.Mix.muSupp (u \ v) =
        Conjectures.Bsd.MegaC14C15.Mix.muSupp u \
          Conjectures.Bsd.MegaC14C15.Mix.muSupp v := by
    intro u v
    ext x
    constructor
    · intro hx
      obtain ⟨l, hl, j, hj⟩ := (hmem (u \ v) x).mp hx
      obtain ⟨hlu, hlv⟩ := Finset.mem_sdiff.mp hl
      refine Finset.mem_sdiff.mpr ⟨(hmem u x).mpr ⟨l, hlu, j, hj⟩, ?_⟩
      intro hxv
      obtain ⟨l', hlv', j', hj'⟩ := (hmem v x).mp hxv
      have hll : l = l' := (hmu l l' j j' (hj.trans hj'.symm)).1
      exact hlv (hll ▸ hlv')
    · intro hx
      obtain ⟨hxu, hxv⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨l, hlu, j, hj⟩ := (hmem u x).mp hxu
      have hlv : l ∉ v := by
        intro hlv
        exact hxv (hj ▸ (hmem_mu v l j).mpr hlv)
      exact (hmem (u \ v) x).mpr
        ⟨l, Finset.mem_sdiff.mpr ⟨hlu, hlv⟩, j, hj⟩
  have hunion : ∀ u v : Finset (Conjectures.Bsd.MegaC14C15.Mix.Lane a),
      Conjectures.Bsd.MegaC14C15.Mix.muSupp (u ∪ v) =
        Conjectures.Bsd.MegaC14C15.Mix.muSupp u ∪
          Conjectures.Bsd.MegaC14C15.Mix.muSupp v := by
    intro u v
    ext x
    constructor
    · intro hx
      obtain ⟨l, hl, j, hj⟩ := (hmem (u ∪ v) x).mp hx
      rcases Finset.mem_union.mp hl with hl | hl
      · exact Finset.mem_union_left _ ((hmem u x).mpr ⟨l, hl, j, hj⟩)
      · exact Finset.mem_union_right _ ((hmem v x).mpr ⟨l, hl, j, hj⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨l, hl, j, hj⟩ := (hmem u x).mp hx
        exact (hmem (u ∪ v) x).mpr ⟨l, Finset.mem_union_left _ hl, j, hj⟩
      · obtain ⟨l, hl, j, hj⟩ := (hmem v x).mp hx
        exact (hmem (u ∪ v) x).mpr ⟨l, Finset.mem_union_right _ hl, j, hj⟩
  have hinter : Conjectures.Bsd.MegaC14C15.Mix.muSupp (s ∩ t) =
      Conjectures.Bsd.MegaC14C15.Mix.muSupp s ∩
        Conjectures.Bsd.MegaC14C15.Mix.muSupp t := by
    ext x
    constructor
    · intro hx
      obtain ⟨l, hl, j, hj⟩ := (hmem (s ∩ t) x).mp hx
      obtain ⟨hls, hlt⟩ := Finset.mem_inter.mp hl
      exact Finset.mem_inter.mpr
        ⟨(hmem s x).mpr ⟨l, hls, j, hj⟩, (hmem t x).mpr ⟨l, hlt, j, hj⟩⟩
    · intro hx
      obtain ⟨hxs, hxt⟩ := Finset.mem_inter.mp hx
      obtain ⟨l, hls, j, hj⟩ := (hmem s x).mp hxs
      obtain ⟨l', hlt, j', hj'⟩ := (hmem t x).mp hxt
      have hll : l = l' := (hmu l l' j j' (hj.trans hj'.symm)).1
      exact (hmem (s ∩ t) x).mpr
        ⟨l, Finset.mem_inter.mpr ⟨hls, hll ▸ hlt⟩, j, hj⟩
  refine ⟨hsdiff s t, ?_, hcard (s \ t), ?_⟩
  · rw [hunion, hsdiff, hsdiff]
  · have heq : Conjectures.Bsd.MegaC14C15.Mix.muSupp s \
        (Conjectures.Bsd.MegaC14C15.Mix.muSupp s ∩
          Conjectures.Bsd.MegaC14C15.Mix.muSupp t) =
        Conjectures.Bsd.MegaC14C15.Mix.muSupp s \
          Conjectures.Bsd.MegaC14C15.Mix.muSupp t := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxs, hxni⟩ := Finset.mem_sdiff.mp hx
        refine Finset.mem_sdiff.mpr ⟨hxs, ?_⟩
        intro hxt
        exact hxni (Finset.mem_inter.mpr ⟨hxs, hxt⟩)
      · intro hx
        obtain ⟨hxs, hxt⟩ := Finset.mem_sdiff.mp hx
        refine Finset.mem_sdiff.mpr ⟨hxs, ?_⟩
        intro hxi
        exact hxt (Finset.mem_inter.mp hxi).2
    have hc := Finset.card_sdiff_add_card
      (Conjectures.Bsd.MegaC14C15.Mix.muSupp s)
      (Conjectures.Bsd.MegaC14C15.Mix.muSupp s ∩
        Conjectures.Bsd.MegaC14C15.Mix.muSupp t)
    rw [Finset.union_eq_left.mpr Finset.inter_subset_left, heq,
      ← hinter, hcard, hcard] at hc
    omega
