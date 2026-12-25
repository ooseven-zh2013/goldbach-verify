import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveBV1
import Conjectures.Bsd.ClosureLowerWaveEV1
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem C13_birth :
    (∀ {s : ℕ → Finset ℕ} {B' : ℕ → Conjectures.Bsd.SeedC03.HMat ℕ} {N : Conjectures.Bsd.SeedC03.Sheet} [N.Length] {Y : ℕ → N.Ob}, Conjectures.Bsd.LowerWaveEV1.TransferStepData s B' N Y → ∀ x n : ℕ, x ∈ s n → x ∉ s 0 → ∃! i : ℕ, i < n ∧ x ∈ s (i + 1) \ s i ∧ (∀ m : ℕ, m ≤ i → x ∉ s m) ∧ (∀ m : ℕ, i < m → x ∈ s m)) := by
  intro s B' N _ Y h
  have hmono : ∀ m n : ℕ, m ≤ n → s m ⊆ s n := by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show m + (k + 1) = (m + k) + 1 from by omega]
      exact ih.trans (h.mono (m + k))
  intro x n hx hx0
  have hex : ∀ n : ℕ, x ∈ s n → ∃ i : ℕ, i < n ∧ x ∈ s (i + 1) \ s i ∧
      ∀ m : ℕ, m ≤ i → x ∉ s m := by
    intro n
    induction n with
    | zero => intro hx; exact absurd hx hx0
    | succ n ih =>
      intro hx
      by_cases hxn : x ∈ s n
      · obtain ⟨i, hi, hmem, hmin⟩ := ih hxn
        exact ⟨i, by omega, hmem, hmin⟩
      · exact ⟨n, by omega, Finset.mem_sdiff.mpr ⟨hx, hxn⟩,
          fun m hm hxm => hxn (hmono m n hm hxm)⟩
  obtain ⟨i, hi, hmem, hmin⟩ := hex n hx
  refine ⟨i, ⟨hi, hmem, hmin, fun m hm =>
    hmono (i + 1) m hm (Finset.mem_sdiff.mp hmem).1⟩, ?_⟩
  intro j hj
  obtain ⟨_, hjmem, hjmin, _⟩ := hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hmin (j + 1) hlt (Finset.mem_sdiff.mp hjmem).1
  · exact hjmin (i + 1) hlt (Finset.mem_sdiff.mp hmem).1

theorem C13_active :
    (∀ {s : ℕ → Finset ℕ} {B' : ℕ → Conjectures.Bsd.SeedC03.HMat ℕ} {N : Conjectures.Bsd.SeedC03.Sheet} [N.Length] {Y : ℕ → N.Ob}, Conjectures.Bsd.LowerWaveEV1.TransferStepData s B' N Y → ∀ m Nn : ℕ, ((Finset.range Nn).filter (fun i => (s (m + i + 1) \ s (m + i)).Nonempty)).card ≤ (s (m + Nn)).card - (s m).card ∧ ((s (m + Nn)).card = (s m).card ↔ ∀ i : ℕ, i < Nn → s (m + i + 1) = s (m + i))) := by
  classical
  intro s B' N _ Y h m Nn
  have hsum : (s (m + Nn)).card = (s m).card +
      ∑ i ∈ Finset.range Nn, (s (m + i + 1) \ s (m + i)).card := by
    induction Nn with
    | zero => simp
    | succ Nn ih =>
      rw [show m + (Nn + 1) = m + Nn + 1 from by omega,
        Finset.sum_range_succ]
      have hc := Finset.card_sdiff_add_card (h.mono (m + Nn))
      omega
  constructor
  · have hle : ((Finset.range Nn).filter
        (fun i => (s (m + i + 1) \ s (m + i)).Nonempty)).card ≤
        ∑ i ∈ Finset.range Nn, (s (m + i + 1) \ s (m + i)).card := by
      rw [Finset.card_filter]
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : (s (m + i + 1) \ s (m + i)).Nonempty
      · rw [if_pos hi]
        exact Finset.card_pos.mpr hi
      · rw [if_neg hi]
        exact Nat.zero_le _
    omega
  · constructor
    · intro heq i hi
      have hsum0 : (∑ i ∈ Finset.range Nn,
          (s (m + i + 1) \ s (m + i)).card) = 0 := by omega
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Nat.zero_le _)).mp hsum0 i (Finset.mem_range.mpr hi)
      have hempty : s (m + i + 1) \ s (m + i) = ∅ :=
        Finset.card_eq_zero.mp hterm
      apply Finset.Subset.antisymm _ (h.mono (m + i))
      intro x hx
      by_contra hxnot
      have hmem : x ∈ s (m + i + 1) \ s (m + i) :=
        Finset.mem_sdiff.mpr ⟨hx, hxnot⟩
      rw [hempty] at hmem
      exact Finset.not_mem_empty x hmem
    · intro hall
      have hsum0 : (∑ i ∈ Finset.range Nn,
          (s (m + i + 1) \ s (m + i)).card) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [hall i (Finset.mem_range.mp hi)]
        simp
      omega

theorem C13_skylip :
    (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [S.Laws], ∀ {ι : Type} [Fintype ι] {E' : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G}, E'.Lsc → ∀ (k : ι → ℝ) (i : ι), (∀ s t : ℝ, s ≤ t → 0 ≤ S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i t) - S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i s) ∧ S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i t) - S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i s) ≤ (t - s) * S.vol (E'.erase i) (Conjectures.Bsd.LowerWaveFV1.verase k i)) ∧ 0 ≤ S.vol (E'.erase i) (Conjectures.Bsd.LowerWaveFV1.verase k i) ∧ (∀ s t : ℝ, dist (S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i t)) (S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i s)) ≤ S.vol (E'.erase i) (Conjectures.Bsd.LowerWaveFV1.verase k i) * dist t s) ∧ Continuous (fun t : ℝ => S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i t))) := by
  classical
  intro G a S _ ι _ E' hE k i
  have hadd : ∀ (s t : ℝ), k + atOne i s + atOne i t = k + atOne i (s + t) := by
    intro s t
    funext j
    by_cases hj : j = i
    · subst hj
      simp [atOne]
      ring
    · simp [atOne, hj]
  have hverase : ∀ s : ℝ, verase (k + atOne i s) i = verase k i := by
    intro s
    funext ⟨j, hj⟩
    simp [verase, atOne, hj]
  have key : ∀ s t : ℝ, s ≤ t →
      0 ≤ S.vol E' (k + atOne i t) - S.vol E' (k + atOne i s) ∧
      S.vol E' (k + atOne i t) - S.vol E' (k + atOne i s) ≤
        (t - s) * S.vol (E'.erase i) (verase k i) := by
    intro s t hst
    have hsec := Sky.Basic.secant (S := S) hE (k + atOne i s) i
      (sub_nonneg.mpr hst)
    rw [hadd s (t - s), show s + (t - s) = t by ring, hverase s] at hsec
    exact hsec
  have hV : 0 ≤ S.vol (E'.erase i) (verase k i) := by
    have h01 := key 0 1 (by norm_num)
    linarith [h01.1, h01.2]
  have hdist : ∀ s t : ℝ,
      dist (S.vol E' (k + atOne i t)) (S.vol E' (k + atOne i s)) ≤
        S.vol (E'.erase i) (verase k i) * dist t s := by
    intro s t
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total s t with hst | hst
    · have hk := key s t hst
      rw [abs_of_nonneg (by linarith [hk.1]),
        abs_of_nonneg (sub_nonneg.mpr hst)]
      exact hk.2
    · have hk := key t s hst
      rw [abs_of_nonpos (by linarith [hk.1]),
        abs_of_nonpos (by linarith [hst] : t - s ≤ 0)]
      have hneg : -(S.vol E' (k + atOne i t) - S.vol E' (k + atOne i s)) =
          S.vol E' (k + atOne i s) - S.vol E' (k + atOne i t) := by ring
      rw [hneg]
      have hmul : S.vol (E'.erase i) (verase k i) * -(t - s) =
          (s - t) * S.vol (E'.erase i) (verase k i) := by ring
      rw [hmul]
      exact hk.2
  refine ⟨key, hV, hdist, ?_⟩
  rw [continuous_iff_continuousAt]
  intro s
  have hbound : ∀ t : ℝ,
      ‖S.vol E' (k + atOne i t) - S.vol E' (k + atOne i s)‖ ≤
        S.vol (E'.erase i) (verase k i) * |t - s| := by
    intro t
    rw [Real.norm_eq_abs]
    have hd := hdist s t
    rwa [Real.dist_eq, Real.dist_eq] at hd
  have hlim : Filter.Tendsto
      (fun t : ℝ => S.vol (E'.erase i) (verase k i) * |t - s|)
      (nhds s) (nhds 0) := by
    have h1 : Filter.Tendsto (fun t : ℝ => |t - s|) (nhds s) (nhds 0) := by
      simpa using (continuousAt_id.sub continuousAt_const).abs
    simpa using h1.const_mul (S.vol (E'.erase i) (verase k i))
  have h0 := squeeze_zero_norm (Filter.Eventually.of_forall hbound) hlim
  have hadd' := h0.add_const (S.vol E' (k + atOne i s))
  simpa [ContinuousAt] using hadd'

theorem C13_skyhom :
    (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [S.Laws], (∀ {ι : Type} [Fintype ι] (k : ι → ℝ) {c : ℝ}, 0 ≤ c → S.vol Conjectures.Bsd.LowerWaveFV1.ProfileEdges.zeroEdge (fun i => c * k i) = c ^ (Fintype.card ι) * S.vol Conjectures.Bsd.LowerWaveFV1.ProfileEdges.zeroEdge k) ∧ (∀ {ι : Type} [Fintype ι] (c : ℝ), S.vol Conjectures.Bsd.LowerWaveFV1.ProfileEdges.zeroEdge (fun _ => c) = (max c 0) ^ (Fintype.card ι)) ∧ (∀ {ι : Type} [Fintype ι] [Nonempty ι], S.vol Conjectures.Bsd.LowerWaveFV1.ProfileEdges.zeroEdge (0 : ι → ℝ) = 0) ∧ (∀ {ι : Type} [Fintype ι] (k k' : ι → ℝ), (∀ i, k i ≤ k' i) → S.vol Conjectures.Bsd.LowerWaveFV1.ProfileEdges.zeroEdge k ≤ S.vol Conjectures.Bsd.LowerWaveFV1.ProfileEdges.zeroEdge k')) := by
  intro G a S _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ι _ k c hc
    rw [Sky.Basic.zero (S := S), Sky.Basic.zero (S := S)]
    have hmax : ∀ i : ι, max (c * k i) 0 = c * max (k i) 0 := by
      intro i
      rcases le_total (k i) 0 with h | h
      · rw [max_eq_right h, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc h),
          mul_zero]
      · rw [max_eq_left h, max_eq_left (mul_nonneg hc h)]
    rw [Finset.prod_congr rfl (fun i _ => hmax i), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ]
  · intro ι _ c
    rw [Sky.Basic.zero (S := S)]
    simp [Finset.prod_const, Finset.card_univ]
  · intro ι _ _
    rw [Sky.Basic.zero (S := S)]
    obtain ⟨i⟩ := ‹Nonempty ι›
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  · intro ι _ k k' hk
    rw [Sky.Basic.zero (S := S), Sky.Basic.zero (S := S)]
    apply Finset.prod_le_prod
    · intro i _
      exact le_max_right (k i) 0
    · intro i _
      exact max_le_max (hk i) le_rfl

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
      rw [Finset.disjoint_left] at hd ⊢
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
      rw [Finset.disjoint_left] at hd ⊢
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
  · have hc := Finset.card_sdiff_add_card
      (Finset.inter_subset_left :
        Conjectures.Bsd.MegaC14C15.Mix.muSupp s ∩
          Conjectures.Bsd.MegaC14C15.Mix.muSupp t ⊆
          Conjectures.Bsd.MegaC14C15.Mix.muSupp s)
    rw [← hinter, hcard, hcard] at hc
    omega
