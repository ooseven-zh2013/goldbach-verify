import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1
open Conjectures.Bsd.RadcomMegaC07C08 Conjectures.Bsd.SeedC03 in
#check @Label.dist_event
#check @Label.event_sdiff
#check @Label.law_real
#check @Label.event_idem
#check @RankedRing
#check @RankedRing.rr_mul_le_left
#check @Sheet.Ob.Hom.rr_eq
#check @Sheet.Arr.len_comp_le_left
#check @Sheet.Arr.len_comp_le_right
#check @Sheet.Arr.continuous_comp
#check @Sheet.Arr.continuous_map₂
#check @Sheet.Ob.Hom.continuous_arr
#check @Sheet.Ob.Hom.dist_eq
example {C : Conjectures.Bsd.SeedC03.Sheet} [C.Length] [C.Ranked] (X : C.Ob) :
    RankedRing X.End := inferInstance
example {C : Conjectures.Bsd.SeedC03.Sheet} [C.Length] [C.Ranked] (X : C.Ob) :
    ContinuousMul X.End := inferInstance


namespace E8Aux
open Conjectures.Bsd.RadcomMegaC07C08 Conjectures.Bsd.SeedC03

variable {C : Sheet} [C.Length] [C.Ranked] [C.Tensor]
  {X Y Z : C.Ob} {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ] {ι : Type*} {A : ι → Type*} [∀ i, MeasurableSpace (A i)]

def Stable' (L : Label X.End α) (U : C.Cut) : Prop :=
  U ≤ X.full ∧ ∀ s, (L.proj s).map U ≤ U

def Commutes' (L : Label X.End α) (K : Label X.End β) : Prop :=
  ∀ s t, Sheet.Arr.comp (L.proj s) (K.proj t) =
    Sheet.Arr.comp (K.proj t) (L.proj s)

private theorem arr_ext {f g : C.Arr} (hs : f.src = g.src) (ht : f.tgt = g.tgt)
    (he : ∀ x : C.El, f.run x = g.run x) : f = g := by
  obtain ⟨fs, ft, fr, fg⟩ := f
  obtain ⟨gs, gt, gr, gg⟩ := g
  simp only [] at hs ht
  subst hs; subst ht
  have hr : fr = gr := AddMonoidHom.ext he
  subst hr; rfl

private theorem hom_ext {f g : X.End} (h : f.arr = g.arr) : f = g := by
  cases f; cases g; cases h; rfl

private theorem src_proj_all (L : Label X.End α) (s : Set α) :
    (L.proj s).src = X := (L.event s).on.src

private theorem tgt_proj_all (L : Label X.End α) (s : Set α) :
    (L.proj s).tgt = X := (L.event s).on.tgt

private theorem event_map {R : Type*} [Ring R] [MetricSpace R]
    (L : Label R α) {f : α → β} (hf : Measurable f)
    {s : Set β} (hs : MeasurableSet s) :
    (L.map f).event s = L.event (f ⁻¹' s) := by
  unfold Label.map Label.mapMeasurable Label.ofEvent
  rw [dif_pos hf]
  simp only []
  exact if_pos hs

private theorem proj_map (L : Label X.End α) {k : α → β} (hk : Measurable k)
    {s : Set β} (hs : MeasurableSet s) :
    (L.map k).proj s = L.proj (k ⁻¹' s) :=
  congrArg Sheet.Ob.Hom.arr (event_map L hk hs)

private theorem proj_nonmeas (L : Label X.End α) {s : Set α}
    (hs : ¬MeasurableSet s) : L.proj s = (0 : X.End).arr :=
  congrArg Sheet.Ob.Hom.arr (L.event_nonmeas hs)

private theorem apply_mem_full (f : C.Arr) (x : C.El) :
    f.run x ∈ f.tgt.full :=
  C.tgt_rule f.good x

private theorem event_empty' (L : Label X.End α) : L.event ∅ = 0 := by
  simpa using L.event_compl MeasurableSet.univ

private theorem event_map_mem' (L : Label X.End α) (f : α → β) (s : Set β) :
    ∃ t, (L.map f).event s = L.event t := by
  by_cases hs : MeasurableSet s
  · by_cases hf : Measurable f
    · exact ⟨f ⁻¹' s, event_map L hf hs⟩
    · have hex : ∃ t, (L.map f).event s = L.event t := by
        unfold Label.map Label.mapMeasurable Label.ofEvent
        rw [dif_neg hf]
        simp only []
        rw [if_pos hs]
        exact ⟨_, rfl⟩
      exact hex
  · exact ⟨∅, by rw [(L.map f).event_nonmeas hs, event_empty']⟩

private theorem proj_map_mem (L : Label X.End α) (f : α → β) (s : Set β) :
    ∃ t, (L.map f).proj s = L.proj t := by
  obtain ⟨t, ht⟩ := event_map_mem' L f s
  exact ⟨t, congrArg Sheet.Ob.Hom.arr ht⟩

private theorem commutes_symm {L : Label X.End α} {K : Label X.End β}
    (h : Commutes' L K) : Commutes' K L :=
  fun s t => (h t s).symm

private theorem comp_zero_proj_left {L : Label X.End α} {K : Label X.End β}
    {s : Set α} (hs : ¬MeasurableSet s) (t : Set β) :
    Sheet.Arr.comp (L.proj s) (K.proj t) =
      Sheet.Arr.comp (K.proj t) (L.proj s) := by
  rw [proj_nonmeas L hs]
  apply arr_ext
  · show (K.proj t).src = (0 : X.End).arr.src
    rw [src_proj_all, (0 : X.End).on.src]
  · show (0 : X.End).arr.tgt = (K.proj t).tgt
    rw [(0 : X.End).on.tgt, tgt_proj_all]
  · intro x
    show (0 : C.El) = (K.proj t).run 0
    exact (map_zero _).symm

private theorem mkCommutes {L : Label X.End α} {K : Label X.End β}
    (h : ∀ s t, MeasurableSet s → MeasurableSet t →
      Sheet.Arr.comp (L.proj s) (K.proj t) =
        Sheet.Arr.comp (K.proj t) (L.proj s)) :
    Commutes' L K := by
  intro s t
  by_cases hs : MeasurableSet s
  · by_cases ht : MeasurableSet t
    · exact h s t hs ht
    · exact (comp_zero_proj_left (L := K) (K := L) ht s).symm
  · exact comp_zero_proj_left hs t

private theorem commutes_map_left {L : Label X.End α} {K : Label X.End β}
    (h : Commutes' L K) (f : α → γ) : Commutes' (L.map f) K := by
  intro s t
  obtain ⟨u, hu⟩ := proj_map_mem L f s
  rw [hu]
  exact h u t

private theorem commutes_map_right {L : Label X.End α} {K : Label X.End β}
    (h : Commutes' L K) (g : β → γ) : Commutes' L (K.map g) :=
  commutes_symm (commutes_map_left (commutes_symm h) g)

private theorem commutes_map_map {L : Label X.End α} {K : Label X.End β}
    (h : Commutes' L K) (f : α → γ) (g : β → γ) :
    Commutes' (L.map f) (K.map g) :=
  commutes_map_right (commutes_map_left h f) g

private theorem commutes_event_iff {L : Label X.End α} {K : Label X.End β} :
    Commutes' L K ↔ ∀ s t, Commute (L.event s) (K.event t) := by
  constructor
  · intro h s t
    have h' := h s t
    show L.event s * K.event t = K.event t * L.event s
    apply hom_ext
    exact h'
  · intro h s t
    show ((L.event s) * (K.event t)).arr = ((K.event t) * (L.event s)).arr
    rw [h s t]

private theorem stable_map_any {L : Label X.End α} {U : C.Cut}
    (h : Stable' L U) (k : α → β) : Stable' (L.map k) U :=
  ⟨h.1, fun s => by
    obtain ⟨t, ht⟩ := proj_map_mem L k s
    rw [ht]
    exact h.2 t⟩

private theorem comm_apply {L : Label X.End α} {M : Label Y.End α}
    {f : C.Arr} (h : L.Intertwines M f) (s : Set α) (x : C.El) :
    f.run ((L.proj s).run x) = (M.proj s).run (f.run x) := by
  show (Sheet.Arr.comp f (L.proj s)).run x =
    (Sheet.Arr.comp (M.proj s) f).run x
  rw [h.comm s]

private theorem intertwines_inv {L : Label X.End α} {M : Label Y.End α}
    {f g : C.Arr} (h : L.Intertwines M f) (hg : Sheet.Arr.On g Y X)
    (hgf : Sheet.Arr.comp g f = Sheet.Ob.id X)
    (hfg : Sheet.Arr.comp f g = Sheet.Ob.id Y) :
    M.Intertwines L g := by
  refine ⟨hg, fun s => ?_⟩
  apply arr_ext
  · show (M.proj s).src = g.src
    rw [src_proj_all, hg.src]
  · show g.tgt = (L.proj s).tgt
    rw [hg.tgt, tgt_proj_all]
  · intro x
    show g.run ((M.proj s).run x) = (L.proj s).run (g.run x)
    set a := g.run ((M.proj s).run x) with ha
    set b := (L.proj s).run (g.run x) with hb
    have hfa : f.run a = (M.proj s).run x := by
      have h1 : f.run a = (Sheet.Ob.id Y).run ((M.proj s).run x) := by
        show (Sheet.Arr.comp f g).run ((M.proj s).run x) = _
        rw [hfg]
      rw [h1]
      apply Sheet.Ob.id_apply
      have hmem := apply_mem_full (M.proj s) x
      rwa [tgt_proj_all] at hmem
    have hfb : f.run b = (M.proj s).run x := by
      rw [hb, comm_apply h s (g.run x)]
      have h1 : f.run (g.run x) = C.pr Y x := by
        show (Sheet.Arr.comp f g).run x = C.pr Y x
        rw [hfg]
        rfl
      rw [h1]
      show (M.proj s).run (C.pr Y x) = (M.proj s).run x
      have hsrc := C.src_rule (M.proj s).good x
      rw [src_proj_all] at hsrc
      exact hsrc
    have hfab : f.run a = f.run b := hfa.trans hfb.symm
    have haX : a ∈ X.full := by
      have hmem := apply_mem_full g ((M.proj s).run x)
      rwa [hg.tgt] at hmem
    have hbX : b ∈ X.full := by
      have hmem := apply_mem_full (L.proj s) (g.run x)
      rwa [tgt_proj_all] at hmem
    have hga : g.run (f.run a) = a := by
      have h1 : g.run (f.run a) = (Sheet.Ob.id X).run a := by
        show (Sheet.Arr.comp g f).run a = _
        rw [hgf]
      rw [h1, Sheet.Ob.id_apply haX]
    have hgb : g.run (f.run b) = b := by
      have h1 : g.run (f.run b) = (Sheet.Ob.id X).run b := by
        show (Sheet.Arr.comp g f).run b = _
        rw [hgf]
      rw [h1, Sheet.Ob.id_apply hbX]
    rw [← hga, hfab, hgb]

private theorem intertwines_inv_iff {L : Label X.End α} {M : Label Y.End α}
    {f g : C.Arr} (hf : Sheet.Arr.On f X Y) (hg : Sheet.Arr.On g Y X)
    (hgf : Sheet.Arr.comp g f = Sheet.Ob.id X)
    (hfg : Sheet.Arr.comp f g = Sheet.Ob.id Y) :
    L.Intertwines M f ↔ M.Intertwines L g :=
  ⟨fun h => intertwines_inv h hg hgf hfg,
   fun h => intertwines_inv h hf hfg hgf⟩

private theorem proj_eq_of_intertwines_inv {L : Label X.End α}
    {M : Label Y.End α} {f g : C.Arr} (h : L.Intertwines M f)
    (hg : Sheet.Arr.On g Y X)
    (hfg : Sheet.Arr.comp f g = Sheet.Ob.id Y) (s : Set α) :
    M.proj s = Sheet.Arr.comp f (Sheet.Arr.comp (L.proj s) g) := by
  apply arr_ext
  · show (M.proj s).src = g.src
    rw [src_proj_all, hg.src]
  · show (M.proj s).tgt = f.tgt
    rw [tgt_proj_all, h.on.tgt]
  · intro x
    show (M.proj s).run x = f.run ((L.proj s).run (g.run x))
    rw [comm_apply h s (g.run x)]
    have h1 : f.run (g.run x) = C.pr Y x := by
      show (Sheet.Arr.comp f g).run x = C.pr Y x
      rw [hfg]
      rfl
    rw [h1]
    show (M.proj s).run x = (M.proj s).run (C.pr Y x)
    have hsrc := C.src_rule (M.proj s).good x
    rw [src_proj_all] at hsrc
    exact hsrc.symm

private theorem inv_unique {f g g' : C.Arr} (hg : Sheet.Arr.On g Y X)
    (hg' : Sheet.Arr.On g' Y X)
    (hgf : Sheet.Arr.comp g f = Sheet.Ob.id X)
    (hfg' : Sheet.Arr.comp f g' = Sheet.Ob.id Y) : g = g' := by
  calc g = Sheet.Arr.comp g (Sheet.Ob.id Y) :=
        (Sheet.Arr.comp_id hg.src).symm
    _ = Sheet.Arr.comp g (Sheet.Arr.comp f g') := by rw [hfg']
    _ = Sheet.Arr.comp (Sheet.Arr.comp g f) g' :=
        (Sheet.Arr.comp_assoc _ _ _).symm
    _ = Sheet.Arr.comp (Sheet.Ob.id X) g' := by rw [hgf]
    _ = g' := Sheet.Arr.id_comp hg'.tgt

private theorem iso_mono_epi {f g : C.Arr} (hf : Sheet.Arr.On f X Y)
    (hg : Sheet.Arr.On g Y X)
    (hgf : Sheet.Arr.comp g f = Sheet.Ob.id X)
    (hfg : Sheet.Arr.comp f g = Sheet.Ob.id Y) :
    f.Mono ∧ f.Epi := by
  constructor
  · show f.ker = ⊥
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨hxfull, hx0⟩ := Sheet.Arr.mem_ker.mp hx
    rw [hf.src] at hxfull
    apply Sheet.Cut.mem_bot.mpr
    have h1 : x = g.run (f.run x) := by
      have h2 : (Sheet.Ob.id X).run x = (Sheet.Arr.comp g f).run x := by
        rw [hgf]
      rw [Sheet.Ob.id_apply hxfull] at h2
      exact h2
    rw [h1, hx0]
    exact map_zero _
  · show f.im = f.tgt.full
    apply le_antisymm (Sheet.Arr.im_le_full f)
    intro y hy
    rw [hf.tgt] at hy
    apply Sheet.Arr.mem_im.mpr
    refine ⟨g.run y, ?_, ?_⟩
    · have hmem := apply_mem_full g y
      rw [hg.tgt, ← hf.src] at hmem
      exact hmem
    · have h1 : f.run (g.run y) = (Sheet.Ob.id Y).run y := by
        show (Sheet.Arr.comp f g).run y = _
        rw [hfg]
      rw [h1, Sheet.Ob.id_apply hy]

open Filter MeasureTheory Set in
open scoped symmDiff Topology in
private theorem event_sdiff' (L : Label X.End α) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event (s \ t) = L.event s - L.event s * L.event t := by
  rw [sdiff_eq, L.event_inter hs ht.compl, L.event_compl ht, mul_sub, mul_one]

open Filter MeasureTheory Set in
open scoped symmDiff Topology in
private theorem event_ortho' (L : Label X.End α) {s t : Set α}
    (h : Disjoint s t) : L.event s * L.event t = 0 := by
  by_cases hs : MeasurableSet s
  · by_cases ht : MeasurableSet t
    · rw [← L.event_inter hs ht, h.inter_eq, event_empty']
    · rw [L.event_nonmeas ht, mul_zero]
  · rw [L.event_nonmeas hs, zero_mul]

open Filter MeasureTheory Set in
open scoped symmDiff Topology in
private theorem event_union_disjoint' (L : Label X.End α) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (h : Disjoint s t) :
    L.event (s ∪ t) = L.event s + L.event t := by
  rw [← compl_compl (s ∪ t), compl_union, L.event_compl (hs.compl.inter ht.compl),
    L.event_inter hs.compl ht.compl, L.event_compl hs, L.event_compl ht,
    sub_mul, one_mul, mul_sub, mul_one, event_ortho' L h]
  abel

open Filter MeasureTheory Set in
open scoped symmDiff Topology in
private theorem event_symmDiff' (L : Label X.End α) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event (s ∆ t) = L.event (s \ t) + L.event (t \ s) :=
  event_union_disjoint' L (hs.diff ht) (ht.diff hs)
    (by exact disjoint_left.2 fun _ h h' ↦ h.2 h'.1)

private theorem event_commute' (L : Label X.End α) (s t : Set α) :
    Commute (L.event s) (L.event t) := by
  by_cases hs : MeasurableSet s
  · by_cases ht : MeasurableSet t
    · unfold Commute SemiconjBy
      rw [← L.event_inter hs ht, ← L.event_inter ht hs, Set.inter_comm]
    · rw [L.event_nonmeas ht]; exact Commute.zero_right _
  · rw [L.event_nonmeas hs]; exact Commute.zero_left _

open Filter MeasureTheory Set in
open scoped symmDiff Topology in
private theorem event_sub_event' (L : Label X.End α) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event s - L.event t = L.event (s \ t) - L.event (t \ s) := by
  rw [event_sdiff' L hs ht, event_sdiff' L ht hs,
    (event_commute' L s t).eq]
  abel

private theorem event_idem' (L : Label X.End α) (s : Set α) :
    IsIdempotentElem (L.event s) := by
  show L.event s * L.event s = L.event s
  by_cases hs : MeasurableSet s
  · rw [← L.event_inter hs hs, Set.inter_self]
  · rw [L.event_nonmeas hs, mul_zero]

private theorem law_real' (L : Label X.End α) {s : Set α}
    (hs : MeasurableSet s) : L.law.real s = rr (L.event s) := by
  show (L.law s).toReal = rr (L.event s)
  rw [L.law_apply hs, ENNReal.toReal_ofReal dist_nonneg]

private theorem rr_add_eq_rr_sub' {x y : X.End}
    (hx : IsIdempotentElem x) (hy : IsIdempotentElem y)
    (h : x * y = 0) (h' : y * x = 0) :
    rr (x + y) = rr (x - y) := by
  have h1 : (x - y) * (x - y) = x + y := by
    rw [sub_mul, mul_sub, mul_sub, hx, hy, h, h']; abel
  have h2 : (x + y) * (x - y) = x - y := by
    rw [add_mul, mul_sub, mul_sub, hx, hy, h, h']; abel
  exact le_antisymm (h1 ▸ rr_mul_le_left _ _)
    ((congrArg rr h2).symm.trans_le (rr_mul_le_left _ _))

open Filter MeasureTheory Set in
open scoped symmDiff Topology in
private theorem dist_event' (L : Label X.End α) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    dist (L.event s) (L.event t) = L.law.real (s ∆ t) := by
  have hd : Disjoint (s \ t) (t \ s) :=
    disjoint_left.2 fun _ h h' ↦ h.2 h'.1
  rw [← rr_sub_eq_dist, event_sub_event' L hs ht,
    law_real' L (hs.symmDiff ht), event_symmDiff' L hs ht,
    rr_add_eq_rr_sub' (event_idem' L _) (event_idem' L _)
      (event_ortho' L hd) (event_ortho' L hd.symm)]

open Filter MeasureTheory Set in
open scoped symmDiff Topology in
private theorem dist_event_of_subset' (L : Label X.End α) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (h : s ⊆ t) :
    dist (L.event s) (L.event t) = L.law.real t - L.law.real s := by
  haveI : IsFiniteMeasure L.law :=
    ⟨by rw [L.law_apply .univ]; exact ENNReal.ofReal_lt_top⟩
  rw [dist_event' L hs ht, symmDiff_of_le h]
  show (L.law (t \ s)).toReal = (L.law t).toReal - (L.law s).toReal
  rw [measure_sdiff h hs.nullMeasurableSet (measure_ne_top _ _),
    ENNReal.toReal_sub_of_le (measure_mono h) (measure_ne_top _ _)]

open Filter MeasureTheory Set in
open scoped symmDiff Topology in
private theorem tendsto_event_iUnion' (L : Label X.End α)
    {ι : Type*} [Preorder ι] [Countable ι] {s : ι → Set α}
    (hs : ∀ i, MeasurableSet (s i)) (hm : Monotone s) :
    Tendsto (fun i ↦ L.event (s i)) atTop (𝓝 (L.event (⋃ i, s i))) := by
  haveI : IsFiniteMeasure L.law :=
    ⟨by rw [L.law_apply .univ]; exact ENNReal.ofReal_lt_top⟩
  have hl : Tendsto (fun i ↦ L.law.real (s i)) atTop
      (𝓝 (L.law.real (⋃ i, s i))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iUnion_atTop hm)
  rw [tendsto_iff_dist_tendsto_zero]
  have hz := (tendsto_const_nhds (x := L.law.real (⋃ i, s i))).sub hl
  rw [sub_self] at hz
  exact hz.congr fun i ↦
    (dist_event_of_subset' L (hs i) (.iUnion hs) (subset_iUnion _ _)).symm

open MeasurableSpace in
private theorem generator_induction' {G : Set (Set α)}
    (hG : generateFrom G = ‹MeasurableSpace α›)
    (p : Set α → Prop) (basic : ∀ s ∈ G, p s)
    (empty : p ∅)
    (compl : ∀ s, MeasurableSet s → p s → p sᶜ)
    (inter : ∀ s t, MeasurableSet s → MeasurableSet t → p s → p t →
      p (s ∩ t))
    (union : ∀ s : ℕ → Set α, Monotone s → (∀ i, MeasurableSet (s i)) →
      (∀ i, p (s i)) → p (⋃ i, s i))
    (s : Set α) (hs : MeasurableSet s) : p s := by
  have por : ∀ s t, MeasurableSet s → MeasurableSet t → p s → p t →
      p (s ∪ t) := by
    intro s t hs ht ps pt
    rw [← Set.compl_compl (s ∪ t), Set.compl_union]
    exact compl _ (hs.compl.inter ht.compl)
      (inter _ _ hs.compl ht.compl (compl _ hs ps) (compl _ ht pt))
  rw [← hG] at hs
  have meas : ∀ t, @MeasurableSet α (generateFrom G) t → MeasurableSet t := by
    rw [hG]; exact fun _ => id
  induction hs with
  | basic s hs => exact basic s hs
  | empty => exact empty
  | compl s hs ih => exact compl s (meas _ hs) ih
  | iUnion s hs ih =>
    rw [← iUnion_accumulate]
    have ha : ∀ i, MeasurableSet (accumulate s i) :=
      fun i => .iUnion fun _ ↦ .iUnion fun _ ↦ meas _ (hs _)
    refine union _ monotone_accumulate ha fun i ↦ ?_
    induction i with
    | zero => simpa [accumulate] using ih 0
    | succ i ih' =>
      rw [accumulate_succ]
      exact por _ _ (ha _) (meas _ (hs _)) ih' (ih _)

open Filter MeasureTheory Set MeasurableSpace in
open scoped symmDiff Topology in
private theorem event_induction₂' (L : Label X.End α) (M : Label Y.End α)
    {G : Set (Set α)} (hG : generateFrom G = ‹MeasurableSpace α›)
    (p : X.End → Y.End → Prop)
    (closed : IsClosed {x : X.End × Y.End | p x.1 x.2})
    (zero : p 0 0)
    (compl : ∀ a b, p a b → p (1 - a) (1 - b))
    (mul : ∀ a b c d, p a b → p c d → p (a * c) (b * d))
    (basic : ∀ s ∈ G, p (L.event s) (M.event s))
    (s : Set α) : p (L.event s) (M.event s) := by
  by_cases hs : MeasurableSet s
  · refine generator_induction' hG _ basic (by simpa [event_empty']) ?_ ?_ ?_ s hs
    · rintro t ht ih
      rw [L.event_compl ht, M.event_compl ht]
      exact compl _ _ ih
    · rintro t u ht hu ih jh
      rw [L.event_inter ht hu, M.event_inter ht hu]
      exact mul _ _ _ _ ih jh
    · rintro t hm ht ih
      exact closed.mem_of_tendsto
        ((tendsto_event_iUnion' L ht hm).prodMk_nhds
          (tendsto_event_iUnion' M ht hm))
        (Eventually.of_forall ih)
  · rw [L.event_nonmeas hs, M.event_nonmeas hs]; exact zero

open MeasurableSpace in
private theorem event_induction' (L : Label X.End α)
    {G : Set (Set α)} (hG : generateFrom G = ‹MeasurableSpace α›)
    (p : X.End → Prop)
    (closed : IsClosed {x | p x})
    (zero : p 0) (compl : ∀ a, p a → p (1 - a))
    (mul : ∀ a b, p a → p b → p (a * b))
    (basic : ∀ s ∈ G, p (L.event s)) (s : Set α) : p (L.event s) :=
  event_induction₂' L L hG (fun a _ ↦ p a) (closed.preimage continuous_fst)
    zero (fun _ _ ↦ compl _) (fun _ _ _ _ ↦ mul _ _) basic s

open MeasurableSpace in
private theorem stable_of_generateFrom {L : Label X.End α} {U : C.Cut}
    {G : Set (Set α)} (hG : generateFrom G = ‹MeasurableSpace α›)
    (hle : U ≤ X.full) (h : ∀ s ∈ G, (L.proj s).map U ≤ U) :
    Stable' L U := by
  refine ⟨hle, fun s => ?_⟩
  have key := event_induction' L hG (fun a => a.arr.map U ≤ U)
    (isClosed_le (by fun_prop) continuous_const)
    (by
      rw [Sheet.Arr.map_le_iff]
      intro x _
      show (0 : C.El) ∈ U
      exact U.sg.zero_mem) ?_ ?_ ?_ s
  · exact key
  · intro a ha
    apply Sheet.Arr.map_le_iff.mpr
    intro x hx
    change (Sheet.Ob.id X - a.arr).run x ∈ U
    rw [Sheet.Arr.sub_apply
      ((⟨rfl, rfl⟩ : Sheet.Arr.On (Sheet.Ob.id X) X X).par a.on),
      Sheet.Ob.id_apply (hle hx)]
    exact U.sub_mem hx (ha (a.arr.mem_map_of_mem hx))
  · intro a b ha hb
    rw [Sheet.Ob.Hom.arr_mul, Sheet.Arr.map_comp]
    exact (a.arr.map_mono hb).trans ha
  · intro s hs
    exact h s hs

private theorem comm_arr_sub {f : C.Arr} {a a' : X.End} {b b' : Y.End}
    (h : Sheet.Arr.comp f a.arr = Sheet.Arr.comp b.arr f)
    (h' : Sheet.Arr.comp f a'.arr = Sheet.Arr.comp b'.arr f) :
    Sheet.Arr.comp f (a - a').arr = Sheet.Arr.comp (b - b').arr f := by
  change Sheet.Arr.comp f (a.arr + (-a').arr) =
    Sheet.Arr.comp (b.arr + (-b').arr) f
  rw [Sheet.Arr.comp_add _ (a.on.par (-a').on), Sheet.Arr.add_comp (b.on.par (-b').on), h,
    Sheet.Ob.Hom.arr_neg, Sheet.Ob.Hom.arr_neg, Sheet.Arr.comp_neg, h',
    Sheet.Arr.neg_comp]

private theorem comm_arr_mul {f : C.Arr} {a a' : X.End} {b b' : Y.End}
    (h : Sheet.Arr.comp f a.arr = Sheet.Arr.comp b.arr f)
    (h' : Sheet.Arr.comp f a'.arr = Sheet.Arr.comp b'.arr f) :
    Sheet.Arr.comp f (a * a').arr = Sheet.Arr.comp (b * b').arr f := by
  rw [Sheet.Ob.Hom.arr_mul, Sheet.Ob.Hom.arr_mul, ← Sheet.Arr.comp_assoc, h,
    Sheet.Arr.comp_assoc, h', Sheet.Arr.comp_assoc]

private theorem comm_arr_one {f : C.Arr} (hf : Sheet.Arr.On f X Y) :
    Sheet.Arr.comp f (1 : X.End).arr =
      Sheet.Arr.comp (1 : Y.End).arr f := by
  rw [Sheet.Ob.Hom.arr_one, Sheet.Ob.Hom.arr_one,
    Sheet.Arr.comp_id hf.src, Sheet.Arr.id_comp hf.tgt]

open MeasurableSpace in
private theorem intertwines_of_generateFrom {L : Label X.End α}
    {M : Label Y.End α} {f : C.Arr} {G : Set (Set α)}
    (hG : generateFrom G = ‹MeasurableSpace α›) (hf : Sheet.Arr.On f X Y)
    (h : ∀ s ∈ G, Sheet.Arr.comp f (L.proj s) =
      Sheet.Arr.comp (M.proj s) f) :
    L.Intertwines M f :=
  ⟨hf, fun s => event_induction₂' L M hG
    (fun a b => Sheet.Arr.comp f a.arr = Sheet.Arr.comp b.arr f)
    (isClosed_eq (by fun_prop) (by fun_prop))
    (by
      apply arr_ext
      · show (0 : X.End).arr.src = f.src
        rw [(0 : X.End).on.src, hf.src]
      · show f.tgt = (0 : Y.End).arr.tgt
        rw [hf.tgt, (0 : Y.End).on.tgt]
      · intro x
        show f.run 0 = 0
        exact map_zero _)
    (fun _ _ => comm_arr_sub (comm_arr_one hf))
    (fun _ _ _ _ => comm_arr_mul) h s⟩

open MeasurableSpace in
private theorem gen_prod' :
    generateFrom ({t | ∃ s, MeasurableSet s ∧ Prod.fst ⁻¹' s = t} ∪
      {t | ∃ s, MeasurableSet s ∧ Prod.snd ⁻¹' s = t}) =
      (inferInstance : MeasurableSpace (α × β)) := by
  rw [← generateFrom_sup_generateFrom, ← comap_eq_generateFrom,
    ← comap_eq_generateFrom]
  rfl

private theorem stable_prod {J : Label X.End (α × β)} {U : C.Cut}
    (h : Stable' (J.map Prod.fst) U) (k : Stable' (J.map Prod.snd) U) :
    Stable' J U := by
  apply stable_of_generateFrom gen_prod' h.1
  rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
  · rw [← proj_map J measurable_fst hs]
    exact h.2 s
  · rw [← proj_map J measurable_snd hs]
    exact k.2 s

private theorem intertwines_prod {J : Label X.End (α × β)}
    {K : Label Y.End (α × β)} {f : C.Arr}
    (h : (J.map Prod.fst).Intertwines (K.map Prod.fst) f)
    (k : (J.map Prod.snd).Intertwines (K.map Prod.snd) f) :
    J.Intertwines K f := by
  apply intertwines_of_generateFrom gen_prod' h.on
  rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
  · rw [← proj_map J measurable_fst hs, ← proj_map K measurable_fst hs]
    exact h.comm s
  · rw [← proj_map J measurable_snd hs, ← proj_map K measurable_snd hs]
    exact k.comm s

open MeasurableSpace in
private theorem gen_pi' :
    generateFrom (⋃ i, {t | ∃ s, MeasurableSet s ∧
      (fun x : ∀ i, A i => x i) ⁻¹' s = t}) =
      (inferInstance : MeasurableSpace (∀ i, A i)) := by
  rw [← iSup_generateFrom]
  simp_rw [← comap_eq_generateFrom]
  rfl

private theorem stable_pi {J : Label X.End (∀ i, A i)} {U : C.Cut}
    (hle : U ≤ X.full)
    (h : ∀ i, Stable' (J.map (fun x : ∀ i, A i => x i)) U) :
    Stable' J U := by
  apply stable_of_generateFrom gen_pi' hle
  intro t ht
  obtain ⟨i, s, hs, rfl⟩ := Set.mem_iUnion.mp ht
  rw [← proj_map J (measurable_pi_apply i) hs]
  exact (h i).2 s

private theorem intertwines_pi {J : Label X.End (∀ i, A i)}
    {K : Label Y.End (∀ i, A i)} {f : C.Arr} (hf : Sheet.Arr.On f X Y)
    (h : ∀ i, (J.map (fun x : ∀ i, A i => x i)).Intertwines
      (K.map (fun x : ∀ i, A i => x i)) f) :
    J.Intertwines K f := by
  apply intertwines_of_generateFrom gen_pi' hf
  intro t ht
  obtain ⟨i, s, hs, rfl⟩ := Set.mem_iUnion.mp ht
  rw [← proj_map J (measurable_pi_apply i) hs,
    ← proj_map K (measurable_pi_apply i) hs]
  exact (h i).comm s

private theorem commutes_prod {L : Label X.End γ} {J : Label X.End (α × β)}
    (h : Commutes' L (J.map Prod.fst)) (k : Commutes' L (J.map Prod.snd)) :
    Commutes' L J := by
  rw [commutes_event_iff] at h k ⊢
  intro s t
  refine event_induction' J gen_prod' (Commute (L.event s))
    (isClosed_eq (continuous_const.mul continuous_id)
      (continuous_id.mul continuous_const))
    (Commute.zero_right _) (fun _ ih =>
      (Commute.one_right _).sub_right ih)
    (fun _ _ ih jh => ih.mul_right jh) ?_ t
  rintro _ (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
  · rw [← event_map J measurable_fst hu]
    exact h s u
  · rw [← event_map J measurable_snd hu]
    exact k s u

private theorem commutes_pi {L : Label X.End γ}
    {J : Label X.End (∀ i, A i)}
    (h : ∀ i, Commutes' L (J.map (fun x : ∀ i, A i => x i))) :
    Commutes' L J := by
  have h' : ∀ i, ∀ s t, Commute (L.event s)
      ((J.map (fun x : ∀ i, A i => x i)).event t) :=
    fun i => commutes_event_iff.mp (h i)
  rw [commutes_event_iff]
  intro s t
  refine event_induction' J gen_pi' (Commute (L.event s))
    (isClosed_eq (continuous_const.mul continuous_id)
      (continuous_id.mul continuous_const))
    (Commute.zero_right _) (fun _ ih =>
      (Commute.one_right _).sub_right ih)
    (fun _ _ ih jh => ih.mul_right jh) ?_ t
  intro _ ht
  obtain ⟨i, u, hu, rfl⟩ := Set.mem_iUnion.mp ht
  rw [← event_map J (measurable_pi_apply i) hu]
  exact h' i s u

end E8Aux

theorem E8ProbeMain : (((∀ {C : Conjectures.Bsd.SeedC03.Sheet} [C.Length] [C.Ranked] [C.Tensor] {X Y : C.Ob} {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {ι : Type} {A : ι → Type} [∀ i, MeasurableSpace (A i)], (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {K : Conjectures.Bsd.RadcomMegaC07C08.Label X.End β}, (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) (K.proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (K.proj t) (L.proj s)) → (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp (K.proj s) (L.proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj t) (K.proj s))) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {K : Conjectures.Bsd.RadcomMegaC07C08.Label X.End β}, (∀ s t, MeasurableSet s → MeasurableSet t → Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) (K.proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (K.proj t) (L.proj s)) → (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) (K.proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (K.proj t) (L.proj s))) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {K : Conjectures.Bsd.RadcomMegaC07C08.Label X.End β}, (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) (K.proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (K.proj t) (L.proj s)) → ∀ (f : α → γ), (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((L.map f).proj s) (K.proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (K.proj t) ((L.map f).proj s))) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {K : Conjectures.Bsd.RadcomMegaC07C08.Label X.End β}, (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) (K.proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (K.proj t) (L.proj s)) → ∀ (g : β → γ), (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) ((K.map g).proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((K.map g).proj t) (L.proj s))) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {K : Conjectures.Bsd.RadcomMegaC07C08.Label X.End β}, (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) (K.proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (K.proj t) (L.proj s)) → ∀ (f : α → γ) (g : β → γ), (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((L.map f).proj s) ((K.map g).proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((K.map g).proj t) ((L.map f).proj s))) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {K : Conjectures.Bsd.RadcomMegaC07C08.Label X.End β}, (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) (K.proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (K.proj t) (L.proj s)) ↔ ∀ s t, Commute (L.event s) (K.event t)) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {U : C.Cut}, (U ≤ X.full ∧ ∀ t, (L.proj t).map U ≤ U) → ∀ (k : α → β), (U ≤ X.full ∧ ∀ t, ((L.map k).proj t).map U ≤ U)) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {f g : C.Arr}, L.Intertwines M f → Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f = Conjectures.Bsd.SeedC03.Sheet.Ob.id X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp f g = Conjectures.Bsd.SeedC03.Sheet.Ob.id Y → M.Intertwines L g) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {f g : C.Arr}, Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y → Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f = Conjectures.Bsd.SeedC03.Sheet.Ob.id X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp f g = Conjectures.Bsd.SeedC03.Sheet.Ob.id Y → (L.Intertwines M f ↔ M.Intertwines L g)) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {f g : C.Arr}, L.Intertwines M f → Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp f g = Conjectures.Bsd.SeedC03.Sheet.Ob.id Y → ∀ s, M.proj s = Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) g)) ∧ (∀ {f g g' : C.Arr}, Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y X → Conjectures.Bsd.SeedC03.Sheet.Arr.On g' Y X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f = Conjectures.Bsd.SeedC03.Sheet.Ob.id X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp f g' = Conjectures.Bsd.SeedC03.Sheet.Ob.id Y → g = g') ∧ (∀ {f g : C.Arr}, Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y → Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f = Conjectures.Bsd.SeedC03.Sheet.Ob.id X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp f g = Conjectures.Bsd.SeedC03.Sheet.Ob.id Y → f.Mono ∧ f.Epi) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {U : C.Cut} {G : Set (Set α)}, MeasurableSpace.generateFrom G = (inferInstance : MeasurableSpace α) → U ≤ X.full → (∀ s ∈ G, (L.proj s).map U ≤ U) → (U ≤ X.full ∧ ∀ t, (L.proj t).map U ≤ U)) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {f : C.Arr} {G : Set (Set α)}, MeasurableSpace.generateFrom G = (inferInstance : MeasurableSpace α) → Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y → (∀ s ∈ G, Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (L.proj s) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (M.proj s) f) → L.Intertwines M f) ∧ (∀ {J : Conjectures.Bsd.RadcomMegaC07C08.Label X.End (α × β)} {U : C.Cut}, (U ≤ X.full ∧ ∀ t, ((J.map Prod.fst).proj t).map U ≤ U) → (U ≤ X.full ∧ ∀ t, ((J.map Prod.snd).proj t).map U ≤ U) → (U ≤ X.full ∧ ∀ t, (J.proj t).map U ≤ U)) ∧ (∀ {J : Conjectures.Bsd.RadcomMegaC07C08.Label X.End (α × β)} {K : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End (α × β)} {f : C.Arr}, (J.map Prod.fst).Intertwines (K.map Prod.fst) f → (J.map Prod.snd).Intertwines (K.map Prod.snd) f → J.Intertwines K f) ∧ (∀ {J : Conjectures.Bsd.RadcomMegaC07C08.Label X.End (∀ i, A i)} {U : C.Cut}, U ≤ X.full → (∀ i, (U ≤ X.full ∧ ∀ t, ((J.map (fun x : ∀ i, A i => x i)).proj t).map U ≤ U)) → (U ≤ X.full ∧ ∀ t, (J.proj t).map U ≤ U)) ∧ (∀ {J : Conjectures.Bsd.RadcomMegaC07C08.Label X.End (∀ i, A i)} {K : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End (∀ i, A i)} {f : C.Arr}, Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y → (∀ i, (J.map (fun x : ∀ i, A i => x i)).Intertwines (K.map (fun x : ∀ i, A i => x i)) f) → J.Intertwines K f) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End γ} {J : Conjectures.Bsd.RadcomMegaC07C08.Label X.End (α × β)}, (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) ((J.map Prod.fst).proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((J.map Prod.fst).proj t) (L.proj s)) → (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) ((J.map Prod.snd).proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((J.map Prod.snd).proj t) (L.proj s)) → (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) (J.proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (J.proj t) (L.proj s))) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End γ} {J : Conjectures.Bsd.RadcomMegaC07C08.Label X.End (∀ i, A i)}, (∀ i, (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) ((J.map (fun x : ∀ i, A i => x i)).proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((J.map (fun x : ∀ i, A i => x i)).proj t) (L.proj s))) → (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) (J.proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (J.proj t) (L.proj s)))))) := by
  intro C _ _ _ X Y α β γ _ _ _ ι A _
  refine ⟨fun h => E8Aux.commutes_symm h,
    fun h => E8Aux.mkCommutes h,
    fun h f => E8Aux.commutes_map_left h f,
    fun h g => E8Aux.commutes_map_right h g,
    fun h f g => E8Aux.commutes_map_map h f g,
    E8Aux.commutes_event_iff,
    fun h k => E8Aux.stable_map_any h k,
    fun h hg hgf hfg => E8Aux.intertwines_inv h hg hgf hfg,
    fun hf hg hgf hfg => E8Aux.intertwines_inv_iff hf hg hgf hfg,
    fun h hg hfg s => E8Aux.proj_eq_of_intertwines_inv h hg hfg s,
    fun hg hg' hgf hfg' => E8Aux.inv_unique hg hg' hgf hfg',
    fun hf hg hgf hfg => E8Aux.iso_mono_epi hf hg hgf hfg,
    fun hG hle h => E8Aux.stable_of_generateFrom hG hle h,
    fun hG hf h => E8Aux.intertwines_of_generateFrom hG hf h,
    fun h k => E8Aux.stable_prod h k,
    fun h k => E8Aux.intertwines_prod h k,
    fun hle h => E8Aux.stable_pi hle h,
    fun hf h => E8Aux.intertwines_pi hf h,
    fun h k => E8Aux.commutes_prod h k,
    fun h => E8Aux.commutes_pi h⟩
