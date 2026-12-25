import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1


namespace E7Aux
open Conjectures.Bsd.RadcomMegaC07C08 Conjectures.Bsd.SeedC03

variable {C : Sheet} [C.Length] [C.Ranked] [C.Tensor]
  {X Y Z : C.Ob} {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

def Stable' (L : Label X.End α) (U : C.Cut) : Prop :=
  U ≤ X.full ∧ ∀ s, (L.proj s).map U ≤ U

private theorem arr_ext {f g : C.Arr} (hs : f.src = g.src) (ht : f.tgt = g.tgt)
    (he : ∀ x : C.El, f.run x = g.run x) : f = g := by
  obtain ⟨fs, ft, fr, fg⟩ := f
  obtain ⟨gs, gt, gr, gg⟩ := g
  simp only [] at hs ht
  subst hs; subst ht
  have hr : fr = gr := AddMonoidHom.ext he
  subst hr; rfl

private theorem src_proj_all (L : Label X.End α) (s : Set α) :
    (L.proj s).src = X := (L.event s).on.src

private theorem tgt_proj_all (L : Label X.End α) (s : Set α) :
    (L.proj s).tgt = X := (L.event s).on.tgt

private theorem on_proj_all (L : Label X.End α) (s : Set α) :
    Sheet.Arr.On (L.proj s) X X := ⟨src_proj_all L s, tgt_proj_all L s⟩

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

private theorem event_commute {R : Type*} [Ring R] [MetricSpace R]
    (L : Label R α) (s t : Set α) : Commute (L.event s) (L.event t) := by
  by_cases hs : MeasurableSet s
  · by_cases ht : MeasurableSet t
    · unfold Commute SemiconjBy
      rw [← L.event_inter hs ht, ← L.event_inter ht hs, Set.inter_comm]
    · rw [L.event_nonmeas ht]; exact Commute.zero_right _
  · rw [L.event_nonmeas hs]; exact Commute.zero_left _

private theorem proj_comm (L : Label X.End α) (s t : Set α) :
    Sheet.Arr.comp (L.proj s) (L.proj t) =
      Sheet.Arr.comp (L.proj t) (L.proj s) := by
  show ((L.event s) * (L.event t)).arr = ((L.event t) * (L.event s)).arr
  rw [event_commute L s t]

private theorem apply_mem_full (f : C.Arr) (x : C.El) :
    f.run x ∈ f.tgt.full :=
  C.tgt_rule f.good x

private theorem im_proj (L : Label X.End α) (s : Set α) :
    (L.proj s).im = (L.proj s).map X.full := by
  show (L.proj s).map (L.proj s).src.full = (L.proj s).map X.full
  rw [src_proj_all]

private theorem cut_le_full (L : Label X.End α) (s : Set α) :
    (L.proj s).im ≤ X.full := by
  rw [im_proj]
  have h := (L.proj s).map_le_full X.full
  rwa [tgt_proj_all] at h

private theorem stable_full (L : Label X.End α) : Stable' L X.full :=
  ⟨le_rfl, fun s => by
    have h := (L.proj s).map_le_full X.full
    rwa [tgt_proj_all] at h⟩

private theorem stable_cut (L : Label X.End α) (s : Set α) :
    Stable' L (L.proj s).im := by
  refine ⟨cut_le_full L s, fun t => ?_⟩
  calc (L.proj t).map (L.proj s).im
      = (L.proj t).map ((L.proj s).map X.full) := by rw [im_proj]
    _ = (Sheet.Arr.comp (L.proj t) (L.proj s)).map X.full :=
        (Sheet.Arr.map_comp _ _ _).symm
    _ = (Sheet.Arr.comp (L.proj s) (L.proj t)).map X.full := by
        rw [proj_comm]
    _ = (L.proj s).map ((L.proj t).map X.full) := Sheet.Arr.map_comp _ _ _
    _ ≤ (L.proj s).map X.full := by
        apply Sheet.Arr.map_mono
        have h := (L.proj t).map_le_full X.full
        rwa [tgt_proj_all] at h
    _ = (L.proj s).im := (im_proj L s).symm

private theorem stable_sup {L : Label X.End α} {U V : C.Cut}
    (h : Stable' L U) (h' : Stable' L V) : Stable' L (U ⊔ V) :=
  ⟨sup_le h.1 h'.1, fun s => by
    rw [Sheet.Arr.map_sup]; exact sup_le_sup (h.2 s) (h'.2 s)⟩

private theorem proj_idem (L : Label X.End α) (s : Set α) :
    Sheet.Arr.comp (L.proj s) (L.proj s) = L.proj s := by
  by_cases hs : MeasurableSet s
  · show ((L.event s) * (L.event s)).arr = (L.event s).arr
    rw [← L.event_inter hs hs, Set.inter_self]
  · rw [proj_nonmeas L hs]
    apply arr_ext
    · rfl
    · rfl
    · intro x; rfl

private theorem proj_apply_apply (L : Label X.End α) (s : Set α) (x : C.El) :
    (L.proj s).run ((L.proj s).run x) = (L.proj s).run x := by
  have h := congrArg (fun f : C.Arr => f.run x) (proj_idem L s)
  exact h

private theorem mem_cut {L : Label X.End α} {s : Set α} {x : C.El} :
    x ∈ (L.proj s).im ↔ (L.proj s).run x = x := by
  constructor
  · intro hx
    obtain ⟨y, _, rfl⟩ := Sheet.Arr.mem_im.mp hx
    exact proj_apply_apply L s y
  · intro h
    apply Sheet.Arr.mem_im.mpr
    refine ⟨x, ?_, h⟩
    rw [src_proj_all]
    have hmem := apply_mem_full (L.proj s) x
    rw [tgt_proj_all] at hmem
    rwa [h] at hmem

private theorem proj_mem (L : Label X.End α) (s : Set α) (x : C.El) :
    (L.proj s).run x ∈ (L.proj s).im :=
  Sheet.Arr.apply_mem_im _ x

private theorem proj_compl (L : Label X.End α) {s : Set α}
    (hs : MeasurableSet s) :
    L.proj sᶜ = Sheet.Ob.id X - L.proj s :=
  congrArg Sheet.Ob.Hom.arr (L.event_compl hs)

private theorem proj_compl_apply (L : Label X.End α) {s : Set α}
    (hs : MeasurableSet s) (x : C.El) :
    (L.proj sᶜ).run x = (Sheet.Ob.id X).run x - (L.proj s).run x := by
  rw [proj_compl L hs]
  exact Sheet.Arr.sub_apply
    ((⟨rfl, rfl⟩ : Sheet.Arr.On (Sheet.Ob.id X) X X).par (on_proj_all L s)) x

private theorem ker_proj (L : Label X.End α) {s : Set α}
    (hs : MeasurableSet s) : (L.proj s).ker = (L.proj sᶜ).im := by
  apply le_antisymm
  · intro x hx
    obtain ⟨hxfull, hx0⟩ := Sheet.Arr.mem_ker.mp hx
    rw [src_proj_all] at hxfull
    apply mem_cut.mpr
    rw [proj_compl_apply L hs, Sheet.Ob.id_apply hxfull, hx0, sub_zero]
  · intro x hx
    have hfix : (L.proj sᶜ).run x = x := mem_cut.mp hx
    have hxfull : x ∈ X.full := cut_le_full L sᶜ hx
    apply Sheet.Arr.mem_ker.mpr
    refine ⟨by rw [src_proj_all]; exact hxfull, ?_⟩
    have h := proj_compl_apply L hs.compl x
    rw [compl_compl, Sheet.Ob.id_apply hxfull, hfix, sub_self] at h
    exact h

private theorem cut_disjoint_compl (L : Label X.End α) {s : Set α}
    (hs : MeasurableSet s) : Disjoint (L.proj s).im (L.proj sᶜ).im := by
  intro a ha hb x hx
  have h1 : (L.proj s).run x = x := mem_cut.mp (ha hx)
  have h2 : (L.proj sᶜ).run x = x := mem_cut.mp (hb hx)
  have hxfull : x ∈ X.full := cut_le_full L s (ha hx)
  rw [proj_compl_apply L hs, Sheet.Ob.id_apply hxfull, h1, sub_self] at h2
  exact Sheet.Cut.mem_bot.mpr h2.symm

private theorem cut_sup_compl (L : Label X.End α) {s : Set α}
    (hs : MeasurableSet s) : (L.proj s).im ⊔ (L.proj sᶜ).im = X.full := by
  apply le_antisymm (sup_le (cut_le_full L s) (cut_le_full L sᶜ))
  intro x hx
  have hsum : (L.proj s).run x + (L.proj sᶜ).run x = x := by
    rw [proj_compl_apply L hs, Sheet.Ob.id_apply hx]
    abel
  rw [← hsum]
  exact Sheet.Cut.add_mem_sup (proj_mem L s x) (proj_mem L sᶜ x)

private theorem map_proj_of_stable {L : Label X.End α} {U : C.Cut}
    (hU : Stable' L U) (s : Set α) :
    (L.proj s).map U = U ⊓ (L.proj s).im := by
  apply le_antisymm (le_inf (hU.2 s) (Sheet.Arr.map_le_im _ _))
  intro x hx
  exact Sheet.Arr.mem_map.mpr ⟨x, hx.1, mem_cut.mp hx.2⟩

private theorem proj_map_cut (L : Label X.End α) (s t : Set α) :
    (L.proj s).map (L.proj t).im = (L.proj t).im ⊓ (L.proj s).im :=
  map_proj_of_stable (stable_cut L t) s

private theorem proj_inter (L : Label X.End α) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.proj (s ∩ t) = Sheet.Arr.comp (L.proj s) (L.proj t) := by
  show (L.event (s ∩ t)).arr = ((L.event s) * (L.event t)).arr
  rw [L.event_inter hs ht]

private theorem cut_inter (L : Label X.End α) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (L.proj (s ∩ t)).im = (L.proj s).im ⊓ (L.proj t).im := by
  rw [proj_inter L hs ht, Sheet.Arr.im_comp, proj_map_cut, inf_comm]

private theorem stable_split {L : Label X.End α} {U : C.Cut}
    (hU : Stable' L U) {s : Set α} (hs : MeasurableSet s) :
    U ⊓ (L.proj s).im ⊔ U ⊓ (L.proj sᶜ).im = U := by
  apply le_antisymm (sup_le inf_le_left inf_le_left)
  intro x hx
  have hxfull : x ∈ X.full := hU.1 hx
  have h1U : (L.proj s).run x ∈ U :=
    hU.2 s ((L.proj s).mem_map_of_mem hx)
  have h2 : (L.proj sᶜ).run x = x - (L.proj s).run x := by
    rw [proj_compl_apply L hs, Sheet.Ob.id_apply hxfull]
  have h2U : (L.proj sᶜ).run x ∈ U := h2 ▸ U.sub_mem hx h1U
  have hsum : (L.proj s).run x + (L.proj sᶜ).run x = x := by
    rw [h2]; abel
  rw [← hsum]
  exact Sheet.Cut.add_mem_sup ⟨h1U, proj_mem L s x⟩ ⟨h2U, proj_mem L sᶜ x⟩

private theorem sup_inf_cut {L : Label X.End α} {U V : C.Cut}
    (h : Stable' L U) (k : Stable' L V) (s : Set α) :
    (U ⊔ V) ⊓ (L.proj s).im =
      U ⊓ (L.proj s).im ⊔ V ⊓ (L.proj s).im := by
  rw [← map_proj_of_stable h, ← map_proj_of_stable k,
    ← map_proj_of_stable (stable_sup h k), Sheet.Arr.map_sup]

private theorem mkStable {L : Label X.End α} {U : C.Cut}
    (hle : U ≤ X.full)
    (h : ∀ s, MeasurableSet s → (L.proj s).map U ≤ U) : Stable' L U :=
  ⟨hle, fun s => by
    by_cases hs : MeasurableSet s
    · exact h s hs
    · rw [proj_nonmeas L hs, Sheet.Arr.map_le_iff]
      intro x _
      show (0 : C.El) ∈ U
      exact U.sg.zero_mem⟩

private theorem stable_iff_split {L : Label X.End α} {U : C.Cut}
    (hle : U ≤ X.full) :
    Stable' L U ↔
      ∀ s, MeasurableSet s →
        U ⊓ (L.proj s).im ⊔ U ⊓ (L.proj sᶜ).im = U := by
  constructor
  · intro h s hs; exact stable_split h hs
  · intro h
    apply mkStable hle
    intro s hs
    rw [Sheet.Arr.map_le_iff]
    intro x hx
    have hx' : x ∈ U ⊓ (L.proj s).im ⊔ U ⊓ (L.proj sᶜ).im := by
      rw [h s hs]; exact hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Sheet.Cut.mem_sup.mp hx'
    rw [map_add]
    have hpa : (L.proj s).run a = a := mem_cut.mp ha.2
    have hpb : (L.proj s).run b = 0 := by
      have hfix : (L.proj sᶜ).run b = b := mem_cut.mp hb.2
      have hbfull : b ∈ X.full := hle hb.1
      have hcompl := proj_compl_apply L hs b
      rw [Sheet.Ob.id_apply hbfull, hfix] at hcompl
      exact (sub_eq_self.mp hcompl.symm)
    rw [hpa, hpb, add_zero]
    exact ha.1

private theorem intertwines_id (L : Label X.End α) :
    L.Intertwines L (Sheet.Ob.id X) :=
  ⟨⟨rfl, rfl⟩, fun s => by
    rw [Sheet.Arr.id_comp (tgt_proj_all L s),
      Sheet.Arr.comp_id (src_proj_all L s)]⟩

private theorem intertwines_proj_self (L : Label X.End α) (s : Set α) :
    L.Intertwines L (L.proj s) :=
  ⟨on_proj_all L s, fun t => proj_comm L s t⟩

private theorem comm_apply {L : Label X.End α} {M : Label Y.End α}
    {f : C.Arr} (h : L.Intertwines M f) (s : Set α) (x : C.El) :
    f.run ((L.proj s).run x) = (M.proj s).run (f.run x) := by
  show (Sheet.Arr.comp f (L.proj s)).run x =
    (Sheet.Arr.comp (M.proj s) f).run x
  rw [h.comm s]

private theorem map_stable {L : Label X.End α} {M : Label Y.End α}
    {f : C.Arr} {U : C.Cut} (h : L.Intertwines M f) (hU : Stable' L U) :
    Stable' M (f.map U) :=
  ⟨by have hle := f.map_le_full U; rwa [h.on.tgt] at hle, fun s => by
    calc (M.proj s).map (f.map U)
        = (Sheet.Arr.comp (M.proj s) f).map U :=
          (Sheet.Arr.map_comp _ _ _).symm
      _ = (Sheet.Arr.comp f (L.proj s)).map U := by rw [← h.comm s]
      _ = f.map ((L.proj s).map U) := Sheet.Arr.map_comp _ _ _
      _ ≤ f.map U := Sheet.Arr.map_mono _ (hU.2 s)⟩

private theorem map_cut_le {L : Label X.End α} {M : Label Y.End α}
    {f : C.Arr} (h : L.Intertwines M f) (s : Set α) :
    f.map (L.proj s).im ≤ (M.proj s).im := by
  calc f.map (L.proj s).im
      = f.map ((L.proj s).map X.full) := by rw [im_proj]
    _ = (Sheet.Arr.comp f (L.proj s)).map X.full :=
        (Sheet.Arr.map_comp _ _ _).symm
    _ = (Sheet.Arr.comp (M.proj s) f).map X.full := by rw [h.comm s]
    _ = (M.proj s).map (f.map X.full) := Sheet.Arr.map_comp _ _ _
    _ ≤ (M.proj s).map Y.full := by
        apply Sheet.Arr.map_mono
        have hle := f.map_le_full X.full
        rwa [h.on.tgt] at hle
    _ = (M.proj s).im := (im_proj M s).symm

private theorem mkIntertwines {L : Label X.End α} {M : Label Y.End α}
    {f : C.Arr} (hf : Sheet.Arr.On f X Y)
    (h : ∀ s, MeasurableSet s →
      Sheet.Arr.comp f (L.proj s) = Sheet.Arr.comp (M.proj s) f) :
    L.Intertwines M f :=
  ⟨hf, fun s => by
    by_cases hs : MeasurableSet s
    · exact h s hs
    · rw [proj_nonmeas _ hs, proj_nonmeas _ hs]
      apply arr_ext
      · show (0 : X.End).arr.src = f.src
        rw [(0 : X.End).on.src, hf.src]
      · show f.tgt = (0 : Y.End).arr.tgt
        rw [hf.tgt, (0 : Y.End).on.tgt]
      · intro x
        show f.run 0 = 0
        exact map_zero _⟩

private theorem intertwines_andThen {L : Label X.End α}
    {M : Label Y.End α} {N : Label Z.End α} {f g : C.Arr}
    (h : L.Intertwines M f) (k : M.Intertwines N g) :
    L.Intertwines N (Sheet.Arr.comp g f) :=
  ⟨k.on.comp h.on, fun s => by
    calc Sheet.Arr.comp (Sheet.Arr.comp g f) (L.proj s)
        = Sheet.Arr.comp g (Sheet.Arr.comp f (L.proj s)) :=
          Sheet.Arr.comp_assoc _ _ _
      _ = Sheet.Arr.comp g (Sheet.Arr.comp (M.proj s) f) := by
          rw [h.comm s]
      _ = Sheet.Arr.comp (Sheet.Arr.comp g (M.proj s)) f :=
          (Sheet.Arr.comp_assoc _ _ _).symm
      _ = Sheet.Arr.comp (Sheet.Arr.comp (N.proj s) g) f := by
          rw [k.comm s]
      _ = Sheet.Arr.comp (N.proj s) (Sheet.Arr.comp g f) :=
          Sheet.Arr.comp_assoc _ _ _⟩

private theorem map_inf_cut {L : Label X.End α} {M : Label Y.End α}
    {f : C.Arr} {U : C.Cut} (h : L.Intertwines M f) (hU : Stable' L U)
    (s : Set α) :
    f.map (U ⊓ (L.proj s).im) = f.map U ⊓ (M.proj s).im := by
  rw [← map_proj_of_stable hU, ← map_proj_of_stable (map_stable h hU),
    ← Sheet.Arr.map_comp, ← Sheet.Arr.map_comp, h.comm s]

private theorem map_cut {L : Label X.End α} {M : Label Y.End α}
    {f : C.Arr} (h : L.Intertwines M f) (s : Set α) :
    f.map (L.proj s).im = f.im ⊓ (M.proj s).im := by
  have him : f.im = f.map X.full := by
    show f.map f.src.full = f.map X.full
    rw [h.on.src]
  rw [him, ← map_inf_cut h (stable_full L) s,
    inf_of_le_right (cut_le_full L s)]

private theorem comap_cut {L : Label X.End α} {M : Label Y.End α}
    {f : C.Arr} (h : L.Intertwines M f) (s : Set α) :
    f.comap (M.proj s).im = (L.proj s).im ⊔ f.ker := by
  have e : f.map (L.proj s).im = f.map (f.comap (M.proj s).im) := by
    rw [map_cut h, Sheet.Arr.map_comap]
  apply le_antisymm
  · intro x hx
    have hx' : x ∈ f.comap (f.map (L.proj s).im) := by
      rw [e]
      exact ⟨hx.1, x, hx, rfl⟩
    rw [Sheet.Arr.comap_map, sup_comm, h.on.src,
      inf_of_le_left (cut_le_full L s)] at hx'
    exact hx'
  · refine sup_le ((Sheet.Arr.map_le_iff_le_comap ?_).mp (map_cut_le h s))
      (Sheet.Arr.comap_mono f bot_le)
    rw [h.on.src]; exact cut_le_full L s

private theorem comap_cut_mono {L : Label X.End α} {M : Label Y.End α}
    {f : C.Arr} (h : L.Intertwines M f) (m : f.Mono) (s : Set α) :
    f.comap (M.proj s).im = (L.proj s).im := by
  rw [comap_cut h, show f.ker = ⊥ from m, sup_bot_eq]

private theorem map_cut_epi {L : Label X.End α} {M : Label Y.End α}
    {f : C.Arr} (h : L.Intertwines M f) (e : f.Epi) (s : Set α) :
    f.map (L.proj s).im = (M.proj s).im := by
  rw [map_cut h]
  apply inf_eq_right.mpr
  have he : f.im = Y.full := by
    have h1 : f.im = f.tgt.full := e
    rwa [h.on.tgt] at h1
  rw [he]; exact cut_le_full M s

private theorem of_map_cut_le {L : Label X.End α} {M : Label Y.End α}
    {f : C.Arr} (hf : Sheet.Arr.On f X Y)
    (h : ∀ s, MeasurableSet s → f.map (L.proj s).im ≤ (M.proj s).im) :
    L.Intertwines M f := by
  apply mkIntertwines hf
  intro s hs
  apply arr_ext
  · rw [Sheet.Arr.src_comp, Sheet.Arr.src_comp, src_proj_all, hf.src]
  · rw [Sheet.Arr.tgt_comp, Sheet.Arr.tgt_comp, tgt_proj_all, hf.tgt]
  · intro x
    show f.run ((L.proj s).run x) = (M.proj s).run (f.run x)
    set a := (L.proj s).run x with ha
    set b := (L.proj sᶜ).run x with hb
    have hfa : f.run a ∈ (M.proj s).im :=
      h s hs (f.mem_map_of_mem (proj_mem L s x))
    have hfb : f.run b ∈ (M.proj sᶜ).im :=
      h sᶜ hs.compl (f.mem_map_of_mem (proj_mem L sᶜ x))
    have hfixa : (M.proj s).run (f.run a) = f.run a := mem_cut.mp hfa
    have hfixb : (M.proj sᶜ).run (f.run b) = f.run b := mem_cut.mp hfb
    have hfbzero : (M.proj s).run (f.run b) = 0 := by
      have hfull : f.run b ∈ Y.full := by
        have hmem := apply_mem_full f b
        rwa [hf.tgt] at hmem
      have hcompl := proj_compl_apply M hs (f.run b)
      rw [Sheet.Ob.id_apply hfull, hfixb] at hcompl
      exact sub_eq_self.mp hcompl.symm
    have hsum : a + b = (Sheet.Ob.id X).run x := by
      rw [hb, proj_compl_apply L hs]
      abel
    have hfx : f.run x = f.run a + f.run b := by
      have h1 : f.run ((Sheet.Ob.id X).run x) = f.run x :=
        Sheet.Arr.apply_id hf.src x
      rw [← hsum, map_add] at h1
      exact h1.symm
    rw [hfx, map_add, hfixa, hfbzero, add_zero]

private theorem commutes_iff_stable {L : Label X.End α}
    {K : Label X.End β} :
    (∀ s t, Sheet.Arr.comp (L.proj s) (K.proj t) =
        Sheet.Arr.comp (K.proj t) (L.proj s)) ↔
      ∀ t, Stable' L (K.proj t).im := by
  constructor
  · intro hc t
    refine ⟨cut_le_full K t, fun s => ?_⟩
    have h' : K.Intertwines K (L.proj s) :=
      ⟨on_proj_all L s, fun u => hc s u⟩
    exact map_cut_le h' t
  · intro h s t
    have h' : K.Intertwines K (L.proj s) :=
      of_map_cut_le (on_proj_all L s) (fun u _ => (h u).2 s)
    exact h'.comm t

private theorem intertwines_proj_of_commutes {L : Label X.End α}
    {K : Label X.End β}
    (hc : ∀ s t, Sheet.Arr.comp (L.proj s) (K.proj t) =
        Sheet.Arr.comp (K.proj t) (L.proj s)) (t : Set β) :
    L.Intertwines L (K.proj t) :=
  ⟨on_proj_all K t, fun s => (hc s t).symm⟩

private theorem intertwines_map_label {L : Label X.End α}
    {M : Label Y.End α} {f : C.Arr} {k : α → β}
    (h : L.Intertwines M f) (hk : Measurable k) :
    (L.map k).Intertwines (M.map k) f :=
  mkIntertwines h.on fun s hs => by
    rw [proj_map L hk hs, proj_map M hk hs]
    exact h.comm _

end E7Aux

theorem E7ProbeMain : (((∀ {C : Conjectures.Bsd.SeedC03.Sheet} [C.Length] [C.Ranked] [C.Tensor] {X Y Z : C.Ob} {α β : Type} [MeasurableSpace α] [MeasurableSpace β], (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α) (s : Set α) (x : C.El), x ∈ (L.proj s).im ↔ (L.proj s).run x = x) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α) (s : Set α) (x : C.El), (L.proj s).run x ∈ (L.proj s).im) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α) {s : Set α}, MeasurableSet s → (L.proj s).ker = (L.proj sᶜ).im) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α) {s : Set α}, MeasurableSet s → Disjoint (L.proj s).im (L.proj sᶜ).im) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α) {s : Set α}, MeasurableSet s → (L.proj s).im ⊔ (L.proj sᶜ).im = X.full) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α) (s t : Set α), (L.proj s).map (L.proj t).im = (L.proj t).im ⊓ (L.proj s).im) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α) {s t : Set α}, MeasurableSet s → MeasurableSet t → (L.proj (s ∩ t)).im = (L.proj s).im ⊓ (L.proj t).im) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {U : C.Cut}, (U ≤ X.full ∧ ∀ t, (L.proj t).map U ≤ U) → ∀ s, (L.proj s).map U = U ⊓ (L.proj s).im) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {U : C.Cut}, (U ≤ X.full ∧ ∀ t, (L.proj t).map U ≤ U) → ∀ {s : Set α}, MeasurableSet s → U ⊓ (L.proj s).im ⊔ U ⊓ (L.proj sᶜ).im = U) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {U V : C.Cut}, (U ≤ X.full ∧ ∀ t, (L.proj t).map U ≤ U) → (V ≤ X.full ∧ ∀ t, (L.proj t).map V ≤ V) → ∀ s, (U ⊔ V) ⊓ (L.proj s).im = U ⊓ (L.proj s).im ⊔ V ⊓ (L.proj s).im) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {U : C.Cut}, U ≤ X.full → (∀ s, MeasurableSet s → (L.proj s).map U ≤ U) → (U ≤ X.full ∧ ∀ t, (L.proj t).map U ≤ U)) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {U : C.Cut}, U ≤ X.full → ((U ≤ X.full ∧ ∀ t, (L.proj t).map U ≤ U) ↔ ∀ s, MeasurableSet s → U ⊓ (L.proj s).im ⊔ U ⊓ (L.proj sᶜ).im = U)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α), L.Intertwines L (Conjectures.Bsd.SeedC03.Sheet.Ob.id X)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α) (s : Set α), L.Intertwines L (L.proj s)) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {N : Conjectures.Bsd.RadcomMegaC07C08.Label Z.End α} {f g : C.Arr}, L.Intertwines M f → M.Intertwines N g → L.Intertwines N (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {f : C.Arr} {U : C.Cut}, L.Intertwines M f → (U ≤ X.full ∧ ∀ t, (L.proj t).map U ≤ U) → ∀ s, f.map (U ⊓ (L.proj s).im) = f.map U ⊓ (M.proj s).im) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {f : C.Arr}, L.Intertwines M f → ∀ s, f.map (L.proj s).im = f.im ⊓ (M.proj s).im) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {f : C.Arr}, L.Intertwines M f → ∀ s, f.comap (M.proj s).im = (L.proj s).im ⊔ f.ker) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {f : C.Arr}, L.Intertwines M f → f.Mono → ∀ s, f.comap (M.proj s).im = (L.proj s).im) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {f : C.Arr}, L.Intertwines M f → f.Epi → ∀ s, f.map (L.proj s).im = (M.proj s).im) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {f : C.Arr}, Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y → (∀ s, MeasurableSet s → f.map (L.proj s).im ≤ (M.proj s).im) → L.Intertwines M f) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {K : Conjectures.Bsd.RadcomMegaC07C08.Label X.End β}, (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) (K.proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (K.proj t) (L.proj s)) ↔ ∀ t, ((K.proj t).im ≤ X.full ∧ ∀ u, (L.proj u).map (K.proj t).im ≤ (K.proj t).im)) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {K : Conjectures.Bsd.RadcomMegaC07C08.Label X.End β}, (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) (K.proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (K.proj t) (L.proj s)) → ∀ t, L.Intertwines L (K.proj t)) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {f : C.Arr} {k : α → β}, L.Intertwines M f → Measurable k → (L.map k).Intertwines (M.map k) f)))) := by
  intro C _ _ _ X Y Z α β _ _
  refine ⟨fun L s x => E7Aux.mem_cut, E7Aux.proj_mem,
    fun L _ hs => E7Aux.ker_proj L hs,
    fun L _ hs => E7Aux.cut_disjoint_compl L hs,
    fun L _ hs => E7Aux.cut_sup_compl L hs,
    E7Aux.proj_map_cut,
    fun L _ _ hs ht => E7Aux.cut_inter L hs ht,
    fun hU s => E7Aux.map_proj_of_stable hU s,
    fun hU _ hs => E7Aux.stable_split hU hs,
    fun h k s => E7Aux.sup_inf_cut h k s,
    fun hle h => E7Aux.mkStable hle h,
    fun hle => E7Aux.stable_iff_split hle,
    E7Aux.intertwines_id, E7Aux.intertwines_proj_self,
    fun h k => E7Aux.intertwines_andThen h k,
    fun h hU s => E7Aux.map_inf_cut h hU s,
    fun h s => E7Aux.map_cut h s,
    fun h s => E7Aux.comap_cut h s,
    fun h m s => E7Aux.comap_cut_mono h m s,
    fun h e s => E7Aux.map_cut_epi h e s,
    fun hf h => E7Aux.of_map_cut_le hf h,
    E7Aux.commutes_iff_stable,
    fun hc t => E7Aux.intertwines_proj_of_commutes hc t,
    fun h hk => E7Aux.intertwines_map_label h hk⟩
