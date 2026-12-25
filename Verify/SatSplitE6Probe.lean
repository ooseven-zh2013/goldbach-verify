import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1


namespace E6Aux
open Conjectures.Bsd.RadcomMegaC07C08 Conjectures.Bsd.SeedC03

variable {C : Sheet} [C.Length] [C.Ranked] [C.Tensor]
  {X Y Z : C.Ob} {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

def Stable' (L : Label X.End α) (U : C.Cut) : Prop :=
  U ≤ X.full ∧ ∀ s, (L.proj s).map U ≤ U

private theorem hom_ext {f g : X.End} (h : f.arr = g.arr) : f = g := by
  cases f; cases g; cases h; rfl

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

private theorem ext_proj {L M : Label X.End α}
    (h : ∀ s, MeasurableSet s → L.proj s = M.proj s) : L = M :=
  Label.ext fun s hs => hom_ext (h s hs)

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

private theorem stable_bot (L : Label X.End α) : Stable' L ⊥ :=
  ⟨bot_le, fun s => by rw [Sheet.Arr.map_bot]⟩

private theorem stable_full (L : Label X.End α) : Stable' L X.full :=
  ⟨le_rfl, fun s => by
    have h := (L.proj s).map_le_full X.full
    rwa [tgt_proj_all] at h⟩

private theorem stable_cut (L : Label X.End α) (s : Set α) :
    Stable' L (L.proj s).im := by
  refine ⟨?_, fun t => ?_⟩
  · rw [im_proj]
    have h := (L.proj s).map_le_full X.full
    rwa [tgt_proj_all] at h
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

private theorem stable_inf {L : Label X.End α} {U V : C.Cut}
    (h : Stable' L U) (h' : Stable' L V) : Stable' L (U ⊓ V) :=
  ⟨inf_le_left.trans h.1, fun s => le_inf
    ((Sheet.Arr.map_mono _ inf_le_left).trans (h.2 s))
    ((Sheet.Arr.map_mono _ inf_le_right).trans (h'.2 s))⟩

private theorem stable_sup {L : Label X.End α} {U V : C.Cut}
    (h : Stable' L U) (h' : Stable' L V) : Stable' L (U ⊔ V) :=
  ⟨sup_le h.1 h'.1, fun s => by
    rw [Sheet.Arr.map_sup]; exact sup_le_sup (h.2 s) (h'.2 s)⟩

private theorem stable_apply_mem {L : Label X.End α} {U : C.Cut}
    (h : Stable' L U) (s : Set α) {x : C.El} (hx : x ∈ U) :
    (L.proj s).run x ∈ U :=
  h.2 s ((L.proj s).mem_map_of_mem hx)

private theorem stable_map_label {L : Label X.End α} {U : C.Cut}
    {k : α → β} (hk : Measurable k) (h : Stable' L U) :
    Stable' (L.map k) U :=
  ⟨h.1, fun s => by
    by_cases hs : MeasurableSet s
    · rw [proj_map L hk hs]; exact h.2 _
    · rw [proj_nonmeas _ hs, Sheet.Arr.map_le_iff]
      intro x _
      show (0 : C.El) ∈ U
      exact U.sg.zero_mem⟩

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

private theorem comap_stable {L : Label X.End α} {M : Label Y.End α}
    {f : C.Arr} {U : C.Cut} (h : L.Intertwines M f) (hU : Stable' M U) :
    Stable' L (f.comap U) :=
  ⟨by have hle := f.comap_le_full U; rwa [h.on.src] at hle, fun s => by
    rw [Sheet.Arr.map_le_iff]
    intro x hx
    rw [Sheet.Arr.mem_comap] at hx ⊢
    refine ⟨?_, ?_⟩
    · rw [h.on.src]
      have hmem := apply_mem_full (L.proj s) x
      rwa [tgt_proj_all] at hmem
    · rw [comm_apply h s x]
      exact stable_apply_mem hU s hx.2⟩

private theorem stable_ker {L : Label X.End α} {M : Label Y.End α}
    {f : C.Arr} (h : L.Intertwines M f) : Stable' L f.ker :=
  comap_stable h (stable_bot M)

private theorem stable_im {L : Label X.End α} {M : Label Y.End α}
    {f : C.Arr} (h : L.Intertwines M f) : Stable' M f.im := by
  have hst := map_stable h (stable_full L)
  have him : f.im = f.map X.full := by
    show f.map f.src.full = f.map X.full
    rw [h.on.src]
  rwa [him]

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

private theorem cancel_mono {L : Label X.End α} {M : Label Y.End α}
    {N : Label Z.End α} {f g : C.Arr} (k : M.Intertwines N g)
    (m : g.Mono) (hf : Sheet.Arr.On f X Y)
    (h : L.Intertwines N (Sheet.Arr.comp g f)) : L.Intertwines M f :=
  ⟨hf, fun s => m.cancel
    (show f.tgt = g.src by rw [hf.tgt, k.on.src])
    (show (M.proj s).tgt = g.src by rw [tgt_proj_all, k.on.src])
    (calc Sheet.Arr.comp g (Sheet.Arr.comp f (L.proj s))
        = Sheet.Arr.comp (Sheet.Arr.comp g f) (L.proj s) :=
          (Sheet.Arr.comp_assoc _ _ _).symm
      _ = Sheet.Arr.comp (N.proj s) (Sheet.Arr.comp g f) := h.comm s
      _ = Sheet.Arr.comp (Sheet.Arr.comp (N.proj s) g) f :=
          (Sheet.Arr.comp_assoc _ _ _).symm
      _ = Sheet.Arr.comp (Sheet.Arr.comp g (M.proj s)) f := by
          rw [k.comm s]
      _ = Sheet.Arr.comp g (Sheet.Arr.comp (M.proj s) f) :=
          Sheet.Arr.comp_assoc _ _ _)⟩

private theorem cancel_epi {L : Label X.End α} {M : Label Y.End α}
    {N : Label Z.End α} {f g : C.Arr} (h : L.Intertwines M f)
    (e : f.Epi) (hg : Sheet.Arr.On g Y Z)
    (k : L.Intertwines N (Sheet.Arr.comp g f)) : M.Intertwines N g :=
  ⟨hg, fun s => e.cancel
    (show f.tgt = (M.proj s).src by rw [h.on.tgt, src_proj_all])
    (show f.tgt = g.src by rw [h.on.tgt, hg.src])
    (calc Sheet.Arr.comp (Sheet.Arr.comp g (M.proj s)) f
        = Sheet.Arr.comp g (Sheet.Arr.comp (M.proj s) f) :=
          Sheet.Arr.comp_assoc _ _ _
      _ = Sheet.Arr.comp g (Sheet.Arr.comp f (L.proj s)) := by
          rw [← h.comm s]
      _ = Sheet.Arr.comp (Sheet.Arr.comp g f) (L.proj s) :=
          (Sheet.Arr.comp_assoc _ _ _).symm
      _ = Sheet.Arr.comp (N.proj s) (Sheet.Arr.comp g f) := k.comm s
      _ = Sheet.Arr.comp (Sheet.Arr.comp (N.proj s) g) f :=
          (Sheet.Arr.comp_assoc _ _ _).symm)⟩

private theorem intertwines_eq {L M : Label X.End α}
    (h : L.Intertwines M (Sheet.Ob.id X)) : L = M :=
  ext_proj fun s _ => by
    have hcomm := h.comm s
    rw [Sheet.Arr.id_comp (tgt_proj_all L s),
      Sheet.Arr.comp_id (src_proj_all M s)] at hcomm
    exact hcomm

private theorem eq_src {L L' : Label X.End α} {M : Label Y.End α}
    {f : C.Arr} (h : L.Intertwines M f) (m : f.Mono)
    (k : L'.Intertwines M f) : L = L' :=
  intertwines_eq (cancel_mono k m ⟨rfl, rfl⟩ (by
    rwa [Sheet.Arr.comp_id h.on.src]))

private theorem eq_tgt {L : Label X.End α} {M M' : Label Y.End α}
    {f : C.Arr} (h : L.Intertwines M f) (e : f.Epi)
    (k : L.Intertwines M' f) : M = M' :=
  intertwines_eq (cancel_epi h e ⟨rfl, rfl⟩ (by
    rwa [Sheet.Arr.id_comp k.on.tgt]))

end E6Aux

theorem E6ProbeMain : (((∀ {C : Conjectures.Bsd.SeedC03.Sheet} [C.Length] [C.Ranked] [C.Tensor] {X Y Z : C.Ob} {α β : Type} [MeasurableSpace α] [MeasurableSpace β], (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α), ((⊥ : C.Cut) ≤ X.full ∧ ∀ t, (L.proj t).map (⊥ : C.Cut) ≤ (⊥ : C.Cut))) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α), (X.full ≤ X.full ∧ ∀ t, (L.proj t).map X.full ≤ X.full)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α) (s : Set α), ((L.proj s).im ≤ X.full ∧ ∀ t, (L.proj t).map (L.proj s).im ≤ (L.proj s).im)) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {U V : C.Cut}, (U ≤ X.full ∧ ∀ t, (L.proj t).map U ≤ U) → (V ≤ X.full ∧ ∀ t, (L.proj t).map V ≤ V) → ((U ⊓ V) ≤ X.full ∧ ∀ t, (L.proj t).map (U ⊓ V) ≤ (U ⊓ V))) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {U V : C.Cut}, (U ≤ X.full ∧ ∀ t, (L.proj t).map U ≤ U) → (V ≤ X.full ∧ ∀ t, (L.proj t).map V ≤ V) → ((U ⊔ V) ≤ X.full ∧ ∀ t, (L.proj t).map (U ⊔ V) ≤ (U ⊔ V))) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {U : C.Cut}, (U ≤ X.full ∧ ∀ t, (L.proj t).map U ≤ U) → ∀ (s : Set α) {x : C.El}, x ∈ U → (L.proj s).run x ∈ U) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {U : C.Cut} {k : α → β}, Measurable k → (U ≤ X.full ∧ ∀ t, (L.proj t).map U ≤ U) → (U ≤ X.full ∧ ∀ t, ((L.map k).proj t).map U ≤ U)) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {f : C.Arr} {U : C.Cut}, L.Intertwines M f → (U ≤ X.full ∧ ∀ t, (L.proj t).map U ≤ U) → ((f.map U) ≤ Y.full ∧ ∀ t, (M.proj t).map (f.map U) ≤ (f.map U))) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {f : C.Arr} {U : C.Cut}, L.Intertwines M f → (U ≤ Y.full ∧ ∀ t, (M.proj t).map U ≤ U) → ((f.comap U) ≤ X.full ∧ ∀ t, (L.proj t).map (f.comap U) ≤ (f.comap U))) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {f : C.Arr}, L.Intertwines M f → (f.ker ≤ X.full ∧ ∀ t, (L.proj t).map f.ker ≤ f.ker)) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {f : C.Arr}, L.Intertwines M f → (f.im ≤ Y.full ∧ ∀ t, (M.proj t).map f.im ≤ f.im)) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {f : C.Arr}, L.Intertwines M f → ∀ s, f.map (L.proj s).im ≤ (M.proj s).im) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {f : C.Arr}, Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y → (∀ s, MeasurableSet s → Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (L.proj s) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (M.proj s) f) → L.Intertwines M f) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {f : C.Arr}, L.Intertwines M f → ∀ (s : Set α) (x : C.El), f.run ((L.proj s).run x) = (M.proj s).run (f.run x)) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {N : Conjectures.Bsd.RadcomMegaC07C08.Label Z.End α} {f g : C.Arr}, M.Intertwines N g → g.Mono → Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y → L.Intertwines N (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f) → L.Intertwines M f) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {N : Conjectures.Bsd.RadcomMegaC07C08.Label Z.End α} {f g : C.Arr}, L.Intertwines M f → f.Epi → Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y Z → L.Intertwines N (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f) → M.Intertwines N g) ∧ (∀ {L M : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α}, L.Intertwines M (Conjectures.Bsd.SeedC03.Sheet.Ob.id X) → L = M) ∧ (∀ {L L' : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {f : C.Arr}, L.Intertwines M f → f.Mono → L'.Intertwines M f → L = L') ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M M' : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {f : C.Arr}, L.Intertwines M f → f.Epi → L.Intertwines M' f → M = M')))) := by
  intro C _ _ _ X Y Z α β _ _
  refine ⟨E6Aux.stable_bot, E6Aux.stable_full, E6Aux.stable_cut,
    fun h h' => E6Aux.stable_inf h h', fun h h' => E6Aux.stable_sup h h',
    fun h s {x} hx => E6Aux.stable_apply_mem h s hx,
    fun hk h => E6Aux.stable_map_label hk h,
    fun h hU => E6Aux.map_stable h hU,
    fun h hU => E6Aux.comap_stable h hU,
    fun h => E6Aux.stable_ker h, fun h => E6Aux.stable_im h,
    fun h s => E6Aux.map_cut_le h s,
    fun hf h => E6Aux.mkIntertwines hf h,
    fun h s x => E6Aux.comm_apply h s x,
    fun k m hf h => E6Aux.cancel_mono k m hf h,
    fun h e hg k => E6Aux.cancel_epi h e hg k,
    fun h => E6Aux.intertwines_eq h,
    fun h m k => E6Aux.eq_src h m k,
    fun h e k => E6Aux.eq_tgt h e k⟩
