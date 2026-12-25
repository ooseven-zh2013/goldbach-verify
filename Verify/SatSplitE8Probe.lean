import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1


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

private theorem map_id' (L : Label X.End α) : L.map id = L :=
  Label.ext fun s hs => by
    rw [event_map L measurable_id hs]
    rfl

private theorem map_map' (L : Label X.End α) {f : α → β} {g : β → γ}
    (hg : Measurable g) (hf : Measurable f) :
    (L.map f).map g = L.map (g ∘ f) :=
  Label.ext fun s hs => by
    rw [event_map _ hg hs, event_map L hf (hg hs),
      event_map L (hg.comp hf) hs, Set.preimage_comp]

private theorem stable_fst_snd {J : Label X.End (α × β)} {U : C.Cut}
    (h : Stable' J U) : Stable' J.fst U ∧ Stable' J.snd U :=
  ⟨stable_map_any h Prod.fst, stable_map_any h Prod.snd⟩

private theorem stable_coord {J : Label X.End (∀ i, A i)} {U : C.Cut}
    (h : Stable' J U) (i : ι) :
    Stable' (J.map (fun x : ∀ i, A i => x i)) U :=
  stable_map_any h _

open scoped Classical in
private theorem event_const' (x : β) {s : Set β} (hs : MeasurableSet s) :
    (Label.const X.End x).event s = if x ∈ s then 1 else 0 := by
  unfold Label.const Label.ofEvent
  simp only []
  rw [if_pos hs]

open scoped Classical in
private theorem commutes_const' (L : Label X.End α) (x : β) :
    Commutes' L (Label.const X.End x) := by
  rw [commutes_event_iff]
  intro s t
  by_cases ht : MeasurableSet t
  · rw [event_const' x ht]
    split
    · exact Commute.one_right _
    · exact Commute.zero_right _
  · rw [(Label.const X.End x).event_nonmeas ht]
    exact Commute.zero_right _

open scoped Classical in
private theorem proj_const' (Z : C.Ob) (x : α) {s : Set α}
    (hs : MeasurableSet s) :
    (Label.const Z.End x).proj s =
      if x ∈ s then Sheet.Ob.id Z else (0 : Z.End).arr := by
  show ((Label.const Z.End x).event s).arr = _
  rw [event_const' x hs]
  split
  · exact Sheet.Ob.Hom.arr_one
  · rfl

open scoped Classical in
private theorem intertwines_const' {f : C.Arr} (hf : Sheet.Arr.On f X Y)
    (x : α) :
    (Label.const X.End x).Intertwines (Label.const Y.End x) f := by
  refine ⟨hf, fun s => ?_⟩
  by_cases hs : MeasurableSet s
  · rw [proj_const' X x hs, proj_const' Y x hs]
    split
    · rw [Sheet.Arr.comp_id hf.src, Sheet.Arr.id_comp hf.tgt]
    · apply arr_ext
      · show (0 : X.End).arr.src = f.src
        rw [(0 : X.End).on.src, hf.src]
      · show f.tgt = (0 : Y.End).arr.tgt
        rw [hf.tgt, (0 : Y.End).on.tgt]
      · intro y
        show f.run 0 = 0
        exact map_zero _
  · rw [proj_nonmeas _ hs, proj_nonmeas _ hs]
    apply arr_ext
    · show (0 : X.End).arr.src = f.src
      rw [(0 : X.End).on.src, hf.src]
    · show f.tgt = (0 : Y.End).arr.tgt
      rw [hf.tgt, (0 : Y.End).on.tgt]
    · intro y
      show f.run 0 = 0
      exact map_zero _

private theorem inv_eq_of_pair {f g : C.Arr} (hf : Sheet.Arr.On f X Y)
    (hg : Sheet.Arr.On g Y X)
    (hgf : Sheet.Arr.comp g f = Sheet.Ob.id X)
    (hfg : Sheet.Arr.comp f g = Sheet.Ob.id Y) : f.inv = g := by
  have hg' : Sheet.Arr.On g (Sheet.Ob.id f.tgt).src f.src :=
    ⟨by show g.src = f.tgt; rw [hg.src, hf.tgt],
     by show g.tgt = f.src; rw [hg.tgt, hf.src]⟩
  have hfg' : Sheet.Arr.comp f g = Sheet.Ob.id f.tgt := by
    rw [hf.tgt]; exact hfg
  have hex : ∃ h, (Sheet.Arr.On h (Sheet.Ob.id f.tgt).src f.src ∧
        Sheet.Arr.comp f h = Sheet.Ob.id f.tgt) ∧
      ∀ h', Sheet.Arr.On h' (Sheet.Ob.id f.tgt).src f.src →
        Sheet.Arr.comp f h' = Sheet.Ob.id f.tgt → h' = h :=
    ⟨g, ⟨hg', hfg'⟩, fun h' hon hcomp => by
      have hon' : Sheet.Arr.On h' Y X :=
        ⟨by have h1 := hon.src; show h'.src = Y; rw [h1]; exact hf.tgt,
         by have h2 := hon.tgt; show h'.tgt = X; rw [h2]; exact hf.src⟩
      have hcomp' : Sheet.Arr.comp f h' = Sheet.Ob.id Y := by
        rw [hf.tgt] at hcomp; exact hcomp
      exact (inv_unique (f := f) (g := g) (g' := h') hg hon' hgf hcomp').symm⟩
  unfold Sheet.Arr.inv Sheet.Arr.into Sheet.Arr.pick
  split with hpos
  · exact (hpos.choose_spec.2 g hg' hfg').symm
  · exact absurd hex hpos

private theorem intertwines_inv_actual {L : Label X.End α}
    {M : Label Y.End α} {f g : C.Arr} (h : L.Intertwines M f)
    (hg : Sheet.Arr.On g Y X)
    (hgf : Sheet.Arr.comp g f = Sheet.Ob.id X)
    (hfg : Sheet.Arr.comp f g = Sheet.Ob.id Y) :
    M.Intertwines L f.inv := by
  rw [inv_eq_of_pair h.on hg hgf hfg]
  exact intertwines_inv h hg hgf hfg

private theorem iso_of_pair_inv_inv {f g : C.Arr}
    (hf : Sheet.Arr.On f X Y) (hg : Sheet.Arr.On g Y X)
    (hgf : Sheet.Arr.comp g f = Sheet.Ob.id X)
    (hfg : Sheet.Arr.comp f g = Sheet.Ob.id Y) :
    f.Iso ∧ g.Iso ∧ f.inv.inv = f := by
  have hinv : f.inv = g := inv_eq_of_pair hf hg hgf hfg
  refine ⟨iso_mono_epi hf hg hgf hfg, iso_mono_epi hg hf hfg hgf, ?_⟩
  have hf' : Sheet.Arr.On f.inv Y X := by
    rw [hinv]; exact hg
  have h1 : Sheet.Arr.comp f f.inv = Sheet.Ob.id Y := by
    rw [hinv]; exact hfg
  have h2 : Sheet.Arr.comp f.inv f = Sheet.Ob.id X := by
    rw [hinv]; exact hgf
  exact inv_eq_of_pair hf' hf h1 h2

end E8Aux

theorem E8ProbeMain : (((∀ {C : Conjectures.Bsd.SeedC03.Sheet} [C.Length] [C.Ranked] [C.Tensor] {X Y : C.Ob} {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {ι : Type} {A : ι → Type} [∀ i, MeasurableSpace (A i)], (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {K : Conjectures.Bsd.RadcomMegaC07C08.Label X.End β}, (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) (K.proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (K.proj t) (L.proj s)) → (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp (K.proj s) (L.proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj t) (K.proj s))) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {K : Conjectures.Bsd.RadcomMegaC07C08.Label X.End β}, (∀ s t, MeasurableSet s → MeasurableSet t → Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) (K.proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (K.proj t) (L.proj s)) → (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) (K.proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (K.proj t) (L.proj s))) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {K : Conjectures.Bsd.RadcomMegaC07C08.Label X.End β}, (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) (K.proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (K.proj t) (L.proj s)) → ∀ (f : α → γ), (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((L.map f).proj s) (K.proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (K.proj t) ((L.map f).proj s))) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {K : Conjectures.Bsd.RadcomMegaC07C08.Label X.End β}, (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) (K.proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (K.proj t) (L.proj s)) → ∀ (g : β → γ), (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) ((K.map g).proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((K.map g).proj t) (L.proj s))) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {K : Conjectures.Bsd.RadcomMegaC07C08.Label X.End β}, (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) (K.proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (K.proj t) (L.proj s)) → ∀ (f : α → γ) (g : β → γ), (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((L.map f).proj s) ((K.map g).proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((K.map g).proj t) ((L.map f).proj s))) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {K : Conjectures.Bsd.RadcomMegaC07C08.Label X.End β}, (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) (K.proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (K.proj t) (L.proj s)) ↔ ∀ s t, Commute (L.event s) (K.event t)) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {U : C.Cut}, (U ≤ X.full ∧ ∀ t, (L.proj t).map U ≤ U) → ∀ (k : α → β), (U ≤ X.full ∧ ∀ t, ((L.map k).proj t).map U ≤ U)) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {f g : C.Arr}, L.Intertwines M f → Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f = Conjectures.Bsd.SeedC03.Sheet.Ob.id X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp f g = Conjectures.Bsd.SeedC03.Sheet.Ob.id Y → M.Intertwines L g) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {f g : C.Arr}, Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y → Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f = Conjectures.Bsd.SeedC03.Sheet.Ob.id X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp f g = Conjectures.Bsd.SeedC03.Sheet.Ob.id Y → (L.Intertwines M f ↔ M.Intertwines L g)) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {f g : C.Arr}, L.Intertwines M f → Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp f g = Conjectures.Bsd.SeedC03.Sheet.Ob.id Y → ∀ s, M.proj s = Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) g)) ∧ (∀ {f g g' : C.Arr}, Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y X → Conjectures.Bsd.SeedC03.Sheet.Arr.On g' Y X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f = Conjectures.Bsd.SeedC03.Sheet.Ob.id X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp f g' = Conjectures.Bsd.SeedC03.Sheet.Ob.id Y → g = g') ∧ (∀ {f g : C.Arr}, Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y → Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f = Conjectures.Bsd.SeedC03.Sheet.Ob.id X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp f g = Conjectures.Bsd.SeedC03.Sheet.Ob.id Y → f.Mono ∧ f.Epi) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α), L.map id = L) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α) {f : α → β} {g : β → γ}, Measurable g → Measurable f → (L.map f).map g = L.map (g ∘ f)) ∧ (∀ {J : Conjectures.Bsd.RadcomMegaC07C08.Label X.End (α × β)} {U : C.Cut}, (U ≤ X.full ∧ ∀ t, (J.proj t).map U ≤ U) → (U ≤ X.full ∧ ∀ t, (J.fst.proj t).map U ≤ U) ∧ (U ≤ X.full ∧ ∀ t, (J.snd.proj t).map U ≤ U)) ∧ (∀ {J : Conjectures.Bsd.RadcomMegaC07C08.Label X.End (∀ i, A i)} {U : C.Cut}, (U ≤ X.full ∧ ∀ t, (J.proj t).map U ≤ U) → ∀ i, (U ≤ X.full ∧ ∀ t, ((J.map (fun x : ∀ i, A i => x i)).proj t).map U ≤ U)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α) (x : β), (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) ((Conjectures.Bsd.RadcomMegaC07C08.Label.const X.End x).proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((Conjectures.Bsd.RadcomMegaC07C08.Label.const X.End x).proj t) (L.proj s))) ∧ (∀ {f : C.Arr}, Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y → ∀ (x : α), (Conjectures.Bsd.RadcomMegaC07C08.Label.const X.End x).Intertwines (Conjectures.Bsd.RadcomMegaC07C08.Label.const Y.End x) f) ∧ (∀ {f g : C.Arr}, Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y → Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f = Conjectures.Bsd.SeedC03.Sheet.Ob.id X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp f g = Conjectures.Bsd.SeedC03.Sheet.Ob.id Y → f.inv = g) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {f g : C.Arr}, L.Intertwines M f → Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f = Conjectures.Bsd.SeedC03.Sheet.Ob.id X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp f g = Conjectures.Bsd.SeedC03.Sheet.Ob.id Y → M.Intertwines L f.inv) ∧ (∀ {f g : C.Arr}, Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y → Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f = Conjectures.Bsd.SeedC03.Sheet.Ob.id X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp f g = Conjectures.Bsd.SeedC03.Sheet.Ob.id Y → f.Iso ∧ g.Iso ∧ f.inv.inv = f)))) := by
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
    E8Aux.map_id',
    fun L _ _ hg hf => E8Aux.map_map' L hg hf,
    fun h => E8Aux.stable_fst_snd h,
    fun h i => E8Aux.stable_coord h i,
    E8Aux.commutes_const',
    fun hf x => E8Aux.intertwines_const' hf x,
    fun hf hg hgf hfg => E8Aux.inv_eq_of_pair hf hg hgf hfg,
    fun h hg hgf hfg => E8Aux.intertwines_inv_actual h hg hgf hfg,
    fun hf hg hgf hfg => E8Aux.iso_of_pair_inv_inv hf hg hgf hfg⟩
