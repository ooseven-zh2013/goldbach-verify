import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

#print Conjectures.Bsd.RadcomMegaC07C08.Label.Same
#print Conjectures.Bsd.RadcomMegaC07C08.Label.Intertwines
#print Conjectures.Bsd.RadcomMegaC07C08.Label.Triangle
#print Conjectures.Bsd.RadcomMegaC07C08.Label.proj
#print Conjectures.Bsd.RadcomMegaC07C08.Label.rehost

namespace E5Aux
open Conjectures.Bsd.RadcomMegaC07C08 Conjectures.Bsd.SeedC03

variable {C : Sheet} [C.Length] [C.Ranked] [C.Tensor]
  {X X' Y Y' Z Z' : C.Ob} {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private theorem hom_ext {f g : X.End} (h : f.arr = g.arr) : f = g := by
  cases f; cases g; cases h; rfl

private theorem arr_ext {f g : C.Arr} (hs : f.src = g.src) (ht : f.tgt = g.tgt)
    (he : ∀ x : C.El, f x = g x) : f = g := by
  obtain ⟨fs, ft, fr, fg⟩ := f
  obtain ⟨gs, gt, gr, gg⟩ := g
  simp only [] at hs ht
  subst hs; subst ht
  have hr : fr = gr := AddMonoidHom.ext he
  subst hr; rfl

private theorem comp_id_arr {f : C.Arr} (h : f.src = X) :
    Sheet.Arr.comp f (Sheet.Ob.id X) = f :=
  arr_ext h.symm rfl (fun x => by
    show f.run (C.pr X x) = f.run x
    rw [← h]
    exact C.src_rule f.good x)

private theorem id_comp_arr {f : C.Arr} (h : f.tgt = X) :
    Sheet.Arr.comp (Sheet.Ob.id X) f = f :=
  arr_ext rfl h.symm (fun x => by
    show C.pr X (f.run x) = f.run x
    rw [← h]
    exact C.pr_self _ (C.tgt_rule f.good x))

private theorem src_proj_all (L : Label X.End α) (s : Set α) :
    (L.proj s).src = X := (L.event s).on.src

private theorem tgt_proj_all (L : Label X.End α) (s : Set α) :
    (L.proj s).tgt = X := (L.event s).on.tgt

private theorem ext_proj {L M : Label X.End α}
    (h : ∀ s, MeasurableSet s → L.proj s = M.proj s) : L = M :=
  Label.ext fun s hs => hom_ext (h s hs)

private theorem same_refl (L : Label X.End α) : L.Same L :=
  ⟨rfl, fun _ => rfl⟩

private theorem same_symm {L : Label X.End α} {M : Label Y.End α}
    (h : L.Same M) : M.Same L :=
  ⟨h.obj.symm, fun _ => (h.proj_eq _).symm⟩

private theorem same_trans {L : Label X.End α} {M : Label Y.End α}
    {N : Label Z.End α} (h : L.Same M) (h' : M.Same N) : L.Same N :=
  ⟨h.obj.trans h'.obj, fun _ => (h.proj_eq _).trans (h'.proj_eq _)⟩

private theorem same_eq {L M : Label X.End α} (h : L.Same M) : L = M :=
  ext_proj fun s _ => h.proj_eq s

private theorem same_of_eq {L M : Label X.End α} (h : L = M) : L.Same M :=
  h ▸ same_refl L

private theorem src_proj (L : Label X.End α) : (L.proj Set.univ).src = X := by
  show (L.event Set.univ).arr.src = X
  rw [L.event_univ]
  rfl

private theorem same_mk' {L : Label X.End α} {M : Label Y.End α}
    (h : ∀ s, MeasurableSet s → L.proj s = M.proj s) : L.Same M := by
  have hxy : X = Y := by
    have := congrArg Sheet.Arr.src (h Set.univ MeasurableSet.univ)
    rwa [src_proj, src_proj] at this
  subst hxy
  exact same_of_eq (ext_proj h)

private theorem same_law_eq {L : Label X.End α} {M : Label Y.End α}
    (h : L.Same M) : L.law = M.law := by
  cases h.obj
  rw [same_eq h]

private theorem pick_spec {R : Type*} [Ring R] [MetricSpace R]
    {p : Label R α → Prop} {ne : Nontrivial R → Nonempty α}
    (h : ∃ x, p x) : p (Label.pick p ne) := by
  unfold Label.pick
  rw [dif_pos h]
  exact h.choose_spec

private theorem rehost_same [Nonempty α] (L : Label X.End α) (h : X = Y) :
    (L.rehost Y).Same L := by
  subst h
  apply same_symm
  unfold Label.rehost
  exact pick_spec ⟨L, same_refl L⟩

private theorem event_map {R : Type*} [Ring R] [MetricSpace R]
    (L : Label R α) {f : α → β} (hf : Measurable f)
    {s : Set β} (hs : MeasurableSet s) :
    (L.map f).event s = L.event (f ⁻¹' s) := by
  unfold Label.map Label.mapMeasurable Label.ofEvent
  rw [dif_pos hf]
  simp only []
  exact if_pos hs

private theorem event_commute {R : Type*} [Ring R] [MetricSpace R]
    (L : Label R α) (s t : Set α) : Commute (L.event s) (L.event t) := by
  by_cases hs : MeasurableSet s
  · by_cases ht : MeasurableSet t
    · unfold Commute SemiconjBy
      rw [← L.event_inter hs ht, ← L.event_inter ht hs, Set.inter_comm]
    · rw [L.event_nonmeas ht]; exact Commute.zero_right _
  · rw [L.event_nonmeas hs]; exact Commute.zero_left _

private theorem intertwines_id (L : Label X.End α) :
    L.Intertwines L (Sheet.Ob.id X) :=
  ⟨⟨rfl, rfl⟩, fun s => by
    rw [id_comp_arr (tgt_proj_all L s), comp_id_arr (src_proj_all L s)]⟩

private theorem intertwines_proj (L : Label X.End α) (s : Set α) :
    L.Intertwines L (L.proj s) :=
  ⟨(L.event s).on, fun t => by
    show ((L.event s) * (L.event t)).arr = ((L.event t) * (L.event s)).arr
    rw [event_commute L s t]⟩

private theorem intertwines_andThen {L : Label X.End α} {M : Label Y.End α}
    {N : Label Z.End α} {f g : C.Arr}
    (h : L.Intertwines M f) (k : M.Intertwines N g) :
    L.Intertwines N (Sheet.Arr.comp g f) :=
  ⟨⟨h.on.src, k.on.tgt⟩, fun s =>
    calc Sheet.Arr.comp (Sheet.Arr.comp g f) (L.proj s)
        = Sheet.Arr.comp g (Sheet.Arr.comp f (L.proj s)) := rfl
      _ = Sheet.Arr.comp g (Sheet.Arr.comp (M.proj s) f) :=
          congrArg (Sheet.Arr.comp g) (h.comm s)
      _ = Sheet.Arr.comp (Sheet.Arr.comp g (M.proj s)) f := rfl
      _ = Sheet.Arr.comp (Sheet.Arr.comp (N.proj s) g) f :=
          congrArg (fun a => Sheet.Arr.comp a f) (k.comm s)
      _ = Sheet.Arr.comp (N.proj s) (Sheet.Arr.comp g f) := rfl⟩

private theorem intertwines_of_same {L : Label X.End α} {M : Label Y.End α}
    {L' : Label X'.End α} {M' : Label Y'.End α} {f : C.Arr}
    (h : L.Intertwines M f) (e : L'.Same L) (e' : M'.Same M) :
    L'.Intertwines M' f := by
  cases e.obj; cases e'.obj; rw [same_eq e, same_eq e']; exact h

private theorem proj_map (L : Label X.End α) {k : α → β} (hk : Measurable k)
    {s : Set β} (hs : MeasurableSet s) :
    (L.map k).proj s = L.proj (k ⁻¹' s) :=
  congrArg Sheet.Ob.Hom.arr (event_map L hk hs)

private theorem proj_nonmeas (L : Label X.End α) {s : Set α}
    (hs : ¬MeasurableSet s) : L.proj s = (0 : X.End).arr :=
  congrArg Sheet.Ob.Hom.arr (L.event_nonmeas hs)

private theorem intertwines_map {L : Label X.End α} {M : Label Y.End α}
    {f : C.Arr} {k : α → β} (hk : Measurable k) (h : L.Intertwines M f) :
    (L.map k).Intertwines (M.map k) f :=
  ⟨h.on, fun s => by
    by_cases hs : MeasurableSet s
    · rw [proj_map L hk hs, proj_map M hk hs, h.comm]
    · rw [proj_nonmeas _ hs, proj_nonmeas _ hs]
      apply arr_ext
      · exact (0 : X.End).on.src.trans h.on.src.symm
      · exact h.on.tgt.trans (0 : Y.End).on.tgt.symm
      · intro x
        show f.run 0 = 0
        exact map_zero _⟩

private theorem isProd_of_same {G : Type*} [Mul G] [MeasurableSpace G]
    {L M N : Label X.End G} {L' M' N' : Label X'.End G}
    (h : Label.IsProd L M N) (hl : L'.Same L) (hm : M'.Same M)
    (hn : N'.Same N) : Label.IsProd L' M' N' := by
  cases hl.obj; rw [same_eq hl, same_eq hm, same_eq hn]; exact h

private theorem triangle_of_same {G : Type*} [Group G] [MeasurableSpace G]
    {L : Label (X * Y).End G} {M : Label (Y * Z).End G}
    {N : Label (X * Z).End G} {L' : Label (X' * Y').End G}
    {M' : Label (Y' * Z').End G} {N' : Label (X' * Z').End G}
    (h : Label.Triangle L M N) (hx : X' = X) (hy : Y' = Y) (hz : Z' = Z)
    (hl : L'.Same L) (hm : M'.Same M) (hn : N'.Same N) :
    Label.Triangle L' M' N' := by
  subst hx; subst hy; subst hz
  rw [same_eq hl, same_eq hm, same_eq hn]; exact h

end E5Aux

theorem e5_candidate : (∀ {C : Conjectures.Bsd.SeedC03.Sheet} [C.Length] [C.Ranked] [C.Tensor] {X X' Y Y' Z Z' : C.Ob} {α β G : Type} [MeasurableSpace α] [MeasurableSpace β] [Group G] [MeasurableSpace G], (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α), L.Same L) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α}, L.Same M → M.Same L) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {N : Conjectures.Bsd.RadcomMegaC07C08.Label Z.End α}, L.Same M → M.Same N → L.Same N) ∧ (∀ {L M : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α}, L.Same M → L = M) ∧ (∀ {L M : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α}, L = M → L.Same M) ∧ (∀ {L M : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α}, L.Same M ↔ L = M) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α}, (∀ s, MeasurableSet s → L.proj s = M.proj s) → L.Same M) ∧ (∀ {L M : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α}, (∀ s, MeasurableSet s → L.proj s = M.proj s) → L = M) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α}, L.Same M → L.law = M.law) ∧ (∀ [Nonempty α] (L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α), X = Y → (L.rehost Y).Same L) ∧ (∀ [Nonempty α] (L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α), X = Y → ∀ s, (L.rehost Y).proj s = L.proj s) ∧ (∀ [Nonempty α] (L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α), L.rehost X = L) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α), L.Intertwines L (Conjectures.Bsd.SeedC03.Sheet.Ob.id X)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α) (s : Set α), L.Intertwines L (L.proj s)) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {N : Conjectures.Bsd.RadcomMegaC07C08.Label Z.End α} {f g : C.Arr}, L.Intertwines M f → M.Intertwines N g → L.Intertwines N (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {L' : Conjectures.Bsd.RadcomMegaC07C08.Label X'.End α} {M' : Conjectures.Bsd.RadcomMegaC07C08.Label Y'.End α} {f : C.Arr}, L.Intertwines M f → L'.Same L → M'.Same M → L'.Intertwines M' f) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {f : C.Arr} {k : α → β}, Measurable k → L.Intertwines M f → (L.map k).Intertwines (M.map k) f) ∧ (∀ {J : Conjectures.Bsd.RadcomMegaC07C08.Label X.End (α × β)} {K : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End (α × β)} {f : C.Arr}, J.Intertwines K f → J.fst.Intertwines K.fst f ∧ J.snd.Intertwines K.snd f) ∧ (∀ {L M N : Conjectures.Bsd.RadcomMegaC07C08.Label X.End G} {L' M' N' : Conjectures.Bsd.RadcomMegaC07C08.Label X'.End G}, Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd L M N → L'.Same L → M'.Same M → N'.Same N → Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd L' M' N') ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label (X * Y).End G} {M : Conjectures.Bsd.RadcomMegaC07C08.Label (Y * Z).End G} {N : Conjectures.Bsd.RadcomMegaC07C08.Label (X * Z).End G} {L' : Conjectures.Bsd.RadcomMegaC07C08.Label (X' * Y').End G} {M' : Conjectures.Bsd.RadcomMegaC07C08.Label (Y' * Z').End G} {N' : Conjectures.Bsd.RadcomMegaC07C08.Label (X' * Z').End G}, Conjectures.Bsd.RadcomMegaC07C08.Label.Triangle L M N → X' = X → Y' = Y → Z' = Z → L'.Same L → M'.Same M → N'.Same N → Conjectures.Bsd.RadcomMegaC07C08.Label.Triangle L' M' N')) := by
  intro C _ _ _ X X' Y Y' Z Z' α β G _ _ _ _
  refine ⟨E5Aux.same_refl, fun h => E5Aux.same_symm h,
    fun h h' => E5Aux.same_trans h h', fun h => E5Aux.same_eq h,
    fun h => E5Aux.same_of_eq h,
    fun {L M} => ⟨fun h => E5Aux.same_eq h, fun h => E5Aux.same_of_eq h⟩,
    fun h => E5Aux.same_mk' h, fun h => E5Aux.ext_proj h,
    fun h => E5Aux.same_law_eq h,
    fun L h => E5Aux.rehost_same L h,
    fun L h s => (E5Aux.rehost_same L h).proj_eq s,
    fun L => E5Aux.same_eq (E5Aux.rehost_same L rfl),
    E5Aux.intertwines_id, E5Aux.intertwines_proj,
    fun h k => E5Aux.intertwines_andThen h k,
    fun h e e' => E5Aux.intertwines_of_same h e e',
    fun hk h => E5Aux.intertwines_map hk h,
    fun {J K f} h => ⟨by
      unfold Conjectures.Bsd.RadcomMegaC07C08.Label.fst
      exact E5Aux.intertwines_map measurable_fst h, by
      unfold Conjectures.Bsd.RadcomMegaC07C08.Label.snd
      exact E5Aux.intertwines_map measurable_snd h⟩,
    fun h hl hm hn => E5Aux.isProd_of_same h hl hm hn,
    fun h hx hy hz hl hm hn => E5Aux.triangle_of_same h hx hy hz hl hm hn⟩
