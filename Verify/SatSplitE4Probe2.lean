import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open scoped Classical

namespace E4Aux
open Conjectures.Bsd.RadcomMegaC07C08

variable {R α β : Type*} [Ring R] [MetricSpace R]
  [MeasurableSpace α] [MeasurableSpace β]

private theorem event_map (L : Label R α) {f : α → β} (hf : Measurable f)
    {s : Set β} (hs : MeasurableSet s) :
    (L.map f).event s = L.event (f ⁻¹' s) := by
  unfold Label.map Label.mapMeasurable Label.ofEvent
  rw [dif_pos hf]
  simp only []
  exact if_pos hs

private theorem law_map (L : Label R α) {f : α → β} (hf : Measurable f) :
    (L.map f).law = MeasureTheory.Measure.map f L.law := by
  unfold Label.map
  rw [dif_pos hf]
  rfl

private theorem event_prod (J : Label R (α × β)) {s : Set α} {t : Set β}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    J.event (s ×ˢ t) = J.fst.event s * J.snd.event t := by
  unfold Label.fst Label.snd
  rw [event_map J measurable_fst hs, event_map J measurable_snd ht]
  exact J.event_inter (measurable_fst hs) (measurable_snd ht)

private theorem event_const (x : α) {s : Set α} (hs : MeasurableSet s) :
    (Label.const R x).event s = if x ∈ s then 1 else 0 := by
  unfold Label.const Label.ofEvent
  simp only []
  exact if_pos hs

private theorem law_const (x : α) :
    (Label.const R x).law =
      ENNReal.ofReal (rr (1 : R)) • MeasureTheory.Measure.dirac x := rfl

private theorem map_const (L : Label R α) (y : β) :
    L.map (fun _ => y) = Label.const R y :=
  Label.ext fun s hs => by
    rw [event_map L measurable_const hs, event_const y hs]
    by_cases hy : y ∈ s <;> simp [Set.preimage, hy, L.event_univ, L.event_empty]

private theorem const_map {f : α → β} (hf : Measurable f) (x : α) :
    (Label.const R x).map f = Label.const R (f x) :=
  Label.ext fun s hs => by
    rw [event_map _ hf hs, event_const _ hs, event_const _ (hf hs)]
    simp only [Set.mem_preimage]

private theorem commutes_const (L : Label R α) (x : β) (s : Set α) (t : Set β) :
    Commute (L.event s) ((Label.const R x).event t) := by
  by_cases ht : MeasurableSet t
  · rw [event_const x ht]
    split
    · exact Commute.one_right _
    · exact Commute.zero_right _
  · rw [(Label.const R x).event_nonmeas ht]
    exact Commute.zero_right _

end E4Aux

theorem e4b_candidate : (∀ {R : Type 1} {α β : Type} [Ring R] [MetricSpace R] [MeasurableSpace α] [MeasurableSpace β], (∀ (J : Conjectures.Bsd.RadcomMegaC07C08.Label R (α × β)) {s : Set α} {t : Set β}, MeasurableSet s → MeasurableSet t → Conjectures.Bsd.RadcomMegaC07C08.Label.event J (s ×ˢ t) = Conjectures.Bsd.RadcomMegaC07C08.Label.event (Conjectures.Bsd.RadcomMegaC07C08.Label.fst J) s * Conjectures.Bsd.RadcomMegaC07C08.Label.event (Conjectures.Bsd.RadcomMegaC07C08.Label.snd J) t) ∧ (∀ (M : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {f : α → β}, Measurable f → Conjectures.Bsd.RadcomMegaC07C08.Label.law (Conjectures.Bsd.RadcomMegaC07C08.Label.map M f) = MeasureTheory.Measure.map f (Conjectures.Bsd.RadcomMegaC07C08.Label.law M)) ∧ (∀ (J : Conjectures.Bsd.RadcomMegaC07C08.Label R (α × β)), Conjectures.Bsd.RadcomMegaC07C08.Label.law (Conjectures.Bsd.RadcomMegaC07C08.Label.fst J) = MeasureTheory.Measure.map Prod.fst (Conjectures.Bsd.RadcomMegaC07C08.Label.law J) ∧ Conjectures.Bsd.RadcomMegaC07C08.Label.law (Conjectures.Bsd.RadcomMegaC07C08.Label.snd J) = MeasureTheory.Measure.map Prod.snd (Conjectures.Bsd.RadcomMegaC07C08.Label.law J)) ∧ (∀ (x : α) {s : Set α}, MeasurableSet s → Conjectures.Bsd.RadcomMegaC07C08.Label.event (Conjectures.Bsd.RadcomMegaC07C08.Label.const R x) s = @ite R (x ∈ s) (Classical.propDecidable _) 1 0) ∧ (∀ (x : α), Conjectures.Bsd.RadcomMegaC07C08.Label.law (Conjectures.Bsd.RadcomMegaC07C08.Label.const R x) = ENNReal.ofReal (Conjectures.Bsd.RadcomMegaC07C08.rr (1 : R)) • MeasureTheory.Measure.dirac x) ∧ (∀ (M : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (y : β), Conjectures.Bsd.RadcomMegaC07C08.Label.map M (fun _ => y) = Conjectures.Bsd.RadcomMegaC07C08.Label.const R y) ∧ (∀ {f : α → β}, Measurable f → ∀ (x : α), Conjectures.Bsd.RadcomMegaC07C08.Label.map (Conjectures.Bsd.RadcomMegaC07C08.Label.const R x) f = Conjectures.Bsd.RadcomMegaC07C08.Label.const R (f x)) ∧ (∀ (M : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (x : β) (s : Set α) (t : Set β), Commute (Conjectures.Bsd.RadcomMegaC07C08.Label.event M s) (Conjectures.Bsd.RadcomMegaC07C08.Label.event (Conjectures.Bsd.RadcomMegaC07C08.Label.const R x) t))) := by
  intro R α β _ _ _ _
  refine ⟨fun J _ _ hs ht => E4Aux.event_prod J hs ht,
    fun M _ hf => E4Aux.law_map M hf,
    fun J => ⟨E4Aux.law_map J measurable_fst, E4Aux.law_map J measurable_snd⟩,
    fun x _ hs => E4Aux.event_const x hs,
    fun x => E4Aux.law_const x,
    fun M y => E4Aux.map_const M y,
    by intro f hf x; exact E4Aux.const_map hf x,
    fun M x s t => E4Aux.commutes_const M x s t⟩
