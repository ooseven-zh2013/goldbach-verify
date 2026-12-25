import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

#print Conjectures.Bsd.RadcomMegaC07C08.Label.Triangle
#print Conjectures.Bsd.RadcomMegaC07C08.Label.insertFactor
#print Conjectures.Bsd.RadcomMegaC07C08.Label.rehost

namespace E4Aux
open Conjectures.Bsd.RadcomMegaC07C08

variable {R α β γ : Type*} [Ring R] [MetricSpace R]
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

private theorem event_map (L : Label R α) {f : α → β} (hf : Measurable f)
    {s : Set β} (hs : MeasurableSet s) :
    (L.map f).event s = L.event (f ⁻¹' s) := by
  unfold Label.map Label.mapMeasurable Label.ofEvent
  rw [dif_pos hf]
  simp only []
  exact if_pos hs

private theorem map_map (L : Label R α) {g : β → γ} {f : α → β}
    (hg : Measurable g) (hf : Measurable f) :
    (L.map f).map g = L.map (g ∘ f) :=
  Label.ext fun s hs => by
    rw [event_map _ hg hs, event_map _ hf (hg hs),
      event_map _ (hg.comp hf) hs, Set.preimage_comp]

private theorem event_commute (L : Label R α) (s t : Set α) :
    Commute (L.event s) (L.event t) := by
  by_cases hs : MeasurableSet s
  · by_cases ht : MeasurableSet t
    · unfold Commute SemiconjBy
      rw [← L.event_inter hs ht, ← L.event_inter ht hs, Set.inter_comm]
    · rw [L.event_nonmeas ht]; exact Commute.zero_right _
  · rw [L.event_nonmeas hs]; exact Commute.zero_left _

private theorem event_map_mem (L : Label R α) (f : α → β) (s : Set β) :
    (L.map f).event s ∈ Set.range L.event := by
  by_cases hs : MeasurableSet s
  · unfold Label.map
    split <;> unfold Label.mapMeasurable Label.ofEvent <;> simp only [] <;>
      rw [if_pos hs] <;> exact ⟨_, rfl⟩
  · exact ⟨∅, by rw [L.event_empty, (L.map f).event_nonmeas hs]⟩

private theorem commutes_map (L : Label R α) (f : α → β) (g : α → γ)
    (s : Set β) (t : Set γ) :
    Commute ((L.map f).event s) ((L.map g).event t) := by
  obtain ⟨u, hu⟩ := event_map_mem L f s
  obtain ⟨v, hv⟩ := event_map_mem L g t
  rw [← hu, ← hv]
  exact event_commute L u v

variable {G H : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [Mul H] [MeasurableSpace H] [MeasurableMul₂ H]
  {L M N : Label R G}

private theorem isProd_map {K : Type*} [Mul K] [MeasurableSpace K] [MeasurableMul₂ K]
    (J : Label R α) {f g k : α → K}
    (hf : Measurable f) (hg : Measurable g) (hk : Measurable k)
    (h : ∀ x, f x * g x = k x) :
    Label.IsProd (J.map f) (J.map g) (J.map k) :=
  ⟨J.map (fun x => (f x, g x)),
   by unfold Label.fst; rw [map_map _ measurable_fst (hf.prodMk hg)]; rfl,
   by unfold Label.snd; rw [map_map _ measurable_snd (hf.prodMk hg)]; rfl,
   by rw [map_map _ measurable_mul (hf.prodMk hg)]
      exact congrArg J.map (funext h)⟩

private theorem isProd_commutes (h : Label.IsProd L M N) :
    (∀ s t, Commute (L.event s) (M.event t)) ∧
    (∀ s t, Commute (L.event s) (N.event t)) ∧
    (∀ s t, Commute (M.event s) (N.event t)) := by
  obtain ⟨J, rfl, rfl, rfl⟩ := h
  refine ⟨fun s t => ?_, fun s t => ?_, fun s t => ?_⟩
  · unfold Label.fst Label.snd; exact commutes_map J _ _ s t
  · unfold Label.fst; exact commutes_map J _ _ s t
  · unfold Label.snd; exact commutes_map J _ _ s t

private theorem isProd_map_transport (h : Label.IsProd L M N)
    {f g k : G → H} (hf : Measurable f) (hg : Measurable g) (hk : Measurable k)
    (he : ∀ x y, f x * g y = k (x * y)) :
    Label.IsProd (L.map f) (M.map g) (N.map k) := by
  obtain ⟨J, rfl, rfl, rfl⟩ := h
  unfold Label.fst Label.snd
  rw [map_map _ hf measurable_fst, map_map _ hg measurable_snd,
    map_map _ hk measurable_mul]
  exact isProd_map J (hf.comp measurable_fst) (hg.comp measurable_snd)
    (hk.comp measurable_mul) (fun x => he x.1 x.2)

private theorem isProd_inv_left (h : Label.IsProd L M N) :
    Label.IsProd (L.map Inv.inv) N M := by
  obtain ⟨J, rfl, rfl, rfl⟩ := h
  have e : (J.fst).map Inv.inv = J.map (fun x => x.1⁻¹) := by
    unfold Label.fst; rw [map_map _ measurable_inv measurable_fst]; rfl
  rw [e]
  exact isProd_map J (measurable_inv.comp measurable_fst) measurable_mul
    measurable_snd (fun x => inv_mul_cancel_left _ _)

private theorem isProd_inv_right (h : Label.IsProd L M N) :
    Label.IsProd N (M.map Inv.inv) L := by
  obtain ⟨J, rfl, rfl, rfl⟩ := h
  have e : (J.snd).map Inv.inv = J.map (fun x => x.2⁻¹) := by
    unfold Label.snd; rw [map_map _ measurable_inv measurable_snd]; rfl
  rw [e]
  exact isProd_map J measurable_mul (measurable_inv.comp measurable_snd)
    measurable_fst (fun x => mul_inv_cancel_right _ _)

end E4Aux

theorem e4_candidate : (∀ {C : Conjectures.Bsd.SeedC03.Sheet} [C.Length] [C.Ranked] [C.Tensor] {X Y Z : C.Ob} {G H : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [Mul H] [MeasurableSpace H] [MeasurableMul₂ H] {L : Conjectures.Bsd.RadcomMegaC07C08.Label (X * Y).End G} {M : Conjectures.Bsd.RadcomMegaC07C08.Label (Y * Z).End G} {N : Conjectures.Bsd.RadcomMegaC07C08.Label (X * Z).End G}, Conjectures.Bsd.RadcomMegaC07C08.Label.Triangle L M N → Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd (Conjectures.Bsd.RadcomMegaC07C08.Label.tensorRight L Z) (Conjectures.Bsd.RadcomMegaC07C08.Label.rehost (Conjectures.Bsd.RadcomMegaC07C08.Label.tensorLeft M X) _) (Conjectures.Bsd.RadcomMegaC07C08.Label.insertFactor N Y) ∧ (∀ s t, Commute (Conjectures.Bsd.RadcomMegaC07C08.Label.event (Conjectures.Bsd.RadcomMegaC07C08.Label.tensorRight L Z) s) (Conjectures.Bsd.RadcomMegaC07C08.Label.event (Conjectures.Bsd.RadcomMegaC07C08.Label.rehost (Conjectures.Bsd.RadcomMegaC07C08.Label.tensorLeft M X) _) t)) ∧ (∀ s t, Commute (Conjectures.Bsd.RadcomMegaC07C08.Label.event (Conjectures.Bsd.RadcomMegaC07C08.Label.tensorRight L Z) s) (Conjectures.Bsd.RadcomMegaC07C08.Label.event (Conjectures.Bsd.RadcomMegaC07C08.Label.insertFactor N Y) t)) ∧ (∀ s t, Commute (Conjectures.Bsd.RadcomMegaC07C08.Label.event (Conjectures.Bsd.RadcomMegaC07C08.Label.rehost (Conjectures.Bsd.RadcomMegaC07C08.Label.tensorLeft M X) _) s) (Conjectures.Bsd.RadcomMegaC07C08.Label.event (Conjectures.Bsd.RadcomMegaC07C08.Label.insertFactor N Y) t)) ∧ Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd (Conjectures.Bsd.RadcomMegaC07C08.Label.map (Conjectures.Bsd.RadcomMegaC07C08.Label.tensorRight L Z) Inv.inv) (Conjectures.Bsd.RadcomMegaC07C08.Label.insertFactor N Y) (Conjectures.Bsd.RadcomMegaC07C08.Label.rehost (Conjectures.Bsd.RadcomMegaC07C08.Label.tensorLeft M X) _) ∧ Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd (Conjectures.Bsd.RadcomMegaC07C08.Label.insertFactor N Y) (Conjectures.Bsd.RadcomMegaC07C08.Label.map (Conjectures.Bsd.RadcomMegaC07C08.Label.rehost (Conjectures.Bsd.RadcomMegaC07C08.Label.tensorLeft M X) _) Inv.inv) (Conjectures.Bsd.RadcomMegaC07C08.Label.tensorRight L Z) ∧ ∀ {f g k : G → H}, Measurable f → Measurable g → Measurable k → (∀ x y, f x * g y = k (x * y)) → Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd (Conjectures.Bsd.RadcomMegaC07C08.Label.map (Conjectures.Bsd.RadcomMegaC07C08.Label.tensorRight L Z) f) (Conjectures.Bsd.RadcomMegaC07C08.Label.map (Conjectures.Bsd.RadcomMegaC07C08.Label.rehost (Conjectures.Bsd.RadcomMegaC07C08.Label.tensorLeft M X) _) g) (Conjectures.Bsd.RadcomMegaC07C08.Label.map (Conjectures.Bsd.RadcomMegaC07C08.Label.insertFactor N Y) k)) := by
  intro C _ _ _ X Y Z G H _ _ _ _ _ _ _ L M N h
  have hp : Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd (Conjectures.Bsd.RadcomMegaC07C08.Label.tensorRight L Z) (Conjectures.Bsd.RadcomMegaC07C08.Label.rehost (Conjectures.Bsd.RadcomMegaC07C08.Label.tensorLeft M X) _) (Conjectures.Bsd.RadcomMegaC07C08.Label.insertFactor N Y) := h
  obtain ⟨h1, h2, h3⟩ := E4Aux.isProd_commutes hp
  exact ⟨hp, h1, h2, h3, E4Aux.isProd_inv_left hp, E4Aux.isProd_inv_right hp,
    fun hf hg hk he => E4Aux.isProd_map_transport hp hf hg hk he⟩
