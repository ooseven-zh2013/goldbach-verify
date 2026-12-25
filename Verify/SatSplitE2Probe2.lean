import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

set_option maxErrors 200

namespace E2Probe
open Conjectures.Bsd.RadcomMegaC07C08

variable {R G α β γ : Type*} [Ring R] [MetricSpace R]
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

theorem event_map (L : Label R α) {f : α → β} (hf : Measurable f)
    {s : Set β} (hs : MeasurableSet s) :
    (L.map f).event s = L.event (f ⁻¹' s) := by
  unfold Label.map Label.mapMeasurable Label.ofEvent
  rw [dif_pos hf]
  simp only []
  exact if_pos hs

theorem map_map (L : Label R α) {g : β → γ} {f : α → β}
    (hg : Measurable g) (hf : Measurable f) :
    (L.map f).map g = L.map (g ∘ f) :=
  Label.ext fun s hs => by
    rw [event_map _ hg hs, event_map _ hf (hg hs),
      event_map _ (hg.comp hf) hs, Set.preimage_comp]

theorem map_id (L : Label R α) : L.map id = L :=
  Label.ext fun s hs => by rw [event_map _ measurable_id hs, Set.preimage_id]

variable [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {L M N : Label R G}

theorem isProd_map (J : Label R (G × G)) {f g k : G × G → G}
    (hf : Measurable f) (hg : Measurable g) (hk : Measurable k)
    (h : ∀ x, f x * g x = k x) :
    Label.IsProd (J.map f) (J.map g) (J.map k) :=
  ⟨J.map (fun x => (f x, g x)),
   by unfold Label.fst; rw [map_map _ measurable_fst (hf.prodMk hg)]; rfl,
   by unfold Label.snd; rw [map_map _ measurable_snd (hf.prodMk hg)]; rfl,
   by rw [map_map _ measurable_mul (hf.prodMk hg)]
      exact congrArg J.map (funext h)⟩

theorem label_inv_inv (L : Label R G) : (L.map Inv.inv).map Inv.inv = L := by
  rw [map_map _ measurable_inv measurable_inv]
  have : (Inv.inv ∘ Inv.inv : G → G) = id := funext fun x => _root_.inv_inv x
  rw [this, map_id]

theorem isProd_inv_left (h : Label.IsProd L M N) :
    Label.IsProd (L.map Inv.inv) N M := by
  obtain ⟨J, rfl, rfl, rfl⟩ := h
  have e : (J.fst).map Inv.inv = J.map (fun x => x.1⁻¹) := by
    unfold Label.fst; rw [map_map _ measurable_inv measurable_fst]; rfl
  rw [e]
  exact isProd_map J (measurable_inv.comp measurable_fst) measurable_mul
    measurable_snd (fun x => inv_mul_cancel_left _ _)

theorem isProd_inv_right (h : Label.IsProd L M N) :
    Label.IsProd N (M.map Inv.inv) L := by
  obtain ⟨J, rfl, rfl, rfl⟩ := h
  have e : (J.snd).map Inv.inv = J.map (fun x => x.2⁻¹) := by
    unfold Label.snd; rw [map_map _ measurable_inv measurable_snd]; rfl
  rw [e]
  exact isProd_map J measurable_mul (measurable_inv.comp measurable_snd)
    measurable_fst (fun x => mul_inv_cancel_right _ _)

theorem isProd_inv_all (h : Label.IsProd L M N) :
    Label.IsProd (M.map Inv.inv) (L.map Inv.inv) (N.map Inv.inv) :=
  isProd_inv_left (isProd_inv_right (isProd_inv_left h))

-- splits iff, tied to SheetSplitting/RepSplitting Splits field
example {C : Conjectures.Bsd.SeedC03.Sheet} [C.Length] [C.Ranked] [C.Tensor]
    {X : C.Ob} (L : Label (X * X).End G) (U : Label X.End G) :
    L.Splits U ↔ Label.IsProd ((U.tensorRight X).map Inv.inv) (U.tensorLeft X) L := by
  unfold Label.Splits
  constructor
  · intro h
    exact isProd_inv_left h
  · intro h
    have := isProd_inv_left h
    rwa [label_inv_inv] at this

end E2Probe
