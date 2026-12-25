import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open Filter Conjectures.Bsd

#check @RadcomC06Faithful.near
#check @RadcomC06Faithful.Fix
#check @RadcomC06Faithful.Pin
#print RadcomC06Faithful.near
#print RadcomC06Faithful.Fix

theorem satSplitENearApi (W : SeedC03.Coh) [W.Strict] :
    (∀ p : RadcomC06Faithful.Pin W,
      ∀ᶠ F in RadcomC06Faithful.near W, RadcomC06Faithful.Fix W F p) ∧
    (∀ {ι : Type} [Small.{0} ι] {P : _ → ι → Prop},
      (∀ i, ∀ᶠ F in RadcomC06Faithful.near W, P F i) →
      ∀ᶠ F in RadcomC06Faithful.near W, ∀ i, P F i) := by
  constructor
  · intro p
    exact ⟨{p}, inferInstance, fun _ h => h p rfl⟩
  · intro ι _ P h
    change ∀ i, ∃ s : Set (RadcomC06Faithful.Pin W), Small.{0} s ∧
      ∀ F, (∀ p ∈ s, RadcomC06Faithful.Fix W F p) → P F i at h
    choose s hs h using h
    exact ⟨⋃ i, s i, inferInstance, fun F hF i =>
      h i F (fun p hp => hF p (Set.mem_iUnion.mpr ⟨i, hp⟩))⟩
