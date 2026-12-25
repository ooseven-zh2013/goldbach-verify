import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithEnv
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.BridgeUpperHwTestsProvider

#check @Conjectures.Bsd.BridgeUpperHwTestsProvider
#print Conjectures.Bsd.BridgeUpperMega.Adapters.StitchToFrozenHwTestsProvider

theorem Conjectures.Bsd.ClosureHwTestsProvider :
    (∀ (e : Conjectures.Bsd.SeedEc.Env) (r : ℕ),
      (r = 0 ∨ r = e.r ∧ e.Untwisted) →
      ∀ T : Set Nat.Primes, Tᶜ.Finite →
        ∃ S ⊆ T, Sᶜ.Finite ∧
          Conjectures.Bsd.SeedTests.Window.CellTests S e.θ e.flip r) :=
  Conjectures.Bsd.BridgeUpperHwTestsProvider

#print axioms Conjectures.Bsd.ClosureHwTestsProvider
