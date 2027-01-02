import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithEnv
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.PortHotSpin
import Conjectures.Bsd.PortHotSpin.Proof.LongFromSpin32
import Conjectures.Bsd.PortHotSpin.Proof.HotDelete32
import Conjectures.Bsd.ClosureHwAirbudgetsPillars
import Conjectures.Bsd.ClosureHwPillarsProvider

/- BSD celllong-rank assembly check 2027-01-02.
   Target pillar L-bsd-closure-hw-celllong-rank, reduced to the single
   missing input HotDebit (the open port-hot-debit statement), and
   alternatively to an unconditional Budgets supply. Spin is already
   landed as PortHotSpin. Only one pillar bundle copy is imported:
   the Clear/Flip/Zero/HotSpin bundles contain duplicate declaration
   names and cannot be imported together. No unconditional proof
   is claimed here. -/

open Filter

/-- The frozen target statement of L-bsd-closure-hw-celllong-rank. -/
def CelllongRankTarget : Prop :=
  ∀ (e : Conjectures.Bsd.SeedEc.Env) (S : Set Nat.Primes), e.Untwisted →
    (∀ (p : Nat.Primes), p ∈ S → p ∉ e.bad) → Sᶜ.Finite →
    Conjectures.Bsd.SeedTests.Window.CellLong S e.θ e.flip e.r

/-- Assembly route 1: landed Spin (PortHotSpin) + HotDebit input,
    joined by LongFromSpin32.celllong_rank after HotDelete32 divert. -/
theorem celllongRank_of_hotDebit (hot : HotDelete32.HotDebit) :
    CelllongRankTarget := by
  intro e S hu hg hf
  exact LongFromSpin32.celllong_rank
    (fun e S hg => HotDelete32.hotSpin Conjectures.Bsd.PortHotSpin e S hg)
    (fun e S hu hg => HotDelete32.hotDebit hot e S hu hg)
    e S hu hg hf

/-- Assembly route 2: unconditional Budgets supply, projected through
    the landed ClosureHwAirbudgetsPillars. -/
theorem celllongRank_of_budgets
    (h : ∀ e : Conjectures.Bsd.SeedEc.Env,
      OAI.NumberTheory.RankCircuits.Assembly.Budgets
        (e.bad : Set Nat.Primes)ᶜ e.θ e.flip (e.r : ℝ)) :
    CelllongRankTarget := by
  intro e S hu hg hf
  exact (Conjectures.Bsd.ClosureHwAirbudgetsPillars e (h e)).2.2.2.1 hu S hg hf

/-- The other three pillars are landed inside the same bundle
    (pair29_site gives CellShort clear/flip, cellLongZero33 gives
    CellLong 0), so the target alone closes
    L-bsd-closure-hw-tests-provider via ClosureHwPillarsProvider. -/
theorem testsProvider_of_celllongRank (h : CelllongRankTarget) :
    ∀ (e : Conjectures.Bsd.SeedEc.Env) (r : ℕ),
      (r = 0 ∨ r = e.r ∧ e.Untwisted) → ∀ T : Set Nat.Primes, Tᶜ.Finite →
      ∃ S ⊆ T, Sᶜ.Finite ∧
        Conjectures.Bsd.SeedTests.Window.CellTests S e.θ e.flip r :=
  Conjectures.Bsd.ClosureHwPillarsProvider
    OddSite28.EC.pair29_site.2
    OddSite28.EC.pair29_site.1
    ShortPhase.TileLift.cellLongZero33
    h

#check @Conjectures.Bsd.PortHotSpin
#check @LongFromSpin32.celllong_rank
#check @HotDelete32.hotDebit
#check @Conjectures.Bsd.ClosureHwAirbudgetsPillars
#check @celllongRank_of_hotDebit
#check @celllongRank_of_budgets
#check @testsProvider_of_celllongRank
