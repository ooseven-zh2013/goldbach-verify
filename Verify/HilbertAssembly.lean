#check @Conjectures.CenterManuscripts.HilbertRationalClassification
#check @Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm
#check @Conjectures.CenterManuscripts.HilbertRationalHighList

import Mathlib
import Conjectures.CenterManuscripts.HilbertRationalClassification
import Conjectures.CenterManuscripts.HilbertRationalHighList
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm

theorem Conjectures.CenterManuscripts.HilbertRationalUnconditional : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; ((∃ a : List (ℤ × ℕ × ℕ) → Option (List (ℚ × ℚ)), Computable a ∧ ∀ l, (a l = none ↔ (Z l).Infinite) ∧ (∀ v, a l = some v → v.Nodup ∧ (∀ u, u ∈ v ↔ u ∈ Z l))) ∧ (∃ b : List (ℤ × ℕ × ℕ) → Bool, Computable b ∧ ∀ l, (b l = true ↔ (Z l).Nonempty)))) := by
  exact Conjectures.CenterManuscripts.HilbertRationalClassification
    Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm
    (Or.inl Conjectures.CenterManuscripts.HilbertRationalHighList)
