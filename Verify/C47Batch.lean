import Mathlib

theorem Conjectures.Millennium.PortWeakBsdRationalOfNumberField : (by classical exact (∀ (K : Type) [Field K] [NumberField K], ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic], ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point) → (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point)) := by
  intro h E _
  exact h ℚ E

theorem Conjectures.Kourovka.PortSolvableSevenOfFiveConjugates : (by classical exact (∀ (G : Type) [Group G], Finite G → (∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) → ∀ S : Subgroup G, Group.IsSolvable S → ∃ g : Fin 5 → G, (⨅ i, S.map (MulAut.conj (g i)).toMonoidHom) = ⊥) → (∀ (G : Type) [Group G], Finite G → (∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) → ∀ S : Subgroup G, Group.IsSolvable S → ∃ g : Fin 7 → G, (⨅ i, S.map (MulAut.conj (g i)).toMonoidHom) = ⊥)) := by
  intro h G _ hfin hnorm S hsolv
  obtain ⟨g, hg⟩ := h G hfin hnorm S hsolv
  refine ⟨fun i => if h5 : i.val < 5 then g ⟨i.val, h5⟩ else g 0, ?_⟩
  rw [← hg]
  apply le_antisymm
  · apply le_iInf
    intro i
    have hi := iInf_le (fun j : Fin 7 => S.map (MulAut.conj (if h5 : j.val < 5 then g ⟨j.val, h5⟩ else g 0)).toMonoidHom) ⟨i.val, by omega⟩
    simpa using hi
  · apply le_iInf
    intro j
    by_cases hj : j.val < 5
    · have hj' := iInf_le (fun i : Fin 5 => S.map (MulAut.conj (g i)).toMonoidHom) ⟨j.val, hj⟩
      simpa [hj] using hj'
    · have hj' := iInf_le (fun i : Fin 5 => S.map (MulAut.conj (g i)).toMonoidHom) 0
      simpa [hj] using hj'

theorem Conjectures.GoldbachOther.PortFiniteOfThirdException : (by classical exact (∀ n : ℕ, Odd n → 1 < n → ¬ Nat.Prime n → n ≠ 5777 → n ≠ 5993 → (∃ p a : ℕ, Nat.Prime p ∧ 0 < a ∧ n = p + 2 * a ^ 2)) → (∃ B : ℕ, ∀ n : ℕ, B < n → Odd n → 1 < n → ¬ Nat.Prime n → (∃ p a : ℕ, Nat.Prime p ∧ 0 < a ∧ n = p + 2 * a ^ 2))) := by
  intro h
  exact ⟨5993, fun n hn ho h1 hp => h n ho h1 hp (by omega) (by omega)⟩
