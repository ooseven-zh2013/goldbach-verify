import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithEnv
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureHwCellshortDivert
import Conjectures.Bsd.ClosureHwCelllongDivert

open Conjectures.Bsd.SeedTests.Window in
theorem Conjectures.Bsd.PortCofiniteOfFour :
    (∀ e : Conjectures.Bsd.SeedEc.Env, e.Untwisted → ∀ c : ℝ, 0 < c →
      c < (e.r : ℝ) → ∀ᶠ X : ℝ in Filter.atTop,
      ∀ P : Conjectures.Bsd.SeedTests.Window.Palette, P.cap ≤ 4 * X^4 →
      (∀ a : ℝ, 2 * X^4 ≤ P.c a) → P.n = 1 →
      Conjectures.Bsd.SeedTests.Window.CellBound (e.bad : Set Nat.Primes)ᶜ
        e.θ e.flip false P X (X^27) (X^24 / 2) c 1) →
    (∀ e : Conjectures.Bsd.SeedEc.Env, ∀ᶠ X : ℝ in Filter.atTop,
      ∀ P : Conjectures.Bsd.SeedTests.Window.Palette, P.cap ≤ 4 * X^4 →
      (∀ a : ℝ, 2 * X^4 ≤ P.c a) → P.n = 1 →
      Conjectures.Bsd.SeedTests.Window.CellBound (e.bad : Set Nat.Primes)ᶜ
        e.θ e.flip true P X (X^27) (X^10 / 2) 0 1) →
    (∀ e : Conjectures.Bsd.SeedEc.Env, ∀ᶠ X : ℝ in Filter.atTop,
      ∀ P : Conjectures.Bsd.SeedTests.Window.Palette, P.cap ≤ 4 * X^4 →
      (P.n : ℝ) ≤ Real.exp (2*X) →
      ∀ χ : Conjectures.Bsd.SeedTests.Window.Color,
      (χ = Conjectures.Bsd.SeedTests.Window.clear ∨ χ = e.flip) →
      Conjectures.Bsd.SeedTests.Window.CellBound (e.bad : Set Nat.Primes)ᶜ
        e.θ χ true P X X (X^10 / 2) 0 1) →
    (∀ e : Conjectures.Bsd.SeedEc.Env, ∀ᶠ X : ℝ in Filter.atTop,
      ∀ P : Conjectures.Bsd.SeedTests.Window.Palette, P.cap ≤ 4 * X^4 →
      (P.n : ℝ) ≤ Real.exp (2*X) →
      ∀ χ : Conjectures.Bsd.SeedTests.Window.Color,
      (χ = Conjectures.Bsd.SeedTests.Window.clear ∨ χ = e.flip) →
      Conjectures.Bsd.SeedTests.Window.CellBound (e.bad : Set Nat.Primes)ᶜ
        e.θ χ true P X X (X^10 / 2) 0 (-1)) →
    ∀ e : Conjectures.Bsd.SeedEc.Env, ∀ (S : Set Nat.Primes),
      (∀ p ∈ S, p ∉ e.bad) → Sᶜ.Finite → ∀ r : ℕ,
      (r = 0 ∨ r = e.r ∧ e.Untwisted) →
      Conjectures.Bsd.SeedTests.Window.CellTests S e.θ e.flip r := by
  intro hdebit hspin hplus hminus e S hbad hfin r hr
  have hsub : S ⊆ (e.bad : Set Nat.Primes)ᶜ := by
    intro p hp
    exact hbad p hp
  have hdiff : ((e.bad : Set Nat.Primes)ᶜ \ S).Finite :=
    hfin.subset (fun p hp => hp.2)
  -- Short tests: merge the two signs and divert from `(e.bad)ᶜ` to `S`.
  have hshort : ∀ χ : Conjectures.Bsd.SeedTests.Window.Color,
      (χ = Conjectures.Bsd.SeedTests.Window.clear ∨ χ = e.flip) →
      Conjectures.Bsd.SeedTests.Window.CellShort S e.θ χ := by
    intro χ hχ
    refine Conjectures.Bsd.ClosureHwCellshortDivert _ _ _ _ hsub hdiff ?_
    filter_upwards [hplus e, hminus e] with X hXplus hXminus P hcap hn ζ hζ
    rcases hζ with rfl | rfl
    · exact hXplus P hcap hn χ hχ
    · exact hXminus P hcap hn χ hχ
  -- Zero-debit spinless bound from the spin bound via constant marks:
  -- with `σ` constant, `mark true (σ i) (σ j) = 1 = mark false _ _`.
  have hfalse : ∀ (P : Conjectures.Bsd.SeedTests.Window.Palette) (X : ℝ),
      1 ≤ X →
      Conjectures.Bsd.SeedTests.Window.CellBound (e.bad : Set Nat.Primes)ᶜ
        e.θ e.flip true P X (X^27) (X^10 / 2) 0 1 →
      Conjectures.Bsd.SeedTests.Window.CellBound (e.bad : Set Nat.Primes)ᶜ
        e.θ e.flip false P X (X^27) (X^24 / 2) 0 1 := by
    intro P X hX1 hcell
    obtain ⟨T0, δ, hδ, h⟩ := hcell
    refine ⟨T0, δ, hδ, fun p hp hlog k hk hcos => ?_⟩
    obtain ⟨R, hR⟩ := h p hp hlog k hk hcos
    refine ⟨R, fun n s x m σ hx hsep hm t a => ?_⟩
    have hconst := hR n s x m (fun _ => true) hx hsep hm t a
    have hD : X^10 / 2 ≤ X^24 / 2 := by
      have : X^10 ≤ X^24 := pow_le_pow_right₀ hX1 (by norm_num)
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hD
      (Finset.sum_nonneg fun i _ => sq_nonneg (m i)))
    convert hconst using 2
    apply Finset.sum_congr rfl
    intro q _
    simp [Conjectures.Bsd.SeedTests.Window.mark]
  -- Long test: divert with `k = 24`; positive debit uses `hdebit`,
  -- nonpositive threshold uses the zero-debit spinless bound.
  have hlong : Conjectures.Bsd.SeedTests.Window.CellLong S e.θ e.flip r := by
    refine Conjectures.Bsd.ClosureHwCelllongDivert _ _ _ _ _ hsub hdiff ?_
    intro c hc
    by_cases hc0 : c ≤ 0
    · refine ⟨0, hc0, 24, by norm_num, ?_⟩
      filter_upwards [hspin e, Filter.eventually_ge_atTop (1 : ℝ)]
        with X hXspin hX1 P hcap hclow hn
      exact ⟨hXspin P hcap hclow hn,
        hfalse P X hX1 (hXspin P hcap hclow hn)⟩
    · have hcpos : 0 < c := lt_of_not_ge hc0
      have hr' : r = e.r ∧ e.Untwisted := by
        rcases hr with rfl | h
        · simp at hc
          linarith
        · exact h
      obtain ⟨rfl, hu⟩ := hr'
      refine ⟨c, le_refl c, 24, by norm_num, ?_⟩
      filter_upwards [hspin e, hdebit e hu c hcpos hc]
        with X hXspin hXdebit P hcap hclow hn
      exact ⟨hXspin P hcap hclow hn, hXdebit P hcap hclow hn⟩
  exact ⟨hshort _ (Or.inl rfl), hshort _ (Or.inr rfl), hlong⟩
