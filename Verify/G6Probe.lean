import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Filter

theorem G6ComparisonRefl : ((∀ {S X : Type} [Finite X] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Pure 0 (L.prod L) (fun p : X × X => if p.1 = p.2 then 1 else 0)) ∧ (∀ {S X : Type} [Finite X] (b r : ℕ) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx b 0 r L t L t) ∧ (∀ {S X : Type} [Finite X] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L t L t)) := by
  have hpure : ∀ {S X : Type} [Finite X] (L : Layout S X),
      Pure 0 (L.prod L) (fun p : X × X => if p.1 = p.2 then 1 else 0) := by
    intro S X _ L
    refine ⟨fun s p => if L.rel s p.1 p.2 then 1 else 0, ?_, ?_, ?_⟩
    · intro s p q h
      have hiff : L.rel s p.1 p.2 ↔ L.rel s q.1 q.2 :=
        ⟨fun hr => L.trans (L.trans (L.symm h.1) hr) h.2,
         fun hr => L.trans (L.trans h.1 hr) (L.symm h.2)⟩
      simp only [hiff]
    · intro s p
      by_cases h : L.rel s p.1 p.2 <;> simp [Small, h]
    · intro p
      have hsub : Function.mulSupport
          (fun s => if L.rel s p.1 p.2 then (1 : ℚ) else 0) ⊆
          ↑L.finite_supp.toFinset := by
        intro s hs
        simp only [Function.mulSupport, Set.mem_setOf_eq, ne_eq, ite_eq_then] at hs
        rw [Set.Finite.mem_toFinset]
        exact ⟨p.1, p.2, fun hr => hs (if_pos hr)⟩
      rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
      by_cases h : p.1 = p.2
      · rw [if_pos h]
        apply Finset.prod_eq_one
        intro s _
        rw [if_pos (by rw [← h]; exact L.refl s p.1)]
      · rw [if_neg h]
        obtain ⟨s, hs⟩ : ∃ s, ¬ L.rel s p.1 p.2 := by
          by_contra hc
          push_neg at hc
          exact h (L.separate hc)
        apply Finset.prod_eq_zero (a := s)
        · rw [Set.Finite.mem_toFinset]
          exact ⟨p.1, p.2, hs⟩
        · rw [if_neg hs]
  have happ : ∀ {S X : Type} [Finite X] (b r : ℕ) (L : Layout S X) (t : X → ℚ),
      Approx b 0 r L t L t := by
    intro S X _ b r L t
    refine ⟨fun p : X × X => if p.1 = p.2 then 1 else 0, ?_, ?_⟩
    · refine ⟨PUnit, inferInstance, fun _ => fun p : X × X =>
        if p.1 = p.2 then 1 else 0, ?_, fun _ => hpure L, fun p => by simp⟩
      have hpos : 0 < 2 ^ r := by positivity
      simp only [Fintype.card_punit]
      omega
    · intro x
      have happly : applyK (fun p : X × X => if p.1 = p.2 then (1 : ℚ) else 0) t x
          = t x := by
        unfold applyK
        rw [finsum_eq_single _ x]
        · simp
        · intro y hy
          simp [show ¬ x = y from fun he => hy he.symm]
      rw [happly, sub_self]
      refine ⟨0, ?_⟩
      simp
  refine ⟨hpure, happ, ?_⟩
  intro S X _ L t c _hc
  refine ⟨0, Filter.Eventually.of_forall fun n => ?_⟩
  simpa using happ (c * n) (n / c) (L.pow n) (tpow t n)


open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem G6SoftApi : ((∀ x : ℝ, 0 ≤ x → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.expBot (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.logBot x) = x) ∧ (∀ c : WithBot ℝ, Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.logBot (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.expBot c) = c) ∧ (∀ {I : Type} [Fintype I] [Nonempty I] (w a : ℝ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.soft w (fun _ => (a : WithBot ℝ)) = ((a + w * Real.log (Fintype.card I : ℝ)) : WithBot ℝ)) ∧ (∀ {I : Type} [Fintype I] [Nonempty I] (w : ℝ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.soft w (fun _ => (⊥ : WithBot ℝ)) = ⊥) ∧ (∀ {I : Type} [Fintype I] [Unique I] (w : ℝ) (c : I → WithBot ℝ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.soft w c = c default)) := by
  have h1 : ∀ x : ℝ, 0 ≤ x → expBot (logBot x) = x := by
    intro x hx
    by_cases h : x = 0
    · subst h
      simp [logBot, expBot]
    · simp [logBot, expBot, h, Real.exp_log (lt_of_le_of_ne hx (Ne.symm h))]
  have h2 : ∀ c : WithBot ℝ, logBot (expBot c) = c := by
    intro c
    by_cases h : c = ⊥
    · subst h
      simp [expBot, logBot]
    · obtain ⟨a, rfl⟩ := WithBot.ne_bot_iff_exists.mp h
      simp [expBot, logBot, Real.exp_ne_zero, Real.log_exp]
  have hscale : ∀ {w : ℝ}, w ≠ 0 → ∀ c : WithBot ℝ,
      scaleBot w (scaleBot w⁻¹ c) = c := by
    intro w hw c
    by_cases h : c = ⊥
    · subst h
      simp [scaleBot]
    · obtain ⟨a, rfl⟩ := WithBot.ne_bot_iff_exists.mp h
      simp only [scaleBot, WithBot.map_coe, WithBot.coe_eq_coe]
      rw [← mul_assoc, mul_inv_cancel₀ hw, one_mul]
  have h3 : ∀ {I : Type} [Fintype I] [Nonempty I] (w a : ℝ),
      soft w (fun _ => (a : WithBot ℝ)) =
        ((a + w * Real.log (Fintype.card I : ℝ)) : WithBot ℝ) := by
    intro I _ _ w a
    by_cases hw : w = 0
    · subst hw
      simp only [zero_mul, add_zero]
      unfold soft
      rw [if_pos rfl]
      apply le_antisymm
      · exact Finset.sup_le (fun i _ => le_rfl)
      · obtain ⟨i⟩ := ‹Nonempty I›
        exact Finset.le_sup (Finset.mem_univ i)
    · have hcard : (0 : ℝ) < Fintype.card I := by
        exact_mod_cast Fintype.card_pos
      have hsum : (∑ _i : I, expBot (scaleBot w⁻¹ (a : WithBot ℝ))) =
          (Fintype.card I : ℝ) * Real.exp (w⁻¹ * a) := by
        simp [scaleBot, expBot, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      unfold soft
      rw [if_neg hw, hsum]
      unfold logBot
      rw [if_neg (mul_ne_zero hcard.ne' (Real.exp_ne_zero _)),
        Real.log_mul hcard.ne' (Real.exp_ne_zero _), Real.log_exp]
      simp only [scaleBot, WithBot.map_coe, WithBot.coe_eq_coe]
      field_simp
      ring
  have h4 : ∀ {I : Type} [Fintype I] [Nonempty I] (w : ℝ),
      soft w (fun _ => (⊥ : WithBot ℝ)) = ⊥ := by
    intro I _ _ w
    by_cases hw : w = 0
    · subst hw
      unfold soft
      rw [if_pos rfl]
      exact le_antisymm (Finset.sup_le (fun i _ => le_rfl)) bot_le
    · simp [soft, hw, scaleBot, expBot, logBot]
  have h5 : ∀ {I : Type} [Fintype I] [Unique I] (w : ℝ) (c : I → WithBot ℝ),
      soft w c = c default := by
    intro I _ _ w c
    by_cases hw : w = 0
    · subst hw
      unfold soft
      rw [if_pos rfl]
      apply le_antisymm
      · exact Finset.sup_le (fun i _ => by rw [Unique.eq_default i])
      · exact Finset.le_sup (Finset.mem_univ default)
    · unfold soft
      rw [if_neg hw, Fintype.sum_unique, h2]
      exact hscale hw (c default)
  exact ⟨h1, h2, h3, h4, h5⟩
