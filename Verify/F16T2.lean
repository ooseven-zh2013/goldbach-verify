import Mathlib
import Conjectures.Bsd.ClosureHwMeetTrapezoidFiber
import Conjectures.Bsd.ClosureHwPairSumCoverCross
import Conjectures.Bsd.ClosureHwBlemishExactCostCover
import Conjectures.Bsd.ClosureHwGearGainBracketUpper
import Conjectures.Bsd.ClosureHwTourSlackAllocation
import Conjectures.Bsd.ClosureHwCoverDebitAggregate
import Conjectures.Bsd.ClosureHwClutchScalarKmono

/- LedgerCert conditional aggregation in bad-pair-sum form for the
two-color scalar bound behind `ClutchGameSupply`.  The comparison
hypothesis carries the bad-pair sum and diag Cauchy term explicitly;
the remaining analytic input is exactly that comparison and the gear
debit constant. -/


noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwBadPairLedgerCertAux

lemma strip_b_ge (q : Strip) : 1000 ≤ q.b := by
  have h := q.bank
  have hc := q.clip
  linarith only [h, hc]

lemma coeff_absorb (q q' : Strip) :
    q.m * q'.m * q.b * q'.b + 3 * (q.m * q'.m) ≤
      2 * (q.m * q'.m * q.b * q'.b) := by
  have hb : (1000 : ℝ) ≤ q.b := strip_b_ge q
  have hb' : (1000 : ℝ) ≤ q'.b := strip_b_ge q'
  have hmm : (0 : ℝ) ≤ q.m * q'.m :=
    mul_nonneg q.weight.le q'.weight.le
  have hprod : (3 : ℝ) ≤ q.b * q'.b := by
    calc (3 : ℝ) ≤ 1000 * 1000 := by norm_num
      _ ≤ q.b * q'.b :=
          mul_le_mul hb hb' (by norm_num) (by linarith only [hb])
  have h1 : 3 * (q.m * q'.m) ≤ (q.m * q'.m) * (q.b * q'.b) := by
    rw [mul_comm 3 (q.m * q'.m)]
    exact mul_le_mul_of_nonneg_left hprod hmm
  have h2 : q.m * q'.m * q.b * q'.b = (q.m * q'.m) * (q.b * q'.b) := by
    ring
  linarith only [h1, h2]

lemma cc_nonneg (q q' : Strip) :
    (0 : ℝ) ≤ q.m * q'.m * q.b * q'.b := by
  have hb : (0 : ℝ) ≤ q.b := by linarith only [strip_b_ge q]
  have hb' : (0 : ℝ) ≤ q'.b := by linarith only [strip_b_ge q']
  exact mul_nonneg (mul_nonneg (mul_nonneg q.weight.le q'.weight.le) hb) hb'

lemma one_sub_exp_ge {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) :
    ℓ / 2 ≤ 1 - Real.exp (-ℓ) := by
  have hexp : ℓ + 1 ≤ Real.exp ℓ := Real.add_one_le_exp ℓ
  have hneg : Real.exp (-ℓ) ≤ (ℓ + 1)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith only [hℓ]) hexp
  have hdiv : ℓ / 2 ≤ ℓ / (1 + ℓ) := by
    apply div_le_div_of_nonneg_left hℓ.le (by linarith only [hℓ])
    linarith only [hℓ1]
  have heq : (1 : ℝ) - (ℓ + 1)⁻¹ = ℓ / (1 + ℓ) := by
    field_simp
    ring
  linarith only [hneg, hdiv, heq]

lemma shift_ge_half (q : PPIdx) : (1 : ℝ) / 2 ≤ shift q := by
  unfold shift ppow
  by_cases h : q.2 = true <;> simp [h] <;>
    nlinarith [half_le_logp q.1, logp_pos q.1]

lemma vol_eq_zero_of_far {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) (j k : I × Bool) (a : E)
    (hfar : ¬ |((L.slot k).x - (L.slot j).x) - shift (L.step a).q| ≤ 1) :
    (MeasureTheory.volume ((L.slot j).meet (L.slot k) (L.step a).q)).toReal
      = 0 := by
  by_contra hne
  have hpos : 0 < (MeasureTheory.volume
      ((L.slot j).meet (L.slot k) (L.step a).q)).toReal :=
    lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
  have hsupp := (Conjectures.Bsd.ClosureHwMeetTrapezoidFiber.1
    (L.slot j) (L.slot k) (L.step a).q).2.2.2.1 hpos
  apply hfar
  rw [abs_le]
  constructor <;> linarith only [hsupp.1, hsupp.2, (L.slot j).short,
    (L.slot k).short, (L.slot j).pos, (L.slot k).pos]

lemma trap_patch_bound {I E : Type} [Fintype I] [Fintype E]
    [DecidableEq I] {S : Set Nat.Primes} {C : ℝ}
    (hpatch : ∀ d : ℝ, ∑ q ∈ patch S d, weight q ≤ C * Real.exp (d / 2))
    (L : Layout I E) (hL : L.Legal S) (j k : I × Bool) :
    (∑ a ∈ Finset.univ.filter
        (fun a => (L.step a).low = j ∧ (L.step a).high = k),
        weight (L.step a).q *
          (MeasureTheory.volume
            ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) ≤
      C * min (L.slot j).ℓ (L.slot k).ℓ *
        Real.exp (((L.slot k).x - (L.slot j).x) / 2) := by
  classical
  set D : ℝ := (L.slot k).x - (L.slot j).x with hD
  set FIB : Finset E := Finset.univ.filter
    (fun a => (L.step a).low = j ∧ (L.step a).high = k) with hFIB
  set NEAR : Finset E := FIB.filter
    (fun a => |D - shift (L.step a).q| ≤ 1) with hNEAR
  have hmin_nonneg : (0 : ℝ) ≤ min (L.slot j).ℓ (L.slot k).ℓ :=
    le_min (L.slot j).pos.le (L.slot k).pos.le
  have hsum_eq : (∑ a ∈ FIB, weight (L.step a).q *
        (MeasureTheory.volume
          ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) =
      ∑ a ∈ NEAR, weight (L.step a).q *
        (MeasureTheory.volume
          ((L.slot j).meet (L.slot k) (L.step a).q)).toReal := by
    apply Eq.symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a haFIB ha
    have hnot : ¬ |D - shift (L.step a).q| ≤ 1 := by
      intro hle
      exact ha (Finset.mem_filter.mpr ⟨haFIB, hle⟩)
    rw [vol_eq_zero_of_far L j k a hnot, mul_zero]
  have hnear_le : (∑ a ∈ NEAR, weight (L.step a).q *
        (MeasureTheory.volume
          ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) ≤
      min (L.slot j).ℓ (L.slot k).ℓ *
        ∑ a ∈ NEAR, weight (L.step a).q := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have hvol := (Conjectures.Bsd.ClosureHwMeetTrapezoidFiber.1
      (L.slot j) (L.slot k) (L.step a).q).2.1
    have h1 := mul_le_mul_of_nonneg_left hvol (weight_pos (L.step a).q).le
    calc weight (L.step a).q *
          (MeasureTheory.volume
            ((L.slot j).meet (L.slot k) (L.step a).q)).toReal
        ≤ weight (L.step a).q * min (L.slot j).ℓ (L.slot k).ℓ := h1
      _ = min (L.slot j).ℓ (L.slot k).ℓ * weight (L.step a).q := by ring
  have hweight_le : (∑ a ∈ NEAR, weight (L.step a).q) ≤
      ∑ q ∈ patch S D, weight q := by
    refine Finset.sum_le_sum_of_injOn (fun a => (L.step a).q) ?_ ?_ ?_ ?_
    · intro a ha a' ha' hq
      have ha2 : a ∈ NEAR := Finset.mem_coe.mp ha
      have ha2' : a' ∈ NEAR := Finset.mem_coe.mp ha'
      rw [hNEAR, Finset.mem_filter, hFIB, Finset.mem_filter] at ha2 ha2'
      obtain ⟨⟨-, hlow, hhigh⟩, -⟩ := ha2
      obtain ⟨⟨-, hlow', hhigh'⟩, -⟩ := ha2'
      apply hL.injective
      have h1 : (L.step a).low = (L.step a').low := by rw [hlow, hlow']
      have h2 : (L.step a).high = (L.step a').high := by rw [hhigh, hhigh']
      calc L.step a = (⟨(L.step a).q, (L.step a).low,
              (L.step a).high⟩ : Step (I × Bool)) := rfl
        _ = (⟨(L.step a').q, (L.step a').low,
              (L.step a').high⟩ : Step (I × Bool)) := by
            have hq2 : (L.step a).q = (L.step a').q := hq
            rw [hq2, h1, h2]
        _ = L.step a' := rfl
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      rw [hNEAR, Finset.mem_filter] at ha
      have hqS : (L.step a).q.1 ∈ S := (hL.edges a).1
      unfold patch
      rw [Set.Finite.mem_toFinset]
      exact ⟨hqS, ha.2⟩
    · intro a _
      simp
    · intro q _ _
      exact (weight_pos q).le
  calc (∑ a ∈ FIB, weight (L.step a).q *
        (MeasureTheory.volume
          ((L.slot j).meet (L.slot k) (L.step a).q)).toReal)
      = ∑ a ∈ NEAR, weight (L.step a).q *
          (MeasureTheory.volume
            ((L.slot j).meet (L.slot k) (L.step a).q)).toReal := hsum_eq
    _ ≤ min (L.slot j).ℓ (L.slot k).ℓ *
          ∑ a ∈ NEAR, weight (L.step a).q := hnear_le
    _ ≤ min (L.slot j).ℓ (L.slot k).ℓ *
          ∑ q ∈ patch S D, weight q :=
        mul_le_mul_of_nonneg_left hweight_le hmin_nonneg
    _ ≤ min (L.slot j).ℓ (L.slot k).ℓ * (C * Real.exp (D / 2)) :=
        mul_le_mul_of_nonneg_left (hpatch D) hmin_nonneg
    _ = C * min (L.slot j).ℓ (L.slot k).ℓ * Real.exp (D / 2) := by ring

lemma trap_nonneg {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (L : Layout I E) (j k : I × Bool) :
    (0 : ℝ) ≤ ∑ a ∈ Finset.univ.filter
        (fun a => (L.step a).low = j ∧ (L.step a).high = k),
        weight (L.step a).q *
          (MeasureTheory.volume
            ((L.slot j).meet (L.slot k) (L.step a).q)).toReal :=
  Finset.sum_nonneg fun a _ =>
    mul_nonneg (weight_pos _).le ENNReal.toReal_nonneg

lemma cross_ge (q q' : Strip) :
    (1 / 2) * (q.m * q'.m * q.b * q'.b) * Real.exp ((q'.x - q.x) / 2) *
        q.ℓ * q'.ℓ ≤
      (q.m * q.b) * (q'.m * q'.b) * Real.exp ((q'.x - q.x) / 2) *
        (1 - Real.exp (-q.ℓ)) * q'.ℓ := by
  have hcc : (0 : ℝ) ≤ (q.m * q'.m * q.b * q'.b) *
      Real.exp ((q'.x - q.x) / 2) :=
    mul_nonneg (cc_nonneg q q') (Real.exp_pos _).le
  have h1 : (q.ℓ / 2) * q'.ℓ ≤ (1 - Real.exp (-q.ℓ)) * q'.ℓ :=
    mul_le_mul_of_nonneg_right
      (one_sub_exp_ge q.pos (by linarith only [q.short])) q'.pos.le
  have h2 := mul_le_mul_of_nonneg_left h1 hcc
  calc (1 / 2) * (q.m * q'.m * q.b * q'.b) *
        Real.exp ((q'.x - q.x) / 2) * q.ℓ * q'.ℓ
      = ((q.m * q'.m * q.b * q'.b) * Real.exp ((q'.x - q.x) / 2)) *
          ((q.ℓ / 2) * q'.ℓ) := by ring
    _ ≤ ((q.m * q'.m * q.b * q'.b) * Real.exp ((q'.x - q.x) / 2)) *
          ((1 - Real.exp (-q.ℓ)) * q'.ℓ) := h2
    _ = (q.m * q.b) * (q'.m * q'.b) * Real.exp ((q'.x - q.x) / 2) *
          (1 - Real.exp (-q.ℓ)) * q'.ℓ := by ring

lemma min_sq_le (q q' : Strip) :
    (min q.ℓ q'.ℓ) ^ 2 ≤ q.ℓ * q'.ℓ := by
  have h := mul_le_mul (min_le_left q.ℓ q'.ℓ) (min_le_right q.ℓ q'.ℓ)
    (le_min q.pos.le q'.pos.le) q.pos.le
  nlinarith only [h]

lemma partition {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} (R : Tracks S θ)
    (L : Layout I E) (χ : Color) :
    L.reward R χ = ∑ j, ∑ k, (∑ a ∈ Finset.univ.filter
        (fun a => (L.step a).low = j ∧ (L.step a).high = k),
        (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) := by
  classical
  unfold Layout.reward
  calc (∑ a, (L.slot (L.step a).low).reward (L.slot (L.step a).high)
          L.d R χ (L.step a).q)
      = ∑ jk ∈ (Finset.univ : Finset (I × Bool)) ×ˢ
            (Finset.univ : Finset (I × Bool)),
          ∑ a ∈ Finset.univ.filter
              (fun a => ((L.step a).low, (L.step a).high) = jk),
            (L.slot (L.step a).low).reward (L.slot (L.step a).high)
              L.d R χ (L.step a).q :=
        (Finset.sum_fiberwise_of_maps_to
          (g := fun a => ((L.step a).low, (L.step a).high))
          (fun a _ => Finset.mem_product.mpr
            ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
          (fun a => (L.slot (L.step a).low).reward
            (L.slot (L.step a).high) L.d R χ (L.step a).q)).symm
    _ = ∑ j, ∑ k, (∑ a ∈ Finset.univ.filter
            (fun a => (L.step a).low = j ∧ (L.step a).high = k),
          (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr ?_ fun a ha => ?_
        · refine Finset.filter_congr fun a _ => ?_
          constructor
          · intro h1
            exact ⟨(Prod.ext_iff.mp h1).1, (Prod.ext_iff.mp h1).2⟩
          · rintro ⟨h1, h2⟩
            exact Prod.ext h1 h2
        · rw [Finset.mem_filter] at ha
          rw [ha.2.1, ha.2.2]


lemma diag_exact (q : Strip) (d : Recipe) :
    q.diag d = q.ℓ * (q.b * q.m) ^ 2 * q.taxLog d := by
  unfold Strip.diag
  ring

lemma tax_ge_log (q : Strip) (d : Recipe) :
    Real.log (2 / q.ℓ) ≤ q.taxLog d := by
  unfold Strip.taxLog
  apply Real.log_le_log (div_pos (by norm_num) q.pos)
  rw [div_le_div_iff₀ q.pos (mul_pos d.jitter q.pos)]
  have hηn : d.η ≤ (d.N : ℝ) := by linarith only [d.small, d.casts]
  have h := mul_le_mul_of_nonneg_right hηn q.pos.le
  nlinarith only [h]

lemma log20_pos : (0 : ℝ) < Real.log 20 :=
  Real.log_pos (by norm_num)

lemma tax_ge_log20 (q : Strip) (d : Recipe) :
    Real.log 20 ≤ q.taxLog d := by
  refine le_trans ?_ (tax_ge_log q d)
  apply Real.log_le_log (by norm_num)
  rw [le_div_iff₀ q.pos]
  linarith only [q.short]

lemma blemish_lower (q : Strip) (d : Recipe) :
    32 * Real.log 20 * (q.m * q.b) ^ 2 * q.ℓ ≤ blemish q := by
  have hexact := (Conjectures.Bsd.ClosureHwBlemishExactCostCover.1 q d).1
  have h1 : q.ℓ / 2 ≤ 1 - Real.exp (-q.ℓ) :=
    one_sub_exp_ge q.pos (by linarith only [q.short])
  have h2 : Real.log 20 ≤ Real.log (2 / q.ℓ) := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ q.pos]
    linarith only [q.short]
  have hcoef : (0 : ℝ) ≤ 64 * (q.m * q.b) ^ 2 := by positivity
  have hprod : (q.ℓ / 2) * Real.log 20 ≤
      (1 - Real.exp (-q.ℓ)) * Real.log (2 / q.ℓ) :=
    mul_le_mul h1 h2 log20_pos.le (by linarith only [h1, q.pos])
  calc 32 * Real.log 20 * (q.m * q.b) ^ 2 * q.ℓ
      = (64 * (q.m * q.b) ^ 2) * ((q.ℓ / 2) * Real.log 20) := by ring
    _ ≤ (64 * (q.m * q.b) ^ 2) *
          ((1 - Real.exp (-q.ℓ)) * Real.log (2 / q.ℓ)) :=
        mul_le_mul_of_nonneg_left hprod hcoef
    _ = blemish q := by rw [hexact]; ring

lemma sqrt_blemish_ge (q q' : Strip) (d : Recipe) :
    32 * Real.log 20 * (q.m * q'.m * q.b * q'.b) * min q.ℓ q'.ℓ ≤
      Real.sqrt (blemish q * blemish q') := by
  have hcc := cc_nonneg q q'
  have hmin : (0 : ℝ) ≤ min q.ℓ q'.ℓ := le_min q.pos.le q'.pos.le
  have hleft_nonneg : (0 : ℝ) ≤
      32 * Real.log 20 * (q.m * q'.m * q.b * q'.b) * min q.ℓ q'.ℓ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) log20_pos.le) hcc) hmin
  refine Real.le_sqrt_of_sq_le ?_
  have hlow := blemish_lower q d
  have hlow' := blemish_lower q' d
  have hlow_nonneg : (0 : ℝ) ≤ 32 * Real.log 20 * (q.m * q.b) ^ 2 * q.ℓ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) log20_pos.le)
      (sq_nonneg _)) q.pos.le
  have hlow'_nonneg : (0 : ℝ) ≤
      32 * Real.log 20 * (q'.m * q'.b) ^ 2 * q'.ℓ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) log20_pos.le)
      (sq_nonneg _)) q'.pos.le
  have hprod := mul_le_mul hlow hlow' hlow'_nonneg
    (le_trans hlow_nonneg hlow)
  have hminsq := min_sq_le q q'
  have hfactor : (0 : ℝ) ≤ (32 * Real.log 20) ^ 2 *
      (q.m * q'.m * q.b * q'.b) ^ 2 := by positivity
  have hstep := mul_le_mul_of_nonneg_left hminsq hfactor
  calc (32 * Real.log 20 * (q.m * q'.m * q.b * q'.b) * min q.ℓ q'.ℓ) ^ 2
      = ((32 * Real.log 20) ^ 2 * (q.m * q'.m * q.b * q'.b) ^ 2) *
          (min q.ℓ q'.ℓ) ^ 2 := by ring
    _ ≤ ((32 * Real.log 20) ^ 2 * (q.m * q'.m * q.b * q'.b) ^ 2) *
          (q.ℓ * q'.ℓ) := hstep
    _ = (32 * Real.log 20 * (q.m * q.b) ^ 2 * q.ℓ) *
          (32 * Real.log 20 * (q'.m * q'.b) ^ 2 * q'.ℓ) := by ring
    _ ≤ blemish q * blemish q' := hprod

lemma sqrt_diag_ge (q q' : Strip) (d : Recipe) :
    (q.m * q'.m * q.b * q'.b) * min q.ℓ q'.ℓ *
        Real.sqrt (q.taxLog d * q'.taxLog d) ≤
      Real.sqrt (q.diag d * q'.diag d) := by
  have hcc := cc_nonneg q q'
  have hmin : (0 : ℝ) ≤ min q.ℓ q'.ℓ := le_min q.pos.le q'.pos.le
  have htax : (0 : ℝ) ≤ q.taxLog d :=
    le_trans log20_pos.le (tax_ge_log20 q d)
  have htax' : (0 : ℝ) ≤ q'.taxLog d :=
    le_trans log20_pos.le (tax_ge_log20 q' d)
  have hleft_nonneg : (0 : ℝ) ≤ (q.m * q'.m * q.b * q'.b) *
      min q.ℓ q'.ℓ * Real.sqrt (q.taxLog d * q'.taxLog d) :=
    mul_nonneg (mul_nonneg hcc hmin) (Real.sqrt_nonneg _)
  refine Real.le_sqrt_of_sq_le ?_
  have hminsq := min_sq_le q q'
  have hfactor : (0 : ℝ) ≤ (q.m * q'.m * q.b * q'.b) ^ 2 *
      (q.taxLog d * q'.taxLog d) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg htax htax')
  have hstep := mul_le_mul_of_nonneg_left hminsq hfactor
  calc ((q.m * q'.m * q.b * q'.b) * min q.ℓ q'.ℓ *
        Real.sqrt (q.taxLog d * q'.taxLog d)) ^ 2
      = ((q.m * q'.m * q.b * q'.b) ^ 2 *
          (q.taxLog d * q'.taxLog d)) * (min q.ℓ q'.ℓ) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg htax htax')]
        ring
    _ ≤ ((q.m * q'.m * q.b * q'.b) ^ 2 *
          (q.taxLog d * q'.taxLog d)) * (q.ℓ * q'.ℓ) := hstep
    _ = q.diag d * q'.diag d := by
        rw [diag_exact q d, diag_exact q' d]; ring


lemma diag_nonneg (q : Strip) (d : Recipe) : (0 : ℝ) ≤ q.diag d := by
  rw [diag_exact q d]
  exact mul_nonneg (mul_nonneg q.pos.le (sq_nonneg _))
    (le_trans log20_pos.le (tax_ge_log20 q d))

lemma cross_nonneg (q q' : Strip) :
    (0 : ℝ) ≤ (q.m * q.b) * (q'.m * q'.b) *
      Real.exp ((q'.x - q.x) / 2) * (1 - Real.exp (-q.ℓ)) * q'.ℓ := by
  have hb : (0 : ℝ) ≤ q.b := by linarith only [strip_b_ge q]
  have hb' : (0 : ℝ) ≤ q'.b := by linarith only [strip_b_ge q']
  have h1 : (0 : ℝ) ≤ 1 - Real.exp (-q.ℓ) := by
    have h := one_sub_exp_ge q.pos (by linarith only [q.short])
    linarith only [h, q.pos]
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg q.weight.le hb)
          (mul_nonneg q'.weight.le hb'))
        (Real.exp_pos _).le)
      h1)
    q'.pos.le

lemma sqrt_diag_prod_le (q q' : Strip) (d : Recipe) :
    Real.sqrt (q.diag d * q'.diag d) ≤
      (q.diag d + q'.diag d) / 2 := by
  calc Real.sqrt (q.diag d * q'.diag d)
      ≤ Real.sqrt (((q.diag d + q'.diag d) / 2) ^ 2) := by
        apply Real.sqrt_le_sqrt
        nlinarith only [sq_nonneg (q.diag d - q'.diag d)]
    _ = (q.diag d + q'.diag d) / 2 :=
        Real.sqrt_sq (by
          linarith only [diag_nonneg q d, diag_nonneg q' d])

lemma layoutBlemish_nonneg {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) : 0 ≤ layoutBlemish L := by
  unfold layoutBlemish
  refine Finset.sum_nonneg fun i _ => ?_
  exact (Conjectures.Bsd.ClosureHwClutchScalarKmono.1 (L.slot i) L.d).1

lemma alloc_sum {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    {r : ℝ} (G : Gear r) (K : ℝ) :
    (∑ i, (G.charge * rush L.d none +
        K * (blemish (L.slot i) + 2 * buy (L.slot i) * loss (L.slot i) L.d) -
        recipeEdge L.d G * (L.slot i).mass)) =
      (∑ i : I × Bool, G.charge * rush L.d none) + K * layoutBlemish L +
        2 * K * (∑ i, buy (L.slot i) * loss (L.slot i) L.d) -
        ∑ i, recipeEdge L.d G * (L.slot i).mass := by
  have h1 : (∑ i : I × Bool, (G.charge * rush L.d none +
        K * (blemish (L.slot i) + 2 * buy (L.slot i) * loss (L.slot i) L.d) -
        recipeEdge L.d G * (L.slot i).mass)) =
      (∑ i : I × Bool, G.charge * rush L.d none) +
        (∑ i : I × Bool, K * (blemish (L.slot i) +
          2 * buy (L.slot i) * loss (L.slot i) L.d)) -
        ∑ i : I × Bool, recipeEdge L.d G * (L.slot i).mass := by
    calc (∑ i : I × Bool, (G.charge * rush L.d none +
            K * (blemish (L.slot i) +
              2 * buy (L.slot i) * loss (L.slot i) L.d) -
            recipeEdge L.d G * (L.slot i).mass))
        = (∑ i : I × Bool, (G.charge * rush L.d none +
            K * (blemish (L.slot i) +
              2 * buy (L.slot i) * loss (L.slot i) L.d))) -
            ∑ i : I × Bool, recipeEdge L.d G * (L.slot i).mass :=
          Finset.sum_sub_distrib (s := (Finset.univ : Finset (I × Bool))) _ _
      _ = (∑ i : I × Bool, G.charge * rush L.d none) +
            (∑ i : I × Bool, K * (blemish (L.slot i) +
              2 * buy (L.slot i) * loss (L.slot i) L.d)) -
            ∑ i : I × Bool, recipeEdge L.d G * (L.slot i).mass := by
          rw [Finset.sum_add_distrib]
  have h2 : (∑ i : I × Bool, K * (blemish (L.slot i) +
        2 * buy (L.slot i) * loss (L.slot i) L.d)) =
      K * layoutBlemish L +
        2 * K * ∑ i : I × Bool, buy (L.slot i) * loss (L.slot i) L.d := by
    calc (∑ i : I × Bool, K * (blemish (L.slot i) +
            2 * buy (L.slot i) * loss (L.slot i) L.d))
        = ∑ i : I × Bool, (K * blemish (L.slot i) +
            2 * K * (buy (L.slot i) * loss (L.slot i) L.d)) := by
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i : I × Bool, K * blemish (L.slot i)) +
            ∑ i : I × Bool, 2 * K * (buy (L.slot i) * loss (L.slot i) L.d) :=
          Finset.sum_add_distrib (s := (Finset.univ : Finset (I × Bool)))
      _ = K * layoutBlemish L +
            2 * K * ∑ i : I × Bool, buy (L.slot i) * loss (L.slot i) L.d := by
          unfold layoutBlemish
          rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [h1, h2]
  ring

lemma epsilon_debit {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    (S : Set Nat.Primes) (hL : L.Legal S) {r : ℝ} (G : Gear r)
    (ε : ℝ) (hε : 0 < ε) :
    (∑ i, recipeEdge L.d G * (L.slot i).mass) ≤
      ε * L.cover + G.g ^ 2 / (1000000 * ε) := by
  obtain ⟨hA2, hmass_le, -⟩ :=
    Conjectures.Bsd.ClosureHwCoverDebitAggregate.1 L S hL
  obtain ⟨hedge0, hedge_le, -⟩ :=
    Conjectures.Bsd.ClosureHwCoverDebitAggregate.2.1 L S hL G
  have hmass_nonneg : 0 ≤ ∑ j, (L.slot j).mass := by
    have h := (Conjectures.Bsd.ClosureHwClutchScalarKmono.2.1 L
      (fun _ => 0)).2.2.1
    unfold Layout.mass at h
    exact h
  set A : ℝ := ∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
    (L.slot (i, false)).ℓ with hAdef
  have hdebit_eq : (∑ i, recipeEdge L.d G * (L.slot i).mass) =
      recipeEdge L.d G * (∑ j, (L.slot j).mass) := by
    rw [Finset.mul_sum]
  have hdebit_gA : (∑ i, recipeEdge L.d G * (L.slot i).mass) ≤
      G.g * A / 500 := by
    rw [hdebit_eq]
    have h := mul_le_mul hedge_le hmass_le hmass_nonneg G.hg.le
    linarith only [h]
  have hyoung : G.g * A / 500 ≤ ε * L.cover + G.g ^ 2 / (1000000 * ε) := by
    have hsq : 0 ≤ ε * (A - G.g / (1000 * ε)) ^ 2 :=
      mul_nonneg hε.le (sq_nonneg _)
    have heq : ε * (A - G.g / (1000 * ε)) ^ 2 =
        ε * A ^ 2 - G.g * A / 500 + G.g ^ 2 / (1000000 * ε) := by
      field_simp
      ring
    have hεA : ε * A ^ 2 ≤ ε * L.cover :=
      mul_le_mul_of_nonneg_left hA2 hε.le
    linarith only [hsq, heq, hεA]
  linarith only [hdebit_gA, hyoung]



end ClosureHwBadPairLedgerCertAux

open ClosureHwBadPairLedgerCertAux in
theorem Conjectures.Bsd.ClosureHwBadPairLedgerCert : ∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) [Nonempty I], L.Legal S → ∀ {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r) (K : ℝ) (χ : Conjectures.Bsd.SeedTests.Window.Color), 0 < r → 0 ≤ K → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ δ : ℝ, 0 < δ → ((4 * C / δ) * L.cover + 2 * C * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 + (∑ j, ∑ k, if (max (L.slot j).ℓ (L.slot k).ℓ) < δ ∧ Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) < Real.exp (((L.slot k).x - (L.slot j).x) / 2) then (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) else 0)) + (((r + G.m) * Real.exp (-(r / G.m))) ^ 2 / (1000000 * ε)) ≤ (∑ i : I × Bool, G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none) + K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L + 2 * K * (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) + G.charge / 2 + (1 - ε) * L.cover + K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ → ((4 * C / δ) * L.cover + 2 * C * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 + (∑ j, ∑ k, if (max (L.slot j).ℓ (L.slot k).ℓ) < δ ∧ Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) < Real.exp (((L.slot k).x - (L.slot j).x) / 2) then (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) else 0)) / 2 + (((r + G.m) * Real.exp (-(r / G.m))) ^ 2 / (1000000 * ε)) ≤ (∑ i : I × Bool, G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none) + K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L + 2 * K * (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) + G.charge / 2 + (1 / 2 - ε) * L.cover + K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ / 2 → (∃ scores : I × Bool → Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Reg L.d → ℝ, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.LedgerCert L G R χ K scores) ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind L.d * (L.reward R χ - L.cover - K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ) ≤ (∑ i, (G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none + K * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish (L.slot i) + 2 * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) - Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass)) + (G.charge * (∑ j : Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Run L.d, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.peak L.d j ^ 2 / Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.tag L.d j) + K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L / 4) ∧ (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) ≤ ε * L.cover + (((r + G.m) * Real.exp (-(r / G.m))) ^ 2 / (1000000 * ε)) ∧ G.g ≤ (r + G.m) * Real.exp (-(r / G.m)) ∧ 2 * r ≤ G.charge ∧ G.charge ≤ 15 * r ∧ L.reward R χ ≤ ((4 * C / δ) * L.cover + 2 * C * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 + (∑ j, ∑ k, if (max (L.slot j).ℓ (L.slot k).ℓ) < δ ∧ Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) < Real.exp (((L.slot k).x - (L.slot j).x) / 2) then (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) else 0)) := by
  intro S hKF
  obtain ⟨C, hC, hpatch⟩ := hKF.patch_mass
  refine ⟨C, hC, fun θ => ?_⟩
  obtain ⟨R, hgauss, hfiber⟩ :=
    Conjectures.Bsd.ClosureHwMeetTrapezoidFiber.2 S θ
  refine ⟨R, hgauss, ?_⟩
  intro I E _ _ _ L _ hL r G K χ hr hK ε hε hεhalf δ hδ hcmp1 hcmp2
  classical

  obtain ⟨Cp, Cz, -, -, nPS, hPS⟩ :=
    Conjectures.Bsd.ClosureHwPairSumCoverCross S hKF
  obtain ⟨Rps, -, hps⟩ := hPS θ
  have hcover_eq : L.cover = ∑ j, ∑ k,
      (((L.slot j).m * (L.slot j).b) * ((L.slot k).m * (L.slot k).b) *
        Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
        (1 - Real.exp (-(L.slot j).ℓ)) * (L.slot k).ℓ) :=
    (hps L hL χ).2.2.2.2.1
  have hdiag_sum : (∑ j, ∑ k,
        Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d)) =
      (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    exact (Real.sqrt_mul (diag_nonneg (L.slot j) L.d) _).symm

  have hpair : ∀ j k : I × Bool,
      (∑ a ∈ Finset.univ.filter
          (fun a => (L.step a).low = j ∧ (L.step a).high = k),
          (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤
        2 * C * ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
          min (L.slot j).ℓ (L.slot k).ℓ *
          Real.exp (((L.slot k).x - (L.slot j).x) / 2) ∧
      (Real.exp (((L.slot k).x - (L.slot j).x) / 2) ≤
        Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) →
        (∑ a ∈ Finset.univ.filter
            (fun a => (L.step a).low = j ∧ (L.step a).high = k),
            (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤
          2 * C * Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d)) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ max (L.slot j).ℓ (L.slot k).ℓ →
        (∑ a ∈ Finset.univ.filter
            (fun a => (L.step a).low = j ∧ (L.step a).high = k),
            (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤
          (4 * C / δ) * (((L.slot j).m * (L.slot j).b) *
            ((L.slot k).m * (L.slot k).b) *
            Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
            (1 - Real.exp (-(L.slot j).ℓ)) * (L.slot k).ℓ)) := by
    intro j k
    have htrap := trap_patch_bound hpatch L hL j k
    have hfib0 := (hfiber L hL χ j k).2.2.1
    have hcc := cc_nonneg (L.slot j) (L.slot k)
    have htrap0 := trap_nonneg L j k
    have hfib : (∑ a ∈ Finset.univ.filter
            (fun a => (L.step a).low = j ∧ (L.step a).high = k),
            (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤
          2 * C * ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
            min (L.slot j).ℓ (L.slot k).ℓ *
            Real.exp (((L.slot k).x - (L.slot j).x) / 2) := by
      have hstep1 := hfib0.trans (mul_le_mul_of_nonneg_right
        (coeff_absorb (L.slot j) (L.slot k)) htrap0)
      have hstep2 := mul_le_mul_of_nonneg_left htrap
        (show (0 : ℝ) ≤ 2 * ((L.slot j).m * (L.slot k).m * (L.slot j).b *
          (L.slot k).b) from mul_nonneg (by norm_num) hcc)
      refine hstep1.trans ?_
      calc (2 * ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b)) *
            (∑ a ∈ Finset.univ.filter
              (fun a => (L.step a).low = j ∧ (L.step a).high = k),
              weight (L.step a).q *
                (MeasureTheory.volume
                  ((L.slot j).meet (L.slot k) (L.step a).q)).toReal)
          ≤ (2 * ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b)) *
              (C * min (L.slot j).ℓ (L.slot k).ℓ *
                Real.exp (((L.slot k).x - (L.slot j).x) / 2)) := hstep2
        _ = 2 * C * ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
              min (L.slot j).ℓ (L.slot k).ℓ *
              Real.exp (((L.slot k).x - (L.slot j).x) / 2) := by ring
    have hexp0 : (0 : ℝ) ≤ Real.exp (((L.slot k).x - (L.slot j).x) / 2) :=
      (Real.exp_pos _).le
    have hdiag : Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) *
          (∑ a ∈ Finset.univ.filter
            (fun a => (L.step a).low = j ∧ (L.step a).high = k),
            (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤
        2 * C * Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
          Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d) := by
      have h1 := mul_le_mul_of_nonneg_left hfib
        (show (0 : ℝ) ≤ Real.sqrt ((L.slot j).taxLog L.d *
          (L.slot k).taxLog L.d) from Real.sqrt_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left
        (sqrt_diag_ge (L.slot j) (L.slot k) L.d)
        (show (0 : ℝ) ≤ 2 * C * Real.exp (((L.slot k).x - (L.slot j).x) / 2) from
          mul_nonneg (mul_nonneg (by norm_num) hC.le) hexp0)
      refine h1.trans ?_
      calc Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) *
            (2 * C * ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
              min (L.slot j).ℓ (L.slot k).ℓ *
              Real.exp (((L.slot k).x - (L.slot j).x) / 2))
          = (2 * C * Real.exp (((L.slot k).x - (L.slot j).x) / 2)) *
              (((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
                min (L.slot j).ℓ (L.slot k).ℓ *
                Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d)) := by
            ring
        _ ≤ (2 * C * Real.exp (((L.slot k).x - (L.slot j).x) / 2)) *
              Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d) := h2
        _ = 2 * C * Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
              Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d) := by ring
    have hcover : ∀ δ : ℝ, 0 < δ →
        δ ≤ max (L.slot j).ℓ (L.slot k).ℓ →
        (∑ a ∈ Finset.univ.filter
            (fun a => (L.step a).low = j ∧ (L.step a).high = k),
            (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤
          (4 * C / δ) * (((L.slot j).m * (L.slot j).b) *
            ((L.slot k).m * (L.slot k).b) *
            Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
            (1 - Real.exp (-(L.slot j).ℓ)) * (L.slot k).ℓ) := by
      intro δ hδ hδmax
      have hcross := cross_ge (L.slot j) (L.slot k)
      have hmin_nonneg : (0 : ℝ) ≤ min (L.slot j).ℓ (L.slot k).ℓ :=
        le_min (L.slot j).pos.le (L.slot k).pos.le
      have hprod : min (L.slot j).ℓ (L.slot k).ℓ * δ ≤
          (L.slot j).ℓ * (L.slot k).ℓ := by
        calc min (L.slot j).ℓ (L.slot k).ℓ * δ
            ≤ min (L.slot j).ℓ (L.slot k).ℓ *
                max (L.slot j).ℓ (L.slot k).ℓ :=
              mul_le_mul_of_nonneg_left hδmax hmin_nonneg
          _ = (L.slot j).ℓ * (L.slot k).ℓ := min_mul_max _ _
      have hcoef : (0 : ℝ) ≤ (1 / 2) *
          ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
          Real.exp (((L.slot k).x - (L.slot j).x) / 2) :=
        mul_nonneg (mul_nonneg (by norm_num) hcc) hexp0
      have hcross2 : (1 / 2) *
            ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
            Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
            (min (L.slot j).ℓ (L.slot k).ℓ * δ) ≤
          ((L.slot j).m * (L.slot j).b) * ((L.slot k).m * (L.slot k).b) *
            Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
            (1 - Real.exp (-(L.slot j).ℓ)) * (L.slot k).ℓ := by
        refine le_trans ?_ hcross
        have h1 := mul_le_mul_of_nonneg_left hprod hcoef
        calc (1 / 2) *
              ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
              Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
              (min (L.slot j).ℓ (L.slot k).ℓ * δ)
            = ((1 / 2) *
                ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
                Real.exp (((L.slot k).x - (L.slot j).x) / 2)) *
                (min (L.slot j).ℓ (L.slot k).ℓ * δ) := by ring
          _ ≤ ((1 / 2) *
                ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
                Real.exp (((L.slot k).x - (L.slot j).x) / 2)) *
                ((L.slot j).ℓ * (L.slot k).ℓ) := h1
          _ = (1 / 2) *
                ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
                Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
                (L.slot j).ℓ * (L.slot k).ℓ := by ring
      have hdiv_nonneg : (0 : ℝ) ≤ 4 * C / δ :=
        div_nonneg (mul_nonneg (by norm_num) hC.le) hδ.le
      have h1 := mul_le_mul_of_nonneg_left hcross2 hdiv_nonneg
      refine hfib.trans ?_
      calc 2 * C * ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
            min (L.slot j).ℓ (L.slot k).ℓ *
            Real.exp (((L.slot k).x - (L.slot j).x) / 2)
          = (4 * C / δ) * ((1 / 2) *
              ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
              Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
              (min (L.slot j).ℓ (L.slot k).ℓ * δ)) := by
            field_simp
            ring
        _ ≤ (4 * C / δ) * (((L.slot j).m * (L.slot j).b) *
              ((L.slot k).m * (L.slot k).b) *
              Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
              (1 - Real.exp (-(L.slot j).ℓ)) * (L.slot k).ℓ) := h1
    have htax_pos : (0 : ℝ) < Real.sqrt ((L.slot j).taxLog L.d *
        (L.slot k).taxLog L.d) := by
      apply Real.sqrt_pos.mpr
      exact mul_pos
        (lt_of_lt_of_le log20_pos (tax_ge_log20 (L.slot j) L.d))
        (lt_of_lt_of_le log20_pos (tax_ge_log20 (L.slot k) L.d))
    have hthresh_tax : Real.exp (((L.slot k).x - (L.slot j).x) / 2) ≤
          Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) →
        (∑ a ∈ Finset.univ.filter
            (fun a => (L.step a).low = j ∧ (L.step a).high = k),
            (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤
          2 * C * Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d) := by
      intro hthr
      have hcoef : (0 : ℝ) ≤ 2 * C *
          Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d) :=
        mul_nonneg (mul_nonneg (by norm_num) hC.le) (Real.sqrt_nonneg _)
      have h1 := mul_le_mul_of_nonneg_left hthr hcoef
      have h2 : Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) *
            (∑ a ∈ Finset.univ.filter
              (fun a => (L.step a).low = j ∧ (L.step a).high = k),
              (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤
          Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) *
            (2 * C * Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d)) := by
        refine hdiag.trans ?_
        calc 2 * C * Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
              Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d)
            = (2 * C * Real.sqrt ((L.slot j).diag L.d *
                (L.slot k).diag L.d)) *
                Real.exp (((L.slot k).x - (L.slot j).x) / 2) := by ring
          _ ≤ (2 * C * Real.sqrt ((L.slot j).diag L.d *
                (L.slot k).diag L.d)) *
                Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) := h1
          _ = Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) *
                (2 * C * Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d)) := by
              ring
      exact le_of_mul_le_mul_left h2 htax_pos
    exact ⟨hfib, hthresh_tax, hcover⟩

  have hreward_bad : L.reward R χ ≤ (4 * C / δ) * L.cover +
      2 * C * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 +
      (∑ j, ∑ k, if max (L.slot j).ℓ (L.slot k).ℓ < δ ∧
          Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) <
            Real.exp (((L.slot k).x - (L.slot j).x) / 2)
        then (∑ a ∈ Finset.univ.filter
            (fun a => (L.step a).low = j ∧ (L.step a).high = k),
            (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) else 0) := by
    have hpoint : ∀ j k : I × Bool,
        (∑ a ∈ Finset.univ.filter
            (fun a => (L.step a).low = j ∧ (L.step a).high = k),
            (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤
          (4 * C / δ) * (((L.slot j).m * (L.slot j).b) *
            ((L.slot k).m * (L.slot k).b) *
            Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
            (1 - Real.exp (-(L.slot j).ℓ)) * (L.slot k).ℓ) +
          2 * C * Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d) +
          (if max (L.slot j).ℓ (L.slot k).ℓ < δ ∧
              Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) <
                Real.exp (((L.slot k).x - (L.slot j).x) / 2)
            then (∑ a ∈ Finset.univ.filter
                (fun a => (L.step a).low = j ∧ (L.step a).high = k),
                (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) else 0) := by
      intro j k
      have hcross_nonneg : (0 : ℝ) ≤ (4 * C / δ) *
          (((L.slot j).m * (L.slot j).b) * ((L.slot k).m * (L.slot k).b) *
            Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
            (1 - Real.exp (-(L.slot j).ℓ)) * (L.slot k).ℓ) :=
        mul_nonneg
          (div_nonneg (mul_nonneg (by norm_num) hC.le) Hδ.le)
          (cross_nonneg (L.slot j) (L.slot k))
      have hdiag_nonneg : (0 : ℝ) ≤ 2 * C *
          Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d) :=
        mul_nonneg (mul_nonneg (by norm_num) hC.le) (Real.sqrt_nonneg _)
      by_cases hbad : max (L.slot j).ℓ (L.slot k).ℓ < δ ∧
          Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) <
            Real.exp (((L.slot k).x - (L.slot j).x) / 2)
      · rw [if_pos hbad]
        linarith only [hcross_nonneg, hdiag_nonneg]
      · rw [if_neg hbad]
        by_cases hmax : δ ≤ max (L.slot j).ℓ (L.slot k).ℓ
        · have h1 := (hpair j k).2.2 δ Hδ hmax
          linarith only [h1, hdiag_nonneg]
        · push_neg at hmax
          have hthr : Real.exp (((L.slot k).x - (L.slot j).x) / 2) ≤
              Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) :=
            le_of_not_gt (fun hgt => hbad ⟨hmax, hgt⟩)
          have h1 := (hpair j k).2.1 hthr
          linarith only [h1, hcross_nonneg]
    calc L.reward R χ
        = ∑ j, ∑ k, (∑ a ∈ Finset.univ.filter
            (fun a => (L.step a).low = j ∧ (L.step a).high = k),
            (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) :=
          partition R L χ
      _ ≤ ∑ j, ∑ k, ((4 * C / δ) * (((L.slot j).m * (L.slot j).b) *
              ((L.slot k).m * (L.slot k).b) *
              Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
              (1 - Real.exp (-(L.slot j).ℓ)) * (L.slot k).ℓ) +
            2 * C * Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d) +
            (if max (L.slot j).ℓ (L.slot k).ℓ < δ ∧
                Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) <
                  Real.exp (((L.slot k).x - (L.slot j).x) / 2)
              then (∑ a ∈ Finset.univ.filter
                  (fun a => (L.step a).low = j ∧ (L.step a).high = k),
                  (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) else 0)) :=
          Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun k _ => hpoint j k
      _ = (4 * C / δ) * L.cover +
            2 * C * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 +
            (∑ j, ∑ k, if max (L.slot j).ℓ (L.slot k).ℓ < δ ∧
                Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) <
                  Real.exp (((L.slot k).x - (L.slot j).x) / 2)
              then (∑ a ∈ Finset.univ.filter
                  (fun a => (L.step a).low = j ∧ (L.step a).high = k),
                  (L.slot j).reward (L.slot k) L.d R χ (L.step a).q)
                else 0) := by
          rw [hcover_eq, ← hdiag_sum]
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

  have hgear := Conjectures.Bsd.ClosureHwGearGainBracketUpper.2 G hr
  have hg_bound : G.g ≤ (r + G.m) * Real.exp (-(r / G.m)) :=
    hgear.2.2.1
  have hcharge_lo : 2 * r ≤ G.charge := hgear.2.2.2.1
  have hcharge_hi : G.charge ≤ 15 * r := hgear.2.2.2.2.1
  have hdebit_eps := epsilon_debit L S hL G ε hε
  have hconst : G.g ^ 2 / (1000000 * ε) ≤
      ((r + G.m) * Real.exp (-(r / G.m))) ^ 2 / (1000000 * ε) := by
    have hsq : G.g ^ 2 ≤ ((r + G.m) * Real.exp (-(r / G.m))) ^ 2 :=
      pow_le_pow_left₀ G.hg.le hg_bound 2
    have hden : (0 : ℝ) < 1000000 * ε :=
      mul_pos (by norm_num) hε
    calc G.g ^ 2 / (1000000 * ε)
        = G.g ^ 2 * (1000000 * ε)⁻¹ := div_eq_mul_inv _ _
      _ ≤ ((r + G.m) * Real.exp (-(r / G.m))) ^ 2 *
            (1000000 * ε)⁻¹ :=
          mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr hden.le)
      _ = ((r + G.m) * Real.exp (-(r / G.m))) ^ 2 /
            (1000000 * ε) := (div_eq_mul_inv _ _).symm
  have hdebit : (∑ i, recipeEdge L.d G * (L.slot i).mass) ≤
      ε * L.cover +
        ((r + G.m) * Real.exp (-(r / G.m))) ^ 2 / (1000000 * ε) := by
    linarith only [hdebit_eps, hconst]
  have hLB0 := layoutBlemish_nonneg L
  obtain ⟨-, -, hpeak, -, hwind_lo, hwind_hi⟩ :=
    Conjectures.Bsd.ClosureHwTourSlackAllocation.1 L.d
  have hcharge : 0 ≤ G.charge := G.charge_nonneg hr
  have hslack : G.charge / 2 ≤
      G.charge * (∑ j : Run L.d, peak L.d j ^ 2 / tag L.d j) +
        K * layoutBlemish L / 4 := by
    have h1 : G.charge / 2 ≤
        G.charge * (∑ j : Run L.d, peak L.d j ^ 2 / tag L.d j) := by
      have h2 := mul_le_mul_of_nonneg_left hpeak hcharge
      have h3 : G.charge * (1 / 2) ≤ G.charge * wind L.d :=
        mul_le_mul_of_nonneg_left hwind_lo hcharge
      linarith only [h2, h3]
    have h4 : 0 ≤ K * layoutBlemish L / 4 :=
      div_nonneg (mul_nonneg hK hLB0) (by norm_num)
    linarith only [h1, h4]
  have hscalar : wind L.d *
      (L.reward R χ - L.cover - K * layoutError L θ) ≤
      (∑ i, (G.charge * rush L.d none +
        K * (blemish (L.slot i) + 2 * buy (L.slot i) * loss (L.slot i) L.d) -
        recipeEdge L.d G * (L.slot i).mass)) +
      (G.charge * (∑ j : Run L.d, peak L.d j ^ 2 / tag L.d j) +
        K * layoutBlemish L / 4) := by
    rw [alloc_sum L G K]
    by_cases hb : 0 ≤ L.reward R χ - L.cover - K * layoutError L θ
    · have hwind_le : wind L.d *
          (L.reward R χ - L.cover - K * layoutError L θ) ≤
          ((4 * C / δ) * L.cover +
            2 * C * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 +
            (∑ j, ∑ k, if max (L.slot j).ℓ (L.slot k).ℓ < δ ∧
                Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) <
                  Real.exp (((L.slot k).x - (L.slot j).x) / 2)
              then (∑ a ∈ Finset.univ.filter
                  (fun a => (L.step a).low = j ∧ (L.step a).high = k),
                  (L.slot j).reward (L.slot k) L.d R χ (L.step a).q)
                else 0)) -
            L.cover - K * layoutError L θ := by
        have h1 : wind L.d *
            (L.reward R χ - L.cover - K * layoutError L θ) ≤
            L.reward R χ - L.cover - K * layoutError L θ :=
          mul_le_of_le_one_left hb hwind_hi
        linarith only [h1, hreward_bad]
      linarith only [hwind_le, hcmp1, hdebit, hslack]
    · push_neg at hb
      have hwind_le : wind L.d *
          (L.reward R χ - L.cover - K * layoutError L θ) ≤
          (((4 * C / δ) * L.cover +
            2 * C * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 +
            (∑ j, ∑ k, if max (L.slot j).ℓ (L.slot k).ℓ < δ ∧
                Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) <
                  Real.exp (((L.slot k).x - (L.slot j).x) / 2)
              then (∑ a ∈ Finset.univ.filter
                  (fun a => (L.step a).low = j ∧ (L.step a).high = k),
                  (L.slot j).reward (L.slot k) L.d R χ (L.step a).q)
                else 0)) -
            L.cover - K * layoutError L θ) / 2 := by
        have h1 : wind L.d *
            (L.reward R χ - L.cover - K * layoutError L θ) ≤
            (1 / 2) * (L.reward R χ - L.cover - K * layoutError L θ) :=
          mul_le_mul_of_nonpos_right hwind_lo hb.le
        linarith only [h1, hreward_bad]
      linarith only [hwind_le, hcmp2, hdebit, hslack]
  obtain ⟨hcert, -⟩ :=
    Conjectures.Bsd.ClosureHwTourSlackAllocation.2.2 L G R χ K hr hK hscalar
  exact ⟨hcert, hscalar, hdebit, hg_bound, hcharge_lo, hcharge_hi,
    hreward_bad⟩
