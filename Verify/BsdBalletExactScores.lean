import Mathlib
import Conjectures.Bsd.UpperAbCabAirbudgetSink
import Conjectures.Bsd.UpperAbLedgerClutchBudget

/- BSD Ballet exact scores characterization 2027-01-02.
   The LedgerCert feasibility problem (net/bank/pay) is a finite LP.
   Its Farkas dual collapses to a single scalar: with
     bankCap i = bank RHS i + buy i * (K * loss i),
     payCap j  = pay RHS j / tag j,
   scores exist (nonempty slot index) iff 0 <= sum bankCap + sum payCap.
   In closed form this is the exact scalar bound below, which is strictly
   weaker than the landed allocation scalar bound: it keeps the pay-side
   charge budget `charge * sum peak^2/tag` and the pulse blemish budget
   `K * layoutBlemish / 4` that the allocation ansatz discards (the reason
   the allocation bound is false in the rank/small-eta regime).
   No unconditional supply is claimed: the remaining core is proving the
   exact scalar bound uniformly over legal layouts (the Ballet game). -/

noncomputable section

open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.SeedTests.Window
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace BalletExact

variable {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
variable {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
variable (G : Gear r) (R : Tracks S θ) (χ : Color) (K : ℝ)

/-- Bank RHS for slot `i` in `LedgerCert.bank`. -/
def bankRHS (i : I × Bool) : ℝ :=
  G.charge * rush L.d none +
    K * (blemish (L.slot i) + buy (L.slot i) * loss (L.slot i) L.d) -
    recipeEdge L.d G * (L.slot i).mass

/-- Row capacity: `buy i * (bank bound on scores i none + K * loss i)`. -/
def bankCap (i : I × Bool) : ℝ :=
  bankRHS L G K i + buy (L.slot i) * (K * loss (L.slot i) L.d)

/-- Pay RHS for run `j`, divided by `tag j`. -/
def payCap (j : Run L.d) : ℝ :=
  (G.charge * rush L.d (some j) +
    pulse L.d (some j) * (K * layoutBlemish L) +
    load L.d j ^ 2 * (L.cover + K * layoutError L θ - L.reward R χ)) /
    tag L.d j

/-- LP slack: total row capacity plus total column capacity. -/
def slack : ℝ := (∑ i, bankCap L G K i) + ∑ j, payCap L G R χ K j

/-- Exact scalar bound, closed form of `0 <= slack`. -/
def exactScalar : Prop :=
  wind L.d * (L.reward R χ - L.cover - K * layoutError L θ) ≤
    (Fintype.card (I × Bool) : ℝ) * (G.charge * (16 * L.d.fee)) +
    G.charge * (∑ j, peak L.d j ^ 2 / tag L.d j) +
    (5 / 4) * K * layoutBlemish L +
    2 * K * (∑ i, buy (L.slot i) * loss (L.slot i) L.d) -
    recipeEdge L.d G * L.mass

private lemma tag_pos (j : Run L.d) : 0 < tag L.d j := by
  unfold tag
  positivity

private lemma buy_pos (i : I × Bool) : 0 < buy (L.slot i) :=
  mul_pos (mul_pos (L.slot i).weight (L.slot i).s_pos) (L.slot i).pos

private lemma blemish_nonneg (q : Strip) : 0 ≤ blemish q := by
  have hw : 0 ≤ invWidth q := by
    unfold invWidth
    apply sub_nonneg.mpr
    apply inv_anti₀ q.s_pos
    rw [Strip.s]
    exact Real.exp_le_exp.mpr (le_add_of_nonneg_right q.pos.le)
  have hl : 0 ≤ Real.log (2 / q.ℓ) :=
    Real.log_nonneg ((le_div_iff₀ q.pos).mpr (by linarith only [q.short]))
  exact mul_nonneg (mul_nonneg q.amp_pos.le (mul_nonneg q.amp_pos.le hw)) hl

/-- Necessity: any LedgerCert forces the slack to be nonnegative.
    This is the Farkas dual certificate with weights `buy i` on net+bank
    and `1 / tag j` on pay. -/
theorem slack_nonneg_of_ledgerCert
    (h : ∃ scores : I × Bool → Reg L.d → ℝ, LedgerCert L G R χ K scores) :
    0 ≤ slack L G R χ K := by
  obtain ⟨scores, cert⟩ := h
  have hrow : ∀ i : I × Bool,
      -(∑ j : Run L.d, buy (L.slot i) * scores i (some j)) ≤ bankCap L G K i := by
    intro i
    have hnet := cert.net i
    rw [Fintype.sum_option] at hnet
    have hmul := mul_le_mul_of_nonneg_left hnet (buy_pos L i).le
    have hbank := cert.bank i
    dsimp only [] at hbank
    rw [← Finset.mul_sum]
    unfold bankCap bankRHS
    linarith only [hmul, hbank]
  have hrows := Finset.sum_le_sum (s := Finset.univ) fun i _ => hrow i
  rw [Finset.sum_neg_distrib, Finset.sum_comm] at hrows
  have hcol : ∀ j : Run L.d,
      (∑ i, buy (L.slot i) * scores i (some j)) ≤ payCap L G R χ K j := by
    intro j
    have hpay := cert.pay j
    have ht := tag_pos L j
    unfold payCap
    rw [le_div_iff₀ ht]
    linarith only [hpay]
  have hcols := Finset.sum_le_sum (s := Finset.univ) fun j _ => hcol j
  unfold slack
  linarith only [hrows, hcols]

/-- Sufficiency (nonempty slots): explicit scores from the slack.
    Row sums of `buy i * scores i (some j)` are `-bankCap i` and column
    sums are `payCap j - slack / N`, via the standard row/column-sum
    matrix `x i j = R i / N + Q j / M - T / (M * N)`. -/
theorem ledgerCert_of_slack_nonneg [Nonempty (I × Bool)]
    (h : 0 ≤ slack L G R χ K) :
    ∃ scores : I × Bool → Reg L.d → ℝ, LedgerCert L G R χ K scores := by
  classical
  set M : ℝ := Fintype.card (I × Bool) with hM
  set N : ℝ := Fintype.card (Run L.d) with hN
  have hMpos : 0 < M := by
    rw [hM]
    exact_mod_cast Fintype.card_pos
  have hNpos : 0 < N := by
    rw [hN, Fintype.card_fin]
    exact lt_of_lt_of_le zero_lt_one L.d.casts
  have hMne : M ≠ 0 := hMpos.ne'
  have hNne : N ≠ 0 := hNpos.ne'
  set Rrow : I × Bool → ℝ := fun i => -bankCap L G K i with hRrow
  set Qcol : Run L.d → ℝ := fun j => payCap L G R χ K j - slack L G R χ K / N with hQcol
  set T : ℝ := ∑ i, Rrow i with hT
  have hQsum : ∑ j, Qcol j = T := by
    have h1 : ∑ j, Qcol j = (∑ j, payCap L G R χ K j) - slack L G R χ K := by
      rw [hQcol]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      rw [← hN, mul_div_cancel₀ _ hNpos.ne']
    rw [h1, hT, hRrow]
    simp only [Finset.sum_neg_distrib]
    unfold slack
    ring
  set x : I × Bool → Run L.d → ℝ :=
    fun i j => Rrow i / N + Qcol j / M - T / (M * N) with hx
  have hrow : ∀ i, ∑ j, x i j = Rrow i := by
    intro i
    rw [hx]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div, hQsum, ← hN]
    field_simp
    ring
  have hcol : ∀ j, ∑ i, x i j = Qcol j := by
    intro j
    rw [hx]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div, ← hT, ← hM]
    field_simp
    ring
  refine ⟨fun i j => match j with
    | none => bankRHS L G K i / buy (L.slot i)
    | some k => x i k / buy (L.slot i), ?_⟩
  constructor
  · intro i
    rw [Fintype.sum_option]
    change -(bankRHS L G K i / buy (L.slot i) +
      ∑ j : Run L.d, x i j / buy (L.slot i)) ≤ K * loss (L.slot i) L.d
    rw [← Finset.sum_div, hrow i, hRrow]
    simp only []
    have hb := (buy_pos L i).ne'
    have heq : bankRHS L G K i / buy (L.slot i) +
        -bankCap L G K i / buy (L.slot i) = -(K * loss (L.slot i) L.d) := by
      unfold bankCap
      field_simp
      ring
    rw [heq]
    simp
  · intro i
    change buy (L.slot i) * (bankRHS L G K i / buy (L.slot i)) ≤ _
    rw [mul_div_cancel₀ _ (buy_pos L i).ne']
    exact le_refl _
  · intro j
    have ht := tag_pos L j
    calc tag L.d j * (∑ i, buy (L.slot i) * (x i j / buy (L.slot i)))
        = tag L.d j * Qcol j := by
          rw [← hcol j]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_div_cancel₀ _ (buy_pos L i).ne']
      _ ≤ tag L.d j * payCap L G R χ K j := by
          apply mul_le_mul_of_nonneg_left _ ht.le
          rw [hQcol]
          simp only []
          exact sub_le_self _ (div_nonneg h hNpos.le)
      _ = G.charge * rush L.d (some j) +
            pulse L.d (some j) * (K * layoutBlemish L) +
            load L.d j ^ 2 * (L.cover + K * layoutError L θ - L.reward R χ) := by
          unfold payCap
          rw [mul_div_cancel₀ _ ht.ne']

/-- Empty slot index: scores are vacuous and pay is the charge budget. -/
theorem ledgerCert_of_isEmpty [IsEmpty I] (hr : 0 < r) :
    ∃ scores : I × Bool → Reg L.d → ℝ, LedgerCert L G R χ K scores := by
  have hE : IsEmpty E :=
    ⟨fun a => IsEmpty.elim (L.step a).low.1⟩
  have hrew : L.reward R χ = 0 := by
    unfold Layout.reward
    exact Fintype.sum_isEmpty _
  have hcov : L.cover = 0 := by
    unfold Layout.cover Layout.moment
    rw [Fintype.sum_isEmpty]
    ring
  have hblem : layoutBlemish L = 0 := by
    unfold layoutBlemish
    exact Fintype.sum_isEmpty _
  have herr : layoutError L θ = 0 := by
    unfold layoutError
    rw [hcov, mul_zero]
  refine ⟨fun _ _ => 0, ?_⟩
  constructor
  · intro i
    exact IsEmpty.elim i.1
  · intro i
    exact IsEmpty.elim i.1
  · intro j
    simp only [mul_zero, Finset.sum_const_zero, mul_zero]
    rw [hrew, hcov, hblem, herr]
    have hg : 0 ≤ G.charge * rush L.d (some j) :=
      mul_nonneg (G.charge_nonneg hr) (sq_nonneg (peak L.d j))
    simp only [mul_zero, add_zero, sub_zero, zero_add]
    exact hg

/-- Closed form of the slack. -/
theorem slack_eq :
    slack L G R χ K =
      ((Fintype.card (I × Bool) : ℝ) * (G.charge * (16 * L.d.fee)) +
        G.charge * (∑ j, peak L.d j ^ 2 / tag L.d j) +
        (5 / 4) * K * layoutBlemish L +
        2 * K * (∑ i, buy (L.slot i) * loss (L.slot i) L.d) -
        recipeEdge L.d G * L.mass) -
      wind L.d * (L.reward R χ - L.cover - K * layoutError L θ) := by
  have hN : (0 : ℝ) < L.d.N := lt_of_lt_of_le zero_lt_one L.d.casts
  have hwind : (∑ j : Run L.d, load L.d j ^ 2 / tag L.d j) = wind L.d :=
    (Conjectures.Bsd.UpperAbLedgerClutchBudget.1 L.d).1
  have hpulse : (∑ j : Run L.d, pulse L.d (some j) / tag L.d j) = 1 / 4 := by
    have hterm : ∀ j : Run L.d, pulse L.d (some j) / tag L.d j = 1 / (4 * L.d.N) := by
      intro j
      have ht := (tag_pos L j).ne'
      have hN' : (L.d.N : ℝ) ≠ 0 := hN.ne'
      unfold pulse load
      field_simp
      ring
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hpay : (∑ j, payCap L G R χ K j) =
      G.charge * (∑ j, peak L.d j ^ 2 / tag L.d j) +
      (1 / 4) * (K * layoutBlemish L) +
      wind L.d * (L.cover + K * layoutError L θ - L.reward R χ) := by
    have hterm : ∀ j : Run L.d, payCap L G R χ K j =
        G.charge * (peak L.d j ^ 2 / tag L.d j) +
        (pulse L.d (some j) / tag L.d j) * (K * layoutBlemish L) +
        (load L.d j ^ 2 / tag L.d j) *
          (L.cover + K * layoutError L θ - L.reward R χ) := by
      intro j
      unfold payCap rush
      ring
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul,
      hpulse, hwind]
  have hbank : (∑ i, bankCap L G K i) =
      (Fintype.card (I × Bool) : ℝ) * (G.charge * (16 * L.d.fee)) +
      K * layoutBlemish L +
      2 * K * (∑ i, buy (L.slot i) * loss (L.slot i) L.d) -
      recipeEdge L.d G * L.mass := by
    have hterm : ∀ i : I × Bool, bankCap L G K i =
        G.charge * (16 * L.d.fee) + K * blemish (L.slot i) +
        2 * K * (buy (L.slot i) * loss (L.slot i) L.d) -
        recipeEdge L.d G * (L.slot i).mass := by
      intro i
      unfold bankCap bankRHS rush
      ring
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    unfold layoutBlemish Layout.mass
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  unfold slack
  rw [hbank, hpay]
  ring

/-- Exact scalar bound iff slack nonnegative. -/
theorem exactScalar_iff_slack_nonneg :
    exactScalar L G R χ K ↔ 0 ≤ slack L G R χ K := by
  unfold exactScalar
  rw [slack_eq L G R χ K]
  constructor <;> intro h <;> linarith only [h]

/-- The landed allocation scalar bound implies the exact one (when
    charge and K are nonnegative): the exact RHS exceeds the allocation
    RHS by `charge * sum peak^2/tag + K * layoutBlemish / 4 >= 0`. -/
theorem exactScalar_of_allocation (hr : 0 < r) (hK : 0 ≤ K)
    (h : wind L.d * (L.reward R χ - L.cover - K * layoutError L θ) ≤
      ∑ i, (G.charge * rush L.d none +
        K * (blemish (L.slot i) + 2 * buy (L.slot i) * loss (L.slot i) L.d) -
        recipeEdge L.d G * (L.slot i).mass)) :
    exactScalar L G R χ K := by
  have halloc : (∑ i, (G.charge * rush L.d none +
        K * (blemish (L.slot i) + 2 * buy (L.slot i) * loss (L.slot i) L.d) -
        recipeEdge L.d G * (L.slot i).mass)) =
      (Fintype.card (I × Bool) : ℝ) * (G.charge * (16 * L.d.fee)) +
      K * layoutBlemish L +
      2 * K * (∑ i, buy (L.slot i) * loss (L.slot i) L.d) -
      recipeEdge L.d G * L.mass := by
    have hterm : ∀ i : I × Bool, (G.charge * rush L.d none +
          K * (blemish (L.slot i) + 2 * buy (L.slot i) * loss (L.slot i) L.d) -
          recipeEdge L.d G * (L.slot i).mass) =
        G.charge * (16 * L.d.fee) + K * blemish (L.slot i) +
        2 * K * (buy (L.slot i) * loss (L.slot i) L.d) -
        recipeEdge L.d G * (L.slot i).mass := by
      intro i
      unfold rush
      ring
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    unfold layoutBlemish Layout.mass
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hpeak : 0 ≤ G.charge * (∑ j, peak L.d j ^ 2 / tag L.d j) :=
    mul_nonneg (G.charge_nonneg hr)
      (Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (tag_pos L j).le)
  have hblem : 0 ≤ K * layoutBlemish L :=
    mul_nonneg hK (Finset.sum_nonneg fun i _ => blemish_nonneg (L.slot i))
  unfold exactScalar
  rw [halloc] at h
  linarith only [h, hpeak, hblem]

/-- Reduction of the supply frontier to the exact scalar bound, uniformly
    over legal layouts. Combined with the landed
    `UpperAbCabAirbudgetSink` and the hot-debit assembly, a uniform exact
    scalar supply yields hot-debit / celllong-rank / tests-provider. -/
theorem airClutchFamily_of_exactScalar
    (supply : ∀ (e : Conjectures.Bsd.SeedEc.Env) (G : Gear (e.r : ℝ)),
      ∃ (R : Tracks (Conjectures.Bsd.PatchUpperBalletAirV4.Air.airspace e) e.θ)
        (fuel overhead K : ℝ),
        0 ≤ fuel ∧ 0 ≤ overhead ∧ 0 ≤ K ∧
        ∀ {I E : Type} [Fintype I] [Fintype E] (L : Layout I E),
          L.Legal (Conjectures.Bsd.PatchUpperBalletAirV4.Air.airspace e) →
          exactScalar L G R clear K ∧
          ((L.d.rank = true → e.flip = clear) → exactScalar L G R e.flip K)) :
    ∀ e : Conjectures.Bsd.SeedEc.Env, AirClutchFamily e := by
  intro e
  refine ⟨fun G => ?_⟩
  obtain ⟨R, fuel, overhead, K, hf, ho, _hK, hscalar⟩ := supply e G
  have hr : (0 : ℝ) < (e.r : ℝ) := by exact_mod_cast e.r_pos
  refine ⟨R, fuel, overhead, K, hf, ho, ?_⟩
  intro I E _ _ L hlegal
  obtain ⟨hclear, hflip⟩ := hscalar L hlegal
  have key : ∀ χ : Color, exactScalar L G R χ K →
      ∃ scores, LedgerCert L G R χ K scores := by
    intro χ hχ
    by_cases hI : Nonempty I
    · obtain ⟨i⟩ := hI
      have : Nonempty (I × Bool) := ⟨(i, false)⟩
      exact ledgerCert_of_slack_nonneg L G R χ K
        ((exactScalar_iff_slack_nonneg L G R χ K).mp hχ)
    · have : IsEmpty I := ⟨fun i => hI ⟨i⟩⟩
      exact ledgerCert_of_isEmpty L G R χ K hr
  exact ⟨key clear hclear, fun h => key e.flip (hflip h)⟩

#check @slack_nonneg_of_ledgerCert
#check @ledgerCert_of_slack_nonneg
#check @ledgerCert_of_isEmpty
#check @exactScalar_iff_slack_nonneg
#check @exactScalar_of_allocation
#check @airClutchFamily_of_exactScalar

end BalletExact

end
