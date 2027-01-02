import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithEnv
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.PortHotSpin
import Conjectures.Bsd.PortHotSpin.Proof.LongFromSpin32
import Conjectures.Bsd.PortHotSpin.Proof.HotDelete32
import Conjectures.Bsd.ClosureHwAirbudgetsPillars
import Conjectures.Bsd.ClosureHwPillarsProvider
import Conjectures.Bsd.ClosureHwUntwistedFlipClear
import Conjectures.Bsd.UpperAbCabAirbudgetSink

/- BSD hot-debit trigger assembly 2027-01-02.
   Exact-parameter reduction of L-bsd-port-hot-debit
   (U = X^27, D = X^24/2, debit c, 0 < c < e.r) to an unconditional
   Budgets supply, and further to AirClutchFamily supply, using only
   landed modules. The rankHalf chain below is adapted from the landed
   ClosureHwBudgetsSlackDeliver (itself adapted from OpenAI/math
   25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0), because that
   module's public statement only gives an existential k >= 11, which
   does not pin U = X^27 and D = X^24/2 simultaneously.
   No unconditional proof is claimed: the supply input is explicit. -/

/- Adapted from the Assembly accounting and delivery proofs in UpperSsBudgetShort
   (OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0). -/
namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open scoped Topology
open Conjectures.Bsd.SeedTests.Window MeasureTheory
open Classical

namespace Picture

variable {I : Type} [Fintype I] {A : Set Nat.Primes} (P : Picture I A)
variable {θ : Nat.Primes → ℝ} {r : ℝ} {G : Gear r} {K D c : ℝ}
variable {R : Tracks A θ} {χ : Color}

theorem spendHalfHD (s : Scenario G K P.S P.d P.U D c) :
    P.S.X/100 * P.reserve - (width^2*c - P.S.X⁻¹/4) * P.Q - P.S.X⁻¹/4 * P.M^2 ≤ D / 2 * P.Q := by
  have hx := P.S.big
  have hq := P.Q_nonneg
  have hx' : 0 < P.S.X := by linarith
  have h₁ : P.S.X/100 * (P.M^2/P.S.X^4) ≤ P.S.X⁻¹/4 * P.M^2 := by
    have q1 : P.S.X⁻¹/4*P.M^2 = P.M^2/(4*P.S.X) := by
      first
      | (field_simp; done)
      | (field_simp; ring)
    have q2 : P.S.X/100*(P.M^2/P.S.X^4) = P.M^2/(100*P.S.X^3) := by
      first
      | (field_simp; done)
      | (field_simp; ring)
    rw [q1, q2]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : P.S.X ≤ P.S.X^3 := by
      nlinarith [one_le_pow₀ (n:=2) hx, mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=2) hx) hx'.le]
    nlinarith [mul_le_mul_of_nonneg_left (show 4*P.S.X ≤ 100*P.S.X^3 by linarith) (sq_nonneg P.M)]
  have hc : P.d.N * P.S.X^10/100 - (width^2*c-P.S.X⁻¹/4) ≤ D / 2 := by
    have a := one_le_mul_of_one_le_of_one_le P.d.casts (one_le_pow₀ (n:=10) hx)
    have b := inv_le_one_of_one_le₀ hx
    have hdiag := s.diagonal
    have hc0 := s.target_nonneg
    have : 0 ≤ width^2 * c := by positivity
    have : 0 ≤ P.S.X⁻¹ := by positivity
    linarith
  unfold reserve
  linarith [mul_le_mul_of_nonneg_right hc hq]

theorem accountHalfHD (hr : 0 < r) (s : Scenario G K P.S P.d P.U D c)
    (hm : P.M = P.S.target P.d) (ha : P.e.Accurate P.d θ P.S.X P.U)
    (hk : 1 ≤ K) (b : Budget G R χ K) (color : P.d.rank = true → χ = clear) :
    (∑ i, ∑ j, if i=j then 0 else P.pair R χ i j +
        (P.C i).m * (P.C j).m * (width^2*c - P.S.X⁻¹/4))
    ≤ D / 2 * P.Q := by
  have e (i j : I) :
      (if i=j then 0 else P.pair R χ i j + (P.C i).m * (P.C j).m * (width^2*c - P.S.X⁻¹/4)) =
        (if i=j then 0 else P.pair R χ i j) + (P.C i).m*(P.C j).m*(width^2*c - P.S.X⁻¹/4) -
          (if i=j then (P.C i).m^2*(width^2*c - P.S.X⁻¹/4) else 0) := by
    by_cases h : i = j
    · subst h; rw [if_pos rfl, if_pos rfl, if_pos rfl]; ring
    · simp only [if_neg h]; ring
  have s1 : ∑ i, ∑ j, (P.C i).m*(P.C j).m*(width^2*c - P.S.X⁻¹/4) =
      P.M^2 * (width^2*c - P.S.X⁻¹/4) := by
    have hM2 : P.M^2 = ∑ i, ∑ j, (P.C i).m*(P.C j).m := by rw [sq, M, Finset.sum_mul_sum]
    rw [hM2, Finset.sum_mul]
    simp_rw [Finset.sum_mul]
  have s2 : ∑ i, (P.C i).m^2*(width^2*c - P.S.X⁻¹/4) = P.Q * (width^2*c - P.S.X⁻¹/4) := by
    rw [Q, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => e i j]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  rw [s1, s2]
  have h1 := P.account_raw hr s hm ha hk (b P.plan P.legal color)
  have h2 := P.spendHalfHD s
  linarith [h1, h2]


end Picture

variable {A : Set Nat.Primes} {θ : Nat.Primes → ℝ} {χ : Color} {R : Tracks A θ}
variable {r K U D c : ℝ} {G : Gear r} {S : Scene} {d : Recipe} {spin : Bool}

theorem layoutHalfHD (hr : 0 < r) (hk : 1 ≤ K) (b : Budget G R χ K)
    (hs : Scenario G K S d U D c) (e : Return)
    (hp : e.p ∈ A) (hl : 100 * (U+1) < logp e.p)
    (ha : e.Accurate d θ S.X U)
    (hrk : d.rank = true → spin = false ∧ χ = clear ∧ e.ζ = 1) :
    LayoutBound A θ χ spin S.P S.X U (D / 2) c e.ζ e.gap := by
  refine ⟨R, ?_⟩
  intro n s x m σ hx sep hm t a
  refine normalize (lt_of_lt_of_le zero_lt_one (S.target_lb d)) s _ ?_ hm
  intro M hM hn
  let f (i : s) : ℝ := if spin && σ i then -1 else 1
  let cells (i : s) : Cell :=
    ⟨x i,a i,M i,hM i,f i,by unfold f; split; exact .inr rfl; exact .inl rfl⟩
  let P : Picture s A := {
    S := S, t := t, d := d, e := e, U := U, C := cells
    jitter_ok := hs.regime.hj
    inside := fun i => hx i i.property
    apart := fun i j h => sep.spaced i i.property j j.property
      (fun he => h (Subtype.ext he))
    avoid := fun i j k h => sep.avoid i i.property j j.property k k.property
      (fun he => h (Subtype.ext he))
    rank := fun h => ⟨(hrk h).2.2, fun i => by simp [cells,f,(hrk h).1]⟩
    span := hl
    prime := hp }
  refine le_trans (le_of_eq ?_) (P.accountHalfHD hr hs hn ha hk b (fun h => (hrk h).2.1))
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : mark spin (σ i) (σ j) = (P.C i).σ * (P.C j).σ := by
    change _ = f i * f j
    dsimp [mark,f]
    cases σ i <;> cases σ j <;> by_cases h : spin = true <;> simp [h]
  rw [mul_add,he]
  split <;> rfl

theorem Scenario.deliverHalfHD {ζ : ℝ} (hs : Scenario G K S d U D c) (hr : 0 < r)
    (hk : 1 ≤ K) (b : Budget G R χ K)
    (hz : ζ = 1 ∨ (ζ = -1 ∧ U ≤ S.X))
    (hrk : d.rank = true → spin = false ∧ χ = clear ∧ ζ = 1) :
    CellBound A θ χ spin S.P S.X U (D / 2) c ζ := by
  have hp : 0 < 1 / exp (U/2+12*S.X) := by positivity
  refine ⟨max (100*(U+1)) (U/2+12*S.X), (1 / exp (U/2+12*S.X))^2, pow_pos hp 2, ?_⟩
  intro p hA hl k hK hc
  let e : Return := ⟨p,k,ζ,hK,hz.imp_right And.left⟩
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hl
  refine layoutHalfHD hr hk b hs e hA h₁ ?_ hrk
  constructor
  · rw [exp_neg]
    have : U/2+12*S.X ≤ e.gap := le_trans (show U/2+12*S.X ≤ 2*logp e.p by
      have := logp_pos p
      change U/2+12*S.X ≤ 2*logp p
      linarith) e.large
    calc (exp e.gap)⁻¹ ≤ (exp (U/2+12*S.X))⁻¹ := inv_anti₀ (exp_pos _) (exp_le_exp.mpr this)
      _ ≤ 2 / exp (U/2+12*S.X) := by
        rw [inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (exp_pos _)]
        nlinarith [exp_pos (U/2+12*S.X)]
  · change √(1+ζ*cos (2*k*θ p)) + (1-ζ)/2*d.η ≤ _
    have hc' := abs_lt.mp hc
    have hsqrt : √(1+ζ*cos (2*k*θ p)) ≤ 1 / exp (U/2+12*S.X) := by
      have hle : 1+ζ*cos (2*k*θ p) ≤ (1 / exp (U/2+12*S.X))^2 := by
        rcases hz.imp_right And.left with h|h <;> rw [h] at hc' ⊢ <;> linarith [hc'.1, hc'.2]
      calc √(1+ζ*cos (2*k*θ p)) ≤ √((1 / exp (U/2+12*S.X))^2) := Real.sqrt_le_sqrt hle
        _ = 1 / exp (U/2+12*S.X) := Real.sqrt_sq hp.le
    have he : (1-ζ)/2*d.η ≤ 1 / exp (U/2+12*S.X) := by
      rcases hz with h|⟨h,hu⟩
      · rw [h]; linarith
      have he : d.η ≤ 1 / exp (U/2+12*S.X) := by
        rw [hs.regime.hj]
        exact (jitter_high _).trans (one_div_le_one_div_of_le (exp_pos _)
          (exp_le_exp.mpr (by linarith [S.big])))
      rw [h]; linarith
    have e2 : 2 / exp (U/2+12*S.X) = 1 / exp (U/2+12*S.X) + 1 / exp (U/2+12*S.X) := by ring
    rw [e2]
    linarith


theorem trialHalfHD {ζ : ℝ}
    (h : threshold G K ≤ S.X) (hr : 0 < r) (hk : 1 ≤ K) (b : Budget G R χ K)
    (hz : ζ = 1 ∨ (ζ = -1 ∧ U ≤ S.X))
    (hu : U ≤ S.X^27) (hd : S.X^10 ≤ D) :
    CellBound A θ χ spin S.P S.X U (D / 2) 0 ζ := by
  have hs : Scenario G K S (S.recipe false) U D 0 :=
    ⟨S.test_regime,hu,by simpa [Scene.recipe] using hd,le_refl _,by simp [Scene.recipe],
      fun _ => rfl,(max_le_iff.mp h).2⟩
  exact hs.deliverHalfHD hr hk b hz (by simp [Scene.recipe])

theorem shortHalfHD (b : Budget G R χ K) (hr : 0 < r) (hk : 1 ≤ K) :
    ∀ᶠ X in atTop, ∀ P : Palette, P.cap ≤ 4 * X ^ 4 → P.n ≤ exp (2 * X) →
      ∀ ζ, ζ = 1 ∨ ζ = -1 → CellBound A θ χ true P X X (X ^ 10 / 2) 0 ζ := by
  filter_upwards [eventually_ge_atTop (threshold G K)] with X h P hc hn ζ hz
  have hx : 1 ≤ X := le_trans (by norm_num) (le_trans (le_max_left _ _) h)
  exact trialHalfHD (S := ⟨X,hx,P,hc,hn⟩) (D := X ^ 10) h hr hk b
    (hz.imp_right (fun h => ⟨h,le_refl X⟩))
    (by simpa using pow_le_pow_right₀ hx (show 1 ≤ 27 by decide)) le_rfl

theorem rankHalfHD (h : threshold G K ≤ S.X) (hr : 0 < r) (hk : 1 ≤ K)
    (b : Budget G R χ K) (hχ : χ = clear) (hc : 0 ≤ c)
    (hg : G.charge - 4 * G.g ≤ -2 * c) (hp : ∀ a, 2 * S.X ^ 4 ≤ S.P.c a) :
    CellBound A θ χ false S.P S.X (S.X ^ 27) (S.X ^ 24 / 2) c 1 := by
  have hx := S.big
  have hx2 : 2 ≤ S.X := (max_le_iff.mp h).1
  have hround : ((S.recipe true).N : ℝ) ≤ S.X ^ 13 := by
    change (⌈S.X ^ 12⌉₊ : ℝ) ≤ S.X ^ 13
    have h12 : 1 ≤ S.X ^ 12 := one_le_pow₀ hx
    calc
      _ ≤ S.X ^ 12 + 1 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ S.X ^ 12)).le
      _ ≤ S.X ^ 12 * 2 := by linarith
      _ ≤ S.X ^ 12 * S.X := mul_le_mul_of_nonneg_left hx2 (by linarith)
      _ = S.X ^ 13 := by ring
  have hreg : S.Regime (S.recipe true) := by
    refine ⟨rfl, hround, fun _ => ⟨?_, hp⟩⟩
    change S.X ^ 12 ≤ (⌈S.X ^ 12⌉₊ : ℝ)
    exact Nat.le_ceil _
  have hdiag : ((S.recipe true).N : ℝ) * S.X ^ 10 ≤ S.X ^ 24 := by
    calc
      _ ≤ S.X ^ 13 * S.X ^ 10 := mul_le_mul_of_nonneg_right hround (by positivity)
      _ = S.X ^ 23 := by ring
      _ ≤ S.X ^ 24 := pow_le_pow_right₀ hx (by decide)
  have hs : Scenario G K S (S.recipe true) (S.X ^ 27) (S.X ^ 24) c :=
    ⟨hreg, le_rfl, hdiag, hc, fun _ => hg, by simp [Scene.recipe], (max_le_iff.mp h).2⟩
  exact hs.deliverHalfHD hr hk b (Or.inl rfl) (fun _ => ⟨rfl, hχ, rfl⟩)

end OAI.NumberTheory.RankCircuits.Assembly

open Filter OAI.NumberTheory.RankCircuits.Assembly

open Filter

/-- Frozen target statement of L-bsd-port-hot-debit. -/
def HotDebitTarget : Prop :=
  ∀ e : Conjectures.Bsd.SeedEc.Env, e.Untwisted →
    ∀ c : ℝ, 0 < c → c < (e.r : ℝ) →
    ∀ᶠ X : ℝ in Filter.atTop, ∀ P : Conjectures.Bsd.SeedTests.Window.Palette,
      P.cap ≤ 4 * X^4 → (∀ a : ℝ, 2 * X^4 ≤ P.c a) → P.n = 1 →
      Conjectures.Bsd.SeedTests.Window.CellBound
        (e.bad : Set Nat.Primes)ᶜ e.θ e.flip false P X (X^27) (X^24 / 2) c 1

/-- Exact hot-debit from an unconditional Budgets supply. -/
theorem hotDebit_of_budgets
    (h : ∀ e : Conjectures.Bsd.SeedEc.Env,
      OAI.NumberTheory.RankCircuits.Assembly.Budgets
        (e.bad : Set Nat.Primes)ᶜ e.θ e.flip (e.r : ℝ)) :
    HotDebitTarget := by
  intro e hu c hc0 hcr
  have hr : (0 : ℝ) < (e.r : ℝ) := by exact_mod_cast e.r_pos
  have hflip : e.flip = Conjectures.Bsd.SeedTests.Window.clear :=
    Conjectures.Bsd.ClosureHwUntwistedFlipClear e hu
  obtain ⟨G, hg⟩ := OAI.NumberTheory.RankCircuits.Assembly.Gear.choose hr
    (max_lt hcr hr)
  obtain ⟨R, K, hk, -, b⟩ := h e G
  filter_upwards [eventually_ge_atTop
    (OAI.NumberTheory.RankCircuits.Assembly.threshold G K)] with X hX P hcap hp hn
  have hx : 1 ≤ X := le_trans (by norm_num) (le_trans (le_max_left _ _) hX)
  have hcount : (P.n : ℝ) ≤ Real.exp (2 * X) := by
    rw [hn, Nat.cast_one]
    exact Real.one_le_exp (by linarith)
  let S : OAI.NumberTheory.RankCircuits.Assembly.Scene := ⟨X, hx, P, hcap, hcount⟩
  have hg' : G.charge - 4 * G.g ≤ -2 * c := by
    have hmax : max c 0 = c := max_eq_left hc0.le
    rw [hmax] at hg
    exact hg.le
  exact OAI.NumberTheory.RankCircuits.Assembly.rankHalfHD (S := S) hX hr hk b
    hflip hc0.le hg' hp

/-- Exact hot-debit from AirClutchFamily supply (the ClutchGameSupply
    frontier), via the landed UpperAbCabAirbudgetSink. -/
theorem hotDebit_of_airClutch
    (h : ∀ e : Conjectures.Bsd.SeedEc.Env,
      Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.AirClutchFamily e) :
    HotDebitTarget := by
  apply hotDebit_of_budgets
  intro e
  have hb := Conjectures.Bsd.UpperAbCabAirbudgetSink.2.1 e (h e)
  exact hb

/-- Celllong-rank target from the same supply, via landed pillars. -/
theorem celllongRank_of_airClutch
    (h : ∀ e : Conjectures.Bsd.SeedEc.Env,
      Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.AirClutchFamily e) :
    ∀ (e : Conjectures.Bsd.SeedEc.Env) (S : Set Nat.Primes), e.Untwisted →
      (∀ (p : Nat.Primes), p ∈ S → p ∉ e.bad) → Sᶜ.Finite →
      Conjectures.Bsd.SeedTests.Window.CellLong S e.θ e.flip e.r := by
  intro e S hu hg hf
  have hb : OAI.NumberTheory.RankCircuits.Assembly.Budgets
      (e.bad : Set Nat.Primes)ᶜ e.θ e.flip (e.r : ℝ) :=
    Conjectures.Bsd.UpperAbCabAirbudgetSink.2.1 e (h e)
  exact (Conjectures.Bsd.ClosureHwAirbudgetsPillars e hb).2.2.2.1 hu S hg hf

#check @hotDebit_of_budgets
#check @hotDebit_of_airClutch
#check @celllongRank_of_airClutch
