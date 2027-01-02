import Mathlib
import Verify.LangNextProbe

/- T3 langlands cuspidal line probe (cuspidal-excursion-proper-ideal,
   cuspidal-support-trace-induction).
   Abstract reductions, in the exact shapes of the frozen statements:
   (1) a windows realization (spectral points for every finite Weil tuple,
       as in cuspidal-source-trace-windows) yields the proper-ideal
       conclusion of cuspidal-excursion-proper-ideal for the same trace;
   (2) windows for a subgroup `L₀ ≤ L` (a Levi dual group) with the same
       torus points transfer to windows for `L`, by restricting regular
       functions;
   (3) hence a central Weil cocycle `η` as in `LangNext.windows_of_eta`
       yields the full excursion conclusion.  The remaining gap for the
       excursion task is constructing `η` (equivalently the excursion
       trace) from the cuspidal input.
   Proof code only. -/

namespace Cuspidal

open Filter Topology

noncomputable section

variable {n : ℕ} {k Γ : Type} [Field k] [TopologicalSpace k] [ContinuousAdd k] [ContinuousMul k]
  [Group Γ] [TopologicalSpace Γ]
  {τ : Γ →* Equiv.Perm (Fin n)} {W gm : Set Γ}

/-- Regular functions `reg m y f` of the frozen statements, for a subgroup
`L` of the matrix units. -/
def reg (τ : Γ →* Equiv.Perm (Fin n))
    {L : Subgroup (Matrix (Fin n) (Fin n) k)ˣ} {m : ℕ}
    (y : Fin m → Γ) (f : (Fin m → L) → k) : Prop :=
  (∃ p : MvPolynomial (Fin m × (Bool × Fin n × Fin n)) k,
    ∀ x : Fin m → L,
      f x = MvPolynomial.eval
        (fun a => if a.2.1 then (x a.1).val.val a.2.2.1 a.2.2.2
          else (x a.1).val.inv a.2.2.1 a.2.2.2) p) ∧
  ∀ (a : L) (x b : Fin m → L),
    (∀ i, (b i).val.val
      = a.val.val * (x i).val.val * LangNext.act τ (y i) a.val.inv) →
    f b = f x

/-- The windows conclusion (continuity, inertia invariance, short-word
traces and the Frobenius regular condition) for torus points `t` and
trace `tr`, as in cuspidal-source-trace-windows. -/
def Windows {L : Subgroup (Matrix (Fin n) (Fin n) k)ˣ} {U : Type}
    (inertia fr : U → Set Γ) (t : U → L) (tr : Γ → k) : Prop :=
  (∀ a ∈ W, ContinuousOn (fun x => tr (x * a)) gm) ∧
  (∀ v, ∀ g ∈ inertia v, ∀ a ∈ W, tr (g * a) = tr a) ∧
  ∀ m, ∀ y : Fin m → Γ, (∀ i, y i ∈ W) →
    ∃ x : Fin m → L,
      (∀ w : List (Fin m), w.length ≤ n ^ 2 + 2 →
        Matrix.trace
            ((w.map fun i => (x i).val.val * LangNext.perm k τ (y i)).prod)
          = tr ((w.map y).prod)) ∧
      ∀ i v, y i ∈ fr v → ∀ f, reg τ (fun _ : Fin 1 => y i) f →
        f (fun _ => x i) = f (fun _ => t v)


/-- A bad discrepancy function for a Weil tuple, as in the frozen
proper-ideal statement. -/
def Bad (τ : Γ →* Equiv.Perm (Fin n)) {L : Subgroup (Matrix (Fin n) (Fin n) k)ˣ} {U : Type} {m : ℕ}
    (fr : U → Set Γ) (t : U → L) (tr : Γ → k) (y : Fin m → Γ)
    (D : (Fin m → L) → k) : Prop :=
  (∃ w : List (Fin m), w.length ≤ n ^ 2 + 2 ∧ ∀ x : Fin m → L,
    D x = Matrix.trace
        ((w.map fun i => (x i).val.val * LangNext.perm k τ (y i)).prod)
      - tr ((w.map y).prod)) ∨
  (∃ i v, y i ∈ fr v ∧ ∃ f, reg τ (fun _ : Fin 1 => y i) f ∧
    ∀ x : Fin m → L, D x = f (fun _ => x i) - f (fun _ => t v))

/-- The proper-ideal conclusion of cuspidal-excursion-proper-ideal for
torus points `t` and trace `tr`. -/
def Proper {L : Subgroup (Matrix (Fin n) (Fin n) k)ˣ} {U : Type}
    (inertia fr : U → Set Γ) (t : U → L) (tr : Γ → k) : Prop :=
  (∀ a ∈ W, ContinuousOn (fun x => tr (x * a)) gm) ∧
  (∀ v, ∀ g ∈ inertia v, ∀ a ∈ W, tr (g * a) = tr a) ∧
  ∀ m, ∀ y : Fin m → Γ, (∀ i, y i ∈ W) →
    ∀ s : ℕ, ∀ D A : Fin s → (Fin m → L) → k,
      (∀ j, Bad τ fr t tr y (D j)) → (∀ j, reg τ y (A j)) →
      ¬ (∀ x, (∑ j, A j x * D j x) = 1)

/-- A windows realization gives the proper-ideal conclusion: evaluate a
putative identity `∑ A j * D j = 1` at the realizing spectral point,
where every bad discrepancy vanishes. -/
theorem proper_of_windows {L : Subgroup (Matrix (Fin n) (Fin n) k)ˣ}
    {U : Type} {inertia fr : U → Set Γ} {t : U → L} {tr : Γ → k}
    (h : Windows (τ := τ) (W := W) (gm := gm) inertia fr t tr) :
    Proper (τ := τ) (W := W) (gm := gm) inertia fr t tr := by
  obtain ⟨hcont, hinert, hwin⟩ := h
  refine ⟨hcont, hinert, ?_⟩
  intro m y hy s D A hbad _hreg hsum
  obtain ⟨x, hword, hfr⟩ := hwin m y hy
  have hzero : ∀ j, D j x = 0 := by
    intro j
    rcases hbad j with ⟨w, hwlen, hw⟩ | ⟨i, v, hiv, f, hf, hDf⟩
    · rw [hw x, hword w hwlen, sub_self]
    · rw [hDf x, hfr i v hiv f hf, sub_self]
  have := hsum x
  simp [hzero] at this

/-- Windows for a subgroup `L₀ ≤ L` with the same torus points (as
matrices) transfer to windows for `L`.  This is the Levi-to-ambient step
needed in cuspidal-support-trace-induction once a cuspidal support on a
Levi has produced windows there. -/
theorem windows_of_subgroup {L₀ L : Subgroup (Matrix (Fin n) (Fin n) k)ˣ}
    (hL : L₀ ≤ L) {U : Type} {inertia fr : U → Set Γ}
    {t₀ : U → L₀} {t : U → L} {tr : Γ → k}
    (ht : ∀ v, (t₀ v).val.val = (t v).val.val)
    (h : Windows (τ := τ) (W := W) (gm := gm) inertia fr t₀ tr) :
    Windows (τ := τ) (W := W) (gm := gm) inertia fr t tr := by
  obtain ⟨hcont, hinert, hwin⟩ := h
  refine ⟨hcont, hinert, ?_⟩
  intro m y hy
  obtain ⟨x₀, hword, hfr⟩ := hwin m y hy
  refine ⟨fun i => ⟨(x₀ i).val, hL (x₀ i).2⟩, hword, ?_⟩
  intro i v hiv f hf
  -- Restrict `f` to `L₀`-points; it stays regular.
  set f₀ : (Fin 1 → L₀) → k :=
    fun x => f (fun i => ⟨(x i).val, hL (x i).2⟩) with hf₀
  have hf₀reg : reg τ (fun _ : Fin 1 => y i) f₀ := by
    obtain ⟨⟨p, hp⟩, hinv⟩ := hf
    constructor
    · refine ⟨p, fun x => ?_⟩
      exact hp _
    · intro a x b hb
      apply hinv ⟨a.val, hL a.2⟩
      intro j
      exact hb j
  have h1 := hfr i v hiv f₀ hf₀reg
  -- The embedded `t₀ v` equals `t v` in `L`, since their matrices agree.
  have htv : (⟨(t₀ v).val, hL (t₀ v).2⟩ : L) = t v := by
    apply Subtype.ext
    apply Units.ext
    exact ht v
  have h2 : f₀ (fun _ => t₀ v) = f (fun _ => t v) := by
    show f (fun _ => (⟨(t₀ v).val, hL (t₀ v).2⟩ : L)) = f (fun _ => t v)
    rw [htv]
  have h3 : f₀ (fun _ => x₀ i)
      = f (fun _ => (⟨(x₀ i).val, hL (x₀ i).2⟩ : L)) := rfl
  rw [h3, h2] at h1
  exact h1

/-- `reg` at `m = 1` is `LangNext.reg1`. -/
theorem reg_one_iff {L : Subgroup (Matrix (Fin n) (Fin n) k)ˣ} {g : Γ}
    {f : (Fin 1 → L) → k} :
    reg τ (fun _ : Fin 1 => g) f ↔ LangNext.reg1 τ g f :=
  Iff.rfl

/-- A central Weil cocycle `η` as exported by the WTDU machinery yields
the full proper-ideal conclusion of cuspidal-excursion-proper-ideal.
The remaining gap for that task is constructing `η` (equivalently the
excursion trace) from the cuspidal automorphic input. -/
theorem proper_of_eta {r : ℕ}
    {L : Subgroup (Matrix (Fin n) (Fin n) k)ˣ}
    {U : Type} {z : U → Fin r → kˣ} {inertia fr : U → Set Γ}
    {u : Fin n → Fin r → ℤ}
    (hLtor : ∀ t : Fin r → kˣ, ∃ g ∈ L, g.val = LangNext.Tmat u t)
    (hWmul : ∀ g ∈ W, ∀ a ∈ W, g * a ∈ W)
    (hgmW : gm ⊆ W) (h1gm : (1 : Γ) ∈ gm)
    (hτlc : IsLocallyConstant τ)
    (hactL : ∀ (g : Γ) (x : L), ∃ y : L, y.val.val = LangNext.act τ g x.val.val)
    (η : Γ → L)
    (hη_cent : ∀ g ∈ W, ∀ x : L, η g * x = x * η g)
    (hη_coc : ∀ g ∈ W, ∀ a ∈ W,
      (η (g * a)).val.val = (η g).val.val * LangNext.act τ g (η a).val.val)
    (hη_gm : ∀ g ∈ gm, η g = 1)
    (h_inertia : ∀ v, ∀ g ∈ inertia v, g ∈ gm ∧ τ g = 1)
    (h_fr : ∀ v, ∀ g ∈ fr v, ∀ t' t : L,
      t'.val.val = LangNext.Tmat u ((z v)⁻¹ * z v) →
      t.val.val = LangNext.Tmat u (z v) →
      ∃ a : L, ((η g)⁻¹ * t').val.val
        = a.val.val * t.val.val * LangNext.act τ g a.val.inv) :
    ∃ (t : U → L) (tr : Γ → k),
      (∀ v, (t v).val.val = LangNext.Tmat u (z v)) ∧
      Proper (τ := τ) (W := W) (gm := gm) inertia fr t tr := by
  obtain ⟨t, tr, ht, hcont, hinert, hwin⟩ :=
    LangNext.windows_of_eta hLtor hWmul hgmW h1gm hτlc hactL η
      hη_cent hη_coc hη_gm h_inertia h_fr
  exact ⟨t, tr, ht, proper_of_windows ⟨hcont, hinert, hwin⟩⟩

end

end Cuspidal
