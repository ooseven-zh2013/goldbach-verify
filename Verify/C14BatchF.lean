import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem C14_skylipcont :
    (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [S.Laws], ∀ {ι : Type} [Fintype ι] {E' : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G}, E'.Lsc → (∀ k k' : ι → ℝ, |S.vol E' k' - S.vol E' k| ≤ ∑ i, |k' i - k i| * S.vol (E'.erase i) (Conjectures.Bsd.LowerWaveFV1.verase (fun j => max (k j) (k' j)) i)) ∧ (∀ (R : ℝ) (k k' : ι → ℝ), (∀ i, k i ≤ R) → (∀ i, k' i ≤ R) → |S.vol E' k' - S.vol E' k| ≤ ∑ i, |k' i - k i| * S.vol (E'.erase i) (Conjectures.Bsd.LowerWaveFV1.verase (fun _ => R) i)) ∧ Continuous (fun k : ι → ℝ => S.vol E' k)) := by
  classical
  intro G a S _
  have hmono : ∀ {ι : Type} [Fintype ι]
      {E' : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G}, E'.Lsc →
      ∀ k k' : ι → ℝ, (∀ i, k i ≤ k' i) → S.vol E' k ≤ S.vol E' k' := by
    intro ι hι E' hE k k' hk
    have key : ∀ t : Finset ι, S.vol E' k ≤
        S.vol E' (k + ∑ i ∈ t, atOne i (k' i - k i)) := by
      intro t
      induction t using Finset.induction with
      | empty => simp
      | insert x t hx ih =>
        rw [Finset.sum_insert hx]
        have hsec : (0 : ℝ) ≤
            S.vol E' ((k + ∑ i ∈ t, atOne i (k' i - k i)) +
              atOne x (k' x - k x)) -
            S.vol E' (k + ∑ i ∈ t, atOne i (k' i - k i)) :=
          (Sky.Basic.secant (S := S) hE _ x (sub_nonneg.mpr (hk x))).1
        have heq : k + (atOne x (k' x - k x) +
            ∑ i ∈ t, atOne i (k' i - k i)) =
            (k + ∑ i ∈ t, atOne i (k' i - k i)) +
              atOne x (k' x - k x) := by
          funext j
          simp only [Pi.add_apply]
          ring
        rw [heq]
        linarith [ih, hsec]
    have h := key Finset.univ
    have heq : k + ∑ i ∈ Finset.univ, atOne i (k' i - k i) = k' := by
      funext j
      have hj : (∑ i ∈ Finset.univ, atOne i (k' i - k i)) j =
          k' j - k j := by
        simp [atOne, Finset.sum_apply]
      rw [Pi.add_apply, hj]
      ring
    rwa [heq] at h
  have hbound : ∀ {ι : Type} [Fintype ι]
      {E' : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G}, E'.Lsc →
      ∀ k k' : ι → ℝ, (∀ i, k i ≤ k' i) →
      S.vol E' k ≤ S.vol E' k' ∧
      S.vol E' k' - S.vol E' k ≤
        ∑ i, (k' i - k i) * S.vol (E'.erase i) (verase k' i) := by
    intro ι hι E' hE k k' hk
    have key : ∀ t : Finset ι,
        S.vol E' (k + ∑ i ∈ t, atOne i (k' i - k i)) - S.vol E' k ≤
          ∑ i ∈ t, (k' i - k i) * S.vol (E'.erase i) (verase k' i) := by
      intro t
      induction t using Finset.induction with
      | empty => simp
      | insert x t hx ih =>
        have hwle : ∀ j : ι,
            (k + ∑ i ∈ t, atOne i (k' i - k i)) j ≤ k' j := by
          intro j
          have hsum : (∑ i ∈ t, atOne i (k' i - k i)) j =
              if j ∈ t then k' j - k j else 0 := by
            rw [Finset.sum_apply]
            simp only [atOne]
            exact Finset.sum_ite_eq t j (fun i => k' i - k i)
          by_cases hj : j ∈ t
          · rw [Pi.add_apply, hsum, if_pos hj]
            linarith [hk j]
          · rw [Pi.add_apply, hsum, if_neg hj, add_zero]
            exact hk j
        have hsec := (Sky.Basic.secant (S := S) hE
          (k + ∑ i ∈ t, atOne i (k' i - k i)) x
          (sub_nonneg.mpr (hk x))).2
        have herase : (E'.erase x).Lsc := fun i j => hE i.1 j.1
        have hle2 : S.vol (E'.erase x)
              (verase (k + ∑ i ∈ t, atOne i (k' i - k i)) x) ≤
            S.vol (E'.erase x) (verase k' x) :=
          hmono herase _ _ (fun j => hwle j.1)
        have hboundx : (k' x - k x) * S.vol (E'.erase x)
              (verase (k + ∑ i ∈ t, atOne i (k' i - k i)) x) ≤
            (k' x - k x) * S.vol (E'.erase x) (verase k' x) :=
          mul_le_mul_of_nonneg_left hle2 (sub_nonneg.mpr (hk x))
        rw [Finset.sum_insert hx, Finset.sum_insert hx]
        have heq : k + (atOne x (k' x - k x) +
            ∑ i ∈ t, atOne i (k' i - k i)) =
            (k + ∑ i ∈ t, atOne i (k' i - k i)) +
              atOne x (k' x - k x) := by
          funext j
          simp only [Pi.add_apply]
          ring
        rw [heq]
        linarith [ih, hsec, hboundx]
    have h := key Finset.univ
    have heq : k + ∑ i ∈ Finset.univ, atOne i (k' i - k i) = k' := by
      funext j
      have hj : (∑ i ∈ Finset.univ, atOne i (k' i - k i)) j =
          k' j - k j := by
        simp [atOne, Finset.sum_apply]
      rw [Pi.add_apply, hj]
      ring
    rw [heq] at h
    exact ⟨hmono hE k k' hk, h⟩
  intro ι hι E' hE
  have htwo : ∀ k k' : ι → ℝ, |S.vol E' k' - S.vol E' k| ≤
      ∑ i, |k' i - k i| * S.vol (E'.erase i)
        (verase (fun j => max (k j) (k' j)) i) := by
    intro k k'
    have hmk : S.vol E' (fun j => min (k j) (k' j)) ≤ S.vol E' k :=
      hmono hE _ _ (fun i => min_le_left (k i) (k' i))
    have hmk' : S.vol E' (fun j => min (k j) (k' j)) ≤ S.vol E' k' :=
      hmono hE _ _ (fun i => min_le_right (k i) (k' i))
    have hkM : S.vol E' k ≤ S.vol E' (fun j => max (k j) (k' j)) :=
      hmono hE _ _ (fun i => le_max_left (k i) (k' i))
    have hk'M : S.vol E' k' ≤ S.vol E' (fun j => max (k j) (k' j)) :=
      hmono hE _ _ (fun i => le_max_right (k i) (k' i))
    have hdiff := (hbound hE (fun j => min (k j) (k' j))
      (fun j => max (k j) (k' j)) (fun i => min_le_max)).2
    have hsum : (∑ i, ((fun j => max (k j) (k' j)) i -
        (fun j => min (k j) (k' j)) i) *
        S.vol (E'.erase i) (verase (fun j => max (k j) (k' j)) i)) =
        ∑ i, |k' i - k i| * S.vol (E'.erase i)
          (verase (fun j => max (k j) (k' j)) i) := by
      apply Finset.sum_congr rfl
      intro i _
      have hmaxmin : max (k i) (k' i) - min (k i) (k' i) = |k' i - k i| := by
        rcases le_total (k i) (k' i) with hle | hle
        · rw [max_eq_right hle, min_eq_left hle,
            abs_of_nonneg (sub_nonneg.mpr hle)]
        · rw [max_eq_left hle, min_eq_right hle,
            abs_of_nonpos (sub_nonpos.mpr hle)]
          ring
      rw [hmaxmin]
    rw [hsum] at hdiff
    refine (abs_le.mpr ⟨by linarith, by linarith⟩).trans hdiff
  refine ⟨htwo, fun R k k' hk hk' => ?_, ?_⟩
  · refine (htwo k k').trans (Finset.sum_le_sum fun i _ => ?_)
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact hmono (fun x y => hE x.1 y.1) _ _
      (fun j => max_le (hk j.1) (hk' j.1))
  · rw [continuous_iff_continuousAt]
    intro k0
    have hboundC : ∀ k : ι → ℝ, (∀ i, k i ≤ k0 i + 1) →
        ‖S.vol E' k - S.vol E' k0‖ ≤
          ∑ i, |k i - k0 i| * S.vol (E'.erase i)
            (verase (fun j => k0 j + 1) i) := by
      intro k hk
      rw [Real.norm_eq_abs]
      refine (htwo k0 k).trans (Finset.sum_le_sum fun i _ => ?_)
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact hmono (fun x y => hE x.1 y.1) _ _
        (fun j => show max (k0 j.1) (k j.1) ≤ k0 j.1 + 1 from
          max_le (by linarith) (hk j.1))
    have hlim : Filter.Tendsto
        (fun k : ι → ℝ => ∑ i, |k i - k0 i| * S.vol (E'.erase i)
          (verase (fun j => k0 j + 1) i))
        (nhds k0) (nhds 0) := by
      have hsumlim : ∀ t : Finset ι, Filter.Tendsto
          (fun k : ι → ℝ => ∑ i ∈ t, |k i - k0 i| * S.vol (E'.erase i)
            (verase (fun j => k0 j + 1) i)) (nhds k0) (nhds 0) := by
        intro t
        induction t using Finset.induction with
        | empty => simpa using tendsto_const_nhds (x := (0 : ℝ))
        | insert a t hat ih =>
          have hfun : (fun k : ι → ℝ => ∑ i ∈ insert a t,
                |k i - k0 i| * S.vol (E'.erase i)
                  (verase (fun j => k0 j + 1) i)) =
              fun k : ι → ℝ => |k a - k0 a| * S.vol (E'.erase a)
                  (verase (fun j => k0 j + 1) a) +
                ∑ i ∈ t, |k i - k0 i| * S.vol (E'.erase i)
                  (verase (fun j => k0 j + 1) i) :=
            funext fun k => Finset.sum_insert hat
          rw [hfun]
          have h1 : Filter.Tendsto (fun k : ι → ℝ => |k a - k0 a|)
              (nhds k0) (nhds 0) := by
            have hca : ContinuousAt (fun k : ι → ℝ => |k a - k0 a|) k0 :=
              ((continuous_apply a).sub continuous_const).abs.continuousAt
            simpa [ContinuousAt] using hca
          simpa using (h1.mul_const _).add ih
      exact hsumlim Finset.univ
    have hev : ∀ᶠ k in nhds k0, ∀ i, k i ≤ k0 i + 1 := by
      rw [Filter.eventually_all]
      intro i
      exact (continuous_apply i).continuousAt.eventually
        (eventually_le_nhds (by linarith))
    have h0 := squeeze_zero_norm' (hev.mono fun k hk => hboundC k hk) hlim
    have hadd' := h0.add_const (S.vol E' k0)
    simpa [ContinuousAt] using hadd'

theorem C14_skyreindex :
    (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [S.Laws], ∀ {ι κ μ : Type} [Fintype ι] [Finite κ] [Finite μ] {E' : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G}, E'.Lsc → (∀ (f : κ ≃ ι) (g : μ ≃ κ) (k : ι → ℝ), S.vol ((E'.submatrix f).submatrix g) ((k ∘ f) ∘ g) = S.vol E' k) ∧ (∀ k : ι → ℝ, S.vol (E'.submatrix (Equiv.refl ι)) k = S.vol E' k) ∧ (∀ (f : κ ≃ ι) (k : ι → ℝ), S.vol ((E'.submatrix f).submatrix f.symm) ((k ∘ f) ∘ f.symm) = S.vol E' k ∧ S.vol (E'.submatrix f) (k ∘ f) ≤ ∏ i, max (k i) 0)) := by
  classical
  intro G a S _ ι κ μ _ _ _ E' hE
  have hsub : ∀ {κ' : Type} [Finite κ'] (f : κ' ≃ ι),
      (E'.submatrix f).Lsc := fun f i j => hE (f i) (f j)
  refine ⟨fun f g k => ?_, fun k => ?_, fun f k => ⟨?_, ?_⟩⟩
  · rw [Sky.Basic.reindex (S := S) (hsub f) g (k ∘ f),
      Sky.Basic.reindex (S := S) hE f k]
  · have h := Sky.Basic.reindex (S := S) hE (Equiv.refl ι) k
    simpa using h
  · rw [Sky.Basic.reindex (S := S) (hsub f) f.symm (k ∘ f),
      Sky.Basic.reindex (S := S) hE f k]
  · rw [Sky.Basic.reindex (S := S) hE f k]
    exact Sky.Basic.bound (S := S) hE k
