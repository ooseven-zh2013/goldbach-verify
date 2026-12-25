import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem C13_skylip :
    (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [S.Laws], ∀ {ι : Type} [Fintype ι] {E' : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G}, E'.Lsc → ∀ (k : ι → ℝ) (i : ι), (∀ s t : ℝ, s ≤ t → 0 ≤ S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i t) - S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i s) ∧ S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i t) - S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i s) ≤ (t - s) * S.vol (E'.erase i) (Conjectures.Bsd.LowerWaveFV1.verase k i)) ∧ 0 ≤ S.vol (E'.erase i) (Conjectures.Bsd.LowerWaveFV1.verase k i) ∧ (∀ s t : ℝ, dist (S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i t)) (S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i s)) ≤ S.vol (E'.erase i) (Conjectures.Bsd.LowerWaveFV1.verase k i) * dist t s) ∧ Continuous (fun t : ℝ => S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i t))) := by
  classical
  intro G a S _ ι _ E' hE k i
  have hadd : ∀ (s t : ℝ), k + atOne i s + atOne i t = k + atOne i (s + t) := by
    intro s t
    funext j
    by_cases hj : j = i
    · subst hj
      simp [atOne]
      ring
    · simp [atOne, hj]
  have hverase : ∀ s : ℝ, verase (k + atOne i s) i = verase k i := by
    intro s
    funext ⟨j, hj⟩
    simp [verase, atOne, hj]
  have key : ∀ s t : ℝ, s ≤ t →
      0 ≤ S.vol E' (k + atOne i t) - S.vol E' (k + atOne i s) ∧
      S.vol E' (k + atOne i t) - S.vol E' (k + atOne i s) ≤
        (t - s) * S.vol (E'.erase i) (verase k i) := by
    intro s t hst
    have hsec := Sky.Basic.secant (S := S) hE (k + atOne i s) i
      (sub_nonneg.mpr hst)
    rw [hadd s (t - s), show s + (t - s) = t by ring, hverase s] at hsec
    exact hsec
  have hV : 0 ≤ S.vol (E'.erase i) (verase k i) := by
    have h01 := key 0 1 (by norm_num)
    linarith [h01.1, h01.2]
  have hdist : ∀ s t : ℝ,
      dist (S.vol E' (k + atOne i t)) (S.vol E' (k + atOne i s)) ≤
        S.vol (E'.erase i) (verase k i) * dist t s := by
    intro s t
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total s t with hst | hst
    · have hk := key s t hst
      rw [abs_of_nonneg (by linarith [hk.1]),
        abs_of_nonneg (sub_nonneg.mpr hst), mul_comm]
      exact hk.2
    · have hk := key t s hst
      rw [abs_of_nonpos (by linarith [hk.1]),
        abs_of_nonpos (by linarith [hst] : t - s ≤ 0)]
      have hneg : -(S.vol E' (k + atOne i t) - S.vol E' (k + atOne i s)) =
          S.vol E' (k + atOne i s) - S.vol E' (k + atOne i t) := by ring
      rw [hneg]
      have hmul : S.vol (E'.erase i) (verase k i) * -(t - s) =
          (s - t) * S.vol (E'.erase i) (verase k i) := by ring
      rw [hmul]
      exact hk.2
  refine ⟨key, hV, hdist, ?_⟩
  rw [continuous_iff_continuousAt]
  intro s
  have hbound : ∀ t : ℝ,
      ‖S.vol E' (k + atOne i t) - S.vol E' (k + atOne i s)‖ ≤
        S.vol (E'.erase i) (verase k i) * |t - s| := by
    intro t
    rw [Real.norm_eq_abs]
    have hd := hdist s t
    rwa [Real.dist_eq, Real.dist_eq] at hd
  have hlim : Filter.Tendsto
      (fun t : ℝ => S.vol (E'.erase i) (verase k i) * |t - s|)
      (nhds s) (nhds 0) := by
    have h1 : Filter.Tendsto (fun t : ℝ => |t - s|) (nhds s) (nhds 0) := by
      have hca : ContinuousAt (fun t : ℝ => |t - s|) s :=
        (continuousAt_id.sub continuousAt_const).abs
      simpa [ContinuousAt] using hca
    simpa using h1.const_mul (S.vol (E'.erase i) (verase k i))
  have h0 := squeeze_zero_norm hbound hlim
  have hadd' := h0.add_const (S.vol E' (k + atOne i s))
  simpa [ContinuousAt] using hadd'

theorem C13_skyhom :
    (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [S.Laws], (∀ {ι : Type} [Fintype ι] (k : ι → ℝ) {c : ℝ}, 0 ≤ c → S.vol Conjectures.Bsd.LowerWaveFV1.ProfileEdges.zeroEdge (fun i => c * k i) = c ^ (Fintype.card ι) * S.vol Conjectures.Bsd.LowerWaveFV1.ProfileEdges.zeroEdge k) ∧ (∀ {ι : Type} [Fintype ι] (c : ℝ), S.vol Conjectures.Bsd.LowerWaveFV1.ProfileEdges.zeroEdge (fun _ : ι => c) = (max c 0) ^ (Fintype.card ι)) ∧ (∀ {ι : Type} [Fintype ι] [Nonempty ι], S.vol Conjectures.Bsd.LowerWaveFV1.ProfileEdges.zeroEdge (0 : ι → ℝ) = 0) ∧ (∀ {ι : Type} [Fintype ι] (k k' : ι → ℝ), (∀ i, k i ≤ k' i) → S.vol Conjectures.Bsd.LowerWaveFV1.ProfileEdges.zeroEdge k ≤ S.vol Conjectures.Bsd.LowerWaveFV1.ProfileEdges.zeroEdge k')) := by
  classical
  intro G a S _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ι _ k c hc
    rw [Sky.Basic.zero (S := S) (fun i => c * k i),
      Sky.Basic.zero (S := S) k]
    have hmax : ∀ i : ι, max (c * k i) 0 = c * max (k i) 0 := by
      intro i
      rcases le_total (k i) 0 with h | h
      · rw [max_eq_right h, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc h),
          mul_zero]
      · rw [max_eq_left h, max_eq_left (mul_nonneg hc h)]
    rw [Finset.prod_congr rfl (fun i _ => hmax i), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ]
  · intro ι _ c
    rw [Sky.Basic.zero (S := S) (fun _ : ι => c)]
    simp [Finset.prod_const, Finset.card_univ]
  · intro ι _ _
    rw [Sky.Basic.zero (S := S) (0 : ι → ℝ)]
    obtain ⟨i⟩ := ‹Nonempty ι›
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  · intro ι _ k k' hk
    rw [Sky.Basic.zero (S := S) k, Sky.Basic.zero (S := S) k']
    have key : ∀ t : Finset ι, (∏ i ∈ t, max (k i) 0) ≤
        ∏ i ∈ t, max (k' i) 0 := by
      intro t
      induction t using Finset.induction with
      | empty => simp
      | insert x t hx ih =>
        rw [Finset.prod_insert hx, Finset.prod_insert hx]
        apply mul_le_mul (max_le_max (hk x) le_rfl) ih
        · apply Finset.prod_nonneg
          intro i _
          exact le_max_right (k i) 0
        · exact le_max_right (k' x) 0
    exact key Finset.univ
