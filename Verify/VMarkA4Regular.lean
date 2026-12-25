import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

set_option maxErrors 300
noncomputable section
open Conjectures.Bsd
open SeedC03 SeedC03.Sheet SeedC04

#check @WallDom.axes_closed
#check @WallDom.rat_closed
#check @WallDom.Valid.add
#check @WallDom.Ray.sq
#check @SeedC03.HMat.On.add
#check @SeedC03.HMat.EntriesIn.add
#check @SeedC03.QRow.EntriesIn.sq
#check @Sheet.eq_of_len_eq
#check @Sheet.Arr.len_add_ker
#check @Sheet.Length.loc_obj

namespace A4Regular

variable {C : Sheet} [C.Length] {J : Type} {W : WallRep C J} {s : Finset ℕ} {c : ℝ}

/-- detP profile hypothesis, exactly the opened lemma
    L-bsd-closure-vmark-detp-ray-profile. -/
def DetPProfile (s : Finset ℕ) : Prop :=
  ∀ {A : HMat ℕ} {v : QRow ℕ}, (WallDom.rat s).Ray v →
    ∃ a K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, ((A + t • v.sq).restr s).detP = K * max (a + t) 0

/-- GrowsAt from detP profile + IsRat rk formula (len/rk form).
    Slope is c * K; its nonnegativity follows from rk ≥ 0 at a large
    natural scalar, as in source Profile.nonneg. -/
theorem growsAt_of_profile (hprof : DetPProfile s) (h : W.IsRat s c)
    (hclosed : (WallDom.rat s).Closed)
    {A : HMat ℕ} {v : QRow ℕ} (hA : (WallDom.rat s).Valid A)
    (hv : (WallDom.rat s).Ray v) :
    W.GrowsAt (WallDom.rat s) (Length.loc C) A v := by
  obtain ⟨a, K, hK, hK'⟩ := hprof hv
  have hrk : ∀ t : ℝ, (WallDom.rat s).Scalar t →
      (W.X (A + t • v.sq)).rk = (c * K) * max (a + t) 0 := by
    intro t ht
    rw [h.rk (hclosed.step' hA hv ht), hK' t]; ring
  have hslope : 0 ≤ c * K := by
    obtain ⟨n, hn⟩ := exists_nat_gt (-a)
    have ht : (WallDom.rat s).Scalar (n : ℝ) := hclosed.rat (RatReal.natCast n)
    have hpos : 0 < max (a + (n : ℝ)) 0 := lt_max_of_lt_left (by linarith)
    refine nonneg_of_mul_nonneg_left ?_ hpos
    rw [← hrk (n : ℝ) ht]
    exact Cut.len_nonneg _
  exact ⟨a, c * K, hslope, fun t ht => hrk t ht⟩

theorem regular_of_profile (hprof : DetPProfile s) (h : W.IsRat s c)
    (hclosed : (WallDom.rat s).Closed) :
    W.Regular (WallDom.rat s) (Length.loc C) where
  isLocal _ _ := trivial
  shape hA hv := Or.inl (growsAt_of_profile hprof h hclosed hA hv)

/-- Len-form exactness criterion (source Pencil.pb_iff, Sized part):
    im f ≤ ker g and equal lengths give Exact, under Ranked. -/
theorem exact_of_im_le_ker_len_eq [C.Ranked] {f g : C.Arr}
    (hmid : f.tgt = g.src) (hle : f.im ≤ g.ker)
    (hlen : len f.im = len g.ker) : Exact f g :=
  ⟨hmid, eq_of_len_eq hle hlen⟩

/-- Sized form: Mono col + len (row.ker) = rk (col.src) + im ≤ ker
    gives Exact col row.  This is the v2 conclusion shape. -/
theorem exact_of_mono_sized [C.Ranked] {f g : C.Arr}
    (hmid : f.tgt = g.src) (hle : f.im ≤ g.ker) (hm : f.Mono)
    (hsized : len g.ker = f.src.rk) : Exact f g := by
  refine exact_of_im_le_ker_len_eq hmid hle ?_
  rw [hsized]
  exact hm.len_eq

end A4Regular
end
