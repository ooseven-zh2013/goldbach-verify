import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

/-! A7 bridge assembly probe: wallpencil-bridge from the two opened lemmas
(pen-rawex-extension, wallpd-domain), taken here as hypotheses hExt/hDom.
Not a submission file. -/

noncomputable section
open Conjectures.Bsd
open SeedC03 SeedC03.Sheet SeedC04

#check @TowerUnified.Pen.of
#check @TowerUnified.Pen.of_map
#check @TowerUnified.Pen.Grid
#check @TowerUnified.Pen.Act
#check @RadcomMegaC07C08.PenExt.ExAt
#check @RadcomMegaC07C08.PenExt.PD
#check @SeedEcTower.Tower.exists_pencil
#check @SeedC03.QMat.single
#check @SeedC03.QMat.sq
#check @SeedC03.HMat.ext_apply
#check @TowerUnified.hmatEquiv_diagId
#check @SeedC03.Sheet.Arr.im_neg
#check @SeedC03.Sheet.Arr.im_le_full
#check @SeedC03.Sheet.Ob.rk_eq_zero
#check @TowerUnified.hmat_on_iff
#check @TowerUnified.hmat_step_iff
#check @TowerUnified.hmatEquiv_add
#check @SeedEcTower.Tower.BasicLaws.H_zero

namespace A7Assembly

variable {C : Sheet} [C.Length] [C.Ranked] [C.Linear KB] [C.Reg]
  {J : Type} {W : WallRep C J} {s : Finset ℕ} {c : ℝ}
  {T : SeedEcTower.Tower} [T.Laws] {m : TowerUnified.MarkMap T C}

/-- Rational PD domain (wallDom). -/
def D (s : Finset ℕ) : Set (SeedEcTower.HMat ℕ) :=
  {A | A ∈ RadcomMegaC07C08.PenExt.pdDom s ∧
    ((TowerUnified.HMatEquiv ℕ).symm A).EntriesIn qRat}

/-- Marker pen on the rational PD domain. -/
def F0 : TowerUnified.Pen T C :=
  TowerUnified.Pen.of s (D s)
    (fun A => W.X ((TowerUnified.HMatEquiv ℕ).symm A))
    (fun A B => m (((TowerUnified.HMatEquiv ℕ).symm B) -
      ((TowerUnified.HMatEquiv ℕ).symm A)) ((TowerUnified.HMatEquiv ℕ).symm A))

theorem equiv_sub (A B : SeedEcTower.HMat ℕ) :
    TowerUnified.HMatEquiv ℕ
        (((TowerUnified.HMatEquiv ℕ).symm B) - ((TowerUnified.HMatEquiv ℕ).symm A)) =
      B - A := by
  have hneg : TowerUnified.HMatEquiv ℕ (-((TowerUnified.HMatEquiv ℕ).symm A)) = -A := by
    have h := TowerUnified.hmatEquiv_smul_real (-1 : ℝ) ((TowerUnified.HMatEquiv ℕ).symm A)
    simp only [Equiv.apply_symm_apply] at h
    simpa using h
  rw [sub_eq_add_neg, TowerUnified.hmatEquiv_add, hneg,
    Equiv.apply_symm_apply, sub_eq_add_neg]

theorem symm_add (A B : SeedEcTower.HMat ℕ) :
    (TowerUnified.HMatEquiv ℕ).symm (A + B) =
      (TowerUnified.HMatEquiv ℕ).symm A + (TowerUnified.HMatEquiv ℕ).symm B := by
  apply (TowerUnified.HMatEquiv ℕ).injective
  rw [TowerUnified.hmatEquiv_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

theorem valid_of_mem {A : SeedEcTower.HMat ℕ} (hA : A ∈ D s) :
    (WallDom.rat s).Valid ((TowerUnified.HMatEquiv ℕ).symm A) := by
  refine ⟨?_, hA.2⟩
  have hon : A.On s := hA.1.1.on
  have h := (TowerUnified.hmat_on_iff ((TowerUnified.HMatEquiv ℕ).symm A) s).mp
  rw [Equiv.apply_symm_apply] at h
  exact h hon

theorem valid_sub {A B : SeedEcTower.HMat ℕ} (hA : A ∈ D s) (hB : B ∈ D s) :
    (WallDom.rat s).Valid
      (((TowerUnified.HMatEquiv ℕ).symm B) - ((TowerUnified.HMatEquiv ℕ).symm A)) := by
  have ha := valid_of_mem hA
  have hb := valid_of_mem hB
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j hne
    by_contra hi
    apply hne
    have h1 : ((TowerUnified.HMatEquiv ℕ).symm B) i j = 0 := by
      by_contra h0; exact hi (hb.1.1 h0)
    have h2 : ((TowerUnified.HMatEquiv ℕ).symm A) i j = 0 := by
      by_contra h0; exact hi (ha.1.1 h0)
    show ((TowerUnified.HMatEquiv ℕ).symm B) i j -
        ((TowerUnified.HMatEquiv ℕ).symm A) i j = 0
    rw [h1, h2, sub_self]
  · intro i j hne
    by_contra hj
    apply hne
    have h1 : ((TowerUnified.HMatEquiv ℕ).symm B) i j = 0 := by
      by_contra h0; exact hj (hb.1.2 h0)
    have h2 : ((TowerUnified.HMatEquiv ℕ).symm A) i j = 0 := by
      by_contra h0; exact hj (ha.1.2 h0)
    show ((TowerUnified.HMatEquiv ℕ).symm B) i j -
        ((TowerUnified.HMatEquiv ℕ).symm A) i j = 0
    rw [h1, h2, sub_self]
  · intro i j
    show ((TowerUnified.HMatEquiv ℕ).symm B) i j -
        ((TowerUnified.HMatEquiv ℕ).symm A) i j ∈ qRat
    exact sub_mem (hb.2 i j) (ha.2 i j)

theorem one_mem_H0 : (1 : T.A) ∈ T.H 0 := by
  rw [T.H_zero]
  exact Submodule.mem_one.mpr ⟨1, map_one _⟩

theorem scalar_mem_H0 (a : KB) : algebraMap KB T.A a ∈ T.H 0 := by
  rw [T.H_zero]
  exact Submodule.mem_one.mpr ⟨a, rfl⟩

theorem step_diagId (i : ℕ) : (SeedEcTower.HMat.diagId {i}).Step := by
  have hstep : (SeedC03.HMat.diagId {i}).Step := by
    refine ⟨SeedC03.color i, SeedC03.QMat.unitRow i, 1, ⟨?_, ?_⟩, one_pos, ?_⟩
    · intro a j hne
      have hj : j = i := by
        by_contra hj
        exact hne (by simp [SeedC03.QMat.unitRow, SeedC03.QMat.single, hj])
      rw [hj]
    · intro a j
      by_cases hj : j = i
      · subst hj
        simpa [SeedC03.QMat.unitRow, SeedC03.QMat.single] using
          (one_mem (SeedC03.Color.coeff (SeedC03.color i)))
      · simpa [SeedC03.QMat.unitRow, SeedC03.QMat.single, hj] using
          (zero_mem (SeedC03.Color.coeff (SeedC03.color i)))
    · apply SeedC03.HMat.ext_apply
      intro a b
      by_cases ha : a = i <;> by_cases hb : b = i <;>
        simp [ha, hb, SeedC03.HMat.diagId, SeedC03.QMat.diagId, SeedC03.QMat.sq,
          SeedC03.QMat.unitRow, SeedC03.QMat.single]
  have h := (TowerUnified.hmat_step_iff (SeedC03.HMat.diagId {i})).mp hstep
  rwa [TowerUnified.hmatEquiv_diagId] at h

variable (hm : TowerUnified.MarkLaws W (WallDom.rat s) (WallDom.rat s).Valid m)
  (hc : TowerUnified.MarkCover W (WallDom.rat s) (WallDom.rat s).Valid m)
  (hlin : TowerUnified.MarkLinear W (WallDom.rat s) m)
  (hr : W.IsRat s c)
  (hlex : ∀ {A H : SeedC03.HMat ℕ} {x y : T.A},
    (WallDom.rat s).Valid A → (WallDom.rat s).Valid H → H.Step →
    TowerUnified.towerPencil T H x y →
    ((m H A x).pair (m H A y)).Mono ∧
    Sheet.Exact ((m H A x).pair (m H A y)) ((-m H (A + H) y).copair (m H (A + H) x)))

theorem map_eq (hm : TowerUnified.MarkLaws W (WallDom.rat s) (WallDom.rat s).Valid m)
    {A B : SeedEcTower.HMat ℕ} {x : T.A}
    (hA : A ∈ D s) (hB : B ∈ D s) (hx : x ∈ T.H (B - A)) :
    (F0 (W := W) (s := s) (m := m)).map A B x =
      m (((TowerUnified.HMatEquiv ℕ).symm B) - ((TowerUnified.HMatEquiv ℕ).symm A))
        ((TowerUnified.HMatEquiv ℕ).symm A) x := by
  apply TowerUnified.Pen.of_map
  have hx' : x ∈ TowerUnified.towerH T
      (((TowerUnified.HMatEquiv ℕ).symm B) - ((TowerUnified.HMatEquiv ℕ).symm A)) := by
    unfold TowerUnified.towerH
    rw [equiv_sub]
    exact hx
  have h := hm.on (valid_of_mem hA) (valid_sub hA hB) hx'
  have hobj : ∀ X : SeedEcTower.HMat ℕ,
      (F0 (W := W) (s := s) (m := m)).obj X = W.X ((TowerUnified.HMatEquiv ℕ).symm X) :=
    fun _ => rfl
  have hsum : (TowerUnified.HMatEquiv ℕ).symm A +
        (((TowerUnified.HMatEquiv ℕ).symm B) - ((TowerUnified.HMatEquiv ℕ).symm A)) =
      (TowerUnified.HMatEquiv ℕ).symm B := by abel
  rw [hsum] at h
  exact h

theorem act (hm : TowerUnified.MarkLaws W (WallDom.rat s) (WallDom.rat s).Valid m) :
    (F0 (W := W) (s := s) (m := m)).Act where
  width hA := hA.1.1
  map_one {A} hA := by
    rw [map_eq hm hA hA (by rw [sub_self]; exact one_mem_H0),
      sub_self]
    exact hm.one (valid_of_mem hA)
  map_add {A B x y} hA hB hx hy := by
    rw [map_eq hm hA hB (add_mem hx hy), map_eq hm hA hB hx, map_eq hm hA hB hy]
    have hx' : x ∈ TowerUnified.towerH T
        (((TowerUnified.HMatEquiv ℕ).symm B) - ((TowerUnified.HMatEquiv ℕ).symm A)) := by
      unfold TowerUnified.towerH; rw [equiv_sub]; exact hx
    have hy' : y ∈ TowerUnified.towerH T
        (((TowerUnified.HMatEquiv ℕ).symm B) - ((TowerUnified.HMatEquiv ℕ).symm A)) := by
      unfold TowerUnified.towerH; rw [equiv_sub]; exact hy
    exact hm.add (valid_of_mem hA) (valid_sub hA hB) hx' hy'
  map_comp {A B E x y} hA hB hE hx hy := by
    rw [map_eq hm hB hE hy, map_eq hm hA hB hx,
      map_eq hm hA hE (by
        have h := T.mul_mem hy hx
        rwa [show E - B + (B - A) = E - A by abel] at h)]
    have hx' : x ∈ TowerUnified.towerH T
        (((TowerUnified.HMatEquiv ℕ).symm B) - ((TowerUnified.HMatEquiv ℕ).symm A)) := by
      unfold TowerUnified.towerH; rw [equiv_sub]; exact hx
    have hy' : y ∈ TowerUnified.towerH T
        (((TowerUnified.HMatEquiv ℕ).symm E) - ((TowerUnified.HMatEquiv ℕ).symm B)) := by
      unfold TowerUnified.towerH; rw [equiv_sub]; exact hy
    have h := hm.mul (valid_of_mem hA) (valid_sub hA hB) (valid_sub hB hE) hx' hy'
    have hsum : ((TowerUnified.HMatEquiv ℕ).symm B - (TowerUnified.HMatEquiv ℕ).symm A) +
          ((TowerUnified.HMatEquiv ℕ).symm E - (TowerUnified.HMatEquiv ℕ).symm B) =
        (TowerUnified.HMatEquiv ℕ).symm E - (TowerUnified.HMatEquiv ℕ).symm A := by abel
    have hbase : (TowerUnified.HMatEquiv ℕ).symm A +
          ((TowerUnified.HMatEquiv ℕ).symm B - (TowerUnified.HMatEquiv ℕ).symm A) =
        (TowerUnified.HMatEquiv ℕ).symm B := by abel
    rw [hsum, hbase] at h
    exact h.symm

theorem linear (hm : TowerUnified.MarkLaws W (WallDom.rat s) (WallDom.rat s).Valid m)
    (hlin : TowerUnified.MarkLinear W (WallDom.rat s) m) :
    RadcomMegaC07C08.PenExt.Linear (F0 (W := W) (s := s) (m := m)) where
  map_sca {A} hA a := by
    rw [map_eq hm hA hA (by
      rw [sub_self]; exact scalar_mem_H0 a), sub_self]
    exact hlin (valid_of_mem hA) a

section CopairApi
variable {X Y Z : C.Ob} {f g : C.Arr}
theorem src_copair' (f g : C.Arr) : (f.copair g).src = f.src.plus g.src := rfl
theorem tgt_copair (f g : C.Arr) : (f.copair g).tgt = f.tgt := rfl

theorem on_copair (hf : f.On X Z) (hg : g.On Y Z) :
    (f.copair g).On (X.plus Y) Z :=
  ⟨by rw [src_copair', hf.src, hg.src], hf.tgt⟩

theorem copair_apply' (f g : C.Arr) (z : C.El) :
    f.copair g z = f (f.src.fst g.src z) + f.tgt.id (g (f.src.snd g.src z)) :=
  congrArg (fun t => f (f.src.fst g.src z) + f.tgt.id (g t))
    (Arr.apply_id (f := f.src.snd g.src) rfl z)

theorem copair_apply (h : f.tgt = g.tgt) (z : C.El) :
    f.copair g z = f (f.src.fst g.src z) + g (f.src.snd g.src z) := by
  rw [copair_apply', Arr.id_apply_apply h.symm]

theorem copair_zip (hf : f.src = X) (hg : g.src = Y) (h : f.tgt = g.tgt)
    (x y : C.El) : f.copair g (X.zip Y x y) = f x + g y := by
  rw [copair_apply h, hf, hg, Ob.fst_zip, Ob.snd_zip, Arr.apply_id hf, Arr.apply_id hg]

theorem copair_inl_apply (hf : f.src = X) (hg : g.src = Y) (x : C.El) :
    f.copair g (X.inl Y x) = f x := by
  subst hf; subst hg
  rw [copair_apply', Ob.fst_inl_apply, Ob.snd_inl_apply, map_zero, map_zero, add_zero,
    Arr.apply_id rfl]

theorem copair_inl (hf : f.src = X) (hg : g.src = Y) :
    (f.copair g).comp (X.inl Y) = f :=
  Arr.ext hf.symm rfl (copair_inl_apply hf hg)

theorem copair_inr_apply (hf : f.src = X) (hg : g.src = Y)
    (h : f.tgt = g.tgt) (x : C.El) :
    f.copair g (X.inr Y x) = g x := by
  subst hf; subst hg
  rw [copair_apply h, Ob.fst_inr_apply, Ob.snd_inr_apply, map_zero, zero_add,
    Arr.apply_id rfl]

theorem copair_inr (hf : f.src = X) (hg : g.src = Y)
    (h : f.tgt = g.tgt) :
    (f.copair g).comp (X.inr Y) = g :=
  Arr.ext hg.symm h (copair_inr_apply hf hg h)

theorem comp_copair (a : C.Arr) (h : f.tgt = g.tgt) :
    a.comp (f.copair g) = (a.comp f).copair (a.comp g) := by
  refine Arr.ext rfl rfl ?_
  intro x
  rw [Arr.comp_apply, copair_apply h,
    copair_apply (f := a.comp f) (g := a.comp g) rfl x]
  exact map_add a.run _ _

theorem copair_plus (ha : a.tgt = f.src) (hb : b.tgt = g.src) :
    (f.copair g).comp (a.plus b) = (f.comp a).copair (g.comp b) := by
  refine Arr.ext rfl rfl ?_
  intro x
  rw [Arr.comp_apply, copair_apply', copair_apply',
    Arr.fst_plus_apply ha hb, Arr.snd_plus_apply ha hb]
  rfl

theorem copair_pair (ha : a.tgt = f.src) (hb : b.tgt = g.src) :
    (f.copair g).comp (a.pair b) = f.comp a + g.comp b := by
  refine Arr.ext rfl rfl ?_
  intro x
  rw [Arr.comp_apply, copair_apply', Arr.pair_apply', ha, hb, Ob.fst_zip, Ob.snd_zip,
    Arr.apply_id rfl, Arr.apply_id rfl]
  rfl

theorem map_copair_box (hf : f.src = X) (hg : g.src = Y) (h : f.tgt = g.tgt)
    (U V : C.Cut) :
    (f.copair g).map (X.box Y U V) = f.map U ⊔ g.map V := by
  rw [Ob.box, Arr.map_sup, ← Arr.map_comp, ← Arr.map_comp,
    copair_inl hf hg, copair_inr hf hg h]

theorem im_copair (h : f.tgt = g.tgt) : (f.copair g).im = f.im ⊔ g.im := by
  show (f.copair g).map (f.copair g).src.full = _
  rw [src_copair', ← Ob.box_full_full, map_copair_box rfl rfl h]
  rfl

end CopairApi

theorem exAt_axis (hm : TowerUnified.MarkLaws W (WallDom.rat s) (WallDom.rat s).Valid m)
    (hc : TowerUnified.MarkCover W (WallDom.rat s) (WallDom.rat s).Valid m)
    (hlin : TowerUnified.MarkLinear W (WallDom.rat s) m)
    (hr : W.IsRat s c)
    (hlex : ∀ {A H : SeedC03.HMat ℕ} {x y : T.A},
      (WallDom.rat s).Valid A → (WallDom.rat s).Valid H → H.Step →
      TowerUnified.towerPencil T H x y →
      ((m H A x).pair (m H A y)).Mono ∧
      Sheet.Exact ((m H A x).pair (m H A y)) ((-m H (A + H) y).copair (m H (A + H) x)))
    (hDom : TowerUnified.Pen.Grid s (D s) ∧
      TowerUnified.Pen.hull s (D s) = RadcomMegaC07C08.PenExt.pdDom s ∧
      ∀ A ∈ D s, 0 < (((TowerUnified.HMatEquiv ℕ).symm A).restr s).detP)
    {i : ℕ} (hi : i ∈ s) :
    ∃ q : ℚ, ∃ x y : T.A, 0 < q ∧
      T.Pencil (q • SeedEcTower.HMat.diagId {i}) x y ∧
      ∀ u ∈ (F0 (W := W) (s := s) (m := m)).dom,
        RadcomMegaC07C08.PenExt.ExAt (F0 (W := W) (s := s) (m := m)) u
          (q • SeedEcTower.HMat.diagId {i}) x y := by
  refine ⟨1, ?_⟩
  rw [one_smul]
  obtain ⟨x, y, hp⟩ := T.exists_pencil (step_diagId i)
  refine ⟨x, y, one_pos, hp, fun u hu => ?_⟩
  set d := SeedEcTower.HMat.diagId {i} with hd_def
  have hd1 : u + d ∈ D s := by
    have h := hDom.1.step hu hi (q := (1 : ℚ)) zero_le_one
    simpa using h
  have hd2 : u + d + d ∈ D s := by
    have h := hDom.1.step hd1 hi (q := (1 : ℚ)) zero_le_one
    simpa using h
  have hdiff : (TowerUnified.HMatEquiv ℕ).symm (u + d) -
        (TowerUnified.HMatEquiv ℕ).symm u = (TowerUnified.HMatEquiv ℕ).symm d := by
    rw [symm_add]; abel
  have hdiff2 : (TowerUnified.HMatEquiv ℕ).symm (u + d + d) -
        (TowerUnified.HMatEquiv ℕ).symm (u + d) = (TowerUnified.HMatEquiv ℕ).symm d := by
    rw [symm_add]; abel
  have hbase : (TowerUnified.HMatEquiv ℕ).symm (u + d) =
      (TowerUnified.HMatEquiv ℕ).symm u + (TowerUnified.HMatEquiv ℕ).symm d :=
    symm_add u d
  have hcol : (F0 (W := W) (s := s) (m := m)).col u d x y =
      (m ((TowerUnified.HMatEquiv ℕ).symm d) ((TowerUnified.HMatEquiv ℕ).symm u) x).pair
        (m ((TowerUnified.HMatEquiv ℕ).symm d) ((TowerUnified.HMatEquiv ℕ).symm u) y) := by
    unfold TowerUnified.Pen.col
    rw [map_eq hm hu hd1 (by rw [add_sub_cancel_left]; exact hp.left), map_eq hm hu hd1 (by rw [add_sub_cancel_left]; exact hp.right), hdiff]
  have hrow : (F0 (W := W) (s := s) (m := m)).row u d x y =
      (-m ((TowerUnified.HMatEquiv ℕ).symm d)
          ((TowerUnified.HMatEquiv ℕ).symm u + (TowerUnified.HMatEquiv ℕ).symm d) y).copair
        (m ((TowerUnified.HMatEquiv ℕ).symm d)
          ((TowerUnified.HMatEquiv ℕ).symm u + (TowerUnified.HMatEquiv ℕ).symm d) x) := by
    unfold TowerUnified.Pen.row
    rw [map_eq hm hd1 hd2 (by rw [show u + d + d - (u + d) = d by abel]; exact hp.right), map_eq hm hd1 hd2 (by rw [show u + d + d - (u + d) = d by abel]; exact hp.left), hdiff2, hbase]
  have hvalidH : (WallDom.rat s).Valid ((TowerUnified.HMatEquiv ℕ).symm d) := by
    have h := valid_sub hu hd1
    rwa [hdiff] at h
  have hstepH : ((TowerUnified.HMatEquiv ℕ).symm d).Step := by
    have h := (TowerUnified.hmat_step_iff ((TowerUnified.HMatEquiv ℕ).symm d))
    rw [Equiv.apply_symm_apply] at h
    exact h.mpr (step_diagId i)
  have hpencilH : TowerUnified.towerPencil T ((TowerUnified.HMatEquiv ℕ).symm d) x y := by
    refine ⟨?_, ?_, hp.bpf⟩ <;> unfold TowerUnified.towerH <;>
      rw [Equiv.apply_symm_apply]
    · exact hp.left
    · exact hp.right
  obtain ⟨hmono, hexact⟩ := hlex (valid_of_mem hu) hvalidH hstepH hpencilH
  have hon : (m ((TowerUnified.HMatEquiv ℕ).symm d)
        ((TowerUnified.HMatEquiv ℕ).symm u + (TowerUnified.HMatEquiv ℕ).symm d) x).On
      (W.X ((TowerUnified.HMatEquiv ℕ).symm u + (TowerUnified.HMatEquiv ℕ).symm d))
      (W.X ((TowerUnified.HMatEquiv ℕ).symm u + (TowerUnified.HMatEquiv ℕ).symm d +
        (TowerUnified.HMatEquiv ℕ).symm d)) := by
    have h := hm.on (A := (TowerUnified.HMatEquiv ℕ).symm u +
        (TowerUnified.HMatEquiv ℕ).symm d) (H := (TowerUnified.HMatEquiv ℕ).symm d)
      (s := x) (by rw [← hbase]; exact valid_of_mem hd1) hvalidH
      (by unfold TowerUnified.towerH; rw [Equiv.apply_symm_apply]; exact hp.left)
    exact h
  have hon_y : (m ((TowerUnified.HMatEquiv ℕ).symm d)
        ((TowerUnified.HMatEquiv ℕ).symm u + (TowerUnified.HMatEquiv ℕ).symm d) y).On
      (W.X ((TowerUnified.HMatEquiv ℕ).symm u + (TowerUnified.HMatEquiv ℕ).symm d))
      (W.X ((TowerUnified.HMatEquiv ℕ).symm u + (TowerUnified.HMatEquiv ℕ).symm d +
        (TowerUnified.HMatEquiv ℕ).symm d)) := by
    have h := hm.on (A := (TowerUnified.HMatEquiv ℕ).symm u +
        (TowerUnified.HMatEquiv ℕ).symm d) (H := (TowerUnified.HMatEquiv ℕ).symm d)
      (s := y) (by rw [← hbase]; exact valid_of_mem hd1) hvalidH
      (by unfold TowerUnified.towerH; rw [Equiv.apply_symm_apply]; exact hp.right)
    exact h
  refine ⟨?_, ?_, ?_⟩
  · rw [hcol, hrow]; exact hexact
  · rw [hcol]; exact hmono
  · rw [hrow]
    show ((-m ((TowerUnified.HMatEquiv ℕ).symm d)
        ((TowerUnified.HMatEquiv ℕ).symm u + (TowerUnified.HMatEquiv ℕ).symm d) y).copair
      (m ((TowerUnified.HMatEquiv ℕ).symm d)
        ((TowerUnified.HMatEquiv ℕ).symm u + (TowerUnified.HMatEquiv ℕ).symm d) x)).im =
      ((-m ((TowerUnified.HMatEquiv ℕ).symm d)
        ((TowerUnified.HMatEquiv ℕ).symm u + (TowerUnified.HMatEquiv ℕ).symm d) y).copair
      (m ((TowerUnified.HMatEquiv ℕ).symm d)
        ((TowerUnified.HMatEquiv ℕ).symm u + (TowerUnified.HMatEquiv ℕ).symm d) x)).tgt.full
    rw [im_copair (by rw [Arr.tgt_neg, hon_y.tgt, hon.tgt]), Arr.im_neg]
    by_cases hbot : (W.X ((TowerUnified.HMatEquiv ℕ).symm u)).full = ⊥
    · have hrk : (W.X ((TowerUnified.HMatEquiv ℕ).symm u)).rk = 0 :=
        Ob.rk_eq_zero.mpr hbot
      rw [hr.rk (valid_of_mem hu)] at hrk
      have hc0 : c = 0 := by
        rcases mul_eq_zero.mp hrk with h | h
        · exact h
        · exact absurd h (ne_of_gt (hDom.2.2 u hu))
      have hfull : (W.X ((TowerUnified.HMatEquiv ℕ).symm u +
            (TowerUnified.HMatEquiv ℕ).symm d + (TowerUnified.HMatEquiv ℕ).symm d)).full =
          ⊥ := by
        apply Ob.rk_eq_zero.mp
        have hvalid2 : (WallDom.rat s).Valid ((TowerUnified.HMatEquiv ℕ).symm u +
            (TowerUnified.HMatEquiv ℕ).symm d + (TowerUnified.HMatEquiv ℕ).symm d) := by
          have h := valid_of_mem hd2
          rwa [symm_add, symm_add] at h
        rw [hr.rk hvalid2, hc0, zero_mul]
      rw [show ((-m ((TowerUnified.HMatEquiv ℕ).symm d)
            ((TowerUnified.HMatEquiv ℕ).symm u + (TowerUnified.HMatEquiv ℕ).symm d)
            y).copair
          (m ((TowerUnified.HMatEquiv ℕ).symm d)
            ((TowerUnified.HMatEquiv ℕ).symm u + (TowerUnified.HMatEquiv ℕ).symm d)
            x)).tgt =
          W.X ((TowerUnified.HMatEquiv ℕ).symm u + (TowerUnified.HMatEquiv ℕ).symm d +
            (TowerUnified.HMatEquiv ℕ).symm d) from by rw [tgt_copair, Arr.tgt_neg, hon_y.tgt], hfull]
      have him_y : (m ((TowerUnified.HMatEquiv ℕ).symm d)
            ((TowerUnified.HMatEquiv ℕ).symm u + (TowerUnified.HMatEquiv ℕ).symm d)
            y).im ≤ ⊥ :=
        le_trans (Arr.im_le_full _) (le_of_eq (by rw [hon_y.tgt]; exact hfull))
      have him_x : (m ((TowerUnified.HMatEquiv ℕ).symm d)
            ((TowerUnified.HMatEquiv ℕ).symm u + (TowerUnified.HMatEquiv ℕ).symm d)
            x).im ≤ ⊥ :=
        le_trans (Arr.im_le_full _) (le_of_eq (by rw [hon.tgt]; exact hfull))
      exact le_antisymm (sup_le him_y him_x) bot_le
    · have hcover := hc (valid_of_mem hu) hvalidH hstepH hpencilH hbot
      rw [show ((-m ((TowerUnified.HMatEquiv ℕ).symm d)
            ((TowerUnified.HMatEquiv ℕ).symm u + (TowerUnified.HMatEquiv ℕ).symm d)
            y).copair
          (m ((TowerUnified.HMatEquiv ℕ).symm d)
            ((TowerUnified.HMatEquiv ℕ).symm u + (TowerUnified.HMatEquiv ℕ).symm d)
            x)).tgt =
          W.X ((TowerUnified.HMatEquiv ℕ).symm u + (TowerUnified.HMatEquiv ℕ).symm d +
            (TowerUnified.HMatEquiv ℕ).symm d) from by rw [tgt_copair, Arr.tgt_neg, hon_y.tgt]]
      exact hcover

theorem bridge_of_lemmas
    (hm : TowerUnified.MarkLaws W (WallDom.rat s) (WallDom.rat s).Valid m)
    (hc : TowerUnified.MarkCover W (WallDom.rat s) (WallDom.rat s).Valid m)
    (hlin : TowerUnified.MarkLinear W (WallDom.rat s) m)
    (hr : W.IsRat s c)
    (hlex : ∀ {A H : SeedC03.HMat ℕ} {x y : T.A},
      (WallDom.rat s).Valid A → (WallDom.rat s).Valid H → H.Step →
      TowerUnified.towerPencil T H x y →
      ((m H A x).pair (m H A y)).Mono ∧
      Sheet.Exact ((m H A x).pair (m H A y)) ((-m H (A + H) y).copair (m H (A + H) x)))
    (hDom : TowerUnified.Pen.Grid s (D s) ∧
      TowerUnified.Pen.hull s (D s) = RadcomMegaC07C08.PenExt.pdDom s ∧
      ∀ A ∈ D s, 0 < (((TowerUnified.HMatEquiv ℕ).symm A).restr s).detP)
    (hExt : ∀ {F : TowerUnified.Pen T C},
      TowerUnified.Pen.Grid F.supp F.dom → F.Act →
      (∀ i ∈ F.supp, ∃ q : ℚ, ∃ x y : T.A, 0 < q ∧
        T.Pencil (q • SeedEcTower.HMat.diagId {i}) x y ∧
        ∀ u ∈ F.dom, RadcomMegaC07C08.PenExt.ExAt F u
          (q • SeedEcTower.HMat.diagId {i}) x y) →
      ∃ G : TowerUnified.Pen T C, G.supp = F.supp ∧
        G.dom = TowerUnified.Pen.hull F.supp F.dom ∧ G.EqOn F F.dom ∧
        RadcomMegaC07C08.PenExt.Ex G ∧
        (RadcomMegaC07C08.PenExt.Linear F → RadcomMegaC07C08.PenExt.Linear G)) :
    ∃ F : TowerUnified.Pen T C, RadcomMegaC07C08.PenExt.PD F s ∧
      (∀ {A : SeedEcTower.HMat ℕ}, A ∈ RadcomMegaC07C08.PenExt.pdDom s →
        ((TowerUnified.HMatEquiv ℕ).symm A).EntriesIn qRat →
        F.obj A = W.X ((TowerUnified.HMatEquiv ℕ).symm A)) ∧
      (∀ {A B' : SeedEcTower.HMat ℕ} {x : T.A},
        A ∈ RadcomMegaC07C08.PenExt.pdDom s →
        B' ∈ RadcomMegaC07C08.PenExt.pdDom s →
        ((TowerUnified.HMatEquiv ℕ).symm A).EntriesIn qRat →
        ((TowerUnified.HMatEquiv ℕ).symm B').EntriesIn qRat →
        x ∈ T.H (B' - A) →
        F.map A B' x = m (((TowerUnified.HMatEquiv ℕ).symm B') -
          ((TowerUnified.HMatEquiv ℕ).symm A)) ((TowerUnified.HMatEquiv ℕ).symm A) x) := by
  obtain ⟨G, hsupp, hdom, heq, hex, hlinG⟩ :=
    hExt hDom.1 (act hm) (fun i hi => exAt_axis hm hc hlin hr hlex hDom hi)
  refine ⟨G, ?_, ?_, ?_⟩
  · exact { hex with
      map_sca := (hlinG (linear hm hlin)).map_sca
      supp := hsupp
      dom := by rw [hdom]; exact hDom.2.1 }
  · intro A hA hrat
    exact heq.obj (show A ∈ D s from ⟨hA, hrat⟩)
  · intro A B' x hA hB hratA hratB hx
    rw [heq.map (show A ∈ D s from ⟨hA, hratA⟩) (show B' ∈ D s from ⟨hB, hratB⟩) hx]
    exact map_eq hm ⟨hA, hratA⟩ ⟨hB, hratB⟩ hx

end A7Assembly
end
