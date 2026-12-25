import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15

open Conjectures.Bsd.MegaC14C15
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified
open Conjectures.Bsd.SeedC03.Sheet

abbrev Coh' := Conjectures.Bsd.SeedC03.Coh

set_option maxErrors 300
#check @HMat.On.add
#check @HMat.On.sub
#check @HMat.On.mono
#check @HMat.On.rat_smul
#check @HMat.add_quad
#check @HMat.sub_quad
#check @HMat.smul_quad
#check @QMat.sq_nonneg
#check @HMat.quad_nonneg
#check @HMat.Graded.add
#check @HMat.Graded.sub
#check @HMat.Graded.rat_smul
#check @QMat.Graded.add
#check @Arr.im_comp_le_im
#check @Arr.map_mono
#check @Arr.im_neg
#check @Arr.neg_apply
#check @Arr.add_apply
#check @Arr.comp_apply
#check @Arr.mem_im
#check @Arr.apply_mem_im
#check @Conjectures.Bsd.SeedC03.Coh.Over.d_mul
#check @Conjectures.Bsd.SeedC03.Coh.charge
#print Conjectures.Bsd.SeedC03.Sheet.Charge
#check @Conjectures.Bsd.SeedC03.Coh.Place.isLine
example {W : Coh'} [W.Here] (t : ℝ) : (W.place none).weight = 1 := by sorry
example {W : Coh'} (A B : W.C.Ob) : W.η.ob (A * B) = W.η.ob A * W.η.ob B := by sorry
example {W : Coh'} (f g : W.C.Arr) : W.η.arr (f * g) = W.η.arr f * W.η.arr g := by sorry

theorem slope_aux {W : Coh'} {A B : W.C.Ob} {s : ℝ} {f : W.C.Arr}
    (h : W.Semi A s) (b : W.Bundle B) (hf : f.On A B) (e : (W.η.arr f).Epi) :
    s * W.r B ≤ W.d B := by sorry

theorem factor_aux {W : Coh'} [W.Strict] {X Y B : W.C.Ob} {f₀ f₁ p : W.C.Arr}
    {g₀ g₁ : W.G.Arr} (h₀ : f₀.On X Y) (h₁ : f₁.On X Y)
    (hm : (f₀.pair f₁).tgt = p.src) (hk : (f₀.pair f₁).im = p.ker)
    (hmono : (f₀.pair f₁).Mono) (hp : p.Epi)
    (i₀ : W.Integral Y B g₀) (i₁ : W.Integral Y B g₁)
    (hc : Arr.comp g₀ (W.η.arr f₁) = Arr.comp g₁ (W.η.arr f₀))
    (hspan : (W.η.ob B).full ≤ g₀.im ⊔ g₁.im) :
    ∃ u, u.On p.tgt B ∧ (W.η.arr u).Epi := by sorry

theorem descent_aux {a : ℕ} {T : Tower} {W : Coh'} [T.Laws] [T.Levels] [T.Bridge]
    [Coh.Coords W] (gs : GaugeSpec T.E) (hd : HorizontalData W T.E) (bm : BaseMultSpec T)
    {M : Mix T W a} [Mix.Core M gs hd bm] [Mix.Energy M] [Mix.Transfer M gs]
    {ι : Type} [Fintype ι] {d : ι → HMat ℕ} {m : ι → LitMult T.E}
    {b : Mix.Frame a} {A L : HMat ℕ} {h C : ℝ}
    (t : Endpoint.Ticket M b A h)
    (k : Endpoint.Pair T gs bm (hmatOnSet (b.mark : Set ℕ) A) L d m C)
    (hs : L.Step) (hw : L.Width b.mark) (h4 : b.Fits A ((4 : ℚ) • L))
    (hf : ∀ i, t.Support gs (d i) (m i))
    (hadmψ : ∀ i, LitMult.Adm gs (Endpoint.dbl L) (Endpoint.rep bm L (k.φ i)))
    (hadmMul : ∀ {d e : HMat ℕ} {m n : LitMult T.E},
      LitMult.Adm gs d m → LitMult.Adm gs e n → LitMult.Adm gs (d + e) (m * n))
    (hadmSub : ∀ {d : HMat ℕ} {m n : LitMult T.E},
      LitMult.Adm gs d m → LitMult.Adm gs d n → LitMult.Adm gs d (m - n)) :
    b.energy (A + L) ≤ h + C := by
  set Δ := Endpoint.dbl L with hΔdef
  have hΔ : Δ = L + L := rfl
  -- frame algebra (to fill)
  have two : Δ.Step := by sorry
  have twice : Δ.Width b.mark := by sorry
  have fits : ∀ {q : ℚ}, q ≤ 4 → b.Fits A (q • L) := by sorry
  have f1 : b.Fits A L := by sorry
  have f2 : b.Fits A Δ := by sorry
  have f3 : b.Fits A (L + Δ) := by sorry
  have f12 : b.Fits (A - L) Δ := by sorry
  have ok4 : b.OK ((A - Δ) - Δ) := by sorry
  have ok : b.OK (A + L) := by sorry
  have mem : ∀ i, k.φ i ∈ T.H Δ := fun i => match i with
    | false => k.pen.left
    | true => k.pen.right
  have admτ : ∀ i, LitMult.Adm gs L (k.τ i) := fun i => ⟨C, k.good i⟩
  have ex : ∀ {S : HMat ℕ}, b.OK S →
      PenExt.ExAt (M.pen b) S Δ (k.φ false) (k.φ true) := by sorry
  have stationary : ∀ {S : HMat ℕ}, b.Fits S Δ → ∀ i,
      M.mult b S Δ (Endpoint.rep bm L (k.φ i)) =
        W.η.arr ((M.pen b).map (S - Δ) S (k.φ i)) := by
    intro S hS i
    exact Mix.Core.mult_baseMult (M := M) gs hd hS (mem i)
  have span : (W.η.ob (M.obj b A)).full =
      (M.mult b A Δ (Endpoint.rep bm L (k.φ true))).im ⊔
        (M.mult b A Δ (Endpoint.rep bm L (k.φ false))).im := by sorry
  have integral : ∀ i, W.Integral (M.obj b (A - L))
      ((W.place none).shift C t.B)
      (Arr.comp (W.η.arr t.p) (M.mult b A L (k.τ i))) := by sorry
  have cover_one : ∀ i,
      (M.mult b A Δ (Endpoint.rep bm L (k.φ i))).im ≤
        (M.mult b A L (k.τ i)).im ⊔ (W.η.arr t.p).ker := by
    intro i
    have ff : ∀ j, b.Fits A (Endpoint.also d L j)
      | none => f1
      | some j => (hf j).fits
    have aa : ∀ j, LitMult.Adm gs (Endpoint.also d L j) (Endpoint.also m (k.τ i) j)
      | none => admτ i
      | some j => (hf j).adm
    refine (Mix.Transfer.im_le (M := M) f2 (hadmψ i) ff aa (k.cover i)).trans
      (Finset.sup_le ?_)
    rintro (_ | j) -
    · exact le_sup_left
    · exact (hf j).kill.trans le_sup_right
  have cover : (W.η.ob ((W.place none).shift C t.B)).full ≤
      (Arr.comp (W.η.arr t.p) (M.mult b A L (k.τ false))).im ⊔
        (Arr.comp (W.η.arr t.p) (M.mult b A L (k.τ true))).im := by sorry
  have vanishing : ∀ {x y : LitMult T.E},
      LitMult.Adm gs (L + Δ) x → LitMult.Adm gs (L + Δ) y →
      LitMult.ImgLE (hmatOnSet (b.mark : Set ℕ) A) (L + Δ) (x - y) d m →
      Arr.comp (W.η.arr t.p) (M.mult b A (L + Δ) x) =
        Arr.comp (W.η.arr t.p) (M.mult b A (L + Δ) y) := by
    intro x y hx hy hv
    have hl : (M.mult b A (L + Δ) (x - y)).im ≤ (W.η.arr t.p).ker :=
      (Mix.Transfer.im_le (M := M) f3 (hadmSub hx hy)
        (fun i => (hf i).fits) (fun i => (hf i).adm) hv).trans
        (Finset.sup_le fun i _ => (hf i).kill)
    have hz := (Arr.comp_eq_zero_iff (g := W.η.arr t.p)
      (f := M.mult b A (L + Δ) (x - y)) (by sorry)).mpr hl
    have hsplit : M.mult b A (L + Δ) x =
        M.mult b A (L + Δ) y + M.mult b A (L + Δ) (x - y) := by
      conv_lhs => rw [show x = y + (x - y) by abel]
      exact Mix.Action.mult_add (M := M) f3 hy (hadmSub hx hy)
    rw [hsplit, Arr.comp_add _ (by sorry), hz, Arr.add_zero_arr]
  have expand : ∀ i j,
      Arr.comp (W.η.arr t.p) (M.mult b A (L + Δ) (k.τ i * Endpoint.rep bm L (k.φ j))) =
        Arr.comp (Arr.comp (W.η.arr t.p) (M.mult b A L (k.τ i)))
          (W.η.arr ((M.pen b).map (A - L - Δ) (A - L) (k.φ j))) := by
    intro i j
    rw [Mix.Action.mult_mul (M := M) f1 f12 (admτ i) (hadmψ j),
      stationary f12 j, Arr.comp_assoc]
  have cross :
      Arr.comp (Arr.comp (W.η.arr t.p) (M.mult b A L (k.τ false)))
          (W.η.arr ((M.pen b).map (A - L - Δ) (A - L) (k.φ true))) =
        Arr.comp (Arr.comp (W.η.arr t.p) (M.mult b A L (k.τ true)))
          (W.η.arr ((M.pen b).map (A - L - Δ) (A - L) (k.φ false))) := by
    rw [← expand, ← expand]
    exact vanishing (hadmMul (admτ _) (hadmψ _)) (hadmMul (admτ _) (hadmψ _)) k.vanish
  have lift : ∃ f, f.On (M.obj b (A + L)) ((W.place none).shift C t.B) ∧
      (W.η.arr f).Epi := by
    sorry
  obtain ⟨f, hfon, hepi⟩ := lift
  have hl := slope_aux (Mix.Energy.semi (M := M) ok) (integral false).right hfon hepi
  sorry
