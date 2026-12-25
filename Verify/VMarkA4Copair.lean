import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

noncomputable section
open Conjectures.Bsd
open SeedC03 SeedC03.Sheet SeedC04

namespace A4Copair

variable {C : Sheet} {X Y Z : C.Ob} {U V : C.Cut} {f g a b : C.Arr} {x y z : C.El}

theorem src_copair (f g : C.Arr) : (f.copair g).src = f.src.plus g.src := rfl
theorem tgt_copair (f g : C.Arr) : (f.copair g).tgt = f.tgt := rfl

theorem on_copair (hf : f.On X Z) (hg : g.On Y Z) :
    (f.copair g).On (X.plus Y) Z :=
  ⟨by rw [src_copair, hf.src, hg.src], hf.tgt⟩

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
  rw [src_copair, ← Ob.box_full_full, map_copair_box rfl rfl h]
  rfl

theorem epi_copair_left (hf : f.Epi) (g : C.Arr) : (f.copair g).Epi :=
  Arr.Epi.of_comp (f := f.src.inl g.src) (by rw [copair_inl rfl rfl]; exact hf)

theorem epi_copair_right (hg : g.Epi) (h : f.tgt = g.tgt) : (f.copair g).Epi :=
  Arr.Epi.of_comp (f := f.src.inr g.src) (by rw [copair_inr rfl rfl h]; exact hg)

theorem mono_copair (h : f.tgt = g.tgt) :
    (f.copair g).Mono ↔ f.Mono ∧ g.Mono ∧ Disjoint f.im g.im := by
  constructor
  · intro m
    have hl : f.im = (f.copair g).map (f.src.inl g.src).im := by
      rw [← Arr.im_comp, copair_inl rfl rfl]
    have hr : g.im = (f.copair g).map (f.src.inr g.src).im := by
      rw [← Arr.im_comp, copair_inr rfl rfl h]
    refine ⟨?_, ?_, ?_⟩
    · have hm := m.comp (Ob.mono_inl (X := f.src) (Y := g.src)) rfl
      rwa [copair_inl rfl rfl] at hm
    · simpa only [copair_inr rfl rfl h] using
        m.comp (Ob.mono_inr (X := f.src) (Y := g.src)) rfl
    · rw [disjoint_iff, hl, hr, ← m.map_inf,
        disjoint_iff.mp (Ob.disjoint_im_inl_inr (X := f.src) (Y := g.src)),
        Arr.map_bot]
  · rintro ⟨mf, mg, hd⟩
    apply Arr.mono_iff.mpr
    intro z hz he
    rw [src_copair] at hz
    have hz' : f.src.zip g.src (f.src.fst g.src z) (f.src.snd g.src z) = z :=
      Ob.unzip z hz
    rw [← hz', copair_zip rfl rfl h] at he
    have hxy : f (f.src.fst g.src z) ∈ f.im ⊓ g.im := by
      refine ⟨f.apply_mem_im _, ?_⟩
      rw [eq_neg_of_add_eq_zero_left he]
      exact Cut.neg_mem _ (g.apply_mem_im _)
    rw [disjoint_iff.mp hd, Cut.mem_bot] at hxy
    rw [hxy, zero_add] at he
    have hx : f.src.fst g.src z = 0 :=
      Arr.mono_iff.mp mf (Ob.fst_mem z) hxy
    have hy : f.src.snd g.src z = 0 :=
      Arr.mono_iff.mp mg (Ob.snd_mem z) he
    rw [← hz', hx, hy, Ob.zip_zero_zero]

end A4Copair
end
