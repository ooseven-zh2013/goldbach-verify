
import Verify.TenPoint.Base
namespace TenVC

abbrev Y := Fin 5
abbrev Z := Fin 5

def swapBlocks : X ≃ X where
  toFun := ![5,6,7,8,9,0,1,2,3,4]
  invFun := ![5,6,7,8,9,0,1,2,3,4]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

def frame (s : Bool) : (Y ⊕ Z) ≃ X :=
  if s then finSumFinEquiv.trans swapBlocks else finSumFinEquiv

def atCol (s : Bool) (i : Y) : X := frame s (.inl i)
def outside (s : Bool) (i : Z) : X := frame s (.inr i)

theorem col_inj (s : Bool) : Function.Injective (atCol s) := by
  intro i j e
  exact Sum.inl.inj ((frame s).injective e)

def block (f : Y → Bool) : ℕ :=
  Nat.bit (f 0) (Nat.bit (f 1) (Nat.bit (f 2) (Nat.bit (f 3) (Nat.bit (f 4) 0))))

theorem block_lt (f : Y → Bool) : block f < 32 := by
  unfold block
  generalize f 0 = a, f 1 = b, f 2 = c, f 3 = d, f 4 = e
  revert a b c d e
  decide +kernel

def view (s : Bool) (h : X → Bool) : ℕ := block (h ∘ atCol s)

theorem view_bit (s : Bool) (h : X → Bool) (i : Y) :
    (view s h).testBit i.val = h (atCol s i) := by
  fin_cases i <;> simp only [view,block,Nat.testBit_bit_zero,Nat.testBit_bit_succ] <;> rfl

theorem views (h : X → Bool) : pack h = view false h + 32 * view true h := by
  change pack h =
    Nat.bit (h 0) (Nat.bit (h 1) (Nat.bit (h 2) (Nat.bit (h 3) (Nat.bit (h 4) 0)))) +
    32 * Nat.bit (h 5) (Nat.bit (h 6) (Nat.bit (h 7) (Nat.bit (h 8) (Nat.bit (h 9) 0))))
  unfold pack
  generalize h 0 = a, h 1 = b, h 2 = c, h 3 = d, h 4 = e, h 5 = f, h 6 = g, h 7 = u, h 8 = v, h 9 = w
  revert a b c d e f g u v w
  decide +kernel

def tile (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tile a b n ||| (if b.testBit n then a <<< (32*n) else 0)

theorem tile_has {a b u v : ℕ} (ha : a.testBit u = true) (hb : b.testBit v = true)
    (n : ℕ) (hv : v < n) : (tile a b n).testBit (u + 32*v) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tile,Nat.testBit_or,Bool.or_eq_true]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hv) with e|e
    · exact Or.inl (ih e)
    · subst v
      exact Or.inr (by simp [hb,Nat.testBit_shiftLeft,ha])

def perm (w : ℕ) (i : Y) : Y := Fin.ofNat 5 ((w >>> (4*i.val)) % 8)
def sign (w : ℕ) (i : Y) : Bool := w.testBit (4*i.val + 3)
def move (w v : ℕ) : ℕ :=
  block (fun i => Bool.xor (v.testBit (perm w i).val) (sign w i))

def changeBlock (s : Bool) (p : Y ≃ Y) : X ≃ X :=
  ((frame s).symm.trans (Equiv.sumCongr p (Equiv.refl Z))).trans (frame s)

def flipBlock (s : Bool) (w : ℕ) (x : X) : Bool :=
  Sum.elim (sign w) (fun _ => false) ((frame s).symm x)

def changed (s : Bool) (p : Y ≃ Y) (w : ℕ) (h : X → Bool) (x : X) : Bool :=
  Bool.xor (h (changeBlock s p x)) (flipBlock s w x)

theorem in_block (s : Bool) (p : Y ≃ Y) (w : ℕ) (h : X → Bool) (i : Y) :
    changed s p w h (atCol s i) = Bool.xor (h (atCol s (p i))) (sign w i) := by
  simp [changed,changeBlock,flipBlock,atCol]

theorem out_block (s : Bool) (p : Y ≃ Y) (w : ℕ) (h : X → Bool) (i : Z) :
    changed s p w h (outside s i) = h (outside s i) := by
  simp [changed,changeBlock,flipBlock,outside]

theorem moved (s : Bool) (w : ℕ) (p : Y ≃ Y) (pe : ∀ i, p i = perm w i)
    (h : X → Bool) : view s (changed s p w h) = move w (view s h) := by
  unfold view move
  apply congrArg block
  funext i
  rw [Function.comp_apply,in_block,pe]
  exact congrArg (fun b => Bool.xor b (sign w i)) (view_bit s h (perm w i)).symm

theorem keep (w : ℕ) (p : Y ≃ Y) (h : X → Bool) :
    view false (changed true p w h) = view false h := by
  unfold view
  apply congrArg block
  funext i
  fin_cases i
  · exact out_block true p w h 0
  · exact out_block true p w h 1
  · exact out_block true p w h 2
  · exact out_block true p w h 3
  · exact out_block true p w h 4

-- Signed coordinate invariance, adapted to TenVC definitions.
theorem invariance (e : X ≃ X) (flip : X → Bool) (H : Set (X → Bool)) :
    let G : Set (X → Bool) := Set.image
      (fun h : X → Bool => fun y : X => Bool.xor (h (e.symm y)) (flip y)) H
    (VC H ↔ VC G) ∧ (Comp H 2 ↔ Comp G 2) := by
  classical
  intro G
  have cancel (a b : Bool) : Bool.xor (Bool.xor a b) b = a := by
    cases a <;> cases b <;> rfl
  have transport (p : X ≃ X) (t : X → Bool)
      (P Q : Set (X → Bool))
      (pull : ∀ g ∈ Q, ∃ h ∈ P, ∀ y, h (p y) = Bool.xor (g y) (t y)) :
      (VC P → VC Q) ∧ (Comp P 2 → Comp Q 2) := by
    constructor
    · intro hv D hD
      rw [← Finset.card_map (f := p.toEmbedding) (s := D)]
      apply hv
      intro f
      obtain ⟨g, hg, agree⟩ := hD (fun y => Bool.xor (f (p y)) (t y))
      obtain ⟨h, hh, eq⟩ := pull g hg
      refine ⟨h, hh, ?_⟩
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      change h (p y) = f (p y)
      rw [eq, agree y hy, cancel]
    · rintro ⟨enc, dec, ok⟩
      let u : (X × Bool) ≃ (X × Bool) := {
        toFun := fun z => (p z.1, Bool.xor z.2 (t z.1))
        invFun := fun z => (p.symm z.1, Bool.xor z.2 (t (p.symm z.1)))
        left_inv := by rintro ⟨y,b⟩; simp [cancel]
        right_inv := by rintro ⟨x,b⟩; simp [cancel] }
      let up (S : Sample) := S.map u.toEmbedding
      let down (T : Sample) := T.map u.symm.toEmbedding
      have undo (T) : up (down T) = T := by
        ext z
        simp [up, down, Finset.mem_map]
      refine ⟨fun S => down (enc (up S)), fun M y => Bool.xor (dec (up M) (p y)) (t y), ?_⟩
      rintro S ⟨g, hg, agree⟩
      obtain ⟨h, hh, eq⟩ := pull g hg
      have hr : Realizes P (up S) := by
        refine ⟨h, hh, ?_⟩
        intro x b hb
        obtain ⟨⟨y,c⟩, hy, he⟩ := Finset.mem_map.mp hb
        change (p y, Bool.xor c (t y)) = (x,b) at he
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        rw [eq, agree y c hy]
      obtain ⟨sub, size, correct⟩ := ok (up S) hr
      refine ⟨?_, ?_, ?_⟩
      · intro z hz
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp (sub ha)
        change u.symm (u w) ∈ S
        rwa [u.symm_apply_apply]
      · simpa only [down, Finset.card_map] using size
      · intro y b hy
        have hm : (p y, Bool.xor b (t y)) ∈ up S :=
          Finset.mem_map.mpr ⟨(y,b), hy, rfl⟩
        change Bool.xor (dec (up (down (enc (up S)))) (p y)) (t y) = b
        rw [undo, correct _ _ hm, cancel]
  have fwd := transport e.symm flip H G (by
    rintro _ ⟨h, hh, rfl⟩
    exact ⟨h, hh, fun y => (cancel _ _).symm⟩)
  have rev := transport e (fun x => flip (e x)) G H (by
    intro h hh
    refine ⟨fun y => Bool.xor (h (e.symm y)) (flip y), ⟨h, hh, rfl⟩, ?_⟩
    intro x
    simp)
  exact ⟨⟨fwd.1, rev.1⟩, ⟨fwd.2, rev.2⟩⟩

def Fits (s : Bool) (a r : ℕ) : Prop :=
  ∀ H : Set (X → Bool), VC H →
    (s = true → ∀ h ∈ H, a.testBit (view false h) = true) →
    (∀ h ∈ H, r.testBit (view s h) = true) → Comp H 2

def Node (s : Bool) (ends : List ℕ) (r : ℕ) : Prop :=
  ∀ a : ℕ, (∀ b ∈ ends, Fits s a b) → Fits s a r

theorem last_node {s : Bool} {ends : List ℕ} {r : ℕ} (hr : r ∈ ends) :
    Node s ends r := fun _ hyp => hyp r hr

def Verify (s : Bool) (r : ℕ) (i j k : Y) (f : Fin 8 → ℕ × ℕ) : Prop :=
  (i ≠ j ∧ i ≠ k ∧ j ≠ k) ∧ ∀ q : Fin 8,
    let w := (f q).2
    (∀ u v : Y, perm w u = perm w v → u = v) ∧
    ∀ v : Fin 32, r.testBit v.val = true →
      (v.val.testBit i.val ≠ q.val.testBit 0 ∨ v.val.testBit j.val ≠ q.val.testBit 1 ∨
        v.val.testBit k.val ≠ q.val.testBit 2) → (f q).1.testBit (move w v.val) = true

theorem step {s : Bool} {ends : List ℕ} {r : ℕ} (i j k : Y) (f : Fin 8 → ℕ × ℕ)
    (ok : Verify s r i j k f) (kids : ∀ q, Node s ends (f q).1) : Node s ends r := by
  intro a base H hv ha hr
  obtain ⟨q,hq⟩ := missing hv (atCol s i) (atCol s j) (atCol s k) (by
    simpa only [ne_eq,(col_inj s).eq_iff] using ok.1)
  let w := (f q).2
  obtain ⟨hinj,sub⟩ := ok.2 q
  have inj : Function.Injective (perm w) := fun {_ _} e => hinj _ _ e
  let p : Y ≃ Y := Equiv.ofBijective (perm w) (Finite.injective_iff_bijective.mp inj)
  let e := changeBlock s p
  have tr := invariance e.symm (flipBlock s w) H
  apply tr.2.mpr
  apply kids q a base _ (tr.1.mp hv)
  · rintro hs _ ⟨h,hh,rfl⟩
    subst s
    change a.testBit (view false (changed true p w h)) = true
    rw [keep w p h]
    exact ha rfl h hh
  · rintro _ ⟨h,hh,rfl⟩
    change (f q).1.testBit (view s (changed s p w h)) = true
    rw [moved s w p (fun _ => rfl)]
    apply sub ⟨view s h,block_lt _⟩ (hr h hh)
    change (view s h).testBit i.val ≠ _ ∨ (view s h).testBit j.val ≠ _ ∨
      (view s h).testBit k.val ≠ _
    rw [view_bit,view_bit,view_bit]
    exact hq h hh

end TenVC
