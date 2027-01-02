import Mathlib


/-!
An alternating cycle certificate for incomplete Steiner triple systems.

Points are numbered from 1 to 19. For each ordered pair we keep a used bit
and a five-bit label of the third point. Zero is reserved for unknown labels.
A record selects a free pair among 1 through 16. Each candidate either opens
a child record or gives an orientation and a second colour witnessing a
short alternating cycle of length four. The least-bit lookup is just a heuristic. Soundness
only uses that removing another bit leaves the true choice available.

The key assertion is verify_zero: in the presence of a compatible completion
a record cannot return success. All decoding uses elementary arithmetic.
-/

namespace Sts19Five

def pos (a b : Nat) : Nat := Nat.add (Nat.mul 20 a) b

def flag (a b : Nat) : Nat := Nat.shiftLeft 1 (pos a b)

def mark (a b c : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (flag a b) (flag b a))
    (flag a c)) (flag c a)) (flag b c)) (flag c b)

def read (t a b : Nat) : Nat := Nat.land (Nat.shiftRight t (Nat.mul 5 (pos a b))) 31

def entry (a b c : Nat) : Nat := Nat.shiftLeft c (Nat.mul 5 (pos a b))

def link (a b c : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (entry a b c) (entry b a c))
    (entry a c b)) (entry c a b)) (entry b c a)) (entry c b a)

def path (t x d q : Nat) : Nat := read t d (read t x q)

def bad (t x a b d : Nat) : Bool :=
  let u := path t x d (read t d a)
  !(Nat.beq d x) && !(Nat.beq d a) && !(Nat.beq d b) &&
    Nat.beq u b

def block (t i j k w : Nat) : Bool :=
  let d := Nat.add (Nat.mod w 19) 1
  bif Nat.ble w 18 then bad t i j k d else
  bif Nat.ble w 37 then bad t j i k d else bad t k i j d

def rest (s : Nat) : Nat := Nat.land s (Nat.sub s 1)

def top (s : Nat) : Nat :=
  Nat.land (Nat.shiftRight 11533576353709293743022441472
    (Nat.mul 5 (Nat.mod (Nat.sub s (rest s)) 19))) 31

def cand (m i j : Nat) : Nat :=
  Nat.xor 131070 (Nat.land (Nat.lor (Nat.shiftRight m (Nat.mul 20 i))
    (Nat.shiftRight m (Nat.mul 20 j))) 131070)

/-- Consume the alternatives of a single pair, returning the unused suffix. -/
def sweep (recCheck : Nat → Nat → Nat → Nat) (t m i j : Nat) (fuel : Nat) :
    Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ _ => 0)
   (fun _ loop s c =>
    bif Nat.beq s 0 then c else
    let k := top s
    let r := bif Nat.beq (Nat.land c 1) 0 then
       recCheck (Nat.lor t (link i j k)) (Nat.lor m (mark i j k)) (Nat.shiftRight c 1)
      else bif block t i j k (Nat.land (Nat.shiftRight c 1) 63) then Nat.shiftRight c 7 else 0
    bif Nat.beq r 0 then 0 else loop (Nat.xor s (Nat.shiftLeft 1 k)) r) fuel

/-- A zero result indicates failure. An accepted record must leave the terminator 1. -/
def verify (fuel : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ _ => 0)
    (fun _ child t m c =>
     let i := Nat.add (Nat.land c 15) 1
     let j := Nat.add (Nat.land (Nat.shiftRight c 4) 15) 1
     bif m.testBit (pos i j) then 0 else
       sweep child t m i j 16 (cand m i j) (Nat.shiftRight c 8)
     ) fuel

theorem pos_eq (a b : Nat) : pos a b = 20*a+b := rfl

theorem flag_eq (a b : Nat) : flag a b = 1 <<< pos a b := rfl

theorem read_eq (t a b : Nat) : read t a b = (t >>> (5 * pos a b)) &&& 31 := rfl

theorem entry_eq (a b c : Nat) : entry a b c = c <<< (5 * pos a b) := rfl

theorem mark_eq (a b c : Nat) : mark a b c =
    flag a b ||| flag b a ||| flag a c ||| flag c a ||| flag b c ||| flag c b := rfl

theorem bad_eq (t x a b d : Nat) : bad t x a b d =
    (d != x && d != a && d != b &&
      (let u := path t x d (read t d a)
       u == b)) := rfl

theorem cand_eq (m i j : Nat) : cand m i j =
    131070 ^^^ (((m >>> (20*i)) ||| (m >>> (20*j))) &&& 131070) := rfl

theorem sweep_succ (run : Nat → Nat → Nat → Nat) (t m i j n s c : Nat) :
    sweep run t m i j (n+1) s c =
    (bif s == 0 then c else
     let k := top s
     let r := bif c &&& 1 == 0 then
        run (t ||| link i j k) (m ||| mark i j k) (c >>> 1)
       else bif block t i j k ((c >>> 1) &&& 63) then c >>> 7 else 0
     bif r == 0 then 0 else sweep run t m i j n (s ^^^ (1 <<< k)) r) := rfl

theorem verify_succ (n t m c : Nat) : verify (n+1) t m c =
    (let i := (c &&& 15) + 1
     let j := ((c >>> 4) &&& 15) + 1
     bif m.testBit (pos i j) then 0 else
       sweep (verify n) t m i j 16 (cand m i j) (c >>> 8)) := rfl

def Pt (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 19
def Out (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 16

theorem Out.pt {i : Nat} (hi : Out i) : Pt i := ⟨hi.1, le_trans hi.2 (by decide)⟩

structure Table where
  f : Nat → Nat → Nat
  range : ∀ i j, i ≤ 19 → j ≤ 19 → f i j ≤ 19
  zero : ∀ i, f i 0 = 0
  symm : ∀ {i j}, Pt i → Pt j → f i j = f j i
  pair : ∀ {i j}, Pt i → Pt j → i ≠ j →
    Pt (f i j) ∧ f i j ≠ i ∧ f i j ≠ j ∧ f i (f i j) = j
  long : ∀ {x a b d}, Pt x → Pt a → Pt b → f x a = b → x ≠ a →
    Pt d → d ≠ x → d ≠ a → d ≠ b →
    let step := fun u => f d (f x u)
    let u := step (f d a)
    u ≠ b

structure Tri (F : Table) (a b c : Nat) : Prop where
  fst : Pt a
  snd : Pt b
  thd : Pt c
  ne : a ≠ b
  eq : F.f a b = c

variable {F : Table} {a b c i j k t m : Nat}

theorem Tri.sw (h : Tri F a b c) : Tri F b a c :=
  ⟨h.snd, h.fst, h.thd, h.ne.symm, (F.symm h.snd h.fst).trans h.eq⟩

theorem Tri.flip (h : Tri F a b c) : Tri F a c b := by
  have hp := F.pair h.fst h.snd h.ne
  exact ⟨h.fst, h.thd, h.snd, by rw [← h.eq]; exact hp.2.1.symm,
    by rw [← h.eq]; exact hp.2.2.2⟩

def Fits (G : Table) (T : Nat) : Prop :=
  ∀ x y, x ≤ 19 → y ≤ 19 → read T x y = 0 ∨ read T x y = G.f x y

def Clear (M x y : Nat) : Prop := M.testBit (pos x y) = false

def Closed (G : Table) (M : Nat) : Prop :=
  ∀ {x y}, Pt x → Pt y → Clear M x y →
    x ≠ y ∧ Clear M x (G.f x y) ∧ Clear M y (G.f x y)

def Full (M : Nat) : Prop := ∀ {x y}, Out x → Pt y → Clear M x y → Out y

theorem pos_inj {x y : Nat} (hb : b ≤ 19) (hy : y ≤ 19) :
    pos a b = pos x y ↔ a = x ∧ b = y := by simp only [pos_eq]; omega

theorem read_or (u v x y : Nat) :
    read (u ||| v) x y = read u x y ||| read v x y := by
  apply Nat.eq_of_testBit_eq
  intro bit
  simp only [read_eq, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or]
  cases u.testBit (5 * pos x y + bit) <;> simp

theorem Fits.add {u v : Nat} (hu : Fits F u) (hv : Fits F v) : Fits F (u ||| v) := by
  intro x y hx hy
  rw [read_or]
  rcases hu x y hx hy with h | h <;> rcases hv x y hx hy with g | g <;>
    simp [h, g, Nat.or_self]

theorem testBit31 (n : Nat) : (31 : Nat).testBit n = decide (n < 5) := by
  rw [show (31 : Nat) = 2^5-1 by decide, Nat.testBit_two_pow_sub_one]

theorem read_entry (x y : Nat) (hc : c ≤ 19) :
    read (entry a b c) x y = if pos a b = pos x y then c else 0 := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [read_eq, Nat.testBit_and, Nat.testBit_shiftRight, entry_eq, Nat.testBit_shiftLeft,
    testBit31]
  have hz : ∀ r, 5 ≤ r → c.testBit r = false := by
    intro r hr
    apply Nat.testBit_lt_two_pow
    exact lt_of_lt_of_le (show c < 2^5 by omega) (Nat.pow_le_pow_right (by decide) hr)
  split
  next h =>
    rw [h, Nat.add_sub_cancel_left]
    by_cases hn : n < 5
    · simp [hn]
    · simp [hn, hz n (by omega)]
  next h =>
    by_cases hn : n < 5
    · rcases lt_or_gt_of_ne h with h' | h'
      · simp [hz (5 * pos x y + n - 5 * pos a b) (by omega)]
      · simp [show ¬5 * pos x y + n ≥ 5 * pos a b by omega]
    · simp [hn]

theorem Tri.single (h : Tri F a b c) : Fits F (entry a b c) := by
  intro x y hx hy
  simp only [read_entry x y h.thd.2, pos_inj h.snd.2 hy]
  split
  next he => right; rw [← he.1, ← he.2]; exact h.eq.symm
  next => exact Or.inl rfl

theorem Tri.fits (h : Tri F a b c) : Fits F (link a b c) :=
  ((((h.single.add h.sw.single).add h.flip.single).add h.flip.sw.single).add
    h.sw.flip.single).add h.sw.flip.sw.single


theorem clear_union {u v : Nat} : Clear (u ||| v) i j ↔ Clear u i j ∧ Clear v i j := by
  simp [Clear, Nat.testBit_or]

theorem clear_flag (hb : Pt b) (hj : Pt j) :
    Clear (flag a b) i j ↔ ¬(a = i ∧ b = j) := by
  simp only [Clear, flag_eq, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_false_iff_not,
    pos_inj hb.2 hj.2]

theorem Tri.open_mark (h : Tri F a b c) (hi : Pt i) (hj : Pt j) (hne : i ≠ j)
    (hl : Clear (mark a b c) i j) :
    Clear (mark a b c) i (F.f i j) ∧ Clear (mark a b c) j (F.f i j) := by
  have p := F.pair hi hj hne
  have hj' := (F.pair hj hi hne.symm).2.2.2
  rw [F.symm hj hi] at hj'
  have hi' := p.2.2.2
  have h1 := h.eq
  have h2 := h.sw.eq
  have h3 := h.flip.eq
  have h4 := h.flip.sw.eq
  have h5 := h.sw.flip.eq
  have h6 := h.sw.flip.sw.eq
  simp only [mark_eq, clear_union, clear_flag h.fst hj, clear_flag h.snd hj,
    clear_flag h.thd hj] at hl
  simp only [mark_eq, clear_union, clear_flag h.fst p.1, clear_flag h.snd p.1,
    clear_flag h.thd p.1]
  constructor <;> grind

theorem Closed.add (hm : Closed F m) (h : Tri F a b c) : Closed F (m ||| mark a b c) := by
  intro x y hx hy hc
  obtain ⟨hu, hv⟩ := clear_union.mp hc
  obtain ⟨hn, h1, h2⟩ := hm hx hy hu
  obtain ⟨h3, h4⟩ := h.open_mark hx hy hn hv
  exact ⟨hn, clear_union.mpr ⟨h1,h3⟩, clear_union.mpr ⟨h2,h4⟩⟩

theorem Full.add {u : Nat} (hm : Full m) : Full (m ||| u) :=
  fun hx hy hc => hm hx hy (clear_union.mp hc).1

theorem Fits.get (h : Fits F t) {u v : Nat} (hi : Pt i) (hv : v ≤ 19)
    (hu : u = 0 ∨ u = v) : read t i u = 0 ∨ read t i u = F.f i v := by
  rcases hu with h0 | rfl
  · rw [h0]
    left
    simpa [F.zero] using h i 0 hi.2 (by decide)
  · exact h i u hi.2 hv

theorem Fits.step (h : Fits F t) {u v x d : Nat} (hx : Pt x) (hd : Pt d)
    (hv : v ≤ 19) (hu : u = 0 ∨ u = v) :
    path t x d u = 0 ∨ path t x d u = F.f d (F.f x v) :=
  h.get hd (F.range _ _ hx.2 hv) (h.get hx hv hu)

theorem Tri.no_bad (h : Tri F a b c) (ht : Fits F t) {d : Nat} (hd : Pt d) :
    bad t a b c d = false := by
  by_contra hf
  have hb : bad t a b c d = true := by simpa using hf
  simp only [bad_eq, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨⟨hda,hdb⟩,hdc⟩,hh⟩ := hb
  have hn := F.long h.fst h.snd h.thd h.eq h.ne hd hda hdb hdc
  have h0 := ht d b hd.2 h.snd.2
  have v0 := F.range d b hd.2 h.snd.2
  have h1 := ht.step h.fst hd v0 h0
  have hc : c ≠ 0 := Nat.ne_of_gt h.thd.1
  exact hn ((h1.resolve_left (by rw [hh]; exact hc)).symm.trans hh)

theorem Tri.no_block (h : Tri F a b c) (ht : Fits F t) (w : Nat) :
    block t a b c w = false := by
  have hd : Pt (Nat.add (Nat.mod w 19) 1) := by change Pt (w % 19 + 1); unfold Pt; omega
  simp only [block, h.no_bad ht hd, h.sw.no_bad ht hd, h.flip.sw.no_bad ht hd, cond_eq_ite, ite_self]


theorem cand_ok (hi : Clear m i k) (hj : Clear m j k) (hk : Out k) :
    (cand m i j).testBit k = true := by
  have h : (131070 : Nat).testBit k = true := by
    obtain ⟨h1,h2⟩ := hk
    interval_cases k <;> decide
  simp only [Clear, pos_eq] at hi hj
  simp [cand_eq, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, h, hi, hj]

theorem keep_bit {s : Nat} (hs : s.testBit k = true) (hd : i ≠ k) :
    (s ^^^ (1 <<< i)).testBit k = true := by
  simp [Nat.testBit_xor, Nat.one_shiftLeft, hd, hs]

def Sound (G : Table) (run : Nat → Nat → Nat → Nat) : Prop :=
  ∀ {u v}, Fits G u → Closed G v → Full v → ∀ data, run u v data = 0

theorem sweep_zero {run : Nat → Nat → Nat → Nat} (hv : Sound F run)
    (ht : Fits F t) (hm : Closed F m) (hf : Full m) (h : Tri F i j k)
    (n s data : Nat) (hs : s.testBit k = true) : sweep run t m i j n s data = 0 := by
  induction n generalizing s data with
  | zero => rfl
  | succ n ih =>
    have hn : s ≠ 0 := by rintro rfl; simp at hs
    simp only [sweep_succ, cond_eq_ite, beq_eq_false_iff_ne.mpr hn, Bool.false_eq_true, ↓reduceIte]
    by_cases hk : top s = k
    · rw [hk]
      simp only [h.no_block ht, Bool.false_eq_true, ↓reduceIte,
        hv (ht.add h.fits) (hm.add h) hf.add, ite_self, beq_self_eq_true]
    · exact ite_eq_left_iff.mpr (fun _ => ih _ _ (keep_bit hs hk))

theorem nibble (x : Nat) : Out ((x &&& 15) + 1) :=
  ⟨Nat.succ_pos _, Nat.succ_le_succ Nat.and_le_right⟩

theorem verify_zero (G : Table) (n : Nat) : Sound G (verify n) := by
  induction n with
  | zero => intros t m _ _ _ data; rfl
  | succ n ih =>
    intro t m ht hm hf data
    let x := (data &&& 15) + 1
    let y := ((data >>> 4) &&& 15) + 1
    have hx : Out x := nibble _
    have hy : Out y := nibble _
    simp only [verify_succ, cond_eq_ite]
    split
    · rfl
    next hn =>
      have he : Clear m x y := Bool.eq_false_iff.mpr hn
      obtain ⟨hne,hxk,hyk⟩ := hm hx.pt hy.pt he
      have hp := (G.pair hx.pt hy.pt hne).1
      exact sweep_zero ih ht hm hf ⟨hx.pt, hy.pt, hp, hne, rfl⟩ _ _ _
        (cand_ok hxk hyk (hf hx hp hxk))


/-- Positions with an outside row and a column in the distinguished triple. -/
def border : Nat := 0xe0000e0000e0000e0000e0000e0000e0000e0000e0000e0000e0000e0000e0000e0000e0000e000000000

theorem border_bit (hi : Out i) (hj : Pt j) (hl : 16 < j) :
    border.testBit (pos i j) = true := by
  obtain ⟨h1,h2⟩ := hi
  obtain ⟨_,h4⟩ := hj
  interval_cases i <;> interval_cases j <;> decide

theorem full_of_border (h : m &&& border = border) : Full m := by
  intro x y hx hy hxy
  refine ⟨hy.1, ?_⟩
  by_contra! hgt
  have w := congrArg (fun u => Nat.testBit u (pos x y)) h
  simp [Nat.testBit_and, border_bit hx hy hgt, show m.testBit (pos x y) = false from hxy] at w

def Dead (s : Nat × Nat) : Prop :=
  ∀ G : Table, Fits G s.1 → Closed G s.2 → False

def replay (s : Nat × Nat) (data : Nat) : Bool :=
  Nat.beq (Nat.land s.2 border) border && Nat.beq (verify 34 s.1 s.2 data) 1

theorem certified {s : Nat × Nat} (data : Nat) (check : replay s data = true) : Dead s := by
  intro G ht hm
  change ((s.2 &&& border == border) && (verify 34 s.1 s.2 data == 1)) = true at check
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at check
  have h := verify_zero G 34 ht hm (full_of_border check.1) data
  exact Nat.zero_ne_one (h.symm.trans check.2)

end Sts19Five


/-! Two matchings with no closed set of four points. -/

namespace Sts19Five

open Finset

abbrev P := Fin 21
abbrev Points := Finset P

structure Circuit where
  X : Points
  size : X.card = 16
  f : P → P
  g : P → P
  fc : ∀ p ∈ X, f p ∈ X
  gc : ∀ p ∈ X, g p ∈ X
  fi : ∀ p ∈ X, f (f p) = p
  gi : ∀ p ∈ X, g (g p) = p
  fn : ∀ p ∈ X, f p ≠ p
  gn : ∀ p ∈ X, g p ≠ p
  sep : ∀ p ∈ X, f p ≠ g p
  barrier : ∀ S ⊆ X, (∀ p ∈ S, f p ∈ S ∧ g p ∈ S) →
    S.card ≠ 4

namespace Circuit

variable {L : Circuit} {r : P} {n m i j : Nat}

def seq (D : Circuit) (a : P) : Nat → P :=
  Nat.rec (motive := fun _ => P) a (fun k p => if k % 2 = 0 then D.f p else D.g p)

def Distinct (D : Circuit) (a : P) (l : Nat) : Prop :=
  ∀ {u v}, u < l → v < l → D.seq a u = D.seq a v → u = v


theorem advance (D : Circuit) (a : P) (k : Nat) :
    D.seq a (k+1) = if k % 2 = 0 then D.f (D.seq a k) else D.g (D.seq a k) := rfl

theorem inside (hr : r ∈ L.X) (k : Nat) : L.seq r k ∈ L.X := by
  induction k with
  | zero => exact hr
  | succ k ih =>
    rw [advance]
    split
    · exact L.fc _ ih
    · exact L.gc _ ih

theorem adj (hr : r ∈ L.X) (k : Nat) :
    (L.f (L.seq r k) = L.seq r (k+1) ∧ L.f (L.seq r (k+1)) = L.seq r k) ∨
    (L.g (L.seq r k) = L.seq r (k+1) ∧ L.g (L.seq r (k+1)) = L.seq r k) := by
  rw [advance]
  split
  · exact .inl ⟨rfl, L.fi _ (inside hr k)⟩
  · exact .inr ⟨rfl, L.gi _ (inside hr k)⟩

theorem next_ne (hr : r ∈ L.X) (k : Nat) : L.seq r (k+1) ≠ L.seq r k := by
  rw [advance]
  split
  · exact L.fn _ (inside hr k)
  · exact L.gn _ (inside hr k)

theorem neighbours (hr : r ∈ L.X) (k : Nat) :
    (L.f (L.seq r (k+1)) = L.seq r k ∧ L.g (L.seq r (k+1)) = L.seq r (k+2)) ∨
    (L.g (L.seq r (k+1)) = L.seq r k ∧ L.f (L.seq r (k+1)) = L.seq r (k+2)) := by
  by_cases hk : k % 2 = 0
  · left
    rw [advance L r (k+1), ite_eq_right (by omega), advance L r k, ite_eq_left hk]
    exact ⟨L.fi _ (inside hr k), rfl⟩
  · right
    rw [advance L r (k+1), ite_eq_left (by omega), advance L r k, ite_eq_right hk]
    exact ⟨L.gi _ (inside hr k), rfl⟩

theorem no_back (hr : r ∈ L.X) (k : Nat) : L.seq r (k+2) ≠ L.seq r k := by
  intro h
  rcases neighbours hr k with ⟨hf,hg⟩ | ⟨hg,hf⟩
  · exact L.sep _ (inside hr (k+1)) (hf.trans (hg.trans h).symm)
  · exact L.sep _ (inside hr (k+1)) ((hf.trans h).trans hg.symm)

theorem repeat_at_zero (hr : r ∈ L.X) (hd : L.Distinct r (m+1))
    (hi : i < m+1) (hh : L.seq r (m+1) = L.seq r i) : i = 0 := by
  cases i with
  | zero => rfl
  | succ i =>
    exfalso
    have hlt : i + 1 < m := by
      by_contra! hle
      have he : i+1=m := by omega
      rw [he] at hh
      exact next_ne hr m hh
    have back := adj hr m
    rw [hh] at back
    have hprev : L.seq r m = L.seq r i ∨ L.seq r m = L.seq r (i+2) := by
      rcases back with hf | hg <;> rcases neighbours hr i with h | h <;>
        first | exact Or.inl (hf.2.symm.trans h.1)
              | exact Or.inr (hf.2.symm.trans h.2)
              | exact Or.inl (hg.2.symm.trans h.1)
              | exact Or.inr (hg.2.symm.trans h.2)
    rcases hprev with h | h
    · have := hd (by omega) (by omega) h
      omega
    · have he := hd (by omega) (by omega) h
      rw [he] at hh
      exact no_back hr (i+1) hh


def part (D : Circuit) (a : P) (l : Nat) : Points := (range l).image (D.seq a)

theorem part_le (hr : r ∈ L.X) (n : Nat) : L.part r n ⊆ L.X := by
  intro p hp
  obtain ⟨i, _, rfl⟩ := mem_image.mp hp
  exact inside hr i

theorem part_size (hd : L.Distinct r n) : (L.part r n).card = n := by
  unfold part
  rw [card_image_of_injOn,card_range]
  intro i hi j hj h
  exact hd (mem_range.mp hi) (mem_range.mp hj) h

theorem closed_large (D : Circuit) {S : Points} (hs : S ⊆ D.X)
    (h : ∀ p ∈ S, D.f p ∈ S ∧ D.g p ∈ S) (hne : 0 < S.card) : 3 ≤ S.card := by
  obtain ⟨p,hp⟩ := card_pos.mp hne
  have hin : p ∈ D.X := hs hp
  have hsub : ({p, D.f p, D.g p} : Points) ⊆ S := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨hp, h p hp⟩
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem, card_pair (D.sep p hin)] at hcard
  · exact hcard
  · simp [Ne.symm (D.fn p hin), Ne.symm (D.gn p hin)]

theorem closed_rest (D : Circuit) {S : Points}
    (h : ∀ p ∈ S, D.f p ∈ S ∧ D.g p ∈ S) :
    ∀ p ∈ D.X \ S, D.f p ∈ D.X \ S ∧ D.g p ∈ D.X \ S := by
  intro p hp
  obtain ⟨hin,hout⟩ := mem_sdiff.mp hp
  constructor
  · refine mem_sdiff.mpr ⟨D.fc p hin, fun hc => hout ?_⟩
    simpa only [D.fi p hin] using (h _ hc).1
  · refine mem_sdiff.mpr ⟨D.gc p hin, fun hc => hout ?_⟩
    simpa only [D.gi p hin] using (h _ hc).2

theorem even_cycle (D : Circuit) {S : Points} (hs : S ⊆ D.X)
    (h : ∀ p ∈ S, D.f p ∈ S ∧ D.g p ∈ S) (hne : 0 < S.card)
    (he : S.card % 2 = 0) : 6 ≤ S.card := by
  have hv := D.closed_large hs h hne
  have hb := D.barrier S hs h
  omega

theorem cycle_length (hr : r ∈ L.X) (hd : L.Distinct r (m+1))
    (h : L.seq r (m+1) = r) : 6 ≤ m+1 ∧ (m+1) % 2 = 0 := by
  have he : m % 2 ≠ 0 := by
    intro he
    have h1 : L.seq r m = L.seq r 1 := by
      change L.seq r m = L.f r
      have hret : L.f (L.seq r m) = r := by simpa [advance L r m, he] using h
      exact (L.fi _ (inside hr m)).symm.trans (congrArg L.f hret)
    have hm : m ≠ 0 := by
      rintro rfl
      exact next_ne hr 0 h
    have := hd (by omega) (by omega) h1
    omega
  have hlast : L.g r = L.seq r m := by
    have hh : L.g (L.seq r m) = r := by simpa [advance L r m, he] using h
    exact (congrArg L.g hh.symm).trans (L.gi _ (inside hr m))
  have hmem : ∀ i, i ≤ m+1 → L.seq r i ∈ L.part r (m+1) := by
    intro i hi
    rcases Nat.lt_or_eq_of_le hi with hl | rfl
    · exact mem_image.mpr ⟨i,mem_range.mpr hl,rfl⟩
    · exact mem_image.mpr ⟨0,mem_range.mpr (Nat.succ_pos _),h.symm⟩
  have hs := part_size hd
  have hclose : ∀ p ∈ L.part r (m+1),
      L.f p ∈ L.part r (m+1) ∧ L.g p ∈ L.part r (m+1) := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    have hi' := mem_range.mp hi
    cases i with
    | zero =>
      change L.f r ∈ _ ∧ L.g r ∈ _
      rw [hlast]
      exact ⟨hmem 1 (by omega),hmem m (by omega)⟩
    | succ i =>
      rcases neighbours hr i with ⟨hf,hg⟩ | ⟨hg,hf⟩
      · rw [hf,hg]
        exact ⟨hmem i (by omega), hmem (i+2) (by omega)⟩
      · rw [hf,hg]
        exact ⟨hmem (i+2) (by omega), hmem i (by omega)⟩
  have hsize := L.even_cycle (part_le hr _) hclose (by omega) (by omega)
  exact ⟨by rwa [hs] at hsize, by omega⟩


theorem distinct (hr : r ∈ L.X) (n : Nat) (hn : n ≤ 6) : L.Distinct r n := by
  induction n with
  | zero => intro i j hi; omega
  | succ n ih =>
    have hd : L.Distinct r n := ih (by omega)
    have hnew : ∀ i < n, L.seq r n ≠ L.seq r i := by
      intro i hi h
      cases n with
      | zero => omega
      | succ m =>
        have he := repeat_at_zero hr hd hi h
        rw [he] at h
        have hl := (cycle_length hr hd h).1
        omega
    intro i j hi hj he
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl <;>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
    · exact hd hi' hj' he
    · exact (hnew _ hi' he.symm).elim
    · exact (hnew _ hj' he).elim
    · rfl

/-- An invariant set of points for the two matchings. -/
def Inv (D : Circuit) (S : Points) : Prop :=
  S ⊆ D.X ∧ ∀ p ∈ S, D.f p ∈ S ∧ D.g p ∈ S

/-- An invariant set of size six; its complement has size ten. -/
structure Sextet (D : Circuit) (S : Points) : Prop where
  inv : D.Inv S
  card : S.card = 6

variable {S : Points}

theorem Inv.compl (hs : L.Inv S) : L.Inv (L.X \ S) :=
  ⟨sdiff_subset, L.closed_rest hs.2⟩

theorem Inv.diff {A B : Points} (ha : L.Inv A) (hb : L.Inv B) : L.Inv (A \ B) := by
  refine ⟨fun p hp => ha.1 (mem_sdiff.mp hp).1, fun p hp => ?_⟩
  obtain ⟨hpA, hpB⟩ := mem_sdiff.mp hp
  have hpX : p ∈ L.X := ha.1 hpA
  constructor
  · refine mem_sdiff.mpr ⟨(ha.2 p hpA).1, fun hc => hpB ?_⟩
    have := (hb.2 _ hc).1
    rwa [L.fi p hpX] at this
  · refine mem_sdiff.mpr ⟨(ha.2 p hpA).2, fun hc => hpB ?_⟩
    have := (hb.2 _ hc).2
    rwa [L.gi p hpX] at this

theorem Sextet.other_inv (hs : L.Sextet S) : L.Inv (L.X \ S) := hs.inv.compl

theorem Sextet.other_card (hs : L.Sextet S) : (L.X \ S).card = 10 := by
  rw [card_sdiff_of_subset hs.inv.1, L.size, hs.card]

theorem inside_inv (hs : L.Inv S) (hr : r ∈ S) (n : Nat) : L.seq r n ∈ S := by
  induction n with
  | zero => exact hr
  | succ n ih =>
    rw [advance]
    split
    · exact (hs.2 _ ih).1
    · exact (hs.2 _ ih).2

/-- The points of an even return form an invariant set. -/
theorem part_inv (hr : r ∈ L.X) {n : Nat} (hn0 : 0 < n) (hne : n % 2 = 0)
    (h : L.seq r n = r) : L.Inv (L.part r n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn0)
  have hm : m % 2 = 1 := by omega
  have hlast : L.g r = L.seq r m := by
    have hh : L.g (L.seq r m) = r := by
      have := h
      rw [advance L r m, if_neg (by omega : ¬ m % 2 = 0)] at this
      exact this
    exact (congrArg L.g hh.symm).trans (L.gi _ (inside hr m))
  have hmem : ∀ i, i ≤ m + 1 → L.seq r i ∈ L.part r (m + 1) := by
    intro i hi
    rcases Nat.lt_or_eq_of_le hi with hl | rfl
    · exact mem_image.mpr ⟨i, mem_range.mpr hl, rfl⟩
    · exact mem_image.mpr ⟨0, mem_range.mpr (Nat.succ_pos _), h.symm⟩
  refine ⟨part_le hr _, fun p hp => ?_⟩
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
  have hi' := mem_range.mp hi
  cases i with
  | zero =>
    change L.f r ∈ _ ∧ L.g r ∈ _
    rw [hlast]
    exact ⟨hmem 1 (by omega), hmem m (by omega)⟩
  | succ i =>
    rcases neighbours hr i with ⟨hf, hg⟩ | ⟨hg, hf⟩
    · rw [hf, hg]
      exact ⟨hmem i (by omega), hmem (i + 2) (by omega)⟩
    · rw [hf, hg]
      exact ⟨hmem (i + 2) (by omega), hmem i (by omega)⟩

theorem cover_sextet (hs : L.Sextet S) (hr : r ∈ S) : L.part r 6 = S := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact inside_inv hs.inv hr i
  · rw [part_size (distinct (L := L) (hs.inv.1 hr) 6 le_rfl), hs.card]

theorem returns_sextet (hs : L.Sextet S) (hr : r ∈ S) : L.seq r 6 = r := by
  have hp : L.seq r 6 ∈ L.part r 6 := by
    rw [cover_sextet hs hr]; exact inside_inv hs.inv hr 6
  obtain ⟨i, hi, h⟩ := mem_image.mp hp
  have he := repeat_at_zero (L := L) (m := 5) (hs.inv.1 hr)
    (distinct (hs.inv.1 hr) 6 le_rfl) (mem_range.mp hi) h.symm
  rw [he] at h
  exact h.symm

/-- A return from the ten-point complement, within ten steps, takes ten steps:
six would leave an invariant four-set and eight an invariant two-set. -/
theorem return_ten (hs : L.Sextet S) {s : P} (hsm : s ∈ L.X \ S)
    {n : Nat} (hn0 : 0 < n) (hn : n ≤ 10) (hd : L.Distinct s n)
    (h : L.seq s n = s) : n = 10 := by
  have hsX : s ∈ L.X := (mem_sdiff.mp hsm).1
  have hsub : L.part s n ⊆ L.X \ S := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact inside_inv hs.other_inv hsm i
  have hpartcard : (L.part s n).card = n := part_size hd
  have hcl := cycle_length (L := L) (m := n - 1) hsX
    (by rwa [Nat.sub_add_cancel hn0]) (by rwa [Nat.sub_add_cancel hn0])
  rw [Nat.sub_add_cancel hn0] at hcl
  obtain ⟨hge, heven⟩ := hcl
  by_cases h6 : n = 6
  · subst h6
    have hdiff : ((L.X \ S) \ L.part s 6).card = 4 := by
      rw [card_sdiff_of_subset hsub, hs.other_card, hpartcard]
    have hinv := hs.other_inv.diff (part_inv hsX hn0 heven h)
    exact absurd hdiff (L.barrier _ hinv.1 hinv.2)
  by_cases h8 : n = 8
  · subst h8
    have hdiff : ((L.X \ S) \ L.part s 8).card = 2 := by
      rw [card_sdiff_of_subset hsub, hs.other_card, hpartcard]
    have hinv := hs.other_inv.diff (part_inv hsX hn0 heven h)
    obtain ⟨p, hp⟩ := card_pos.mp (by rw [hdiff]; decide : 0 < ((L.X \ S) \ L.part s 8).card)
    have hpX : p ∈ L.X := hinv.1 hp
    have hsub3 : ({p, L.f p, L.g p} : Points) ⊆ (L.X \ S) \ L.part s 8 := by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨hp, hinv.2 p hp⟩
    have hcard := card_le_card hsub3
    rw [hdiff, card_insert_of_notMem, card_pair (L.sep p hpX)] at hcard
    · omega
    · simp [Ne.symm (L.fn p hpX), Ne.symm (L.gn p hpX)]
  · omega

theorem distinct_decet (hs : L.Sextet S) {s : P} (hsm : s ∈ L.X \ S) :
    L.Distinct s 10 := by
  have hsX : s ∈ L.X := (mem_sdiff.mp hsm).1
  have aux : ∀ n, n ≤ 10 → L.Distinct s n := by
    intro n
    induction n with
    | zero => intro _ i j hi; omega
    | succ n ih =>
      intro hn
      have hd : L.Distinct s n := ih (by omega)
      have hnew : ∀ i < n, L.seq s n ≠ L.seq s i := by
        intro i hi he
        cases n with
        | zero => omega
        | succ m =>
          have he0 := repeat_at_zero (L := L) (m := m) hsX hd hi he
          rw [he0] at he
          have := return_ten hs hsm (by omega) (by omega) hd he
          omega
      intro i j hi hj he
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl <;>
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
      · exact hd hi' hj' he
      · exact (hnew _ hi' he.symm).elim
      · exact (hnew _ hj' he).elim
      · rfl
  exact aux 10 le_rfl

theorem cover_decet (hs : L.Sextet S) {s : P} (hsm : s ∈ L.X \ S) :
    L.part s 10 = L.X \ S := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact inside_inv hs.other_inv hsm i
  · rw [part_size (distinct_decet hs hsm), hs.other_card]

theorem returns_decet (hs : L.Sextet S) {s : P} (hsm : s ∈ L.X \ S) :
    L.seq s 10 = s := by
  have hsX : s ∈ L.X := (mem_sdiff.mp hsm).1
  have hp : L.seq s 10 ∈ L.part s 10 := by
    rw [cover_decet hs hsm]; exact inside_inv hs.other_inv hsm 10
  obtain ⟨i, hi, h⟩ := mem_image.mp hp
  have he := repeat_at_zero (L := L) (m := 9) hsX (distinct_decet hs hsm)
    (mem_range.mp hi) h.symm
  rw [he] at h
  exact h.symm

theorem long (hr : r ∈ L.X) :
    let step := fun u => L.f (L.g u)
    let u := step (L.f r)
    u ≠ L.g r := by
  have hn : ∀ i, 0 < i → i < 6 → L.seq r i ≠ r := by
    intro i hp hi he
    have := distinct hr 6 le_rfl hi (show 0 < 6 by decide) he
    omega
  have h1 := hn 4 (by decide) (by decide)
  exact fun h => h1 ((congrArg L.g h).trans (L.gi _ hr))

end Circuit

/-- A derived triple system with closed sets of four excluded. -/
structure Space where
  V : Points
  size : V.card = 19
  f : P → P → P
  comm : ∀ {x y}, x ∈ V → y ∈ V → x ≠ y → f x y = f y x
  pair : ∀ {x y}, x ∈ V → y ∈ V → x ≠ y →
    f x y ∈ V ∧ f x y ≠ x ∧ f x y ≠ y ∧ f x (f x y) = y
  barrier : ∀ {x y}, x ∈ V → y ∈ V → x ≠ y →
    ∀ S ⊆ V \ {x,y,f x y}, (∀ p ∈ S, f x p ∈ S ∧ f y p ∈ S) →
      S.card ≠ 4

namespace Space

def part (D : Space) (x y : P) : Points := D.V \ {x,y,D.f x y}

variable {D : Space} {x y p : P}

theorem part_mem : p ∈ D.part x y ↔ p ∈ D.V ∧ p ≠ x ∧ p ≠ y ∧ p ≠ D.f x y := by
  simp [part]

theorem part_card (hx : x ∈ D.V) (hy : y ∈ D.V) (hne : x ≠ y) :
    (D.part x y).card = 16 := by
  obtain ⟨hz,hzx,hzy,_⟩ := D.pair hx hy hne
  have hs : ({x,y,D.f x y} : Points) ⊆ D.V := by
    simp [insert_subset_iff,hx,hy,hz]
  unfold part
  rw [card_sdiff_of_subset hs, D.size, card_insert_of_notMem, card_pair hzy.symm]
  simp [hne,hzx.symm]

theorem part_symm (hx : x ∈ D.V) (hy : y ∈ D.V) (hne : x ≠ y) :
    D.part y x = D.part x y := by
  ext p
  rw [part_mem,part_mem,D.comm hx hy hne]
  exact ⟨fun h => ⟨h.1,h.2.2.1,h.2.1,h.2.2.2⟩,
    fun h => ⟨h.1,h.2.2.1,h.2.1,h.2.2.2⟩⟩

theorem image_mem (hx : x ∈ D.V) (hy : y ∈ D.V) (hne : x ≠ y)
    (hp : p ∈ D.part x y) : D.f x p ∈ D.part x y := by
  obtain ⟨h,hpx,hpy,hpz⟩ := part_mem.mp hp
  obtain ⟨hr,hrx,_,hi⟩ := D.pair hx h hpx.symm
  refine part_mem.mpr ⟨hr,hrx,fun he => hpz ?_, fun he => hpy ?_⟩
  · exact hi.symm.trans (congrArg (D.f x) he)
  · exact hi.symm.trans ((congrArg (D.f x) he).trans (D.pair hx hy hne).2.2.2)

def circuit (D : Space) {x y : P} (hx : x ∈ D.V) (hy : y ∈ D.V) (hne : x ≠ y) : Circuit where
  X := D.part x y
  size := part_card hx hy hne
  f := D.f x
  g := D.f y
  fc := fun _ => image_mem hx hy hne
  gc := by
    rw [part_symm hy hx hne.symm]
    exact fun _ => image_mem hy hx hne.symm
  fi := fun _ h =>
    (D.pair hx (part_mem.mp h).1 (part_mem.mp h).2.1.symm).2.2.2
  gi := fun _ h =>
    (D.pair hy (part_mem.mp h).1 (part_mem.mp h).2.2.1.symm).2.2.2
  fn := fun _ h =>
    (D.pair hx (part_mem.mp h).1 (part_mem.mp h).2.1.symm).2.2.1
  gn := fun _ h =>
    (D.pair hy (part_mem.mp h).1 (part_mem.mp h).2.2.1.symm).2.2.1
  sep := by
    intro p hp he
    obtain ⟨h,hpx,hpy,_⟩ := part_mem.mp hp
    rw [D.comm hx h hpx.symm, D.comm hy h hpy.symm] at he
    exact hne ((D.pair h hx hpx).2.2.2.symm.trans
      ((congrArg (D.f p) he).trans (D.pair h hy hpy).2.2.2))
  barrier := D.barrier hx hy hne

theorem long (hx : x ∈ D.V) (ha : p ∈ D.V) (hne : x ≠ p) (hy : y ∈ D.V)
    (hyx : y ≠ x) (hyp : y ≠ p) (hyb : y ≠ D.f x p) :
    let step := fun u => D.f y (D.f x u)
    let u := step (D.f y p)
    u ≠ D.f x p := by
  have hp : p ∈ D.part y x := by
    rw [part_symm hx hy hyx.symm]
    refine part_mem.mpr ⟨ha,hne.symm,hyp.symm,fun h => hyb ?_⟩
    rw [h,(D.pair hx hy hyx.symm).2.2.2]
  exact Circuit.long (L := D.circuit hy hx hyx) hp

end Space

end Sts19Five


/-! Comparing two ways of labelling a six-cycle and a ten-cycle. -/

namespace Sts19Five

def tone (x y d : Nat) : Nat := if d % 2 = 0 then x else y

/-- Label after the edge out of i+1 on a six-cycle (labels 1-6) or a
ten-cycle (labels 7-16). -/
def around (i : Nat) : Nat :=
  if i < 6 then (i + 1) % 6 + 1 else 6 + (i - 6 + 1) % 10 + 1

/-- A code in [0,120) selects a first vertex on the six-cycle, a first
vertex on the ten-cycle, and whether the two link colours are exchanged.
The direction of travel on each cycle is forced by the colour choice. -/
def slot (u i : Nat) : Nat :=
  let a := u % 6
  let b := (u / 6) % 10
  let c := (u / 60) % 2
  if i < 6 then
    (if a % 2 = c then (a + i) % 6 else (a + 6 - i) % 6) + 1
  else
    6 + (if b % 2 = c then (b + (i - 6)) % 10 else (b + 10 - (i - 6) % 10) % 10) + 1

def Minimum (G : Table) : Prop :=
  ∀ {u n w}, u < 120 → n < 16 → Out w →
    w < G.f 19 (n+1) →
    (∀ j < n, G.f 19 (slot u j) = slot u (G.f 19 (j+1) - 1)) →
    G.f 19 (slot u n) ≠ slot u (w - 1)

variable {F : Table} {t m x y u j n w : Nat}

theorem slot_out (u i : Nat) : Out (slot u i) := by
  unfold Out slot
  dsimp only
  split
  · split <;> omega
  · split <;> omega

def agree (t u i k : Nat) : Bool :=
  read t 19 (slot u i) == slot u (k-1)

def tie (t u n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i acc =>
    let k := read t 19 (i+1)
    acc && k != 0 && agree t u i k) n

def first (t u n w : Nat) : Bool :=
  decide (w < read t 19 (n+1)) && agree t u n w && tie t u n

theorem agree_ok (ht : Fits F t) (ha : agree t u j w = true) :
    F.f 19 (slot u j) = slot u (w-1) := by
  have h := ht 19 (slot u j) (by decide) (slot_out u j).pt.2
  have hh : read t 19 (slot u j) = slot u (w-1) := beq_iff_eq.mp ha
  exact (h.resolve_left (by rw [hh]; exact Nat.ne_of_gt (slot_out _ _).1)).symm.trans hh

theorem tie_ok (ht : Fits F t) (hn : n < 16) (ha : tie t u n = true) :
    ∀ i < n, F.f 19 (slot u i) = slot u (F.f 19 (i+1) - 1) := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    change (tie t u n && read t 19 (n+1) != 0 && agree t u n (read t 19 (n+1))) = true at ha
    simp only [Bool.and_eq_true, bne_iff_ne] at ha
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hl | rfl
    · exact ih (by omega) ha.1.1 i hl
    · have he := (ht 19 (i+1) (by decide) (by omega)).resolve_left ha.1.2
      rw [← he]
      exact agree_ok ht ha.2

theorem first_no (hmin : Minimum F) (ht : Fits F t) (hu : u < 120)
    (hn : n < 16) (hw : Out w) : first t u n w = false := by
  by_contra he0
  have he : first t u n w = true := by simpa using he0
  simp only [first, Bool.and_eq_true, decide_eq_true_eq] at he
  have hc := (ht 19 (n+1) (by decide) (by omega)).resolve_left
    (Nat.ne_of_gt (Nat.zero_lt_of_lt he.1.1))
  exact hmin hu hn hw (hc ▸ he.1.1) (tie_ok ht hn he.2) (agree_ok ht he.1.2)

def earlier (t z : Nat) : Bool :=
  first t ((z &&& 127) % 120) ((z >>> 8) &&& 15) (((z >>> 12) &&& 15) + 1)

theorem earlier_no (hmin : Minimum F) (ht : Fits F t) (z : Nat) :
    earlier t z = false :=
  first_no hmin ht (Nat.mod_lt _ (by decide))
    (Nat.lt_succ_of_le Nat.and_le_right) (nibble _)

def BoundC (M : Nat) : Prop := ∀ {i}, Pt i → Clear M 19 i → Out i

def PartialDead (s : Nat × Nat) : Prop :=
  ∀ G : Table, Minimum G → Fits G s.1 → Closed G s.2 → BoundC s.2 → False

def Reduced (l : List (Nat × Nat)) : Prop := ∀ s ∈ l, PartialDead s

theorem Dead.weaken {s : Nat × Nat} (h : Dead s) : PartialDead s :=
  fun G _ ht hm _ => h G ht hm

theorem reduced_nil : Reduced [] := by simp [Reduced]

theorem reduced_cons {s : Nat × Nat} {l : List (Nat × Nat)} (h : PartialDead s)
    (hs : Reduced l) : Reduced (s :: l) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | h'
  · exact h
  · exact hs _ h'

def leaf (l : List (Nat × Nat)) (t m data : Nat) : Nat :=
  match l[data &&& 1023]? with
  | none => 0
  | some q => if q.1 == t && q.2 == m then data >>> 10 else 0

def prune (l : List (Nat × Nat)) (fuel : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ _ => 0)
    (fun _ child t m c =>
      let d := c >>> 2
      if c &&& 3 == 0 then (if earlier t d then d >>> 16 else 0)
      else if c &&& 3 == 1 then leaf l t m d else
      let i := (d &&& 15) + 1
      if m.testBit (pos 19 i) then 0 else
      sweep child t m 19 i 16 (cand m 19 i) (d >>> 4)) fuel


variable {l : List (Nat × Nat)}

theorem BoundC.add (hm : BoundC m) (u : Nat) : BoundC (m ||| u) :=
  fun hp hc => hm hp (clear_union.mp hc).1

def LocalSound (G : Table) (run : Nat → Nat → Nat → Nat) : Prop :=
  ∀ {u v}, Fits G u → Closed G v → BoundC v → ∀ data, run u v data = 0

theorem reject_list (hl : Reduced l) (hmin : Minimum F) (ht : Fits F t)
    (hm : Closed F m) (hf : BoundC m) (data : Nat) : leaf l t m data = 0 := by
  unfold leaf
  split
  · rfl
  next q hq =>
    split
    next h =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact (hl q (List.mem_of_getElem? hq) F hmin (h.1.symm ▸ ht)
        (h.2.symm ▸ hm) (h.2.symm ▸ hf)).elim
    · rfl

theorem local_sweep {run : Nat → Nat → Nat → Nat} (hv : LocalSound F run)
    (ht : Fits F t) (hm : Closed F m) (hf : BoundC m) (h : Tri F 19 x y)
    (n s data : Nat) (hs : s.testBit y = true) : sweep run t m 19 x n s data = 0 := by
  induction n generalizing s data with
  | zero => rfl
  | succ n ih =>
    have hn : s ≠ 0 := by rintro rfl; simp at hs
    simp only [sweep_succ, cond_eq_ite, beq_eq_false_iff_ne.mpr hn, Bool.false_eq_true,
      ↓reduceIte]
    by_cases hk : top s = y
    · rw [hk]
      simp only [h.no_block ht, Bool.false_eq_true, ↓reduceIte,
        hv (ht.add h.fits) (hm.add h) (hf.add _), ite_self, beq_self_eq_true]
    · exact ite_eq_left_iff.mpr (fun _ => ih _ _ (keep_bit hs hk))

theorem prune_zero (hl : Reduced l) (hmin : Minimum F) (fuel : Nat) :
    LocalSound F (prune l fuel) := by
  induction fuel with
  | zero => intro t m _ _ _ data; rfl
  | succ n ih =>
    intro t m ht hm hf data
    let x := ((data >>> 2) &&& 15) + 1
    have hx : Out x := nibble _
    have hz : Pt 19 := ⟨by decide, by decide⟩
    simp only [prune]
    split
    · simp [earlier_no hmin ht]
    split
    · exact reject_list hl hmin ht hm hf _
    split
    · rfl
    next hn =>
      have he : Clear m 19 x := Bool.eq_false_iff.mpr hn
      obtain ⟨hne,hxk,hyk⟩ := hm hz hx.pt he
      have hp := (F.pair hz hx.pt hne).1
      exact local_sweep ih ht hm hf ⟨hz, hx.pt, hp, hne, rfl⟩ _ _ _
        (cand_ok hxk hyk (hf hp hxk))

theorem reduced_check {s : Nat × Nat} (l : List (Nat × Nat)) (hl : Reduced l)
    (data : Nat) (hh : prune l 10 s.1 s.2 data = 1) : PartialDead s := by
  intro G hmin ht hm hf
  have hn := prune_zero hl hmin 10 ht hm hf data
  exact Nat.zero_ne_one (hn.symm.trans hh)


structure Canon (G : Table) : Prop where
  min : Minimum G
  abc : Tri G 17 18 19
  edge : ∀ i, i < 16 → Tri G (tone 17 18 i) (i+1) (around i)

def diag : Nat :=
  0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200000

theorem diag_clear {i k : Nat} (hi : Pt i) (hk : Pt k) : Clear diag i k ↔ i ≠ k := by
  have calcDiag : ∀ a b : Fin 20,
      diag.testBit (pos a.val b.val) = decide (a.val = b.val ∧ a.val ≠ 0) := by decide +kernel
  have h := calcDiag ⟨i, Nat.lt_succ_of_le hi.2⟩ ⟨k, Nat.lt_succ_of_le hk.2⟩
  change diag.testBit (pos i k) = decide (i = k ∧ i ≠ 0) at h
  simp [Clear, h, Nat.ne_of_gt hi.1]

theorem diag_closed (G : Table) : Closed G diag := by
  intro i k hi hk hc
  have hn := (diag_clear hi hk).mp hc
  have h := G.pair hi hk hn
  exact ⟨hn, (diag_clear hi h.1).mpr h.2.1.symm, (diag_clear hk h.1).mpr h.2.2.1.symm⟩

def insertRow (s : Nat × Nat) (a b c : Nat) : Nat × Nat :=
  (s.1 ||| link a b c, s.2 ||| mark a b c)

def initRows (n : Nat) : Nat × Nat :=
  Nat.rec (motive := fun _ => Nat × Nat)
    (insertRow (0, diag) 17 18 19)
    (fun i s => insertRow s (tone 17 18 i) (i+1) (around i)) n

theorem initial_ok (hc : Canon F) {n : Nat} (hn : n ≤ 16) :
    Fits F (initRows n).1 ∧ Closed F (initRows n).2 := by
  induction n with
  | zero =>
    have ht : Fits F 0 := by
      intro i j _ _
      left
      simp [read_eq]
    exact ⟨ht.add hc.abc.fits, Closed.add (diag_closed F) hc.abc⟩
  | succ i ih =>
    obtain ⟨ht,hm⟩ := ih (by omega)
    exact ⟨ht.add (hc.edge i hn).fits, hm.add (hc.edge i hn)⟩

theorem initial_bound : BoundC (initRows 16).2 := by
  intro i hi h
  refine ⟨hi.1, ?_⟩
  by_contra! hl
  have h19 := hi.2
  interval_cases i <;> revert h <;> unfold Clear <;> decide +kernel

theorem eliminate (h : PartialDead (initRows 16)) (hc : Canon F) : False :=
  h F hc.min (initial_ok hc le_rfl).1 (initial_ok hc le_rfl).2 initial_bound

end Sts19Five


/-! Labellings of a derived triple system by walks in two link matchings. -/

namespace Sts19Five

open Finset

def Whole (D : Space) : Prop := ∀ {x y}, x ∈ D.V → y ∈ D.V → D.f x y ∈ D.V

structure Frame (D : Space) where
  lab : Nat → P
  total : Whole D
  mem : ∀ {i}, Pt i → lab i ∈ D.V
  inj : ∀ {i j}, Pt i → Pt j → lab i = lab j → i = j
  onto : ∀ {p}, p ∈ D.V → ∃ i, Pt i ∧ lab i = p
  abc : D.f (lab 17) (lab 18) = lab 19
  arc : ∀ i, i < 16 →
    D.f (lab (tone 17 18 i)) (lab (i+1)) = lab (around i)

namespace Frame

variable {D : Space} {x y r : P} {i j k l d : Nat}

theorem pt17 : Pt 17 := ⟨by decide, by decide⟩
theorem pt18 : Pt 18 := ⟨by decide, by decide⟩
theorem pt19 : Pt 19 := ⟨by decide, by decide⟩


def index : Finset Nat := (range 20).erase 0

theorem in_index : i ∈ index ↔ Pt i := by
  simp only [index, mem_erase, mem_range, Pt]
  omega

theorem size_index : index.card = 19 := by decide

/-- A surjection of the 19 labels suffices for injectivity and range. -/
def ofOnto (hd : Whole D) (g : Nat → P)
    (h : ∀ {p}, p ∈ D.V → ∃ i, Pt i ∧ g i = p)
    (habc : D.f (g 17) (g 18) = g 19)
    (he : ∀ i, i < 16 → D.f (g (tone 17 18 i)) (g (i+1)) = g (around i)) :
    Frame D := by
  have himg : D.V = index.image g := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro p hp
      obtain ⟨i,hi,heq⟩ := h hp
      exact mem_image.mpr ⟨i,in_index.mpr hi,heq⟩
    · exact card_image_le.trans (by rw [size_index,D.size])
  refine ⟨g,hd,?_,?_,h,habc,he⟩
  · intro i hi
    rw [himg]
    exact mem_image.mpr ⟨i,in_index.mpr hi,rfl⟩
  · intro i j hi hj hij
    have hn : (index.image g).card = index.card := by rw [← himg,D.size,size_index]
    exact card_image_iff.mp hn (in_index.mpr hi) (in_index.mpr hj) hij

def number (D : Space) {x y : P} (hx : x ∈ D.V) (hy : y ∈ D.V)
    (hxy : x ≠ y) (r s : P) (i : Nat) : P :=
  if i = 17 then x else if i = 18 then y else if i = 19 then D.f x y else
    (D.circuit hx hy hxy).seq (if i ≤ 6 then r else s) (if i ≤ 6 then i - 1 else i - 7)

theorem number_out (hx : x ∈ D.V) (hy : y ∈ D.V) (hxy : x ≠ y) (r s : P)
    (i : Nat) (hi : i < 16) :
    number D hx hy hxy r s (i+1) =
      (D.circuit hx hy hxy).seq (if i < 6 then r else s) (if i < 6 then i else i - 6) := by
  simp only [number, show i+1 ≠ 17 by omega, show i+1 ≠ 18 by omega,
    show i+1 ≠ 19 by omega, if_false]
  by_cases h : i < 6 <;> simp [h, show i + 1 ≤ 6 ↔ i < 6 by omega]

variable {S : Points} {s : P}

theorem number_onto (hx : x ∈ D.V) (hy : y ∈ D.V) (hxy : x ≠ y)
    (hS : (D.circuit hx hy hxy).Sextet S) (hr : r ∈ S) (hs : s ∈ D.part x y \ S) :
    ∀ {p}, p ∈ D.V → ∃ i, Pt i ∧ number D hx hy hxy r s i = p := by
  intro p hp
  by_cases e : p = x
  · exact ⟨17, pt17, e.symm⟩
  by_cases e' : p = y
  · exact ⟨18, pt18, e'.symm⟩
  by_cases e'' : p = D.f x y
  · exact ⟨19, pt19, e''.symm⟩
  let L := D.circuit hx hy hxy
  have hv : p ∈ L.X := Space.part_mem.mpr ⟨hp, e, e', e''⟩
  by_cases h : p ∈ S
  · have hseg : p ∈ L.part r 6 := (Circuit.cover_sextet hS hr).symm ▸ h
    obtain ⟨i, hi, h⟩ := mem_image.mp hseg
    have hl := mem_range.mp hi
    refine ⟨i+1, by unfold Pt; omega, ?_⟩
    rw [number_out hx hy hxy r s i (by omega), if_pos hl, if_pos hl]
    exact h
  · have hseg : p ∈ L.part s 10 := by
      rw [Circuit.cover_decet hS hs]; exact mem_sdiff.mpr ⟨hv, h⟩
    obtain ⟨i, hi, h⟩ := mem_image.mp hseg
    have hl := mem_range.mp hi
    refine ⟨i+7, by unfold Pt; omega, ?_⟩
    have : number D hx hy hxy r s (i+7) = L.seq s i := by
      have h1 := number_out hx hy hxy r s (i+6) (by omega)
      rw [show i + 6 + 1 = i + 7 by omega, if_neg (by omega : ¬ i + 6 < 6),
        if_neg (by omega : ¬ i + 6 < 6), show i + 6 - 6 = i by omega] at h1
      exact h1
    rw [this]
    exact h

theorem number_step (hx : x ∈ D.V) (hy : y ∈ D.V) (hxy : x ≠ y)
    (hS : (D.circuit hx hy hxy).Sextet S) (hr : r ∈ S) (hs : s ∈ D.part x y \ S)
    (i : Nat) (hi : i < 16) :
    D.f (number D hx hy hxy r s (tone 17 18 i)) (number D hx hy hxy r s (i+1)) =
      number D hx hy hxy r s (around i) := by
  let L := D.circuit hx hy hxy
  have htone : number D hx hy hxy r s (tone 17 18 i) =
      if i % 2 = 0 then x else y := by
    unfold tone number
    split <;> simp
  have adv : ∀ (p : P) (k : Nat),
      D.f (if k % 2 = 0 then x else y) (L.seq p k) = L.seq p (k+1) := by
    intro p k
    rw [Circuit.advance]
    split <;> rfl
  rw [htone, number_out hx hy hxy r s i hi]
  by_cases hi6 : i < 6
  · rw [if_pos hi6, if_pos hi6]
    by_cases h5 : i = 5
    · subst h5
      have har : around 5 = 1 := by decide
      rw [har]
      have hnum1 : number D hx hy hxy r s 1 = r := by
        have h1 := number_out hx hy hxy r s 0 (by decide)
        simpa using h1
      rw [hnum1]
      have := adv r 5
      rw [Circuit.returns_sextet hS hr] at this
      simpa using this
    · have har : around i = i + 2 := by
        unfold around
        rw [if_pos hi6, Nat.mod_eq_of_lt (by omega : i + 1 < 6)]
        omega
      rw [har]
      have h1 := number_out hx hy hxy r s (i+1) (by omega)
      rw [show i + 1 + 1 = i + 2 by omega, if_pos (by omega : i + 1 < 6),
        if_pos (by omega : i + 1 < 6)] at h1
      rw [h1]
      exact adv r i
  · rw [if_neg hi6, if_neg hi6]
    by_cases h15 : i = 15
    · subst h15
      have har : around 15 = 7 := by decide
      rw [har]
      have hnum7 : number D hx hy hxy r s 7 = s := by
        have h1 := number_out hx hy hxy r s 6 (by decide)
        simpa using h1
      rw [hnum7]
      have := adv s 9
      rw [Circuit.returns_decet hS hs] at this
      simpa using this
    · have har : around i = i + 2 := by
        unfold around
        rw [if_neg hi6, Nat.mod_eq_of_lt (by omega : i - 6 + 1 < 10)]
        omega
      rw [har]
      have h1 := number_out hx hy hxy r s (i+1) (by omega)
      rw [show i + 1 + 1 = i + 2 by omega, if_neg (by omega : ¬ i + 1 < 6),
        if_neg (by omega : ¬ i + 1 < 6), show i + 1 - 6 = i - 6 + 1 by omega] at h1
      rw [h1]
      have hpar : (i - 6) % 2 = i % 2 := by omega
      have := adv s (i - 6)
      rwa [hpar] at this

theorem exists_frame (ht : Whole D) (hx : x ∈ D.V) (hy : y ∈ D.V) (hxy : x ≠ y)
    (hS : (D.circuit hx hy hxy).Sextet S) : Nonempty (Frame D) := by
  obtain ⟨r, hr⟩ := card_pos.mp (show 0 < S.card by rw [hS.card]; decide)
  obtain ⟨s, hs⟩ := card_pos.mp (show 0 < ((D.circuit hx hy hxy).X \ S).card by
    rw [hS.other_card]; decide)
  exact ⟨ofOnto ht _ (number_onto hx hy hxy hS hr hs) rfl (number_step hx hy hxy hS hr hs)⟩

noncomputable def name (L : Frame D) (v : P) : Nat :=
  if h : v ∈ D.V then (L.onto h).choose else 1

theorem name_spec (L : Frame D) {v : P} (h : v ∈ D.V) :
    Pt (L.name v) ∧ L.lab (L.name v) = v := by
  simp only [name, dite_eq_left h]
  exact (L.onto h).choose_spec

theorem separate (L : Frame D) (hi : Pt i) (hj : Pt j) (h : i ≠ j) :
    L.lab i ≠ L.lab j := fun he => h (L.inj hi hj he)

noncomputable def val (L : Frame D) (i j : Nat) : Nat :=
  if j = 0 then 0 else L.name (D.f (L.lab i) (L.lab j))

theorem val_le (L : Frame D) (i j : Nat) : L.val i j ≤ 19 := by
  unfold val name
  split
  · decide
  split
  next h => exact (L.onto h).choose_spec.1.2
  · decide

theorem val_spec (L : Frame D) (hi : Pt i) (hj : Pt j) :
    Pt (L.val i j) ∧ L.lab (L.val i j) = D.f (L.lab i) (L.lab j) := by
  rw [val,ite_eq_right (Nat.ne_of_gt hj.1)]
  exact L.name_spec (L.total (L.mem hi) (L.mem hj))

theorem val_pt (L : Frame D) (hi : Pt i) (hj : Pt j) : Pt (L.val i j) :=
  (L.val_spec hi hj).1

theorem label_val (L : Frame D) (hi : Pt i) (hj : Pt j) :
    L.lab (L.val i j) = D.f (L.lab i) (L.lab j) := (L.val_spec hi hj).2

theorem val_comm (L : Frame D) (hi : Pt i) (hj : Pt j) : L.val i j = L.val j i := by
  by_cases he : i = j
  · rw [he]
  apply L.inj (L.val_pt hi hj) (L.val_pt hj hi)
  rw [L.label_val hi hj,L.label_val hj hi]
  exact D.comm (L.mem hi) (L.mem hj) (L.separate hi hj he)

theorem val_pair (L : Frame D) (hi : Pt i) (hj : Pt j) (hne : i ≠ j) :
    Pt (L.val i j) ∧ L.val i j ≠ i ∧ L.val i j ≠ j ∧ L.val i (L.val i j) = j := by
  obtain ⟨_,h1,h2,h3⟩ := D.pair (L.mem hi) (L.mem hj) (L.separate hi hj hne)
  have hp := L.val_pt hi hj
  refine ⟨hp, fun h => h1 ?_, fun h => h2 ?_, L.inj (L.val_pt hi hp) hj ?_⟩
  · rw [← L.label_val hi hj,h]
  · rw [← L.label_val hi hj,h]
  · rw [L.label_val hi hp,L.label_val hi hj,h3]

theorem val_long (L : Frame D) (hi : Pt i) (hj : Pt j) (hk : Pt k)
    (he : L.val i j = k) (hne : i ≠ j) (hd : Pt d)
    (hdi : d ≠ i) (hdj : d ≠ j) (hdk : d ≠ k) :
    let step := fun u => L.val d (L.val i u)
    let u := step (L.val d j)
    u ≠ k := by
  have heq : D.f (L.lab i) (L.lab j) = L.lab k := by rw [← L.label_val hi hj,he]
  have hb : L.lab d ≠ D.f (L.lab i) (L.lab j) := heq.symm ▸ L.separate hd hk hdk
  have hlong := Space.long (L.mem hi) (L.mem hj) (L.separate hi hj hne)
    (L.mem hd) (L.separate hd hi hdi) (L.separate hd hj hdj) hb
  let next := fun v => L.val d (L.val i v)
  have hp : ∀ v, Pt v → Pt (next v) := fun _ h => L.val_pt hd (L.val_pt hi h)
  have hf : ∀ v, Pt v → L.lab (next v) = D.f (L.lab d) (D.f (L.lab i) (L.lab v)) := by
    intro v hv
    exact (L.label_val hd (L.val_pt hi hv)).trans (congrArg _ (L.label_val hi hv))
  have h0 := L.val_pt hd hj
  have he0 := L.label_val hd hj
  have he1 := (hf _ h0).trans (congrArg (fun a => D.f (L.lab d) (D.f (L.lab i) a)) he0)
  exact fun h => hlong (he1.symm.trans ((congrArg L.lab h).trans heq.symm))

noncomputable def table (L : Frame D) : Table where
  f := L.val
  range := fun i j _ _ => L.val_le i j
  zero := fun _ => rfl
  symm := L.val_comm
  pair := L.val_pair
  long := L.val_long


theorem main_tri (L : Frame D) : Tri L.table 17 18 19 := by
  refine ⟨pt17,pt18,pt19,by decide,L.inj (L.val_pt pt17 pt18) pt19 ?_⟩
  exact (L.label_val pt17 pt18).trans L.abc

theorem arc_tri (L : Frame D) (i : Nat) (hi : i < 16) :
    Tri L.table (tone 17 18 i) (i+1) (around i) := by
  have hp : Pt (tone 17 18 i) := by unfold tone; split <;> first | exact pt17 | exact pt18
  have hq : Pt (i+1) := by unfold Pt; omega
  have hu : Pt (around i) := by unfold Pt around; split <;> omega
  refine ⟨hp,hq,hu,by unfold tone; split <;> omega,L.inj (L.val_pt hp hq) hu ?_⟩
  exact (L.label_val hp hq).trans (L.arc i hi)

theorem out_row (L : Frame D) (hi : Out i) : Out (L.table.f 19 i) := by
  have hn : 19 ≠ i := by have := hi.2; omega
  have hp := L.table.pair pt19 hi.pt hn
  have he : L.table.f 19 i ≠ 17 := by
    intro h
    have e := hp.2.2.2
    rw [h,L.main_tri.flip.sw.eq] at e
    have := hi.2
    omega
  have hf : L.table.f 19 i ≠ 18 := by
    intro h
    have e := hp.2.2.2
    rw [h,L.main_tri.sw.flip.sw.eq] at e
    have := hi.2
    omega
  have h1 := hp.1
  have h2 := hp.2.1
  unfold Pt at h1
  unfold Out
  omega

theorem lab_step (L : Frame D) (hi : Pt i) (hj : Pt j) :
    L.lab (L.table.f i j) = D.f (L.lab i) (L.lab j) := L.label_val hi hj

/-- Re-indexing by the two starts, exchanging the link colours if requested. -/
def perm (u i : Nat) : Nat :=
  if i ≤ 16 then slot u (i-1) else if i = 19 then 19 else if u < 60 then i else 35-i

def undo (u i : Nat) : Nat :=
  let a := u % 6
  let b := (u / 6) % 10
  let c := (u / 60) % 2
  if i ≤ 6 then
    (if a % 2 = c then (i - 1 + 6 - a) % 6 else (a + 6 - (i - 1)) % 6) + 1
  else if i ≤ 16 then
    7 + (if b % 2 = c then (i - 7 + 10 - b) % 10 else (b + 10 - (i - 7)) % 10)
  else perm u i

set_option maxHeartbeats 200000000 in
theorem perm_full : ∀ u : Fin 120, ∀ i : Fin 19,
    let j := undo u.val (i.val+1)
    1 ≤ j ∧ j ≤ 19 ∧ perm u.val j = i.val + 1 := by decide +kernel

set_option maxHeartbeats 200000000 in
theorem perm_arcs : ∀ u : Fin 120, ∀ i : Fin 16,
    let c := perm u.val (tone 17 18 i.val)
    let a := perm u.val (i.val+1)
    let b := perm u.val (around i.val)
    (a-1 < 16 ∧ c = tone 17 18 (a-1) ∧ a-1+1 = a ∧ around (a-1) = b) ∨
    (b-1 < 16 ∧ c = tone 17 18 (b-1) ∧ b-1+1 = b ∧ around (b-1) = a) := by decide +kernel

theorem move_arc (L : Frame D) (u : Nat) (hu : u < 120) (i : Nat) (hi : i < 16) :
    D.f (L.lab (perm u (tone 17 18 i))) (L.lab (perm u (i+1))) = L.lab (perm u (around i)) := by
  have hp := perm_arcs ⟨u,hu⟩ ⟨i,hi⟩
  dsimp only at hp
  rcases hp with ⟨ha,hc,h1,h2⟩ | ⟨hb,hc,h1,h2⟩
  · have hn := L.arc _ ha
    rw [h1,h2] at hn
    rw [hc]
    exact hn
  · have tr := (L.arc_tri _ hb).flip
    have hn := (L.lab_step tr.fst tr.snd).symm.trans (congrArg L.lab tr.eq)
    rw [h1,h2] at hn
    rw [hc]
    exact hn

theorem reframe (L : Frame D) (u : Nat) (hu : u < 120) :
    ∃ K : Frame D, K.lab 19 = L.lab 19 ∧
      ∀ n < 16, K.lab (n+1) = L.lab (slot u n) := by
  let g := fun i => L.lab (perm u i)
  have onto : ∀ {p}, p ∈ D.V → ∃ i, Pt i ∧ g i = p := by
    intro p hp
    obtain ⟨q,⟨hl,hq⟩,he⟩ := L.onto hp
    have hg := perm_full ⟨u,hu⟩ ⟨q-1,by omega⟩
    dsimp only at hg
    rw [show q-1+1=q by omega] at hg
    exact ⟨_,⟨hg.1,hg.2.1⟩,(congrArg L.lab hg.2.2).trans he⟩
  have habc : D.f (g 17) (g 18) = g 19 := by
    by_cases h : u < 60
    · simpa [g,perm,h] using L.abc
    · have v := D.comm (L.mem pt18) (L.mem pt17) (L.separate pt18 pt17 (by decide))
      simpa [g,perm,h] using v.trans L.abc
  refine ⟨ofOnto L.total g onto habc (L.move_arc u hu), rfl, ?_⟩
  intro n hn
  change L.lab (perm u (n+1)) = _
  rw [perm,ite_eq_left (show n+1 ≤ 16 by omega),Nat.add_sub_cancel]

theorem compare_at (L K : Frame D) {u : Nat} (he : K.lab 19 = L.lab 19)
    (ha : ∀ n < 16, K.lab (n+1) = L.lab (slot u n))
    {n w : Nat} (hn : n < 16) (hw : Out w)
    (heq : L.table.f 19 (slot u n) = slot u (w-1)) :
    K.table.f 19 (n+1) = w := by
  have hp : Pt (n+1) := by unfold Pt; omega
  have hw' := hw
  unfold Out at hw'
  apply K.inj (K.val_pt pt19 hp) hw.pt
  rw [K.label_val pt19 hp,he,ha n hn,← L.lab_step pt19 (slot_out u n).pt,heq,
    ← ha (w-1) (by omega),show w-1+1 = w by omega]

theorem choose_lex {α : Type} (g : α → Nat → Nat) (a : α) (m : Nat) :
    ∃ b : α, ∀ c : α, ∀ i < m, (∀ j < i, g c j = g b j) → g b i ≤ g c i := by
  classical
  induction m with
  | zero => exact ⟨a, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ m ih =>
    obtain ⟨b,hb⟩ := ih
    have h : ∃ n : Nat, ∃ v : α, (∀ j < m, g v j = g b j) ∧ g v m = n :=
      ⟨g b m,b,fun _ _ => rfl,rfl⟩
    obtain ⟨u,hu,he⟩ := Nat.find_spec h
    refine ⟨u, ?_⟩
    intro c i hi hp
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · rw [hu _ hlt]
      exact hb c i hlt (fun j hj => (hp j hj).trans (hu j (by omega)))
    · rw [he]
      by_contra! hlt
      exact Nat.find_min h hlt ⟨c,fun j hj => (hp j hj).trans (hu j hj),rfl⟩

theorem exists_canon (ht : Whole D) (hx : x ∈ D.V) (hy : y ∈ D.V) (hxy : x ≠ y)
    (hS : (D.circuit hx hy hxy).Sextet S) : ∃ G : Table, Canon G := by
  obtain ⟨L₀⟩ := exists_frame ht hx hy hxy hS
  obtain ⟨L,hL⟩ := choose_lex (fun K : Frame D => fun n => K.table.f 19 (n+1)) L₀ 16
  refine ⟨L.table, ?_, L.main_tri, L.arc_tri⟩
  intro u n w hu hn hw hlt hp he
  obtain ⟨K,hk,ha⟩ := L.reframe u hu
  have hcomp := hL K n hn (fun j hj =>
    L.compare_at K hk ha (by omega) (L.out_row (by unfold Out; omega)) (hp j hj))
  exact (Nat.not_le_of_lt hlt) (hcomp.trans (Nat.le_of_eq
    (L.compare_at K hk ha hn hw he)))

end Frame

end Sts19Five


/-! Derivation at the two points common to a witnessing pair of triples. -/

namespace Sts19Five
namespace Bridge

open Finset

abbrev Blocks := Finset Points

def linkEdges (D : Blocks) (T B : Points) :=
  (D.filter (fun C => T ⊆ C ∧ C ≠ B)).image (fun C => C \ T)

def count (X : Points) (E : Blocks) (n : Nat) :=
  ((X.powersetCard n).filter (fun S => ∀ e ∈ E, e ⊆ S ∨ Disjoint e S)).card

def rank (X : Points) (E : Blocks) :=
  let a := count X E 4
  let b := count X E 6
  if 3 ≤ a then 1 else if 2 ≤ a then 2 else
  if 1 ≤ a then (if 1 ≤ b then 3 else 4) else
  if 1 ≤ b then 5 else if 1 ≤ count X E 8 then 6 else 7

def occurs (D : Blocks) (k : Nat) :=
  ∃ B ∈ D, ∃ T ⊆ B, ∃ U ⊆ B, T.card = 3 ∧ U.card = 3 ∧ (T ∩ U).card = 2 ∧
    rank (univ \ B) (linkEdges D T B ∪ linkEdges D U B) = k

def Design (D : Blocks) : Prop :=
  (∀ B ∈ D, B.card = 5) ∧ (∀ Q : Points, Q.card = 4 → ∃! B : Points, B ∈ D ∧ Q ⊆ B)

structure Anchor where
  pts : Points
  two : pts.card = 2

def V (A : Anchor) : Points := univ \ A.pts
def T (A : Anchor) (x : P) := insert x A.pts
def Q (A : Anchor) (x y : P) := insert y (T A x)
def B (A : Anchor) (x y z : P) := insert z (Q A x y)

variable {D : Blocks} {x y z p : P} {A : Anchor}

theorem residual_size (A : Anchor) : (V A).card = 19 := by
  rw [V,card_sdiff_of_subset (subset_univ _), A.two, card_univ]
  decide

theorem residual {v : P} : v ∈ V A ↔ v ∉ A.pts := by simp [V]

theorem triple_size (hx : x ∈ V A) : (T A x).card = 3 := by
  rw [T, card_insert_of_notMem (residual.mp hx),A.two]

theorem quad_size (hx : x ∈ V A) (hy : y ∈ V A) (hxy : x ≠ y) : (Q A x y).card = 4 := by
  rw [Q, card_insert_of_notMem, triple_size hx]
  simp [T,hxy.symm,residual.mp hy]

theorem away : z ∉ Q A x y ↔ z ∈ V A ∧ z ≠ x ∧ z ≠ y := by
  simp only [Q, T, mem_insert, residual]
  grind

theorem complete (h : Design D) (hx : x ∈ V A) (hy : y ∈ V A) (hxy : x ≠ y) :
    ∃! v, v ∉ Q A x y ∧ B A x y v ∈ D := by
  have hc := quad_size hx hy hxy
  obtain ⟨C,⟨hC,hq⟩,hu⟩ := h.2 _ hc
  have h1 : (C \ Q A x y).card = 1 := by rw [card_sdiff_of_subset hq, h.1 _ hC, hc]
  obtain ⟨v,hv⟩ := card_eq_one.mp h1
  have hmem : v ∈ C \ Q A x y := by rw [hv]; exact mem_singleton_self _
  have he : B A x y v = C := by
    rw [B, ← singleton_union, ← hv, sdiff_union_of_subset hq]
  refine ⟨v, ⟨(mem_sdiff.mp hmem).2, he.symm ▸ hC⟩, ?_⟩
  intro w hw
  have h' := hu (B A x y w) ⟨hw.2, subset_insert _ _⟩
  have hwc : w ∈ C := by rw [← h']; exact mem_insert_self _ _
  exact mem_singleton.mp (hv ▸ (mem_sdiff.mpr ⟨hwc,hw.1⟩ : w ∈ C \ Q A x y))

noncomputable def third (A : Anchor) (h : Design D) (a b : P) : P :=
  if e : a ∈ V A ∧ b ∈ V A ∧ a ≠ b then (complete h e.1 e.2.1 e.2.2).exists.choose else a

theorem third_spec (h : Design D) (hx : x ∈ V A) (hy : y ∈ V A) (hxy : x ≠ y) :
    (third A h x y ∈ V A ∧ third A h x y ≠ x ∧ third A h x y ≠ y) ∧
      B A x y (third A h x y) ∈ D := by
  rw [← away, third, dite_eq_left (show x ∈ V A ∧ y ∈ V A ∧ x ≠ y from ⟨hx,hy,hxy⟩)]
  exact (complete h hx hy hxy).exists.choose_spec

theorem third_eq (h : Design D) (hx : x ∈ V A) (hy : y ∈ V A) (hxy : x ≠ y)
    (hz : z ∉ Q A x y) (hB : B A x y z ∈ D) : third A h x y = z := by
  obtain ⟨ha,hb⟩ := third_spec h hx hy hxy
  exact (complete h hx hy hxy).unique ⟨away.mpr ha,hb⟩ ⟨hz,hB⟩

theorem third_comm (h : Design D) (hx : x ∈ V A) (hy : y ∈ V A) (hxy : x ≠ y) :
    third A h x y = third A h y x := by
  obtain ⟨⟨hv,hn,hm⟩,hB⟩ := third_spec h hy hx hxy.symm
  apply third_eq h hx hy hxy (away.mpr ⟨hv,hm,hn⟩)
  simpa only [B,Q,T,insert_comm x y A.pts] using hB

theorem third_pair (h : Design D) (hx : x ∈ V A) (hy : y ∈ V A) (hxy : x ≠ y) :
    third A h x y ∈ V A ∧ third A h x y ≠ x ∧ third A h x y ≠ y ∧ third A h x (third A h x y) = y := by
  obtain ⟨⟨hv,hn,hm⟩,hB⟩ := third_spec h hx hy hxy
  refine ⟨hv,hn,hm,third_eq h hx hv hn.symm (away.mpr ⟨hy,hxy.symm,hm.symm⟩) ?_⟩
  simpa only [B,Q,insert_comm y (third A h x y) (T A x)] using hB


theorem outside_eq (x y z : P) : V A \ {x,y,z} = univ \ B A x y z := by
  ext v
  simp only [mem_sdiff, mem_insert, mem_singleton, residual, mem_univ, B,Q,T]
  grind

theorem links_closed (h : Design D) (hx : x ∈ V A) (R S : Points)
    (hS : ∀ p ∈ S, p ∈ V A ∧ p ≠ x ∧ third A h x p ∈ S) :
    ∀ e ∈ linkEdges D (T A x) R, e ⊆ S ∨ Disjoint e S := by
  intro e he
  obtain ⟨C,hC,rfl⟩ := mem_image.mp he
  obtain ⟨hCD,hTC,_⟩ := mem_filter.mp hC
  by_cases hd : Disjoint (C \ T A x) S
  · exact .inr hd
  left
  obtain ⟨p,hp,hpS⟩ := not_disjoint_iff.mp hd
  obtain ⟨hpv,hpx,hq⟩ := hS p hpS
  have hquad : Q A x p ⊆ C :=
    insert_subset_iff.mpr ⟨(mem_sdiff.mp hp).1,hTC⟩
  have hB := (third_spec h hx hpv hpx.symm).2
  have heq : C = B A x p (third A h x p) :=
    (h.2 _ (quad_size hx hpv hpx.symm)).unique ⟨hCD,hquad⟩ ⟨hB,subset_insert _ _⟩
  intro z hz
  obtain ⟨hzc,hzt⟩ := mem_sdiff.mp hz
  rw [heq,B,Q] at hzc
  rcases mem_insert.mp hzc with rfl | hz'
  · exact hq
  rcases mem_insert.mp hz' with rfl | hz''
  · exact hpS
  · exact (hzt hz'').elim

theorem triple_inter (hxy : x ≠ y) : (T A x ∩ T A y).card = 2 := by
  have he : T A x ∩ T A y = A.pts := by
    ext v
    simp only [T,mem_inter,mem_insert]
    grind
  rw [he,A.two]

theorem rank_barrier {X S : Points} {E : Blocks} (hr : 5 ≤ rank X E)
    (hs : S ⊆ X) (he : ∀ e ∈ E, e ⊆ S ∨ Disjoint e S) :
    S.card ≠ 4 := by
  have hcount : ∀ n, S.card = n → 1 ≤ count X E n := by
    intro n hn
    exact card_pos.mpr ⟨S,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hs,hn⟩,he⟩⟩
  have h4 := hcount 4
  unfold rank at hr
  dsimp only at hr
  repeat' split at hr
  all_goals omega

theorem barrier (h : Design D) (hmin : ∀ j, occurs D j → 5 ≤ j)
    (hx : x ∈ V A) (hy : y ∈ V A) (hne : x ≠ y)
    (S : Points) (hs : S ⊆ V A \ {x,y,third A h x y})
    (hcl : ∀ p ∈ S, third A h x p ∈ S ∧ third A h y p ∈ S) :
    S.card ≠ 4 := by
  let R := B A x y (third A h x y)
  have hR : R ∈ D := (third_spec h hx hy hne).2
  have hxt : T A x ⊆ R := (subset_insert _ _).trans (subset_insert _ _)
  have hyt : T A y ⊆ R := by
    unfold R B Q T
    rw [insert_comm y x A.pts]
    exact (subset_insert _ _).trans (subset_insert _ _)
  have hr : 5 ≤ rank (univ \ R) (linkEdges D (T A x) R ∪ linkEdges D (T A y) R) :=
    hmin _ ⟨R,hR,T A x,hxt,T A y,hyt,triple_size hx,triple_size hy,triple_inter hne,rfl⟩
  have hv : ∀ p ∈ S, p ∈ V A ∧ p ≠ x ∧ p ≠ y := by
    intro p hp
    have hw := hs hp
    simp only [mem_sdiff,mem_insert,mem_singleton] at hw
    grind
  rw [outside_eq] at hs
  apply rank_barrier hr hs
  intro e he
  rcases mem_union.mp he with hl | hl
  · exact links_closed h hx R S (fun p hp =>
      ⟨(hv p hp).1,(hv p hp).2.1,(hcl p hp).1⟩) e hl
  · exact links_closed h hy R S (fun p hp =>
      ⟨(hv p hp).1,(hv p hp).2.2,(hcl p hp).2⟩) e hl


noncomputable def derived (A : Anchor) (h : Design D) (hmin : ∀ j, occurs D j → 5 ≤ j) : Space where
  V := V A
  size := residual_size A
  f := third A h
  comm := third_comm h
  pair := third_pair h
  barrier := barrier h hmin

theorem whole (A : Anchor) (h : Design D) (hmin : ∀ j, occurs D j → 5 ≤ j) :
    Whole (derived A h hmin) := by
  intro p q hp hq
  change p ∈ V A at hp
  change q ∈ V A at hq
  change third A h p q ∈ V A
  by_cases e : p = q
  · subst q
    simpa [third] using hp
  · exact (third_pair h hp hq e).1

/-- Rank five supplies a closed six-set in the outside point set. -/
theorem six_witness {X : Points} {E : Blocks} (he : rank X E = 5) :
    ∃ S ⊆ X, S.card = 6 ∧ ∀ e ∈ E, e ⊆ S ∨ Disjoint e S := by
  have hc : 1 ≤ count X E 6 := by
    unfold rank at he
    dsimp only at he
    repeat' split at he
    all_goals omega
  obtain ⟨S,hS⟩ := card_pos.mp hc
  obtain ⟨hp,hcl⟩ := mem_filter.mp hS
  exact ⟨S,(mem_powersetCard.mp hp).1,(mem_powersetCard.mp hp).2,hcl⟩

theorem as_triple {W : Points} (h : A.pts ⊆ W) (hW : W.card = 3) :
    ∃ x ∈ V A, W = T A x := by
  have he : (W \ A.pts).card = 1 := by rw [card_sdiff_of_subset h, hW, A.two]
  obtain ⟨x,hx⟩ := card_eq_one.mp he
  have hmem : x ∈ W \ A.pts := by rw [hx]; exact mem_singleton_self _
  refine ⟨x,residual.mpr (mem_sdiff.mp hmem).2,?_⟩
  rw [T, ← singleton_union, ← hx, sdiff_union_of_subset h]

theorem link_invariant (h : Design D) (hx : x ∈ V A) {R S : Points} (hT : T A x ⊆ R)
    (hcl : ∀ e ∈ linkEdges D (T A x) R, e ⊆ S ∨ Disjoint e S)
    (hp : p ∈ S) (hout : p ∉ R) : third A h x p ∈ S := by
  have hpt : p ∉ T A x := fun z => hout (hT z)
  have hpv : p ∈ V A := residual.mpr (fun z => hpt (mem_insert_of_mem z))
  have hne : x ≠ p := fun e => hpt (e ▸ mem_insert_self _ _)
  let C := B A x p (third A h x p)
  obtain ⟨ht,hC⟩ := third_spec h hx hpv hne
  have hpC : p ∈ C := mem_insert_of_mem (mem_insert_self _ _)
  have htC : T A x ⊆ C := (subset_insert _ _).trans (subset_insert _ _)
  have hneq : C ≠ R := fun e => hout (e ▸ hpC)
  have hlink : C \ T A x ∈ linkEdges D (T A x) R :=
    mem_image.mpr ⟨C,mem_filter.mpr ⟨hC,htC,hneq⟩,rfl⟩
  have hsub := (hcl _ hlink).resolve_right
    (not_disjoint_iff.mpr ⟨p,mem_sdiff.mpr ⟨hpC,hpt⟩,hp⟩)
  exact hsub (mem_sdiff.mpr ⟨mem_insert_self _ _,
    fun hc => away.mpr ht (mem_insert_of_mem hc)⟩)

theorem build_table (h : Design D) (h5 : occurs D 5) (hmin : ∀ j, occurs D j → 5 ≤ j) :
    ∃ G : Table, Canon G := by
  obtain ⟨R,hR,T₁,hT,T₂,hU,ht,hu,hcap,hrank⟩ := h5
  let A : Anchor := ⟨T₁ ∩ T₂,hcap⟩
  obtain ⟨x,hx,he⟩ := as_triple (A := A) inter_subset_left ht
  obtain ⟨y,hy,hf⟩ := as_triple (A := A) inter_subset_right hu
  have hxy : x ≠ y := by
    intro eq
    have e : T₁ = T₂ := by rw [he,hf,eq]
    rw [e,inter_self,hu] at hcap
    contradiction
  rw [he] at hT
  rw [hf] at hU
  rw [he,hf] at hrank
  have hq : Q A x y ⊆ R := insert_subset_iff.mpr ⟨hU (mem_insert_self _ _),hT⟩
  have hB : B A x y (third A h x y) = R :=
    (h.2 _ (quad_size hx hy hxy)).unique
      ⟨(third_spec h hx hy hxy).2,subset_insert _ _⟩ ⟨hR,hq⟩
  obtain ⟨S,hS,hc,hE⟩ := six_witness hrank
  apply Frame.exists_canon (whole A h hmin) (x := x) (y := y) hx hy hxy (S := S)
  refine ⟨⟨?_,?_⟩,hc⟩
  · change S ⊆ V A \ {x,y,third A h x y}
    rw [outside_eq,hB]
    exact hS
  · intro p hp
    have hout := (mem_sdiff.mp (hS hp)).2
    exact ⟨link_invariant h hx hT (fun e hmem => hE e (mem_union_left _ hmem)) hp hout,
      link_invariant h hy hU (fun e hmem => hE e (mem_union_right _ hmem)) hp hout⟩

end Bridge
end Sts19Five

-- Probe checks: the adapted core exposes the same interface as type six.
#check @Sts19Five.Bridge.build_table
#check @Sts19Five.Canon
#check @Sts19Five.Frame.exists_canon
