import Mathlib
namespace TenVC

def cube (m v : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 =>
    let p := cube m v n
    let t := if v.testBit n then 2 * 3^n else 3^n
    (p <<< t) ||| (if m.testBit n then 0 else p)

def source (r : ℕ) : ℕ :=
  (List.range 1024).foldr (fun h p =>
    if r.testBit h then cube 0 h 10 ||| p else p) 0

def offsets : ℕ := 0xc500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bd00000000000000000000000000000000000000000000000000000000000000b9000000000000000000000000000000b500000000000000b1000000ad00a9a5a3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009b000000000000000000000000000000000000000000000000000000000000009700000000000000000000000000000093000000000000008f0000008b008783810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d00000000000000000000000000000000000000000000000000000000000000790000000000000000000000000000007500000000000000710000006d00696563000000000000000000000000000000000000000000000000000000000000005f0000000000000000000000000000005b000000000000005700000053004f4b490000000000000000000000000000004500000000000000410000003d00393533000000000000002f0000002b002723210000001d00191513000f0b0905030100

def messages : List (ℕ × ℕ) :=
  [(0, 0), (1, 1), (1, 0), (2, 2), (2, 0), (3, 3), (3, 2), (3, 1), (3, 0), (4, 4), (4, 0), (5, 5), (5, 4), (5, 1), (5, 0), (6, 6), (6, 4), (6, 2), (6, 0), (8, 8), (8, 0), (9, 9), (9, 8), (9, 1), (9, 0), (10, 10), (10, 8), (10, 2), (10, 0), (12, 12), (12, 8), (12, 4), (12, 0), (16, 16), (16, 0), (17, 17), (17, 16), (17, 1), (17, 0), (18, 18), (18, 16), (18, 2), (18, 0), (20, 20), (20, 16), (20, 4), (20, 0), (24, 24), (24, 16), (24, 8), (24, 0), (32, 32), (32, 0), (33, 33), (33, 32), (33, 1), (33, 0), (34, 34), (34, 32), (34, 2), (34, 0), (36, 36), (36, 32), (36, 4), (36, 0), (40, 40), (40, 32), (40, 8), (40, 0), (48, 48), (48, 32), (48, 16), (48, 0), (64, 64), (64, 0), (65, 65), (65, 64), (65, 1), (65, 0), (66, 66), (66, 64), (66, 2), (66, 0), (68, 68), (68, 64), (68, 4), (68, 0), (72, 72), (72, 64), (72, 8), (72, 0), (80, 80), (80, 64), (80, 16), (80, 0), (96, 96), (96, 64), (96, 32), (96, 0), (128, 128), (128, 0), (129, 129), (129, 128), (129, 1), (129, 0), (130, 130), (130, 128), (130, 2), (130, 0), (132, 132), (132, 128), (132, 4), (132, 0), (136, 136), (136, 128), (136, 8), (136, 0), (144, 144), (144, 128), (144, 16), (144, 0), (160, 160), (160, 128), (160, 32), (160, 0), (192, 192), (192, 128), (192, 64), (192, 0), (256, 256), (256, 0), (257, 257), (257, 256), (257, 1), (257, 0), (258, 258), (258, 256), (258, 2), (258, 0), (260, 260), (260, 256), (260, 4), (260, 0), (264, 264), (264, 256), (264, 8), (264, 0), (272, 272), (272, 256), (272, 16), (272, 0), (288, 288), (288, 256), (288, 32), (288, 0), (320, 320), (320, 256), (320, 64), (320, 0), (384, 384), (384, 256), (384, 128), (384, 0), (512, 512), (512, 0), (513, 513), (513, 512), (513, 1), (513, 0), (514, 514), (514, 512), (514, 2), (514, 0), (516, 516), (516, 512), (516, 4), (516, 0), (520, 520), (520, 512), (520, 8), (520, 0), (528, 528), (528, 512), (528, 16), (528, 0), (544, 544), (544, 512), (544, 32), (544, 0), (576, 576), (576, 512), (576, 64), (576, 0), (640, 640), (640, 512), (640, 128), (640, 0), (768, 768), (768, 512), (768, 256), (768, 0)]

def entry (tab m u : ℕ) : ℕ :=
  let w := ((offsets >>> (8*m)) &&& 255)
  let j := if u = 0 then 0 else if u = m then 1 else if 2*u ≤ m then 2 else 3
  (tab >>> (10*(w+j))) &&& 1023

def available (tab : ℕ) (q : ℕ × ℕ) : ℕ :=
  let h := entry tab q.1 q.2
  if h &&& q.1 = q.2 then cube q.1 h 10 else 0

def covered (tab : ℕ) : ℕ :=
  messages.foldr (fun q r => available tab q ||| r) 0

def Good (r tab : ℕ) : Prop := source r &&& covered tab = source r
-- A ternary digit specifies absence, a negative example, or a positive one.
def rank (d v : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => rank d v n + if d.testBit n then (if v.testBit n then 2*3^n else 3^n) else 0

theorem rank_lt (d v n : ℕ) : rank d v n < 3^n := by
  induction n with
  | zero => simp [rank]
  | succ n ih =>
    rw [rank, pow_succ]
    split_ifs <;> omega

theorem cube_lt (m v n : ℕ) : cube m v n < 2^(3^n) := by
  induction n with
  | zero => simp [cube]
  | succ n ih =>
    rw [cube]
    apply Nat.or_lt_two_pow
    · rw [Nat.shiftLeft_eq]
      refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ih (by positivity)) ?_
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      rw [pow_succ]
      split <;> omega
    · split
      · exact pow_pos (by decide) _
      · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
          (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (Nat.le_succ _)))

theorem shift_test {p k L : ℕ} (hp : p < 2^L) (hk : k < L)
    (s t : ℕ) (hs : s = 0 ∨ s = L ∨ s = 2*L) (ht : t = L ∨ t = 2*L) :
    (p <<< t).testBit (k+s) = true ↔ s = t ∧ p.testBit k = true := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  rcases lt_trichotomy s t with h|h|h
  · have : ¬ k + s ≥ t := by omega
    simp [this, h.ne]
  · subst t
    simp
  · have eq : p.testBit (k+s-t) = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hp (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega)))
    simp [eq,h.ne']

theorem single_step {p k L : ℕ} (hp : p < 2^L) (hk : k < L)
    (m h d v : Bool) :
    ((p <<< (if h then 2*L else L)) ||| (if m then 0 else p)).testBit
      (k + if d then (if v then 2*L else L) else 0) = true ↔
    p.testBit k = true ∧ (m = true → d = true) ∧ (d = true → h = v) := by
  rw [Nat.testBit_or,Bool.or_eq_true,shift_test hp hk _ _
    (by split_ifs <;> omega) (by split <;> omega)]
  have p1 : p.testBit (k + L) = false := Nat.testBit_lt_two_pow
    (lt_of_lt_of_le hp (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega)))
  have p2 : p.testBit (k + 2*L) = false := Nat.testBit_lt_two_pow
    (lt_of_lt_of_le hp (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega)))
  have e : L ≠ 2*L := by omega
  have e0 : L ≠ 0 := by omega
  cases d <;> cases m <;> cases h <;> cases v <;>
    simp [p1,p2,e,e.symm,e0,e0.symm]

theorem cube_spec (d v m h n : ℕ) :
    (cube m h n).testBit (rank d v n) = true ↔
    ∀ i < n, (m.testBit i = true → d.testBit i = true) ∧
      (d.testBit i = true → h.testBit i = v.testBit i) := by
  induction n with
  | zero => simp [cube,rank]
  | succ n ih =>
    rw [cube,rank,single_step (cube_lt m h n) (rank_lt d v n),ih]
    constructor
    · rintro ⟨hi,hj⟩ i lt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with hlt|rfl
      · exact hi i hlt
      · exact hj
    · intro ha
      exact ⟨fun i lt => ha i (Nat.lt_succ_of_lt lt),ha n (Nat.lt_succ_self _)⟩


abbrev X := Fin 10
abbrev Sample := Finset (X × Bool)

def pack (f : X → Bool) : ℕ :=
  Nat.bit (f 0) (Nat.bit (f 1) (Nat.bit (f 2) (Nat.bit (f 3)
    (Nat.bit (f 4) (Nat.bit (f 5) (Nat.bit (f 6) (Nat.bit (f 7)
      (Nat.bit (f 8) (Nat.bit (f 9) 0)))))))))

theorem pack_lt (f : X → Bool) : pack f < 1024 := by
  unfold pack
  generalize f 0 = a, f 1 = b, f 2 = c, f 3 = d, f 4 = e, f 5 = g, f 6 = h, f 7 = j, f 8 = k, f 9 = l
  revert a b c d e g h j k l
  decide +kernel

theorem read_pack (f : X → Bool) (i : X) : (pack f).testBit i.val = f i := by
  fin_cases i <;>
    simp only [pack, Nat.testBit_bit_zero, Nat.testBit_bit_succ] <;> rfl

theorem pack_eq (f : X → Bool) (n : ℕ) (hn : n < 1024)
    (h : ∀ i : X, f i = n.testBit i.val) : pack f = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 10
  · exact (read_pack f ⟨i,hi⟩).trans (h ⟨i,hi⟩)
  · have hp : 1024 ≤ (2 : ℕ) ^ i :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 10 ≤ i by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (pack_lt f) hp),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hn hp)]

def masks : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 17, 18, 20, 24, 32, 33, 34, 36, 40, 48, 64, 65, 66, 68, 72, 80, 96, 128, 129, 130, 132, 136, 144, 160, 192, 256, 257, 258, 260, 264, 272, 288, 320, 384, 512, 513, 514, 516, 520, 528, 544, 576, 640, 768]

theorem sparse : ∀ m ∈ masks, m < 1024 ∧
    ∃ i j : X, m &&& (2^i.val ||| 2^j.val) = m := by decide +kernel

theorem support_mem : ∀ q ∈ messages, q.1 ∈ masks := by decide +kernel
theorem fold_bit {α : Type} (f : α → ℕ) (xs : List α) (k : ℕ) :
    (xs.foldr (fun x p => f x ||| p) 0).testBit k = true ↔
    ∃ x ∈ xs, (f x).testBit k = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,ih]
    simp

theorem source_bit {r v : ℕ} (hv : v < 1024) (hr : r.testBit v = true) (d : ℕ) :
    (source r).testBit (rank d v 10) = true := by
  have hs : (cube 0 v 10).testBit (rank d v 10) = true := by
    rw [cube_spec]
    simp
  unfold source
  have hm := List.mem_range.mpr hv
  generalize List.range 1024 = xs at hm ⊢
  induction xs with
  | nil => simp at hm
  | cons h hs' ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · rw [ite_eq_left hr,Nat.testBit_or,hs,Bool.true_or]
    · split
      · rw [Nat.testBit_or,ih hm,Bool.or_true]
      · exact ih hm

theorem witness (r tab v d : ℕ) (ht : Good r tab) (hv : v < 1024) (hr : r.testBit v = true) :
    ∃ m ∈ masks, ∀ i : X, (m.testBit i.val = true → d.testBit i.val = true) ∧
      (d.testBit i.val = true → (entry tab m (v &&& m)).testBit i.val = v.testBit i.val) := by
  have hsource := source_bit hv hr d
  unfold Good at ht
  have eq := congrArg (fun x : ℕ => x.testBit (rank d v 10)) ht
  simp only [Nat.testBit_and,hsource,Bool.true_and] at eq
  rw [covered,fold_bit (available tab) messages] at eq
  obtain ⟨⟨m,u⟩,hmsg,hbit⟩ := eq
  have hm : m ∈ masks := support_mem _ hmsg
  simp only [available] at hbit
  split at hbit
  next hentry =>
    have hcube := (cube_spec _ _ _ _ _).mp hbit
    have hu : v &&& m = u := by
      rw [← hentry]
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and,Nat.testBit_and]
      by_cases hj : j < 10
      · cases e : m.testBit j
        · simp
        · rw [(hcube j hj).2 ((hcube j hj).1 e)]
      · have hp : 1024 ≤ (2 : ℕ) ^ j :=
          Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 10 ≤ j by omega)
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (sparse m hm).1 hp)]
        simp
    refine ⟨m,hm,?_⟩
    rw [hu]
    exact fun i => hcube i.val i.isLt
  next => simp at hbit

def VC (H : Set (X → Bool)) : Prop :=
  ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ 2

def Realizes (H : Set (X → Bool)) (S : Sample) : Prop :=
  ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b

def Comp (H : Set (X → Bool)) (k : ℕ) : Prop :=
  ∃ (enc : Sample → Sample) (dec : Sample → X → Bool),
    ∀ S, Realizes H S → enc S ⊆ S ∧ (enc S).card ≤ k ∧
      ∀ x b, (x,b) ∈ S → dec (enc S) x = b

def dom (S : Sample) (i : X) : Bool := decide ((i,true) ∈ S ∨ (i,false) ∈ S)

def pos (S : Sample) (i : X) : Bool := decide ((i,true) ∈ S)

def decode (rows : ℕ) (T : Sample) (i : X) : Bool :=
  (entry rows (pack (dom T)) (pack (pos T))).testBit i.val

theorem dom_spec {S : Sample} {h : X → Bool} (ok : ∀ x b, (x,b) ∈ S → h x = b)
    (i : X) : dom S i = true ↔ (i,h i) ∈ S := by
  simp only [dom, decide_eq_true_eq]
  constructor
  · rintro (t|t) <;> rw [ok _ _ t] <;> exact t
  · intro ht
    cases e : h i
    · exact Or.inr (e ▸ ht)
    · exact Or.inl (e ▸ ht)

theorem small {m : ℕ} (hm : m ∈ masks) {T : Sample} {h : X → Bool}
    (spec : ∀ i b, (i,b) ∈ T ↔ m.testBit i.val = true ∧ h i = b) : T.card ≤ 2 := by
  obtain ⟨_,i,j,hij⟩ := sparse m hm
  have sub : T ⊆ {(i,h i), (j,h j)} := by
    rintro ⟨k,b⟩ hb
    obtain ⟨hk,rfl⟩ := (spec k b).mp hb
    have e := congrArg (fun n : ℕ => n.testBit k.val) hij
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow, hk, Bool.true_and,
      Bool.or_eq_true, decide_eq_true_eq] at e
    rcases e with e | e
    · have : i = k := Fin.ext e
      subst k
      simp
    · have : j = k := Fin.ext e
      subst k
      simp
  exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans (by simp))

theorem fromTable (H : Set (X → Bool)) (r rows : ℕ) (v : Good r rows)
    (allowed : ∀ h ∈ H, r.testBit (pack h) = true) : Comp H 2 := by
  classical
  have compress : ∀ S : Sample, ∃ T : Sample, Realizes H S →
      T ⊆ S ∧ T.card ≤ 2 ∧ ∀ x b, (x,b) ∈ S → decode rows T x = b := by
    intro S
    by_cases real : Realizes H S
    · obtain ⟨h,hh,ok⟩ := real
      let d : Fin 1024 := ⟨pack (dom S),pack_lt _⟩
      obtain ⟨m,hm,gate_ok⟩ := witness r rows (pack h) d.val v (pack_lt h) (allowed h hh)
      let T := S.filter fun z => m.testBit z.1.val = true
      have spec (i : X) (b : Bool) : (i,b) ∈ T ↔ m.testBit i.val = true ∧ h i = b := by
        simp only [T, Finset.mem_filter]
        constructor
        · rintro ⟨t,w⟩
          exact ⟨w,ok _ _ t⟩
        · rintro ⟨w,rfl⟩
          have z := (gate_ok i).1 w
          change (pack (dom S)).testBit i.val = true at z
          rw [read_pack, dom_spec ok] at z
          exact ⟨z,w⟩
      have maskT : pack (dom T) = m := by
        apply pack_eq _ _ (sparse m hm).1
        intro i
        simp only [dom, spec]
        cases h i <;> simp
      have posT : pack (pos T) = pack h &&& m := by
        apply pack_eq _ _ (lt_of_le_of_lt Nat.and_le_left (pack_lt h))
        intro i
        simp only [pos, spec, Nat.testBit_and, read_pack]
        cases h i <;> simp
      refine ⟨T, fun _ => ⟨Finset.filter_subset _ _,small hm spec,?_⟩⟩
      intro i y hy
      have z : d.val.testBit i.val = true := by
        change (pack (dom S)).testBit i.val = true
        rw [read_pack,dom_spec ok,ok _ _ hy]
        exact hy
      rw [decode, maskT, posT, (gate_ok i).2 z, read_pack, ok _ _ hy]
    · exact ⟨∅, fun e => False.elim (real e)⟩
  choose enc henc using compress
  exact ⟨enc,decode rows,henc⟩

-- The family of rows of weight at most two needs more than one example.
theorem lower : ∃ H : Set (X → Bool), VC H ∧ ¬ Comp H 1 := by
  classical
  let H : Set (X → Bool) := {h | (Finset.univ.filter fun i => h i = true).card ≤ 2}
  refine ⟨H,?_,?_⟩
  · intro D sh
    obtain ⟨h,hh,ha⟩ := sh (fun _ => true)
    apply le_trans (Finset.card_le_card _) hh
    exact fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha i hi⟩
  · rintro ⟨enc,dec,good⟩
    let A : Finset (Finset X) := Finset.univ.powersetCard 2
    let B : Finset Sample :=
      insert ∅ (Finset.univ.image fun q : X × Bool => ({q} : Sample))
    let f (U : Finset X) (i : X) := decide (i ∈ U)
    let graph (U : Finset X) : Sample := Finset.univ.image fun i => (i,f U i)
    have legal (U : Finset X) (hu : U ∈ A) : Realizes H (graph U) := by
      refine ⟨f U,?_,?_⟩
      · change (Finset.univ.filter fun i => f U i = true).card ≤ 2
        have eq : (Finset.univ.filter fun i => f U i = true) = U := by ext; simp [f]
        rw [eq,(Finset.mem_powersetCard.mp hu).2]
      · intro x y hy
        obtain ⟨i,_,he⟩ := Finset.mem_image.mp hy
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        rfl
    have recov (U : Finset X) (hu : U ∈ A) (i : X) :
        dec (enc (graph U)) i = f U i :=
      (good _ (legal U hu)).2.2 _ _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    have bound : A.card ≤ B.card := by
      apply Finset.card_le_card_of_injOn (fun U => enc (graph U))
      · intro U hu
        have h1 := (good _ (legal U hu)).2.1
        apply Finset.mem_insert.mpr
        rcases Nat.eq_zero_or_pos (enc (graph U)).card with z|z
        · exact Or.inl (Finset.card_eq_zero.mp z)
        · obtain ⟨q,hq⟩ := Finset.card_eq_one.mp (show (enc (graph U)).card = 1 by omega)
          exact Or.inr (Finset.mem_image.mpr ⟨q,Finset.mem_univ _,hq.symm⟩)
      · intro U hu V hv e
        change enc (graph U) = enc (graph V) at e
        ext i
        have he := (recov U hu i).symm.trans ((congrArg (fun M => dec M i) e).trans (recov V hv i))
        simpa [f] using he
    have ca : A.card = 45 := by
      unfold A
      rw [Finset.card_powersetCard,Finset.card_univ]
      decide
    have cb : B.card ≤ 21 := by
      apply (Finset.card_insert_le _ _).trans
      apply (Nat.add_le_add_right Finset.card_image_le 1).trans
      rw [Finset.card_univ]
      decide
    omega

-- The splitting rule uses a trace missing from every three-point projection.
def triple (a b c : Bool) : Fin 8 :=
  Fin.ofNat 8 (Nat.bit a (Nat.bit b (Nat.bit c 0)))

theorem triple_bits : ∀ a b c : Bool,
    (triple a b c).val.testBit 0 = a ∧ (triple a b c).val.testBit 1 = b ∧
    (triple a b c).val.testBit 2 = c := by decide +kernel

def Avoid (i j k : X) (q : Fin 8) (h : X → Bool) : Prop :=
  h i ≠ q.val.testBit 0 ∨ h j ≠ q.val.testBit 1 ∨ h k ≠ q.val.testBit 2

theorem missing {H : Set (X → Bool)} (hv : VC H) (i j k : X)
    (hc : i ≠ j ∧ i ≠ k ∧ j ≠ k) : ∃ q : Fin 8, ∀ h ∈ H, Avoid i j k q h := by
  by_contra! bad
  have hh := hv {i,j,k} (by
    intro f
    obtain ⟨h,hh,hq⟩ := bad (triple (f i) (f j) (f k))
    obtain ⟨h0,h1,h2⟩ := triple_bits (f i) (f j) (f k)
    simp only [Avoid,h0,h1,h2, not_or,ne_eq,not_not] at hq
    refine ⟨h,hh,?_⟩
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact hq.1
    · exact hq.2.1
    · exact hq.2.2)
  simp [hc.1,hc.2.1,hc.2.2] at hh


def column : ℕ → ℕ
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000
  | 6 => 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000
  | 7 => 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000
  | 8 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000
  | 9 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

def mismatch (i : X) (b : Bool) : ℕ :=
  if b then (2^1024 - 1) ^^^ column i.val else column i.val

set_option maxHeartbeats 5000000 in
theorem mismatch_spec : ∀ i : X, ∀ b : Bool, ∀ v : Fin 1024,
    (mismatch i b).testBit v.val = true ↔ v.val.testBit i.val ≠ b := by decide +kernel

def smaller (r : ℕ) (i j k : X) (q : Fin 8) : ℕ :=
  r &&& (mismatch i (q.val.testBit 0) ||| mismatch j (q.val.testBit 1) |||
    mismatch k (q.val.testBit 2))

theorem smaller_ok {r : ℕ} {i j k : X} {q : Fin 8} {h : X → Bool}
    (hr : r.testBit (pack h) = true) (ha : Avoid i j k q h) :
    (smaller r i j k q).testBit (pack h) = true := by
  have test (x : X) (b : Bool) :
      (mismatch x b).testBit (pack h) = true ↔ h x ≠ b := by
    have th := mismatch_spec x b ⟨pack h,pack_lt h⟩
    change _ ↔ (pack h).testBit x.val ≠ b at th
    rw [read_pack] at th
    exact th
  simp only [smaller,Nat.testBit_and,Nat.testBit_or,hr,Bool.true_and,
    Bool.or_eq_true,test,or_assoc]
  exact ha

inductive Proof where
  | leaf (tab : ℕ)
  | cut (i j k : X) (kids : Fin 8 → Proof)

def check : Proof → ℕ → Bool
  | .leaf tab, r => source r &&& covered tab == source r
  | .cut i j k kids, r =>
    decide (i ≠ j ∧ i ≠ k ∧ j ≠ k) &&
      decide (∀ q, check (kids q) (smaller r i j k q) = true)

def Solved (r : ℕ) : Prop :=
  ∀ H : Set (X → Bool), VC H → (∀ h ∈ H, r.testBit (pack h) = true) → Comp H 2

theorem sound (t : Proof) (r : ℕ) (ok : check t r = true) : Solved r := by
  induction t generalizing r with
  | leaf tab =>
    rw [check,beq_iff_eq] at ok
    exact fun H _ allowed => fromTable H r tab ok allowed
  | cut i j k kids ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
    intro H hv allowed
    obtain ⟨q,hq⟩ := missing hv i j k ok.1
    exact ih q _ (ok.2 q) H hv (fun h hh => smaller_ok (allowed h hh) (hq h hh))

end TenVC
