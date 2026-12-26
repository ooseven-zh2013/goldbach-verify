import Mathlib
#check @Lagrange.interpolate
#check @Lagrange.eval_interpolate_at_node
#check @Lagrange.degree_interpolate_lt
#check @Polynomial.natDegree_lt_of_degree_lt
#check @Polynomial.card_roots
#check @Polynomial.mem_roots
#check @Polynomial.natDegree_sub_le
#check @Nat.exists_eq_two_pow_mul_odd
#check @Nat.one_le_log_iff
#check @Nat.pow_log_le_self
#check @Nat.lt_pow_succ_log_self
#check @Finset.exists_min_image
#check @Finset.exists_max_image
#check @Finset.sum_mul_sq_le_sq_mul_sq
#check @List.take_left
#check @List.take_append_of_le_length
#check @List.take_append_drop
#check @List.append_inj_right
#check @List.cons_injective
#check @Finset.card_biUnion
#check @div_le_div_of_nonneg_right
#check @div_le_div_iff
#check @div_lt_div_iff
#check @Real.add_one_le_exp
#check @one_div_le_one_div_of_le
#check @Finset.filter_subset_filter
#check @Multiset.toFinset_card_le
#check @Nat.not_even_iff_odd
#check @Finset.nonempty_iff_ne_empty


theorem Conjectures.MolsTen.CaroWeiIndependentSetBound : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool), (∀ i, adj i i = false) → (∀ i j, adj i j = adj j i) → ∃ S : Finset (Fin n), (∀ u ∈ S, ∀ v ∈ S, adj u v = false) ∧ ∑ v, 1 / (((Finset.univ.filter (fun w => adj v w = true)).card : ℝ) + 1) ≤ (S.card : ℝ) := by
  intro n adj hdiag hsymm
  classical
  have key : ∀ k : ℕ, ∀ s : Finset (Fin n), s.card = k →
      ∃ S : Finset (Fin n), S ⊆ s ∧ (∀ u ∈ S, ∀ v ∈ S, adj u v = false) ∧
        ∑ v ∈ s, 1 / (((s.filter (fun w => adj v w = true)).card : ℝ) + 1) ≤ (S.card : ℝ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro s hcard
      by_cases hs : s = ∅
      · subst hs
        exact ⟨∅, by simp, by simp, by simp⟩
      · obtain ⟨v₀, hv₀⟩ : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
        obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image s
          (fun u => (s.filter (fun w => adj u w = true)).card) ⟨v₀, hv₀⟩
        set d : Fin n → ℕ := fun u => (s.filter (fun w => adj u w = true)).card with hd
        set N : Finset (Fin n) := insert v (s.filter (fun w => adj v w = true)) with hN
        have hvN : v ∉ s.filter (fun w => adj v w = true) := by simp [hdiag v]
        have hNcard : N.card = d v + 1 := by
          rw [hN, Finset.card_insert_of_notMem hvN]
          simp [hd, Nat.add_comm]
        have hNs : N ⊆ s := by
          intro u hu
          simp only [hN, Finset.mem_insert, Finset.mem_filter] at hu
          rcases hu with rfl | hu
          · exact hv
          · exact hu.1
        have hcard' : (s \ N).card < k := by
          rw [← hcard]
          apply Finset.card_lt_card
          constructor
          · exact Finset.sdiff_subset
          · intro hsub
            have hvmem : v ∈ s \ N := hsub hv
            simp [hN] at hvmem
        obtain ⟨S, hSsub, hSindep, hSsum⟩ := ih (s \ N).card hcard' (s \ N) rfl
        have hvS : v ∉ S := by
          intro h
          have := hSsub h
          simp [hN] at this
        have hSsub_s : S ⊆ s := fun u hu => (Finset.mem_sdiff.mp (hSsub hu)).1
        refine ⟨insert v S, ?_, ?_, ?_⟩
        · intro u hu
          simp only [Finset.mem_insert] at hu
          rcases hu with rfl | hu
          · exact hv
          · exact hSsub_s hu
        · intro u hu w hw
          simp only [Finset.mem_insert] at hu hw
          have hnotadj : ∀ x ∈ S, adj v x = false := by
            intro x hx
            have hxdiff := hSsub hx
            have hxN : x ∉ N := (Finset.mem_sdiff.mp hxdiff).2
            have hxs : x ∈ s := (Finset.mem_sdiff.mp hxdiff).1
            cases h : adj v x with
            | false => rfl
            | true =>
              exfalso
              apply hxN
              simp [hN, hxs, h]
          rcases hu with rfl | hu <;> rcases hw with rfl | hw
          · exact hdiag v
          · exact hnotadj w hw
          · rw [hsymm u v]; exact hnotadj u hu
          · exact hSindep u hu w hw
        · have hsplit : ∑ u ∈ s, 1 / (((s.filter (fun w => adj u w = true)).card : ℝ) + 1)
              = (∑ u ∈ N, 1 / (((s.filter (fun w => adj u w = true)).card : ℝ) + 1))
                + ∑ u ∈ s \ N, 1 / (((s.filter (fun w => adj u w = true)).card : ℝ) + 1) := by
            rw [← Finset.sum_sdiff hNs, add_comm]
          have hNsum : ∑ u ∈ N, 1 / (((s.filter (fun w => adj u w = true)).card : ℝ) + 1) ≤ 1 := by
            calc ∑ u ∈ N, 1 / (((s.filter (fun w => adj u w = true)).card : ℝ) + 1)
                ≤ ∑ _u ∈ N, 1 / ((d v : ℝ) + 1) := by
                  apply Finset.sum_le_sum
                  intro u hu
                  apply one_div_le_one_div_of_le (by positivity)
                  have hle : d v ≤ d u := hmin u (hNs hu)
                  simp only [hd]
                  exact_mod_cast Nat.add_le_add_right hle 1
              _ = 1 := by
                  rw [Finset.sum_const, hNcard, nsmul_eq_mul]
                  push_cast
                  exact mul_one_div_cancel (by positivity)
          have hdiffsum : ∑ u ∈ s \ N, 1 / (((s.filter (fun w => adj u w = true)).card : ℝ) + 1)
              ≤ ∑ u ∈ s \ N, 1 / ((((s \ N).filter (fun w => adj u w = true)).card : ℝ) + 1) := by
            apply Finset.sum_le_sum
            intro u _
            apply one_div_le_one_div_of_le (by positivity)
            have hle : ((s \ N).filter (fun w => adj u w = true)).card
                ≤ (s.filter (fun w => adj u w = true)).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
            exact_mod_cast Nat.add_le_add_right hle 1
          have hcardinsert : (insert v S).card = S.card + 1 :=
            Finset.card_insert_of_notMem hvS
          rw [hsplit, hcardinsert]
          push_cast
          linarith [hNsum, hdiffsum, hSsum]
  obtain ⟨S, -, hindep, hsum⟩ := key n Finset.univ (by simp)
  exact ⟨S, hindep, hsum⟩


theorem Conjectures.MolsTen.MantelTriangleFreeBound : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool), (∀ i, adj i i = false) → (∀ i j, adj i j = adj j i) → (∀ u v w, adj u v = true → adj v w = true → adj u w = true → False) → 2 * ∑ v, (Finset.univ.filter (fun w => adj v w = true)).card ≤ n ^ 2 := by
  intro n adj _hdiag hsymm htri
  classical
  set d : Fin n → ℝ := fun v => ((Finset.univ.filter (fun w => adj v w = true)).card : ℝ) with hd
  have hdeg : ∀ u v, adj u v = true → d u + d v ≤ (n : ℝ) := by
    intro u v huv
    have hdisj : Disjoint (Finset.univ.filter (fun w => adj u w = true))
        (Finset.univ.filter (fun w => adj v w = true)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
      exact htri u v w huv hw2 hw1
    have hle : (Finset.univ.filter (fun w => adj u w = true)).card
        + (Finset.univ.filter (fun w => adj v w = true)).card ≤ n := by
      calc (Finset.univ.filter (fun w => adj u w = true)).card
            + (Finset.univ.filter (fun w => adj v w = true)).card
          = ((Finset.univ.filter (fun w => adj u w = true))
              ∪ (Finset.univ.filter (fun w => adj v w = true))).card :=
            (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    simp only [hd]
    exact_mod_cast hle
  have hswap : ∑ v, ∑ w ∈ Finset.univ.filter (fun w => adj v w = true), d w
      = ∑ v, (d v) ^ 2 := by
    have h1 : ∑ v, ∑ w ∈ Finset.univ.filter (fun w => adj v w = true), d w
        = ∑ v, ∑ w, (if adj v w = true then d w else 0) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_filter]
    have h2 : ∑ w, ∑ v, (if adj v w = true then d w else 0)
        = ∑ w, (d w) ^ 2 := by
      apply Finset.sum_congr rfl
      intro w _
      rw [← Finset.sum_filter]
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun v => adj v w = true)).card
          = (Finset.univ.filter (fun v => adj w v = true)).card := by
        apply Finset.card_congr (fun v _ => v)
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          rw [hsymm w v]; exact hv
        · intro v _ _ _ h; exact h
        · intro v hv
          exact ⟨v, by simpa [hsymm v w] using hv, rfl⟩
      rw [hcard]
      simp [hd, sq]
    rw [h1, Finset.sum_comm]
    exact h2
  have hkey : 2 * ∑ v, (d v) ^ 2 ≤ (n : ℝ) * ∑ v, d v := by
    have hsum : ∑ v, ∑ w ∈ Finset.univ.filter (fun w => adj v w = true), (d v + d w)
        ≤ ∑ v, ∑ _w ∈ Finset.univ.filter (fun w => adj v w = true), (n : ℝ) := by
      apply Finset.sum_le_sum
      intro v _
      apply Finset.sum_le_sum
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact hdeg v w hw
    have hL : ∑ v, ∑ w ∈ Finset.univ.filter (fun w => adj v w = true), (d v + d w)
        = 2 * ∑ v, (d v) ^ 2 := by
      have hexpand : ∀ v : Fin n,
          ∑ w ∈ Finset.univ.filter (fun w => adj v w = true), (d v + d w)
            = (d v) ^ 2 + ∑ w ∈ Finset.univ.filter (fun w => adj v w = true), d w := by
        intro v
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        simp [hd, sq]
      rw [Finset.sum_congr rfl (fun v _ => hexpand v), Finset.sum_add_distrib, hswap]
      ring
    have hR : ∑ v, ∑ _w ∈ Finset.univ.filter (fun w => adj v w = true), (n : ℝ)
        = (n : ℝ) * ∑ v, d v := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_const, nsmul_eq_mul]
      simp [hd, mul_comm]
    rw [hL, hR] at hsum
    exact hsum
  have hcauchy : (∑ v, d v) ^ 2 ≤ (n : ℝ) * ∑ v, (d v) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ)) d
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h
    exact h
  have hDnn : 0 ≤ ∑ v, d v := by
    apply Finset.sum_nonneg
    intro v _
    simp [hd]
  have hreal : 2 * ∑ v, d v ≤ (n : ℝ) ^ 2 := by
    by_cases hD : ∑ v, d v = 0
    · rw [hD]
      positivity
    · have hDpos : 0 < ∑ v, d v := lt_of_le_of_ne hDnn (Ne.symm hD)
      have step1 : 2 * (∑ v, d v) ^ 2 ≤ (n : ℝ) * (2 * ∑ v, (d v) ^ 2) := by
        linarith [hcauchy]
      have step2 : (n : ℝ) * (2 * ∑ v, (d v) ^ 2) ≤ (n : ℝ) * ((n : ℝ) * ∑ v, d v) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
      have step3 : (∑ v, d v) * (2 * ∑ v, d v) ≤ (∑ v, d v) * (n : ℝ) ^ 2 := by
        nlinarith [step1, step2]
      exact le_of_mul_le_mul_left step3 hDpos
  have hcast : ((2 * ∑ v, (Finset.univ.filter (fun w => adj v w = true)).card : ℕ) : ℝ)
      ≤ ((n ^ 2 : ℕ) : ℝ) := by
    push_cast
    simp only [hd] at hreal
    push_cast at hreal
    linarith [hreal]
  exact_mod_cast hcast


def Conjectures.MolsTen.KraftAllBoolLists : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => ((Conjectures.MolsTen.KraftAllBoolLists n).image (fun l => false :: l))
      ∪ ((Conjectures.MolsTen.KraftAllBoolLists n).image (fun l => true :: l))

theorem Conjectures.MolsTen.KraftPrefixCodeInequality : ∀ (ι : Type) (s : Finset ι) (c : ι → List Bool), (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ c i <+: c j) → ∑ i ∈ s, (1 / 2 : ℝ) ^ (c i).length ≤ 1 := by
  intro ι s c hprefix
  classical
  set allLists := Conjectures.MolsTen.KraftAllBoolLists with hall
  have hmem_of_length : ∀ (L : ℕ) (w : List Bool), w.length = L → w ∈ allLists L := by
    intro L
    induction L with
    | zero =>
      intro w hw
      have : w = [] := List.length_eq_zero.mp hw
      subst this
      simp [hall, Conjectures.MolsTen.KraftAllBoolLists]
    | succ L ih =>
      intro w hw
      cases w with
      | nil => simp at hw
      | cons b t =>
        have ht : t.length = L := by simpa using hw
        have htmem := ih t ht
        cases b with
        | false =>
          simp only [hall, Conjectures.MolsTen.KraftAllBoolLists, Finset.mem_union,
            Finset.mem_image]
          exact Or.inl ⟨t, htmem, rfl⟩
        | true =>
          simp only [hall, Conjectures.MolsTen.KraftAllBoolLists, Finset.mem_union,
            Finset.mem_image]
          exact Or.inr ⟨t, htmem, rfl⟩
  have hlength_of_mem : ∀ (L : ℕ) (w : List Bool), w ∈ allLists L → w.length = L := by
    intro L
    induction L with
    | zero =>
      intro w hw
      simp only [hall, Conjectures.MolsTen.KraftAllBoolLists, Finset.mem_singleton] at hw
      rw [hw]; rfl
    | succ L ih =>
      intro w hw
      simp only [hall, Conjectures.MolsTen.KraftAllBoolLists, Finset.mem_union,
        Finset.mem_image] at hw
      rcases hw with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> simp [ih t ht]
  have hcard_all : ∀ L : ℕ, (allLists L).card = 2 ^ L := by
    intro L
    induction L with
    | zero => simp [hall, Conjectures.MolsTen.KraftAllBoolLists]
    | succ L ih =>
      have hdisj : Disjoint ((allLists L).image (fun l => false :: l))
          ((allLists L).image (fun l => true :: l)) := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        simp only [Finset.mem_image] at hw1 hw2
        obtain ⟨a, -, rfl⟩ := hw1
        obtain ⟨b, -, hb⟩ := hw2
        simp at hb
      have hinj : ∀ b : Bool, Function.Injective (fun l : List Bool => b :: l) := by
        intro b a₁ a₂ h
        exact List.cons_injective b h
      calc (allLists (L + 1)).card
          = ((allLists L).image (fun l => false :: l)).card
            + ((allLists L).image (fun l => true :: l)).card := by
            simp only [hall, Conjectures.MolsTen.KraftAllBoolLists]
            exact Finset.card_union_of_disjoint hdisj
        _ = 2 ^ L + 2 ^ L := by
            rw [Finset.card_image_of_injective _ (hinj false),
              Finset.card_image_of_injective _ (hinj true), ih]
        _ = 2 ^ (L + 1) := by ring
  by_cases hs : s = ∅
  · subst hs
    simp
  · obtain ⟨i₀, hi₀⟩ : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
    obtain ⟨i₁, hi₁, hmax⟩ := Finset.exists_max_image s (fun i => (c i).length) ⟨i₀, hi₀⟩
    set L := (c i₁).length with hL
    set E : ι → Finset (List Bool) :=
      fun i => (allLists (L - (c i).length)).image (fun t => c i ++ t) with hE
    have hEcard : ∀ i ∈ s, (E i).card = 2 ^ (L - (c i).length) := by
      intro i _
      simp only [hE]
      rw [Finset.card_image_of_injective]
      · exact hcard_all _
      · intro a b h
        exact List.append_inj_right (c i) h
    have hEsub : ∀ i ∈ s, E i ⊆ allLists L := by
      intro i hi w hw
      simp only [hE, Finset.mem_image] at hw
      obtain ⟨t, ht, rfl⟩ := hw
      apply hmem_of_length
      rw [List.length_append, hlength_of_mem _ t ht]
      exact Nat.add_sub_cancel' (hmax i hi)
    have hcomparable : ∀ {a b w : List Bool}, a <+: w → b <+: w →
        a.length ≤ b.length → a <+: b := by
      intro a b w ha hb hle
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, hy⟩ := hb
      have htake : a = b.take a.length := by
        have h1 : (a ++ x).take a.length = a := List.take_left
        have h2 : (b ++ y).take a.length = b.take a.length :=
          List.take_append_of_le_length hle
        rw [hy] at h1
        rw [← h1, h2]
      exact ⟨b.drop a.length, by rw [htake]; exact List.take_append_drop _ _⟩
    have hdisj : (s : Set ι).Pairwise (Disjoint on E) := by
      intro i hi j hj hij
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hwi hwj
      simp only [hE, Finset.mem_image] at hwi hwj
      obtain ⟨t₁, -, rfl⟩ := hwi
      obtain ⟨t₂, -, hEq⟩ := hwj
      have hpre_i : c i <+: c i ++ t₁ := ⟨t₁, rfl⟩
      have hpre_j : c j <+: c i ++ t₁ := ⟨t₂, hEq.symm⟩
      rcases le_total (c i).length (c j).length with hle | hle
      · exact hprefix i hi j hj hij (hcomparable hpre_i hpre_j hle)
      · exact hprefix j hj i hi (Ne.symm hij) (hcomparable hpre_j hpre_i hle)
    have hcount : ∑ i ∈ s, 2 ^ (L - (c i).length) ≤ 2 ^ L := by
      calc ∑ i ∈ s, 2 ^ (L - (c i).length)
          = ∑ i ∈ s, (E i).card := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hEcard i hi]
        _ = (s.biUnion E).card := (Finset.card_biUnion hdisj).symm
        _ ≤ (allLists L).card := by
            apply Finset.card_le_card
            intro w hw
            simp only [Finset.mem_biUnion] at hw
            obtain ⟨i, hi, hwi⟩ := hw
            exact hEsub i hi hwi
        _ = 2 ^ L := hcard_all L
    have hterm : ∀ i ∈ s, (1 / 2 : ℝ) ^ (c i).length
        = (2 ^ (L - (c i).length) : ℝ) / (2 : ℝ) ^ L := by
      intro i hi
      have hle : (c i).length ≤ L := hmax i hi
      have hpow : (2 : ℝ) ^ L = (2 : ℝ) ^ (c i).length * (2 : ℝ) ^ (L - (c i).length) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [hpow]
      field_simp
      rw [one_div, inv_pow]
    calc ∑ i ∈ s, (1 / 2 : ℝ) ^ (c i).length
        = (∑ i ∈ s, (2 ^ (L - (c i).length) : ℝ)) / (2 : ℝ) ^ L := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i hi
          rw [hterm i hi]
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          have hcast : ((∑ i ∈ s, 2 ^ (L - (c i).length) : ℕ) : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by
            exact_mod_cast hcount
          push_cast at hcast
          exact hcast


theorem Conjectures.MolsTen.HarmonicNumberNoninteger : ∀ n : ℕ, 2 ≤ n → ∀ m : ℤ, ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ) ≠ (m : ℚ) := by
  intro n hn m hEq
  classical
  set t := Nat.log 2 n with ht
  have ht1 : 1 ≤ t := by
    rw [ht, Nat.one_le_log_iff]
    constructor
    · norm_num
    · exact hn
  have h2t_le : 2 ^ t ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt : n < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  set D : ℕ := ∏ k ∈ (Finset.Icc 1 n).filter Odd, k with hD
  have hDodd : Odd D := by
    have hgen : ∀ s : Finset ℕ, (∀ k ∈ s, Odd k) → Odd (∏ k ∈ s, k) := by
      intro s
      induction s using Finset.induction with
      | empty => intro _; simp
      | insert a s has ih =>
        intro hodd
        rw [Finset.prod_insert has]
        exact Odd.mul (hodd a (Finset.mem_insert_self a s))
          (ih (fun k hk => hodd k (Finset.mem_insert_of_mem hk)))
    apply hgen
    intro k hk
    exact (Finset.mem_filter.mp hk).2
  have hterm_int : ∀ k ∈ (Finset.Icc 1 n).erase (2 ^ t),
      ∃ z : ℤ, ((2 ^ (t - 1) * D : ℕ) : ℚ) / (k : ℚ) = (z : ℚ) := by
    intro k hk
    have hkIcc : k ∈ Finset.Icc 1 n := Finset.mem_of_mem_erase hk
    have hk_ne : k ≠ 2 ^ t := (Finset.mem_erase.mp hk).1
    simp only [Finset.mem_Icc] at hkIcc
    obtain ⟨s, u, hu_odd, hk_eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : k ≠ 0)
    -- hk_eq : k = 2 ^ s * u
    have hu_pos : 0 < u := by
      rcases hu_odd with ⟨r, hr⟩
      omega
    have hs_lt : s < t := by
      by_contra hnot
      push_neg at hnot
      have h2s : 2 ^ t ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hnot
      have hk_ge : 2 ^ t ≤ k := by
        rw [hk_eq]
        calc 2 ^ t ≤ 2 ^ s := h2s
          _ = 2 ^ s * 1 := (mul_one _).symm
          _ ≤ 2 ^ s * u := Nat.mul_le_mul_left _ hu_pos
      by_cases hs_eq : s = t
      · subst hs_eq
        have hu_lt : u < 2 := by
          by_contra hnot2
          push_neg at hnot2
          have hu_ge : 3 ≤ u := by
            rcases hu_odd with ⟨r, hr⟩
            omega
          have : 3 * 2 ^ t ≤ k := by
            rw [hk_eq]
            have h := Nat.mul_le_mul_left (2 ^ t) hu_ge
            calc 3 * 2 ^ t = 2 ^ t * 3 := by ring
              _ ≤ 2 ^ t * u := h
          have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
          omega
        interval_cases u
        · omega
        · apply hk_ne
          rw [hk_eq]
          simp
      · have hs_gt : t < s := lt_of_le_of_ne hnot (Ne.symm hs_eq)
        have h2s2 : 2 ^ (t + 1) ≤ 2 ^ s :=
          Nat.pow_le_pow_right (by norm_num) hs_gt
        have : 2 ^ (t + 1) ≤ k := by
          calc 2 ^ (t + 1) ≤ 2 ^ s := h2s2
            _ ≤ 2 ^ s * u := by
                calc 2 ^ s = 2 ^ s * 1 := (mul_one _).symm
                  _ ≤ 2 ^ s * u := Nat.mul_le_mul_left _ hu_pos
            _ = k := hk_eq.symm
        omega
    have hu_le : u ≤ n := by
      calc u = 1 * u := (one_mul _).symm
        _ ≤ 2 ^ s * u := Nat.mul_le_mul_right _ (Nat.one_le_two_pow)
        _ = k := hk_eq.symm
        _ ≤ n := hkIcc.2
    have hu_mem : u ∈ (Finset.Icc 1 n).filter Odd := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hu_pos, hu_le⟩, hu_odd⟩
    have hu_dvd : u ∣ D := Finset.dvd_prod_of_mem (fun k => k) hu_mem
    obtain ⟨D', hD'⟩ := hu_dvd
    refine ⟨(2 ^ (t - 1 - s) * D' : ℕ), ?_⟩
    have hpow : 2 ^ (t - 1) = 2 ^ s * 2 ^ (t - 1 - s) := by
      rw [← pow_add]
      congr 1
      omega
    have hk_pos_q : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hu_pos_q : (u : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hu_pos)
    have h2s_pos_q : ((2 : ℚ) ^ s) ≠ 0 := by positivity
    field_simp
    rw [hk_eq, hD', hpow]
    push_cast
    ring
  choose f hf using hterm_int
  have hsplit : ((2 ^ (t - 1) * D : ℕ) : ℚ) * (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ))
      = ((∑ k ∈ (Finset.Icc 1 n).erase (2 ^ t), f k : ℤ) : ℚ) + (D : ℚ) / 2 := by
    have hmem : 2 ^ t ∈ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc]
      constructor
      · positivity
      · exact h2t_le
    rw [Finset.mul_sum]
    rw [← Finset.add_sum_erase _ _ hmem]
    have hmain : ((2 ^ (t - 1) * D : ℕ) : ℚ) * ((1 : ℚ) / ((2 ^ t : ℕ) : ℚ))
        = (D : ℚ) / 2 := by
      have hpow : (2 : ℚ) ^ t = 2 * (2 : ℚ) ^ (t - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel ht1]
        rw [pow_succ]
        ring
      field_simp
      push_cast
      rw [hpow]
      ring
    rw [hmain]
    have herase : ∑ k ∈ (Finset.Icc 1 n).erase (2 ^ t),
        ((2 ^ (t - 1) * D : ℕ) : ℚ) * ((1 : ℚ) / (k : ℚ))
        = ((∑ k ∈ (Finset.Icc 1 n).erase (2 ^ t), f k : ℤ) : ℚ) := by
      rw [Int.cast_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have h := hf k hk
      rw [mul_one_div] at *
      exact h
    rw [herase]
    ring
  rw [hEq] at hsplit
  have hleft_int : ∃ z : ℤ, ((2 ^ (t - 1) * D : ℕ) : ℚ) * (m : ℚ) = (z : ℚ) :=
    ⟨((2 ^ (t - 1) * D : ℕ) : ℤ) * m, by push_cast; ring⟩
  obtain ⟨z, hz⟩ := hleft_int
  rw [hz] at hsplit
  have hDhalf : (D : ℚ) / 2
      = ((z - ∑ k ∈ (Finset.Icc 1 n).erase (2 ^ t), f k : ℤ) : ℚ) := by
    have h := hsplit
    rw [Int.cast_sub] at *
    linarith [h]
  have hDeven : Even D := by
    have h2 : (D : ℚ) = 2 * ((z - ∑ k ∈ (Finset.Icc 1 n).erase (2 ^ t), f k : ℤ) : ℚ) := by
      linarith [hDhalf]
    have hcast : ((D : ℤ) : ℚ)
        = ((2 * (z - ∑ k ∈ (Finset.Icc 1 n).erase (2 ^ t), f k) : ℤ) : ℚ) := by
      push_cast
      convert h2 using 1 <;> push_cast <;> ring
    have hInt : (D : ℤ)
        = 2 * (z - ∑ k ∈ (Finset.Icc 1 n).erase (2 ^ t), f k) := by
      exact_mod_cast hcast
    have hNat : D = 2 * (z - ∑ k ∈ (Finset.Icc 1 n).erase (2 ^ t), f k).toNat := by
      have hnonneg : 0 ≤ z - ∑ k ∈ (Finset.Icc 1 n).erase (2 ^ t), f k := by
        by_contra hneg
        push_neg at hneg
        have : (D : ℤ) < 0 := by rw [hInt]; omega
        omega
      have h := congrArg Int.toNat hInt
      simp only [Int.toNat_mul, Int.toNat_ofNat] at h
      rw [Int.toNat_natCast] at h
      exact h
    exact ⟨(z - ∑ k ∈ (Finset.Icc 1 n).erase (2 ^ t), f k).toNat, by omega⟩
  exact Nat.not_even_iff_odd.mpr hDodd hDeven


theorem Conjectures.MolsTen.FareyMediantDenominatorBound : ∀ (a c p : ℤ) (b d q : ℕ), 0 < b → 0 < d → 0 < q → (b : ℤ) * c - a * (d : ℤ) = 1 → (a : ℚ) / (b : ℚ) < (p : ℚ) / (q : ℚ) → (p : ℚ) / (q : ℚ) < (c : ℚ) / (d : ℚ) → b + d ≤ q := by
  intro a c p b d q hb hd hq hdet h1 h2
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have hqq : (0 : ℚ) < q := by exact_mod_cast hq
  have hnum1 : 1 ≤ (b : ℤ) * p - a * (q : ℤ) := by
    have h : (a : ℚ) * q < (p : ℚ) * b := by
      rw [div_lt_div_iff hbq hqq] at h1
      convert h1 using 1 <;> ring
    have h' : a * (q : ℤ) < (b : ℤ) * p := by
      have hcast : ((a * (q : ℤ) : ℤ) : ℚ) < (((b : ℤ) * p : ℤ) : ℚ) := by
        push_cast
        convert h using 1 <;> ring
      exact_mod_cast hcast
    omega
  have hnum2 : 1 ≤ (q : ℤ) * c - (d : ℤ) * p := by
    have h : (p : ℚ) * d < (c : ℚ) * q := by
      rw [div_lt_div_iff hqq hdq] at h2
      convert h2 using 1 <;> ring
    have h' : (d : ℤ) * p < (q : ℤ) * c := by
      have hcast : (((d : ℤ) * p : ℤ) : ℚ) < (((q : ℤ) * c : ℤ) : ℚ) := by
        push_cast
        convert h using 1 <;> ring
      exact_mod_cast hcast
    omega
  have hgap1 : (1 : ℚ) / ((b : ℚ) * q) ≤ (p : ℚ) / q - (a : ℚ) / b := by
    have heq : (p : ℚ) / q - (a : ℚ) / b
        = (((b : ℤ) * p - a * (q : ℤ) : ℤ) : ℚ) / ((b : ℚ) * q) := by
      field_simp
      push_cast
      ring
    rw [heq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    · exact_mod_cast hnum1
  have hgap2 : (1 : ℚ) / ((d : ℚ) * q) ≤ (c : ℚ) / d - (p : ℚ) / q := by
    have heq : (c : ℚ) / d - (p : ℚ) / q
        = (((q : ℤ) * c - (d : ℤ) * p : ℤ) : ℚ) / ((d : ℚ) * q) := by
      field_simp
      push_cast
      ring
    rw [heq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    · exact_mod_cast hnum2
  have htotal : (c : ℚ) / d - (a : ℚ) / b = 1 / ((b : ℚ) * d) := by
    have hdetq : (b : ℚ) * c - a * d = 1 := by
      have hcast : (((b : ℤ) * c - a * (d : ℤ) : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
        rw [hdet]
      push_cast at hcast
      convert hcast using 1 <;> ring
    field_simp
    linarith [hdetq]
  have hsum : (1 : ℚ) / ((b : ℚ) * q) + 1 / ((d : ℚ) * q) ≤ 1 / ((b : ℚ) * d) := by
    have h := add_le_add hgap1 hgap2
    have heq : ((p : ℚ) / q - (a : ℚ) / b) + ((c : ℚ) / d - (p : ℚ) / q)
        = (c : ℚ) / d - (a : ℚ) / b := by ring
    rw [heq, htotal] at h
    exact h
  have hfrac : ((b : ℚ) + d) / ((b : ℚ) * d * q) ≤ 1 / ((b : ℚ) * d) := by
    have heq : (1 : ℚ) / ((b : ℚ) * q) + 1 / ((d : ℚ) * q)
        = ((b : ℚ) + d) / ((b : ℚ) * d * q) := by
      field_simp
      ring
    rw [heq] at hsum
    exact hsum
  rw [div_le_div_iff (by positivity) (by positivity)] at hfrac
  have hbd : (0 : ℚ) < (b : ℚ) * d := by positivity
  have hle : (b : ℚ) + d ≤ q := by
    have h := (mul_le_mul_right hbd).mp (by
      convert hfrac using 1 <;> ring)
    convert h using 1 <;> ring
  have hle' : ((b + d : ℕ) : ℚ) ≤ (q : ℚ) := by
    push_cast
    exact hle
  exact_mod_cast hle'


theorem Conjectures.MolsTen.ChernoffExponentialBound : ∀ (ι : Type) (s : Finset ι) (w X : ι → ℝ) (lam t : ℝ), 0 ≤ lam → (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s.filter (fun i => t ≤ X i), w i ≤ Real.exp (-lam * t) * ∑ i ∈ s, w i * Real.exp (lam * X i) := by
  intro ι s w X lam t hlam hw
  classical
  set g : ι → ℝ := fun i => Real.exp (-lam * t) * (w i * Real.exp (lam * X i)) with hg
  have hg_nonneg : ∀ i ∈ s, 0 ≤ g i := by
    intro i hi
    simp only [hg]
    exact mul_nonneg (Real.exp_nonneg _)
      (mul_nonneg (hw i hi) (Real.exp_nonneg _))
  have hterm : ∀ i ∈ s.filter (fun i => t ≤ X i), w i ≤ g i := by
    intro i hi
    have hi_s : i ∈ s := (Finset.mem_filter.mp hi).1
    have hi_t : t ≤ X i := (Finset.mem_filter.mp hi).2
    have hexp : (1 : ℝ) ≤ Real.exp (lam * (X i - t)) := by
      have h := Real.add_one_le_exp (lam * (X i - t))
      have hnonneg : 0 ≤ lam * (X i - t) :=
        mul_nonneg hlam (by linarith)
      linarith
    have heq : g i = w i * Real.exp (lam * (X i - t)) := by
      simp only [hg]
      rw [← Real.exp_add]
      ring_nf
    rw [heq]
    calc w i = w i * 1 := (mul_one _).symm
      _ ≤ w i * Real.exp (lam * (X i - t)) :=
          mul_le_mul_of_nonneg_left hexp (hw i hi_s)
  calc ∑ i ∈ s.filter (fun i => t ≤ X i), w i
      ≤ ∑ i ∈ s.filter (fun i => t ≤ X i), g i := Finset.sum_le_sum hterm
    _ ≤ ∑ i ∈ s, g i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg Finset.filter_subset
        intro i hi _
        exact hg_nonneg i hi
    _ = Real.exp (-lam * t) * ∑ i ∈ s, w i * Real.exp (lam * X i) := by
        rw [Finset.mul_sum]


theorem Conjectures.MolsTen.ShamirPolynomialInterpolation : ∀ (F : Type) [Field F] [DecidableEq F] (n : ℕ), 0 < n → ∀ x y : Fin n → F, Function.Injective x → ∃! p : Polynomial F, p.natDegree < n ∧ ∀ i, p.eval (x i) = y i := by
  intro F _ _ n hn x y hx
  classical
  have hinj : Set.InjOn x ↑Finset.univ := by
    intro i _ j _ h
    exact hx h
  refine ⟨Lagrange.interpolate Finset.univ x y, ⟨?_, ?_⟩, ?_⟩
  · by_cases hzero : Lagrange.interpolate Finset.univ x y = 0
    · rw [hzero]
      simp [hn]
    · have hdeg := Lagrange.degree_interpolate_lt (s := Finset.univ) (v := x) (r := y) hinj
      simp only [Finset.card_univ, Fintype.card_fin] at hdeg
      have h := Polynomial.natDegree_lt_of_degree_lt hdeg
      exact h
  · intro i
    exact Lagrange.eval_interpolate_at_node hinj (Finset.mem_univ i)
  · intro p hp
    obtain ⟨hpdeg, hpeval⟩ := hp
    by_contra hne
    have hsub_ne : p - Lagrange.interpolate Finset.univ x y ≠ 0 := by
      intro h
      apply hne
      exact sub_eq_zero.mp h
    have hroots_card : (Finset.univ.image x).card
        ≤ (p - Lagrange.interpolate Finset.univ x y).roots.toFinset.card := by
      apply Finset.card_le_card
      intro z hz
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hz
      obtain ⟨i, rfl⟩ := hz
      simp only [Multiset.mem_toFinset]
      rw [Polynomial.mem_roots hsub_ne]
      simp only [Polynomial.IsRoot, Polynomial.eval_sub]
      rw [hpeval i, Lagrange.eval_interpolate_at_node hinj (Finset.mem_univ i),
        sub_self]
    have himage_card : (Finset.univ.image x).card = n := by
      rw [Finset.card_image_of_injective _ hx]
      simp
    have htoFinset : (p - Lagrange.interpolate Finset.univ x y).roots.toFinset.card
        ≤ (p - Lagrange.interpolate Finset.univ x y).roots.card :=
      Multiset.toFinset_card_le _
    have hcard_roots := Polynomial.card_roots (p - Lagrange.interpolate Finset.univ x y)
    have hnatdeg_sub : (p - Lagrange.interpolate Finset.univ x y).natDegree < n := by
      calc (p - Lagrange.interpolate Finset.univ x y).natDegree
          ≤ max p.natDegree (Lagrange.interpolate Finset.univ x y).natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ < n := by
            apply max_lt hpdeg
            by_cases hzero : Lagrange.interpolate Finset.univ x y = 0
            · rw [hzero]; simp [hn]
            · have hdeg := Lagrange.degree_interpolate_lt (s := Finset.univ) (v := x)
                (r := y) hinj
              simp only [Finset.card_univ, Fintype.card_fin] at hdeg
              exact Polynomial.natDegree_lt_of_degree_lt hdeg
    omega


theorem Conjectures.MolsTen.KantorovichInequality : ∀ (ι : Type) (s : Finset ι) (a : ι → ℝ) (m M : ℝ), 0 < m → m ≤ M → (∀ i ∈ s, m ≤ a i ∧ a i ≤ M) → (∑ i ∈ s, a i) * (∑ i ∈ s, 1 / a i) ≤ (M + m) ^ 2 * (s.card : ℝ) ^ 2 / (4 * M * m) := by
  intro ι s a m M hm hmM ha
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  have hpoint : ∀ i ∈ s, a i + m * M * (1 / a i) ≤ M + m := by
    intro i hi
    obtain ⟨hai1, hai2⟩ := ha i hi
    have hai_pos : 0 < a i := lt_of_lt_of_le hm hai1
    have hprod : (a i - m) * (a i - M) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hdiv : m * M * (1 / a i) ≤ M + m - a i := by
      rw [mul_one_div, div_le_iff₀ hai_pos]
      nlinarith [hprod]
    linarith
  have hsum : (∑ i ∈ s, a i) + m * M * (∑ i ∈ s, 1 / a i) ≤ (M + m) * (s.card : ℝ) := by
    calc (∑ i ∈ s, a i) + m * M * (∑ i ∈ s, 1 / a i)
        = ∑ i ∈ s, (a i + m * M * (1 / a i)) := by
          rw [Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ ∑ _i ∈ s, (M + m) := Finset.sum_le_sum hpoint
      _ = (M + m) * (s.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hA : 0 ≤ ∑ i ∈ s, a i := by
    apply Finset.sum_nonneg
    intro i hi
    linarith [(ha i hi).1, hm.le]
  have hB : 0 ≤ ∑ i ∈ s, 1 / a i := by
    apply Finset.sum_nonneg
    intro i hi
    have : 0 < a i := lt_of_lt_of_le hm (ha i hi).1
    positivity
  have hsq : 4 * (m * M) * ((∑ i ∈ s, a i) * (∑ i ∈ s, 1 / a i))
      ≤ ((∑ i ∈ s, a i) + m * M * (∑ i ∈ s, 1 / a i)) ^ 2 := by
    have h := sq_nonneg ((∑ i ∈ s, a i) - m * M * (∑ i ∈ s, 1 / a i))
    nlinarith [h]
  have hbound : ((∑ i ∈ s, a i) + m * M * (∑ i ∈ s, 1 / a i)) ^ 2
      ≤ ((M + m) * (s.card : ℝ)) ^ 2 := by
    apply sq_le_sq' _ hsum
    have h1 : 0 ≤ (∑ i ∈ s, a i) + m * M * (∑ i ∈ s, 1 / a i) := by
      have : 0 ≤ m * M * (∑ i ∈ s, 1 / a i) := by positivity
      linarith
    have h2 : 0 ≤ (M + m) * (s.card : ℝ) := by positivity
    linarith
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M * m)]
  nlinarith [hsq, hbound]
