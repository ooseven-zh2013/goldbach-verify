import Mathlib


theorem Conjectures.MolsTen.WalshParsevalIdentity : ∀ (n : ℕ) (f : (Fin n → Bool) → ℤ), (∑ a : Fin n → Bool, (∑ x : Fin n → Bool, f x * ∏ i : Fin n, (if a i = true ∧ x i = true then (-1 : ℤ) else 1)) ^ 2) = (2 : ℤ) ^ n * ∑ x : Fin n → Bool, (f x) ^ 2 := by
  intro n f
  classical
  set χ : (Fin n → Bool) → (Fin n → Bool) → ℤ :=
    fun a x => ∏ i : Fin n, (if a i = true ∧ x i = true then (-1 : ℤ) else 1)
    with hχ
  have hcard : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have horth : ∀ x y : Fin n → Bool,
      ∑ a : Fin n → Bool, χ a x * χ a y
        = if x = y then (2 : ℤ) ^ n else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl]
      have hterm : ∀ a : Fin n → Bool, χ a x * χ a x = 1 := by
        intro a
        rw [hχ]
        simp only []
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_eq_one
        intro i _
        by_cases h : a i = true ∧ x i = true <;> simp [h]
      rw [Finset.sum_congr rfl (fun a _ => hterm a), Finset.sum_const, hcard,
        nsmul_eq_mul, mul_one]
      norm_num
    · rw [if_neg hxy]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
      set e : (Fin n → Bool) → (Fin n → Bool) :=
        fun a => Function.update a i (!(a i)) with he
      have heinv : Function.Involutive e := by
        intro a
        funext j
        by_cases hji : j = i
        · subst hji
          simp [he, Function.update_self]
        · simp [he, Function.update_noteq hji]
      have hflip : ∀ a : Fin n → Bool, χ (e a) x * χ (e a) y
          = - (χ a x * χ a y) := by
        intro a
        have hsplit : ∀ b : Fin n → Bool, ∀ z : Fin n → Bool,
            χ b z = (if b i = true ∧ z i = true then (-1 : ℤ) else 1)
              * ∏ j ∈ Finset.univ.erase i,
                  (if b j = true ∧ z j = true then (-1 : ℤ) else 1) := by
          intro b z
          rw [hχ]
          simp only []
          exact (Finset.mul_prod_erase Finset.univ
            (fun j => if b j = true ∧ z j = true then (-1 : ℤ) else 1)
            (Finset.mem_univ i)).symm
        have herase : ∀ z : Fin n → Bool,
            ∏ j ∈ Finset.univ.erase i,
                (if e a j = true ∧ z j = true then (-1 : ℤ) else 1)
              = ∏ j ∈ Finset.univ.erase i,
                  (if a j = true ∧ z j = true then (-1 : ℤ) else 1) := by
          intro z
          apply Finset.prod_congr rfl
          intro j hj
          rw [Finset.mem_erase] at hj
          have hja : e a j = a j := by
            rw [he]
            simp only []
            exact Function.update_noteq hj.1 _ _
          rw [hja]
        have hei : e a i = !(a i) := by
          rw [he]
          simp only []
          exact Function.update_self i _ a
        rw [hsplit (e a) x, hsplit (e a) y, hsplit a x, hsplit a y,
          herase x, herase y, hei]
        cases hai : a i <;> cases hxi : x i <;> cases hyi : y i <;>
          simp_all
      have hS : (∑ a : Fin n → Bool, χ a x * χ a y)
          = - ∑ a : Fin n → Bool, χ a x * χ a y := by
        calc (∑ a : Fin n → Bool, χ a x * χ a y)
            = ∑ a : Fin n → Bool, χ (e a) x * χ (e a) y := by
              exact (Equiv.sum_comp (Equiv.ofInvolutive e heinv)
                (fun a => χ a x * χ a y)).symm
          _ = ∑ a : Fin n → Bool, - (χ a x * χ a y) := by
              apply Finset.sum_congr rfl
              intro a _
              exact hflip a
          _ = - ∑ a : Fin n → Bool, χ a x * χ a y := by
              rw [Finset.sum_neg_distrib]
      linarith [hS]
  calc (∑ a : Fin n → Bool, (∑ x : Fin n → Bool, f x * χ a x) ^ 2)
      = ∑ a : Fin n → Bool, ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          f x * f y * (χ a x * χ a y) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [sq, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        ring
    _ = ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ a : Fin n → Bool,
          f x * f y * (χ a x * χ a y) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_comm
    _ = ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          f x * f y * (if x = y then (2 : ℤ) ^ n else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        rw [← Finset.mul_sum, horth x y]
    _ = ∑ x : Fin n → Bool, f x * f x * (2 : ℤ) ^ n := by
        apply Finset.sum_congr rfl
        intro x _
        have hterm : ∀ y : Fin n → Bool,
            f x * f y * (if x = y then (2 : ℤ) ^ n else 0)
              = if x = y then f x * f x * (2 : ℤ) ^ n else 0 := by
          intro y
          by_cases hxy : x = y
          · subst hxy
            rw [if_pos rfl, if_pos rfl]
          · rw [if_neg hxy, if_neg hxy, mul_zero]
        rw [Finset.sum_congr rfl (fun y _ => hterm y),
          Finset.sum_ite_eq Finset.univ x (fun _ => f x * f x * (2 : ℤ) ^ n),
          if_pos (Finset.mem_univ x)]
    _ = (2 : ℤ) ^ n * ∑ x : Fin n → Bool, (f x) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring


theorem Conjectures.MolsTen.MooreGraphGirthFiveBound : ∀ (v d : ℕ) (adj : Fin v → Fin v → Bool), 0 < v → (∀ x y : Fin v, adj x y = adj y x) → (∀ x : Fin v, adj x x = false) → (∀ x : Fin v, (Finset.univ.filter (fun y => adj x y = true)).card = d) → (∀ x y : Fin v, adj x y = true → ∀ z : Fin v, ¬ (adj x z = true ∧ adj y z = true)) → (∀ x y : Fin v, x ≠ y → (Finset.univ.filter (fun z => adj x z = true ∧ adj y z = true)).card ≤ 1) → d ^ 2 + 1 ≤ v := by
  intro v d adj hv hsymm hirr hdeg htri hcommon
  classical
  obtain ⟨x0⟩ : Nonempty (Fin v) := ⟨⟨0, hv⟩⟩
  set N : Finset (Fin v) := Finset.univ.filter (fun y => adj x0 y = true) with hN
  set T : Finset (Fin v) := N.biUnion
    (fun y => (Finset.univ.filter (fun z => adj y z = true)).erase x0) with hT
  have hNcard : N.card = d := hdeg x0
  have hx0N : x0 ∉ N := by
    rw [hN]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hirr x0]
    exact Bool.false_ne_true
  have hx0T : x0 ∉ T := by
    rw [hT, Finset.mem_biUnion]
    rintro ⟨y, -, hy⟩
    rw [Finset.mem_erase] at hy
    exact hy.1 rfl
  have hdisjNT : Disjoint N T := by
    rw [Finset.disjoint_left]
    intro z hzN hzT
    rw [hN] at hzN
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hzN
    rw [hT, Finset.mem_biUnion] at hzT
    obtain ⟨y, hyN, hz⟩ := hzT
    rw [hN] at hyN
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyN
    rw [Finset.mem_erase, Finset.mem_filter] at hz
    exact htri x0 y hyN z ⟨hzN, hz.2.2⟩
  have hdisjT : ∀ y1 ∈ N, ∀ y2 ∈ N, y1 ≠ y2 →
      Disjoint ((Finset.univ.filter (fun z => adj y1 z = true)).erase x0)
        ((Finset.univ.filter (fun z => adj y2 z = true)).erase x0) := by
    intro y1 hy1 y2 hy2 hy
    rw [hN] at hy1 hy2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [Finset.mem_erase, Finset.mem_filter] at hz1 hz2
    have hsub : ({x0, z} : Finset (Fin v)) ⊆
        Finset.univ.filter (fun w => adj y1 w = true ∧ adj y2 w = true) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ w, ?_, ?_⟩
      · rcases hw with rfl | rfl
        · rw [hsymm y1 x0]; exact hy1
        · exact hz1.2.2
      · rcases hw with rfl | rfl
        · rw [hsymm y2 x0]; exact hy2
        · exact hz2.2.2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm hz1.1)] at hle
    have hle1 := hcommon y1 y2 hy
    omega
  have hTcard : T.card = d * (d - 1) := by
    rw [hT, Finset.card_biUnion hdisjT]
    have hpiece : ∀ y ∈ N,
        ((Finset.univ.filter (fun z => adj y z = true)).erase x0).card
          = d - 1 := by
      intro y hy
      rw [hN] at hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hx0mem : x0 ∈ Finset.univ.filter (fun z => adj y z = true) := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ x0, ?_⟩
        rw [hsymm y x0]; exact hy
      rw [Finset.card_erase_of_mem hx0mem, hdeg y]
    rw [Finset.sum_congr rfl hpiece, Finset.sum_const, hNcard, smul_eq_mul]
  have htotal : (insert x0 (N ∪ T)).card = 1 + d + d * (d - 1) := by
    rw [Finset.card_insert_of_not_mem, Finset.card_union_of_disjoint hdisjNT,
      hNcard, hTcard]
    simp only [Finset.mem_union, not_or]
    exact ⟨hx0N, hx0T⟩
  have hle : (insert x0 (N ∪ T)).card ≤ v := by
    have h := Finset.card_le_card (Finset.subset_univ (insert x0 (N ∪ T)))
    rwa [Finset.card_univ, Fintype.card_fin] at h
  rw [htotal] at hle
  have harith : d ^ 2 + 1 = 1 + d + d * (d - 1) := by
    cases d with
    | zero => simp
    | succ e =>
      simp only [Nat.add_sub_cancel]
      ring
  omega


theorem Conjectures.MolsTen.RaoBinaryOrthogonalArrayBound : ∀ (k N : ℕ) (row : Fin N → Fin k → Bool), 0 < N → (∀ i : Fin k, (Finset.univ.filter (fun j => row j i = true)).card * 2 = N) → (∀ i i' : Fin k, i ≠ i' → ∀ a b : Bool, (Finset.univ.filter (fun j => row j i = a ∧ row j i' = b)).card * 4 = N) → k + 1 ≤ N := by
  intro k N row hN hbal hpair
  classical
  set c : Fin k → Fin N → ℝ :=
    fun i j => if row j i = true then 1 else -1 with hc
  have hbal_sum : ∀ i : Fin k, ∑ j : Fin N, c i j = 0 := by
    intro i
    have hterm : ∀ j : Fin N, c i j
        = 2 * (if row j i = true then (1 : ℝ) else 0) - 1 := by
      intro j
      rw [hc]
      simp only []
      cases h : row j i <;> simp [h]
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_boole]
    have hconst : ∑ _j : Fin N, (1 : ℝ) = N := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
    rw [hconst]
    have h := hbal i
    have h2 : ((Finset.univ.filter (fun j => row j i = true)).card : ℝ) * 2
        = N := by exact_mod_cast h
    linarith [h2]
  have hortho : ∀ i i' : Fin k, i ≠ i' → ∑ j : Fin N, c i j * c i' j = 0 := by
    intro i i' hi
    have hterm : ∀ j : Fin N, c i j * c i' j
        = 2 * (if row j i = row j i' then (1 : ℝ) else 0) - 1 := by
      intro j
      rw [hc]
      simp only []
      cases h1 : row j i <;> cases h2 : row j i' <;> simp [h1, h2]
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_boole]
    have hconst : ∑ _j : Fin N, (1 : ℝ) = N := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
    rw [hconst]
    have hTT := hpair i i' hi true true
    have hFF := hpair i i' hi false false
    have heq : (Finset.univ.filter (fun j => row j i = row j i'))
        = (Finset.univ.filter
            (fun j => row j i = true ∧ row j i' = true))
          ∪ (Finset.univ.filter
            (fun j => row j i = false ∧ row j i' = false)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      cases h1 : row j i <;> cases h2 : row j i' <;> simp [h1, h2]
    have hdisj : Disjoint
        (Finset.univ.filter (fun j => row j i = true ∧ row j i' = true))
        (Finset.univ.filter (fun j => row j i = false ∧ row j i' = false)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      rw [hj1.1] at hj2
      exact Bool.true_ne_false hj2.1
    have hcard : (Finset.univ.filter (fun j => row j i = row j i')).card * 2
        = N := by
      rw [heq, Finset.card_union_of_disjoint hdisj]
      omega
    have h2 : ((Finset.univ.filter (fun j => row j i = row j i')).card : ℝ) * 2
        = N := by exact_mod_cast hcard
    linarith [h2]
  set v : Fin (k + 1) → Fin N → ℝ := Fin.cons (fun _ => 1) c with hv
  have hdot : ∀ a b : Fin (k + 1),
      ∑ t : Fin N, v a t * v b t = if a = b then (N : ℝ) else 0 := by
    intro a b
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨i', rfl⟩
    · simp [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    · have hne : (0 : Fin (k + 1)) ≠ Fin.succ i' := by
        simp
      rw [if_neg hne]
      simp only [hv, Fin.cons_zero, Fin.cons_succ]
      simp only [one_mul]
      exact hbal_sum i'
    · have hne : Fin.succ i ≠ (0 : Fin (k + 1)) := by
        simp
      rw [if_neg hne]
      simp only [hv, Fin.cons_zero, Fin.cons_succ]
      simp only [mul_one]
      exact hbal_sum i
    · by_cases hii : i = i'
      · subst hii
        rw [if_pos rfl]
        simp only [hv, Fin.cons_succ]
        have hterm : ∀ t : Fin N, c i t * c i t = 1 := by
          intro t
          rw [hc]
          simp only []
          cases h : row t i <;> simp [h]
        rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      · have hne : Fin.succ i ≠ Fin.succ i' := by
          simp [hii]
        rw [if_neg hne]
        simp only [hv, Fin.cons_succ]
        exact hortho i i' hii
  have hli : LinearIndependent ℝ v := by
    rw [linearIndependent_iff']
    intro s g hsum j hj
    have hcoord : ∀ t : Fin N, ∑ i ∈ s, g i * v i t = 0 := by
      intro t
      have h := congrFun hsum t
      simpa [Finset.sum_apply] using h
    have hdotj : ∑ i ∈ s, g i * (∑ t : Fin N, v j t * v i t) = 0 := by
      calc ∑ i ∈ s, g i * (∑ t : Fin N, v j t * v i t)
          = ∑ i ∈ s, ∑ t : Fin N, v j t * (g i * v i t) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro t _
            ring
        _ = ∑ t : Fin N, ∑ i ∈ s, v j t * (g i * v i t) := Finset.sum_comm
        _ = ∑ t : Fin N, v j t * (∑ i ∈ s, g i * v i t) := by
            apply Finset.sum_congr rfl
            intro t _
            rw [Finset.mul_sum]
        _ = 0 := by
            apply Finset.sum_eq_zero
            intro t _
            rw [hcoord t, mul_zero]
    have hterm : ∀ i ∈ s, g i * (∑ t : Fin N, v j t * v i t)
        = if i = j then g i * N else 0 := by
      intro i _
      rw [hdot j i]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl]
      · rw [if_neg (Ne.symm hij), if_neg hij, mul_zero]
    rw [Finset.sum_congr rfl hterm,
      Finset.sum_ite_eq' s j (fun i => g i * N), if_pos hj] at hdotj
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
    rcases mul_eq_zero.mp hdotj with h | h
    · exact h
    · exact absurd h hN'
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hle
  exact hle


theorem Conjectures.MolsTen.AffineResolvableIntersectionEquation : ∀ (v k mu b : ℕ) (A : Finset (Fin v)) (C : Fin b → Finset (Fin v)), A.card = k → (∀ i : Fin b, (C i).card = k) → (∀ i j : Fin b, i ≠ j → Disjoint (C i) (C j)) → Finset.univ.biUnion C = Finset.univ → (∀ i : Fin b, (A ∩ C i).card = mu) → mu * v = k * k := by
  intro v k mu b A C hA hC hdisj hcover hinter
  classical
  have hdisj' : ∀ i ∈ (Finset.univ : Finset (Fin b)),
      ∀ j ∈ (Finset.univ : Finset (Fin b)), i ≠ j → Disjoint (C i) (C j) := by
    intro i _ j _ hij
    exact hdisj i j hij
  have hbv : b * k = v := by
    have h := congrArg Finset.card hcover
    rw [Finset.card_biUnion hdisj'] at h
    simp only [Finset.card_univ, Fintype.card_fin] at h
    have hsum : ∑ i : Fin b, (C i).card = b * k := by
      rw [Finset.sum_congr rfl (fun i _ => hC i), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hsum] at h
    exact h
  have hAeq : A = Finset.univ.biUnion (fun i : Fin b => A ∩ C i) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter,
      true_and]
    constructor
    · intro hx
      have hx2 : x ∈ Finset.univ.biUnion C := by
        rw [hcover]
        exact Finset.mem_univ x
      rw [Finset.mem_biUnion] at hx2
      obtain ⟨i, _, hi⟩ := hx2
      exact ⟨i, hx, hi⟩
    · rintro ⟨i, hx, -⟩
      exact hx
  have hdisjA : ∀ i ∈ (Finset.univ : Finset (Fin b)),
      ∀ j ∈ (Finset.univ : Finset (Fin b)), i ≠ j →
      Disjoint (A ∩ C i) (A ∩ C j) := by
    intro i _ j _ hij
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
      (hdisj i j hij)
  have hbk : b * mu = k := by
    have h := congrArg Finset.card hAeq
    rw [Finset.card_biUnion hdisjA, hA] at h
    have hsum : ∑ i : Fin b, (A ∩ C i).card = b * mu := by
      rw [Finset.sum_congr rfl (fun i _ => hinter i), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hsum] at h
    exact h.symm
  calc mu * v = mu * (b * k) := by rw [hbv]
    _ = (b * mu) * k := by ring
    _ = k * k := by rw [hbk]


theorem Conjectures.MolsTen.BentDerivativeBalanced : ∀ (n : ℕ) (f : (Fin n → Bool) → ℤ) (a : Fin n → Bool), (∀ x : Fin n → Bool, f x = 1 ∨ f x = -1) → a ≠ (fun _ => false) → (∑ x : Fin n → Bool, f x * f (fun i => Bool.xor (x i) (a i))) = 0 → 2 * (Finset.univ.filter (fun x : Fin n → Bool => f (fun i => Bool.xor (x i) (a i)) = f x)).card = 2 ^ n := by
  intro n f a hf _ha hsum
  classical
  have hterm : ∀ x : Fin n → Bool,
      f x * f (fun i => Bool.xor (x i) (a i))
        = 2 * (if f (fun i => Bool.xor (x i) (a i)) = f x then (1 : ℤ) else 0)
          - 1 := by
    intro x
    rcases hf x with hx | hx <;> rcases hf (fun i => Bool.xor (x i) (a i)) with hy | hy <;>
      simp [hx, hy]
  rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_sub_distrib,
    ← Finset.mul_sum] at hsum
  rw [Finset.sum_boole] at hsum
  have hcard : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hconst : ∑ _x : Fin n → Bool, (1 : ℤ) = 2 ^ n := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
    norm_num
  rw [hconst] at hsum
  have h2 : (2 : ℤ) * (Finset.univ.filter
        (fun x : Fin n → Bool =>
          f (fun i => Bool.xor (x i) (a i)) = f x)).card = 2 ^ n := by
    linarith [hsum]
  exact_mod_cast h2


theorem Conjectures.MolsTen.StronglyRegularComplementParameters : ∀ (v k lam mu : ℕ) (adj : Fin v → Fin v → Bool), (∀ x y : Fin v, adj x y = adj y x) → (∀ x : Fin v, adj x x = false) → (∀ x : Fin v, (Finset.univ.filter (fun y => adj x y = true)).card = k) → (∀ x y : Fin v, x ≠ y → adj x y = true → (Finset.univ.filter (fun z => adj x z = true ∧ adj y z = true)).card = lam) → (∀ x y : Fin v, x ≠ y → adj x y = false → (Finset.univ.filter (fun z => adj x z = true ∧ adj y z = true)).card = mu) → ∀ x y : Fin v, x ≠ y → ((Finset.univ.filter (fun z => z ≠ x ∧ z ≠ y ∧ adj x z = false ∧ adj y z = false)).card : ℤ) = if adj x y = true then (v : ℤ) - 2 * k + lam else (v : ℤ) - 2 - 2 * k + mu := by
  intro v k lam mu adj hsymm hirr hdeg hlam hmu x y hxy
  classical
  set A : Finset (Fin v) := Finset.univ.filter (fun z => adj x z = true) with hA
  set B : Finset (Fin v) := Finset.univ.filter (fun z => adj y z = true) with hB
  set U : Finset (Fin v) := {x, y} ∪ A ∪ B with hU
  have hSeq : Finset.univ.filter
        (fun z => z ≠ x ∧ z ≠ y ∧ adj x z = false ∧ adj y z = false)
      = Finset.univ \ U := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      hU, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hA, hB]
    constructor
    · rintro ⟨hzx, hzy, hxz, hyz⟩
      refine ⟨trivial, ?_⟩
      rintro (⟨rfl | rfl⟩ | ⟨-, h⟩ | ⟨-, h⟩)
      · exact hzx rfl
      · exact hzy rfl
      · rw [hxz] at h; exact Bool.false_ne_true h
      · rw [hyz] at h; exact Bool.false_ne_true h
    · rintro ⟨-, hzU⟩
      push_neg at hzU
      obtain ⟨⟨hzx, hzy⟩, hzA, hzB⟩ := hzU
      refine ⟨hzx, hzy, ?_, ?_⟩
      · cases h : adj x z with
        | false => rfl
        | true => exact absurd ⟨trivial, h⟩ hzA
      · cases h : adj y z with
        | false => rfl
        | true => exact absurd ⟨trivial, h⟩ hzB
  have hAB : (A ∩ B).card
      = (Finset.univ.filter
          (fun z => adj x z = true ∧ adj y z = true)).card := by
    congr 1
    ext z
    simp [hA, hB, and_comm, and_left_comm, and_assoc]
  have hUcard : U.card + ({x, y} ∩ (A ∪ B)).card
      = 2 + (A ∪ B).card := by
    have h := Finset.card_union_add_card_inter ({x, y} : Finset (Fin v)) (A ∪ B)
    have hUeq : U = {x, y} ∪ (A ∪ B) := by
      rw [hU, Finset.union_assoc]
    rw [hUeq, Finset.card_pair hxy] at h
    omega
  have hABunion : (A ∪ B).card + (A ∩ B).card = 2 * k := by
    have h := Finset.card_union_add_card_inter A B
    rw [hA, hB, hdeg x, hdeg y] at h
    omega
  have hScard : (Finset.univ.filter
        (fun z => z ≠ x ∧ z ≠ y ∧ adj x z = false ∧ adj y z = false)).card
      + U.card = v := by
    rw [hSeq]
    have h := Finset.card_sdiff_add_card (s := (Finset.univ : Finset (Fin v)))
      (t := U) (Finset.subset_univ U)
    rwa [Finset.card_univ, Fintype.card_fin] at h
  by_cases hadj : adj x y = true
  · rw [if_pos hadj]
    have hcommon : (A ∩ B).card = lam := by
      rw [hAB]
      exact hlam x y hxy hadj
    have hxy_in : ({x, y} : Finset (Fin v)) ⊆ A ∪ B := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · apply Finset.mem_union_right
        rw [hB]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hsymm y x]
        exact hadj
      · apply Finset.mem_union_left
        rw [hA]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hadj
    have hinter2 : ({x, y} ∩ (A ∪ B)).card = 2 := by
      rw [Finset.inter_eq_left.mpr hxy_in, Finset.card_pair hxy]
    have h1 : (Finset.univ.filter
          (fun z => z ≠ x ∧ z ≠ y ∧ adj x z = false ∧ adj y z = false)).card
        + 2 * k = v + lam := by omega
    have h2 : (((Finset.univ.filter
          (fun z => z ≠ x ∧ z ≠ y ∧ adj x z = false ∧ adj y z = false)).card : ℤ))
        + 2 * k = v + lam := by exact_mod_cast h1
    linarith [h2]
  · rw [if_neg hadj]
    have hadj' : adj x y = false := by
      cases h : adj x y with
      | false => rfl
      | true => exact absurd h hadj
    have hcommon : (A ∩ B).card = mu := by
      rw [hAB]
      exact hmu x y hxy hadj'
    have hx_not : x ∉ A ∪ B := by
      simp only [Finset.mem_union, hA, hB, Finset.mem_filter, Finset.mem_univ,
        true_and, not_or]
      constructor
      · rw [hirr x]; exact Bool.false_ne_true
      · rw [hsymm y x, hadj']; exact Bool.false_ne_true
    have hy_not : y ∉ A ∪ B := by
      simp only [Finset.mem_union, hA, hB, Finset.mem_filter, Finset.mem_univ,
        true_and, not_or]
      constructor
      · rw [hadj']; exact Bool.false_ne_true
      · rw [hirr y]; exact Bool.false_ne_true
    have hinter2 : ({x, y} ∩ (A ∪ B)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_not_mem]
      intro z hz
      rw [Finset.mem_inter] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz.1 with rfl | rfl
      · exact hx_not hz.2
      · exact hy_not hz.2
    have h1 : (Finset.univ.filter
          (fun z => z ≠ x ∧ z ≠ y ∧ adj x z = false ∧ adj y z = false)).card
        + 2 + 2 * k = v + mu := by omega
    have h2 : (((Finset.univ.filter
          (fun z => z ≠ x ∧ z ≠ y ∧ adj x z = false ∧ adj y z = false)).card : ℤ))
        + 2 + 2 * k = v + mu := by exact_mod_cast h1
    linarith [h2]


theorem Conjectures.MolsTen.RamseyThreeThreeBound : ∀ (adj : Fin 6 → Fin 6 → Bool), (∀ x y : Fin 6, adj x y = adj y x) → (∀ x : Fin 6, adj x x = false) → (∃ x y z : Fin 6, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ adj x y = true ∧ adj x z = true ∧ adj y z = true) ∨ (∃ x y z : Fin 6, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ adj x y = false ∧ adj x z = false ∧ adj y z = false) := by
  intro adj hsymm hirr
  classical
  have hfalse : ∀ u w : Fin 6, adj u w ≠ true → adj u w = false := by
    intro u w h
    cases h2 : adj u w with
    | false => rfl
    | true => exact absurd h2 h
  have pick3 : ∀ S : Finset (Fin 6), 3 ≤ S.card →
      ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    intro S hS
    have hpos : 0 < S.card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    have h1 : 2 ≤ (S.erase a).card := by
      rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase a).card)
    rw [Finset.mem_erase] at hb
    have h2 : 1 ≤ ((S.erase a).erase b).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb.1, hb.2⟩)]
      omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase a).erase b).card)
    rw [Finset.mem_erase] at hc
    rw [Finset.mem_erase] at hc
    exact ⟨a, ha, b, hb.2, c, hc.2.2, Ne.symm hb.1, Ne.symm hc.2.1,
      Ne.symm hc.1⟩
  set x0 : Fin 6 := 0 with hx0
  set N : Finset (Fin 6) :=
    (Finset.univ.erase x0).filter (fun z => adj x0 z = true) with hN
  set M : Finset (Fin 6) :=
    (Finset.univ.erase x0).filter (fun z => ¬ adj x0 z = true) with hM
  have hsum : N.card + M.card = 5 := by
    have h := Finset.card_filter_add_card_filter_not (Finset.univ.erase x0)
      (fun z => adj x0 z = true)
    have hcard : (Finset.univ.erase x0).card = 5 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x0), Finset.card_univ,
        Fintype.card_fin]
    rw [hcard] at h
    exact h
  by_cases hN3 : 3 ≤ N.card
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := pick3 N hN3
    rw [hN] at ha hb hc
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
      at ha hb hc
    -- ha : a ≠ x0 ∧ adj x0 a = true, etc.
    by_cases hab2 : adj a b = true
    · exact Or.inl ⟨x0, a, b, Ne.symm ha.1, Ne.symm hb.1, hab, ha.2, hb.2,
        hab2⟩
    by_cases hac2 : adj a c = true
    · exact Or.inl ⟨x0, a, c, Ne.symm ha.1, Ne.symm hc.1, hac, ha.2, hc.2,
        hac2⟩
    by_cases hbc2 : adj b c = true
    · exact Or.inl ⟨x0, b, c, Ne.symm hb.1, Ne.symm hc.1, hbc, hb.2, hc.2,
        hbc2⟩
    exact Or.inr ⟨a, b, c, hab, hac, hbc, hfalse a b hab2, hfalse a c hac2,
      hfalse b c hbc2⟩
  · have hM3 : 3 ≤ M.card := by omega
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := pick3 M hM3
    rw [hM] at ha hb hc
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
      at ha hb hc
    have ha2 : adj x0 a = false := hfalse x0 a ha.2
    have hb2 : adj x0 b = false := hfalse x0 b hb.2
    have hc2 : adj x0 c = false := hfalse x0 c hc.2
    by_cases hab2 : adj a b = true
    · by_cases hac2 : adj a c = true
      · by_cases hbc2 : adj b c = true
        · exact Or.inl ⟨a, b, c, hab, hac, hbc, hab2, hac2, hbc2⟩
        · exact Or.inr ⟨x0, b, c, Ne.symm hb.1, Ne.symm hc.1, hbc, hb2, hc2,
            hfalse b c hbc2⟩
      · exact Or.inr ⟨x0, a, c, Ne.symm ha.1, Ne.symm hc.1, hac, ha2, hc2,
          hfalse a c hac2⟩
    · exact Or.inr ⟨x0, a, b, Ne.symm ha.1, Ne.symm hb.1, hab, ha2, hb2,
        hfalse a b hab2⟩
