import Mathlib


theorem Conjectures.MolsTen.PackingDesignCount : ∀ (v k t b : ℕ) (B : Fin b → Finset (Fin v)), (∀ i : Fin b, (B i).card = k) → (∀ T : Finset (Fin v), T.card = t → ∀ i j : Fin b, T ⊆ B i → T ⊆ B j → i = j) → b * Nat.choose k t ≤ Nat.choose v t := by
  intro v k t b B hcard hpack
  classical
  have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin b)),
      ∀ j ∈ (Finset.univ : Finset (Fin b)), i ≠ j →
      Disjoint ((B i).powersetCard t) ((B j).powersetCard t) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro T hTi hTj
    rw [Finset.mem_powersetCard] at hTi hTj
    exact hij (hpack T hTi.2 i j hTi.1 hTj.1)
  have hsub : Finset.univ.biUnion (fun i : Fin b => (B i).powersetCard t)
      ⊆ (Finset.univ : Finset (Fin v)).powersetCard t := by
    intro T hT
    rw [Finset.mem_biUnion] at hT
    obtain ⟨i, _, hi⟩ := hT
    rw [Finset.mem_powersetCard] at hi ⊢
    exact ⟨Finset.subset_univ T, hi.2⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin] at h1
  have hsum : ∑ i : Fin b, ((B i).powersetCard t).card
      = b * Nat.choose k t := by
    calc ∑ i : Fin b, ((B i).powersetCard t).card
        = ∑ _i : Fin b, Nat.choose k t := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.card_powersetCard, hcard i]
      _ = b * Nat.choose k t := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hsum] at h1
  exact h1


theorem Conjectures.MolsTen.FranklModPTownBound : ∀ (p n m : ℕ) (A : Fin m → Finset (Fin n)), Nat.Prime p → (∀ i : Fin m, (A i).card % p ≠ 0) → (∀ i j : Fin m, i ≠ j → ((A i ∩ A j).card) % p = 0) → m ≤ n := by
  intro p n m A hp hdiag hoff
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  set x : Fin m → Fin n → ZMod p :=
    fun i t => if t ∈ A i then 1 else 0 with hx
  have hdot : ∀ i j : Fin m,
      ∑ t : Fin n, x i t * x j t = ((A i ∩ A j).card : ZMod p) := by
    intro i j
    have hcong : ∀ t : Fin n, x i t * x j t
        = if t ∈ A i ∩ A j then (1 : ZMod p) else 0 := by
      intro t
      rw [hx]
      simp only []
      by_cases hi : t ∈ A i <;> by_cases hj : t ∈ A j <;>
        simp [hi, hj, Finset.mem_inter]
    rw [Finset.sum_congr rfl (fun t _ => hcong t)]
    rw [Finset.sum_boole]
    have hfilter : Finset.univ.filter (fun t => t ∈ A i ∩ A j) = A i ∩ A j := by
      ext t
      simp
    rw [hfilter]
  have hcast_ne : ∀ i : Fin m, ((A i).card : ZMod p) ≠ 0 := by
    intro i h0
    apply hdiag i
    have hdvd : p ∣ (A i).card := by
      have h := (CharP.cast_eq_zero_iff (ZMod p) p (A i).card).mp h0
      exact h
    exact Nat.mod_eq_zero_of_dvd hdvd
  have hcast_off : ∀ i j : Fin m, i ≠ j →
      ((A i ∩ A j).card : ZMod p) = 0 := by
    intro i j hij
    rw [CharP.cast_eq_zero_iff (ZMod p) p]
    exact Nat.dvd_of_mod_eq_zero (hoff i j hij)
  have hli : LinearIndependent (ZMod p) x := by
    rw [linearIndependent_iff']
    intro s g hsum j hj
    have hcoord : ∀ t : Fin n, ∑ i ∈ s, g i * x i t = 0 := by
      intro t
      have h := congrFun hsum t
      simpa [Finset.sum_apply] using h
    have hdotj : ∑ i ∈ s, g i * (∑ t : Fin n, x j t * x i t) = 0 := by
      calc ∑ i ∈ s, g i * (∑ t : Fin n, x j t * x i t)
          = ∑ i ∈ s, ∑ t : Fin n, x j t * (g i * x i t) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro t _
            ring
        _ = ∑ t : Fin n, ∑ i ∈ s, x j t * (g i * x i t) := Finset.sum_comm
        _ = ∑ t : Fin n, x j t * (∑ i ∈ s, g i * x i t) := by
            apply Finset.sum_congr rfl
            intro t _
            rw [Finset.mul_sum]
        _ = 0 := by
            apply Finset.sum_eq_zero
            intro t _
            rw [hcoord t, mul_zero]
    have hterm : ∀ i ∈ s, g i * (∑ t : Fin n, x j t * x i t)
        = if i = j then g j * ((A j).card : ZMod p) else 0 := by
      intro i _
      by_cases hij : i = j
      · subst hij
        rw [hdot i i]
        simp [Finset.inter_self]
      · rw [hdot j i, hcast_off j i (Ne.symm hij)]
        simp [hij]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s j
      (fun _ => g j * ((A j).card : ZMod p)), if_pos hj] at hdotj
    rcases mul_eq_zero.mp hdotj with h | h
    · exact h
    · exact absurd h (hcast_ne j)
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hle
  exact hle


theorem Conjectures.MolsTen.SymmetricDesignBlockIntersection : ∀ (v k lam b : ℕ) (B : Fin b → Finset (Fin v)), b = v → (∀ i : Fin b, (B i).card = k) → (∀ x : Fin v, (Finset.univ.filter (fun i => x ∈ B i)).card = k) → (∀ x y : Fin v, x ≠ y → (Finset.univ.filter (fun i => x ∈ B i ∧ y ∈ B i)).card = lam) → lam * (v - 1) = k * (k - 1) → ∀ i j : Fin b, i ≠ j → (B i ∩ B j).card = lam := by
  intro v k lam b B hb hcard hrep hpair hparam i j hij
  classical
  -- Fix block j; show every other block meets it in lam points by second moment.
  set ind : Fin b → Fin v → ℤ :=
    fun i x => if x ∈ B i then 1 else 0 with hind
  set X : Fin b → ℤ := fun i => ((B i ∩ B j).card : ℤ) with hXdef
  have hsum_ind : ∀ i : Fin b, ∑ x : Fin v, ind i x = k := by
    intro i
    rw [hind]
    simp only []
    rw [Finset.sum_boole]
    have hfilter : Finset.univ.filter (fun x => x ∈ B i) = B i := by
      ext x; simp
    rw [hfilter, hcard i]
  have hX : ∀ i : Fin b, X i = ∑ x : Fin v, ind i x * ind j x := by
    intro i
    rw [hXdef]
    simp only []
    have hcong : ∀ x : Fin v, ind i x * ind j x
        = if x ∈ B i ∩ B j then (1 : ℤ) else 0 := by
      intro x
      rw [hind]
      simp only []
      by_cases h1 : x ∈ B i <;> by_cases h2 : x ∈ B j <;>
        simp [h1, h2, Finset.mem_inter]
    rw [Finset.sum_congr rfl (fun x _ => hcong x), Finset.sum_boole]
    have hfilter : Finset.univ.filter (fun x => x ∈ B i ∩ B j) = B i ∩ B j := by
      ext x
      simp
    rw [hfilter]
  have hcount : ∀ x y : Fin v,
      ∑ i : Fin b, ind i x * ind i y = if x = y then (k : ℤ) else lam := by
    intro x y
    have hcong : ∀ i : Fin b, ind i x * ind i y
        = if x ∈ B i ∧ y ∈ B i then (1 : ℤ) else 0 := by
      intro i
      rw [hind]
      simp only []
      by_cases h1 : x ∈ B i <;> by_cases h2 : y ∈ B i <;> simp [h1, h2]
    rw [Finset.sum_congr rfl (fun i _ => hcong i), Finset.sum_boole]
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl]
      have hfilter : Finset.univ.filter (fun i => x ∈ B i ∧ x ∈ B i)
          = Finset.univ.filter (fun i => x ∈ B i) := by
        ext i; simp
      rw [hfilter, hrep x]
    · rw [if_neg hxy, hpair x y hxy]
  have hfirst : ∑ i : Fin b, X i = (k : ℤ) * k := by
    rw [Finset.sum_congr rfl (fun i _ => hX i), Finset.sum_comm]
    have hinner : ∀ x : Fin v,
        ∑ i : Fin b, ind i x * ind j x = k * ind j x := by
      intro x
      rw [← Finset.sum_mul]
      have h := hcount x x
      rw [if_pos rfl] at h
      have hsq : ∀ i : Fin b, ind i x * ind i x = ind i x := by
        intro i
        rw [hind]
        simp only []
        by_cases h1 : x ∈ B i <;> simp [h1]
      rw [Finset.sum_congr rfl (fun i _ => hsq i)] at h
      rw [h]
    rw [Finset.sum_congr rfl (fun x _ => hinner x), ← Finset.mul_sum,
      hsum_ind j]
  have hsecond : ∑ i : Fin b, (X i) ^ 2 = lam * k * (k - 1) + k ^ 2 := by
    have hexp : ∀ i : Fin b, (X i) ^ 2
        = ∑ x : Fin v, ∑ y : Fin v, ind j x * ind j y * (ind i x * ind i y) := by
      intro i
      rw [hX i, sq, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    rw [Finset.sum_congr rfl (fun i _ => hexp i)]
    rw [Finset.sum_comm]
    have hswap : ∀ x : Fin v,
        ∑ i : Fin b, ∑ y : Fin v, ind j x * ind j y * (ind i x * ind i y)
          = ∑ y : Fin v, ∑ i : Fin b, ind j x * ind j y * (ind i x * ind i y) := by
      intro x
      exact Finset.sum_comm
    rw [Finset.sum_congr rfl (fun x _ => hswap x)]
    have hinner : ∀ x y : Fin v,
        ∑ i : Fin b, ind j x * ind j y * (ind i x * ind i y)
          = ind j x * ind j y * (if x = y then (k : ℤ) else lam) := by
      intro x y
      rw [← Finset.mul_sum, hcount x y]
    have hcong2 : ∀ x : Fin v,
        ∑ y : Fin v, ∑ i : Fin b, ind j x * ind j y * (ind i x * ind i y)
          = ∑ y : Fin v, ind j x * ind j y * (if x = y then (k : ℤ) else lam) := by
      intro x
      apply Finset.sum_congr rfl
      intro y _
      exact hinner x y
    rw [Finset.sum_congr rfl (fun x _ => hcong2 x)]
    have hterm : ∀ x y : Fin v,
        ind j x * ind j y * (if x = y then (k : ℤ) else lam)
          = lam * (ind j x * ind j y)
            + if x = y then ((k : ℤ) - lam) * ind j x else 0 := by
      intro x y
      by_cases hxy : x = y
      · subst hxy
        rw [hind]
        simp only []
        by_cases h1 : x ∈ B j <;> simp [h1] <;> ring
      · simp [hxy]
        ring
    have hcong3 : ∀ x : Fin v,
        ∑ y : Fin v, ind j x * ind j y * (if x = y then (k : ℤ) else lam)
          = ∑ y : Fin v, (lam * (ind j x * ind j y)
              + if x = y then ((k : ℤ) - lam) * ind j x else 0) := by
      intro x
      apply Finset.sum_congr rfl
      intro y _
      exact hterm x y
    rw [Finset.sum_congr rfl (fun x _ => hcong3 x)]
    have hsplit : ∀ x : Fin v,
        ∑ y : Fin v, (lam * (ind j x * ind j y)
            + if x = y then ((k : ℤ) - lam) * ind j x else 0)
          = (∑ y : Fin v, lam * (ind j x * ind j y))
            + ((k : ℤ) - lam) * ind j x := by
      intro x
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ x
        (fun _ => ((k : ℤ) - lam) * ind j x)]
      simp
    rw [Finset.sum_congr rfl (fun x _ => hsplit x), Finset.sum_add_distrib]
    have hpart1 : ∑ x : Fin v, ∑ y : Fin v, lam * (ind j x * ind j y)
        = lam * k * k := by
      have h1 : ∀ x : Fin v, ∑ y : Fin v, lam * (ind j x * ind j y)
          = lam * ind j x * k := by
        intro x
        have heq : ∑ y : Fin v, lam * (ind j x * ind j y)
            = (lam * ind j x) * ∑ y : Fin v, ind j y := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y _
          ring
        rw [heq, hsum_ind j]
        ring
      rw [Finset.sum_congr rfl (fun x _ => h1 x)]
      have heq2 : ∑ x : Fin v, lam * ind j x * k
          = (lam * k) * ∑ x : Fin v, ind j x := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
      rw [heq2, hsum_ind j]
      ring
    have hpart2 : ∑ x : Fin v, ((k : ℤ) - lam) * ind j x
        = (k - lam) * k := by
      rw [← Finset.mul_sum, hsum_ind j]
    rw [hpart1, hpart2]
    ring
  have hvar : ∑ i' : Fin b, (X i' - lam) ^ 2 = ((k : ℤ) - lam) ^ 2 := by
    have hexp : ∀ i' : Fin b, (X i' - lam) ^ 2
        = (X i') ^ 2 - 2 * lam * X i' + lam ^ 2 := by
      intro i'; ring
    rw [Finset.sum_congr rfl (fun i' _ => hexp i'),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, hsecond,
      ← Finset.mul_sum, hfirst]
    have hconst : ∑ _i' : Fin b, (lam : ℤ) ^ 2 = b * lam ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hconst, hb]
    have hparam' : (lam : ℤ) * (v - 1) = k * (k - 1) := by
      by_cases hv : v = 0
      · subst hv
        rw [hb] at i
        exact absurd i.2 (by simp)
      · have hv1 : 1 ≤ v := Nat.one_le_iff_ne_zero.mpr hv
        have hcast : ((lam * (v - 1) : ℕ) : ℤ) = ((k * (k - 1) : ℕ) : ℤ) := by
          rw [hparam]
        rw [Nat.cast_mul, Nat.cast_sub hv1, Nat.cast_one] at hcast
        have hkcast : ((k * (k - 1) : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · simp
          · rw [Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one]
        rw [hkcast] at hcast
        exact hcast
    nlinarith [hparam']
  have hXj : X j = k := by
    rw [hXdef]
    simp only []
    rw [Finset.inter_self, hcard j]
  have herase : ∑ i' ∈ Finset.univ.erase j, (X i' - lam) ^ 2 = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun i' => (X i' - lam) ^ 2) (Finset.mem_univ j)
    rw [hvar, hXj] at hsplit
    linarith
  have hterm0 : (X i - lam) ^ 2 = 0 := by
    have hnonneg : ∀ i' ∈ Finset.univ.erase j, 0 ≤ (X i' - lam) ^ 2 := by
      intro i' _
      positivity
    have h := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp herase
    apply h
    rw [Finset.mem_erase]
    exact ⟨hij, Finset.mem_univ i⟩
  have hXi : X i = lam := by
    have h : X i - lam = 0 := pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp hterm0
    linarith
  rw [hXdef] at hXi
  simp only [] at hXi
  exact_mod_cast hXi


theorem Conjectures.MolsTen.StronglyRegularParameterEquation : ∀ (v k lam mu : ℕ) (adj : Fin v → Fin v → Bool), 0 < v → (∀ x y : Fin v, adj x y = adj y x) → (∀ x : Fin v, adj x x = false) → (∀ x : Fin v, (Finset.univ.filter (fun y => adj x y = true)).card = k) → (∀ x y : Fin v, x ≠ y → adj x y = true → (Finset.univ.filter (fun z => adj x z = true ∧ adj y z = true)).card = lam) → (∀ x y : Fin v, x ≠ y → adj x y = false → (Finset.univ.filter (fun z => adj x z = true ∧ adj y z = true)).card = mu) → ((v : ℤ) - k - 1) * mu = k * ((k : ℤ) - lam - 1) := by
  intro v k lam mu adj hv hsymm hirr hdeg hlam hmu
  classical
  obtain ⟨x0⟩ : Nonempty (Fin v) := ⟨⟨0, hv⟩⟩
  set ind : Fin v → Fin v → ℤ :=
    fun x y => if adj x y = true then 1 else 0 with hind
  have hsum_ind : ∀ x : Fin v, ∑ y : Fin v, ind x y = k := by
    intro x
    rw [hind]
    simp only []
    rw [Finset.sum_boole, hdeg x]
  have hcommon : ∀ z : Fin v, z ≠ x0 →
      (∑ y : Fin v, ind x0 y * ind z y)
        = if adj x0 z = true then (lam : ℤ) else (mu : ℤ) := by
    intro z hz
    have hcong : ∀ y : Fin v, ind x0 y * ind z y
        = if adj x0 y = true ∧ adj z y = true then (1 : ℤ) else 0 := by
      intro y
      rw [hind]
      simp only []
      by_cases h1 : adj x0 y = true <;> by_cases h2 : adj z y = true <;>
        simp [h1, h2]
    rw [Finset.sum_congr rfl (fun y _ => hcong y), Finset.sum_boole]
    by_cases hadj : adj x0 z = true
    · rw [if_pos hadj, hlam x0 z (Ne.symm hz) hadj]
    · have hadj' : adj x0 z = false := by
        cases h : adj x0 z with
        | false => rfl
        | true => exact absurd h hadj
      rw [if_neg hadj, hmu x0 z (Ne.symm hz) hadj']
  -- First evaluation: paths of length two from x0
  have hpath : ∑ z ∈ Finset.univ.erase x0, ∑ y : Fin v, ind x0 y * ind z y
      = (k : ℤ) * (k - 1) := by
    rw [Finset.sum_comm]
    have hinner : ∀ y : Fin v,
        ∑ z ∈ Finset.univ.erase x0, ind x0 y * ind z y
          = ind x0 y * (k - ind x0 y) := by
      intro y
      rw [← Finset.mul_sum]
      congr 1
      have htotal : ∑ z : Fin v, ind z y = k := by
        have h := hsum_ind y
        rw [← h]
        apply Finset.sum_congr rfl
        intro z _
        rw [hind]
        simp only []
        rw [hsymm z y]
      have hsplit := Finset.add_sum_erase Finset.univ (fun z => ind z y)
        (Finset.mem_univ x0)
      rw [htotal] at hsplit
      linarith
    rw [Finset.sum_congr rfl (fun y _ => hinner y)]
    have hexp : ∀ y : Fin v, ind x0 y * ((k : ℤ) - ind x0 y)
        = k * ind x0 y - ind x0 y := by
      intro y
      rw [hind]
      simp only []
      by_cases h : adj x0 y = true <;> simp [h] <;> ring
    rw [Finset.sum_congr rfl (fun y _ => hexp y), Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsum_ind x0]
    ring
  -- Second evaluation: split by adjacency to x0
  have hsplit_eval : ∑ z ∈ Finset.univ.erase x0, ∑ y : Fin v, ind x0 y * ind z y
      = (v - 1 : ℤ) * mu + (lam - mu) * k := by
    have hcong : ∀ z ∈ Finset.univ.erase x0,
        (∑ y : Fin v, ind x0 y * ind z y)
          = mu + if adj x0 z = true then ((lam : ℤ) - mu) else 0 := by
      intro z hz
      rw [Finset.mem_erase] at hz
      rw [hcommon z hz.1]
      by_cases h : adj x0 z = true <;> simp [h]
    rw [Finset.sum_congr rfl hcong, Finset.sum_add_distrib]
    have hcard_erase : (Finset.univ.erase x0).card = v - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x0), Finset.card_univ,
        Fintype.card_fin]
    have hsum_const : ∑ _z ∈ Finset.univ.erase x0, (mu : ℤ)
        = (v - 1 : ℤ) * mu := by
      rw [Finset.sum_const, hcard_erase, nsmul_eq_mul,
        Nat.cast_sub hv, Nat.cast_one]
      ring
    have hsum_ite : ∑ z ∈ Finset.univ.erase x0,
          (if adj x0 z = true then ((lam : ℤ) - mu) else 0)
        = (lam - mu) * k := by
      rw [← Finset.sum_filter]
      have hfilter : (Finset.univ.erase x0).filter (fun z => adj x0 z = true)
          = Finset.univ.filter (fun z => adj x0 z = true) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
          true_and, and_true]
        constructor
        · rintro ⟨_, h⟩; exact h
        · intro h
          refine ⟨?_, h⟩
          intro hzx
          subst hzx
          rw [hirr x0] at h
          exact Bool.false_ne_true h
      rw [hfilter, Finset.sum_const, hdeg x0, nsmul_eq_mul]
      ring
    rw [hsum_const, hsum_ite]
  rw [hsplit_eval] at hpath
  have hv1 : (1 : ℤ) ≤ v := by exact_mod_cast hv
  push_cast at hpath ⊢
  linarith [hpath]


theorem Conjectures.MolsTen.HammingSpherePackingBound : ∀ (n t M : ℕ) (c : Fin M → Fin n → Bool), (∀ i j : Fin M, i ≠ j → 2 * t + 1 ≤ (Finset.univ.filter (fun x : Fin n => c i x ≠ c j x)).card) → M * (∑ s ∈ Finset.range (t + 1), Nat.choose n s) ≤ 2 ^ n := by
  intro n t M c hdist
  classical
  set Φ : Fin M × {S : Finset (Fin n) // S.card ≤ t} → (Fin n → Bool) :=
    fun p x => xor (c p.1 x) (decide (x ∈ p.2.1)) with hΦ
  have hinj : Function.Injective Φ := by
    intro p q hpq
    obtain ⟨i, S, hS⟩ := p
    obtain ⟨j, T, hT⟩ := q
    have hpoint : ∀ x : Fin n,
        xor (c i x) (decide (x ∈ S)) = xor (c j x) (decide (x ∈ T)) := by
      intro x
      have h := congrFun hpq x
      simpa [hΦ] using h
    have hij : i = j := by
      by_contra hij
      have hsub : Finset.univ.filter (fun x : Fin n => c i x ≠ c j x)
          ⊆ S ∪ T := by
        intro x hx
        rw [Finset.mem_filter] at hx
        by_contra hxST
        rw [Finset.mem_union] at hxST
        push_neg at hxST
        have h := hpoint x
        rw [decide_eq_false hxST.1, decide_eq_false hxST.2] at h
        simp only [Bool.xor_false] at h
        exact hx.2 h
      have hle1 := Finset.card_le_card hsub
      have hle2 := Finset.card_union_le S T
      have hge := hdist i j hij
      omega
    subst hij
    have hST : S = T := by
      ext x
      have h := hpoint x
      by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T
      · simp [hxS, hxT]
      · rw [decide_eq_true hxS, decide_eq_false hxT] at h
        cases hci : c i x <;> simp [hci] at h
      · rw [decide_eq_false hxS, decide_eq_true hxT] at h
        cases hci : c i x <;> simp [hci] at h
      · simp [hxS, hxT]
    simp [hST]
  have hcard_sub : Fintype.card {S : Finset (Fin n) // S.card ≤ t}
      = ∑ s ∈ Finset.range (t + 1), Nat.choose n s := by
    rw [Fintype.card_subtype]
    have heq : Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ t)
        = (Finset.range (t + 1)).biUnion
            (fun s => (Finset.univ : Finset (Fin n)).powersetCard s) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
      constructor
      · intro hS
        exact ⟨S.card, by omega, Finset.subset_univ S, rfl⟩
      · rintro ⟨s, hs, _, rfl⟩
        omega
    rw [heq]
    have hdisj : ∀ s ∈ Finset.range (t + 1),
        ∀ s' ∈ Finset.range (t + 1), s ≠ s' →
        Disjoint ((Finset.univ : Finset (Fin n)).powersetCard s)
          ((Finset.univ : Finset (Fin n)).powersetCard s') := by
      intro s _ s' _ hss'
      rw [Finset.disjoint_left]
      intro S hS hS'
      rw [Finset.mem_powersetCard] at hS hS'
      exact hss' (by rw [← hS.2, hS'.2])
    rw [Finset.card_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hle := Fintype.card_le_of_injective Φ hinj
  rw [Fintype.card_prod, Fintype.card_fin, hcard_sub] at hle
  have hcod : Fintype.card (Fin n → Bool) = 2 ^ n := by
    simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hcod] at hle
  exact hle


theorem Conjectures.MolsTen.ConferenceMatrixEvenOrder : ∀ (n : ℕ) (C : Fin n → Fin n → ℤ), (∀ i : Fin n, C i i = 0) → (∀ i j : Fin n, i ≠ j → C i j = 1 ∨ C i j = -1) → (∀ i j : Fin n, i ≠ j → ∑ t : Fin n, C i t * C j t = 0) → (∃ i j : Fin n, i ≠ j) → Even n := by
  intro n C hdiag hoff horth ⟨i, j, hij⟩
  classical
  set S := (Finset.univ.erase i).erase j with hS
  have hprod : ∀ t ∈ S, C i t * C j t = 1 ∨ C i t * C j t = -1 := by
    intro t ht
    rw [hS, Finset.mem_erase, Finset.mem_erase] at ht
    have h1 := hoff i t (Ne.symm ht.2.1)
    have h2 := hoff j t (Ne.symm ht.1)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> norm_num
  have hsumS : ∑ t ∈ S, C i t * C j t = 0 := by
    have h := horth i j hij
    rw [← h]
    apply Finset.sum_subset
    · intro t ht
      rw [hS] at ht
      exact Finset.mem_univ t
    · intro t _ htS
      by_cases hti : t = i
      · rw [hti, hdiag i]; ring
      · by_cases htj : t = j
        · rw [htj, hdiag j]; ring
        · exfalso
          apply htS
          rw [hS, Finset.mem_erase, Finset.mem_erase]
          exact ⟨htj, hti, Finset.mem_univ t⟩
  set P := S.filter (fun t => C i t * C j t = 1) with hP
  have hsplit := Finset.sum_filter_add_sum_filter_not S
    (fun t => C i t * C j t = 1) (fun t => C i t * C j t)
  rw [hsumS] at hsplit
  have hPsum : ∑ t ∈ P, C i t * C j t = P.card := by
    rw [hP]
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) ?_]
    · simp
    · intro t ht
      rw [Finset.mem_filter] at ht
      exact ht.2
  have hQsum : ∑ t ∈ S.filter (fun t => ¬ C i t * C j t = 1), C i t * C j t
      = -((S.filter (fun t => ¬ C i t * C j t = 1)).card : ℤ) := by
    rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℤ)) ?_]
    · simp
    · intro t ht
      rw [Finset.mem_filter] at ht
      rcases hprod t ht.1 with h | h
      · exact absurd h ht.2
      · exact h
  rw [← hP] at hsplit
  rw [hPsum, hQsum] at hsplit
  have hPQ : P.card = (S.filter (fun t => ¬ C i t * C j t = 1)).card := by
    have h : (P.card : ℤ)
        = ((S.filter (fun t => ¬ C i t * C j t = 1)).card : ℤ) := by linarith
    exact_mod_cast h
  have hcardS : S.card + 2 = n := by
    rw [hS, Finset.card_erase_of_mem, Finset.card_erase_of_mem,
      Finset.card_univ, Fintype.card_fin]
    · have h2 : 2 ≤ n := by
        have hle := Finset.card_le_card (s := ({i, j} : Finset (Fin n)))
          (t := Finset.univ) (Finset.subset_univ _)
        rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin] at hle
        exact hle
      omega
    · exact Finset.mem_univ i
    · rw [Finset.mem_erase]
      exact ⟨Ne.symm hij, Finset.mem_univ j⟩
  have hPQsum : P.card + (S.filter (fun t => ¬ C i t * C j t = 1)).card = S.card := by
    rw [hP, Finset.card_filter_add_card_filter_not]
  exact ⟨P.card + 1, by omega⟩


theorem Conjectures.MolsTen.SteinerLambdaSFormula : ∀ (v k t s lam lams b : ℕ) (B : Fin b → Finset (Fin v)) (S : Finset (Fin v)), (∀ i : Fin b, (B i).card = k) → (∀ T : Finset (Fin v), T.card = t → (Finset.univ.filter (fun i => T ⊆ B i)).card = lam) → S.card = s → s ≤ t → (Finset.univ.filter (fun i => S ⊆ B i)).card = lams → lams * Nat.choose (k - s) (t - s) = lam * Nat.choose (v - s) (t - s) := by
  intro v k t s lam lams b B S hcard hlam hScard hst hlams
  classical
  -- Count of t-sets between S and a fixed superset U of size u
  have hbetween : ∀ U : Finset (Fin v), S ⊆ U →
      (Finset.univ.filter (fun T : Finset (Fin v) =>
        T.card = t ∧ S ⊆ T ∧ T ⊆ U)).card
        = Nat.choose (U.card - s) (t - s) := by
    intro U hSU
    have hbij : (Finset.univ.filter (fun T : Finset (Fin v) =>
          T.card = t ∧ S ⊆ T ∧ T ⊆ U)).card
        = ((U \ S).powersetCard (t - s)).card := by
      apply Finset.card_bij (fun T _ => T \ S)
      · intro T hT
        rw [Finset.mem_filter] at hT
        obtain ⟨_, hTcard, hST, hTU⟩ := hT
        rw [Finset.mem_powersetCard]
        constructor
        · intro x hx
          rw [Finset.mem_sdiff] at hx ⊢
          exact ⟨hTU hx.1, hx.2⟩
        · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hST, hTcard, hScard]
      · intro T₁ hT₁ T₂ hT₂ hEq
        rw [Finset.mem_filter] at hT₁ hT₂
        have h1 : S ∪ (T₁ \ S) = T₁ := Finset.union_sdiff_of_subset hT₁.2.2.1
        have h2 : S ∪ (T₂ \ S) = T₂ := Finset.union_sdiff_of_subset hT₂.2.2.1
        rw [← h1, ← h2, hEq]
      · intro W hW
        rw [Finset.mem_powersetCard] at hW
        refine ⟨S ∪ W, ?_, ?_⟩
        · rw [Finset.mem_filter]
          have hdisj : Disjoint S W := by
            rw [Finset.disjoint_left]
            intro x hxS hxW
            have hx := hW.1 hxW
            rw [Finset.mem_sdiff] at hx
            exact hx.2 hxS
          refine ⟨Finset.mem_univ _, ?_, Finset.subset_union_left, ?_⟩
          · rw [Finset.card_union_of_disjoint hdisj, hScard, hW.2]
            omega
          · apply Finset.union_subset hSU
            intro x hx
            have hx' := hW.1 hx
            rw [Finset.mem_sdiff] at hx'
            exact hx'.1
        · have hdisj : Disjoint S W := by
            rw [Finset.disjoint_left]
            intro x hxS hxW
            have hx := hW.1 hxW
            rw [Finset.mem_sdiff] at hx
            exact hx.2 hxS
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨h | h, hS⟩
            · exact absurd h hS
            · exact h
          · intro hxW
            refine ⟨Or.inr hxW, ?_⟩
            intro hxS
            exact Finset.disjoint_left.mp hdisj hxS hxW
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff,
      Finset.inter_eq_left.mpr hSU, hScard]
  -- Double count pairs (i, T) with S ⊆ T ⊆ B i, |T| = t, via indicators
  set F := Finset.univ.filter (fun T : Finset (Fin v) => T.card = t ∧ S ⊆ T) with hF
  have hFcard : F.card = Nat.choose (v - s) (t - s) := by
    have h := hbetween Finset.univ (Finset.subset_univ S)
    have heq : Finset.univ.filter (fun T : Finset (Fin v) =>
          T.card = t ∧ S ⊆ T ∧ T ⊆ Finset.univ) = F := by
      ext T
      simp [hF, and_assoc]
    rw [heq, Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hLHS : ∑ i : Fin b, ∑ T ∈ F, (if T ⊆ B i then 1 else 0)
      = lams * Nat.choose (k - s) (t - s) := by
    have hinner : ∀ i : Fin b,
        ∑ T ∈ F, (if T ⊆ B i then 1 else 0)
          = if S ⊆ B i then Nat.choose (k - s) (t - s) else 0 := by
      intro i
      rw [Finset.sum_boole]
      by_cases hSi : S ⊆ B i
      · rw [if_pos hSi]
        have heq : F.filter (fun T => T ⊆ B i)
            = Finset.univ.filter (fun T : Finset (Fin v) =>
                T.card = t ∧ S ⊆ T ∧ T ⊆ B i) := by
          ext T
          simp [hF, and_assoc]
        rw [heq, hbetween (B i) hSi, hcard i]
        exact Nat.cast_id _
      · rw [if_neg hSi]
        have hempty : F.filter (fun T => T ⊆ B i) = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro T hT
          rw [Finset.mem_filter] at hT
          rw [hF, Finset.mem_filter] at hT
          exact hSi (Finset.Subset.trans hT.1.2.2 hT.2)
        rw [hempty, Finset.card_empty]
        simp
    rw [Finset.sum_congr rfl (fun i _ => hinner i)]
    have hcong : ∀ i : Fin b,
        (if S ⊆ B i then Nat.choose (k - s) (t - s) else 0)
          = Nat.choose (k - s) (t - s) * (if S ⊆ B i then 1 else 0) := by
      intro i
      by_cases h : S ⊆ B i <;> simp [h]
    rw [Finset.sum_congr rfl (fun i _ => hcong i), ← Finset.mul_sum,
      Finset.sum_boole, hlams, Nat.cast_id]
    ring
  have hRHS : ∑ i : Fin b, ∑ T ∈ F, (if T ⊆ B i then 1 else 0)
      = lam * Nat.choose (v - s) (t - s) := by
    rw [Finset.sum_comm]
    have hinner : ∀ T ∈ F, ∑ i : Fin b, (if T ⊆ B i then 1 else 0) = lam := by
      intro T hT
      rw [hF, Finset.mem_filter] at hT
      rw [Finset.sum_boole, hlam T hT.2.1]
      exact Nat.cast_id _
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, hFcard, smul_eq_mul]
    ring
  rw [hLHS] at hRHS
  exact hRHS
