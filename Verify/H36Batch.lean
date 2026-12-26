import Mathlib

theorem Conjectures.MolsTen.OrthogonalArrayBushBound : ∀ (q k : ℕ) (α : Type) [Fintype α] [DecidableEq α], Fintype.card α = q → 2 ≤ q → 2 ≤ k → ∀ (f : Fin (q * q) → Fin k → α), (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → Function.Bijective (fun r => (f r j₁, f r j₂))) → k ≤ q + 1 := by
  intro q k α _ _ hcard hq hk f hpair
  classical
  obtain ⟨r₀⟩ : Nonempty (Fin (q * q)) := ⟨⟨0, by nlinarith⟩⟩
  have hfiber : ∀ j : Fin k,
      (Finset.univ.filter (fun r => f r j = f r₀ j)).card = q := by
    intro j
    obtain ⟨j', hj'⟩ : ∃ j' : Fin k, j' ≠ j := by
      by_cases hj0 : j = ⟨0, by omega⟩
      · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
        rw [hj0] at h
        exact absurd (congrArg Fin.val h) (by simp)
      · exact ⟨⟨0, by omega⟩, Ne.symm hj0⟩
    have hbij := hpair j j' (Ne.symm hj')
    set e := Equiv.ofBijective (fun r => (f r j, f r j')) hbij with he
    have hcard' : (Finset.univ.filter (fun r => f r j = f r₀ j)).card
        = (Finset.univ : Finset α).card := by
      apply Finset.card_nbij' (fun r => f r j') (fun b => e.symm (f r₀ j, b))
      · intro r _
        exact Finset.mem_univ _
      · intro b _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h := e.apply_symm_apply (f r₀ j, b)
        simp only [he, Equiv.ofBijective_apply] at h
        simpa using congrArg Prod.fst h
      · intro r hr
        have hr : f r j = f r₀ j := by simpa using hr
        apply e.injective
        simp only [he, Equiv.ofBijective_apply, Equiv.apply_symm_apply]
        exact Prod.ext hr.symm rfl
      · intro b _
        have h := e.apply_symm_apply (f r₀ j, b)
        simp only [he, Equiv.ofBijective_apply] at h
        simpa using congrArg Prod.snd h
    rw [hcard', Finset.card_univ, hcard]
  have hsum : ∑ j : Fin k,
      (Finset.univ.filter (fun r => r ≠ r₀ ∧ f r j = f r₀ j)).card
      = k * (q - 1) := by
    rw [Finset.sum_congr rfl (g := fun _ : Fin k => q - 1) ?_]
    · simp [Finset.sum_const, Finset.card_univ]
    · intro j _
      have heq : Finset.univ.filter (fun r => r ≠ r₀ ∧ f r j = f r₀ j)
          = (Finset.univ.filter (fun r => f r j = f r₀ j)).erase r₀ := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, and_comm]
      rw [heq, Finset.card_erase_of_mem (by simp), hfiber j]
  have hagree : ∀ r : Fin (q * q), r ≠ r₀ →
      (Finset.univ.filter (fun j => f r j = f r₀ j)).card ≤ 1 := by
    intro r hr
    rw [Finset.card_le_one]
    intro j₁ hj₁ j₂ hj₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    by_contra hne
    exact hr ((hpair j₁ j₂ hne).injective (Prod.ext hj₁ hj₂))
  have hupper : ∑ j : Fin k,
      (Finset.univ.filter (fun r => r ≠ r₀ ∧ f r j = f r₀ j)).card
      ≤ q * q - 1 := by
    have h1 : ∀ j : Fin k,
        (Finset.univ.filter (fun r => r ≠ r₀ ∧ f r j = f r₀ j)).card
        = ∑ r ∈ Finset.univ.erase r₀, (if f r j = f r₀ j then 1 else 0) := by
      intro j
      have hset : Finset.univ.filter (fun r => r ≠ r₀ ∧ f r j = f r₀ j)
          = (Finset.univ.erase r₀).filter (fun r => f r j = f r₀ j) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
          and_true]
        tauto
      rw [hset, Finset.card_filter]
    rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_comm]
    calc ∑ r ∈ Finset.univ.erase r₀, ∑ j : Fin k,
          (if f r j = f r₀ j then 1 else 0)
        = ∑ r ∈ Finset.univ.erase r₀,
          (Finset.univ.filter (fun j => f r j = f r₀ j)).card := by
          apply Finset.sum_congr rfl
          intro r _
          rw [Finset.card_filter]
      _ ≤ ∑ _r ∈ Finset.univ.erase r₀, 1 := by
          apply Finset.sum_le_sum
          intro r hr
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hr
          exact hagree r hr
      _ = q * q - 1 := by
          simp [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r₀),
            Finset.card_univ]
  rw [hsum] at hupper
  have hfactor : q * q - 1 = (q - 1) * (q + 1) := by
    cases q with
    | zero => omega
    | succ q =>
      have h : (q + 1) * (q + 1) = q * (q + 2) + 1 := by ring
      show (q + 1) * (q + 1) - 1 = q * (q + 2)
      omega
  rw [hfactor, Nat.mul_comm k (q - 1)] at hupper
  exact Nat.le_of_mul_le_mul_left hupper (by omega)

theorem Conjectures.MolsTen.TournamentKingVertex : ∀ (n : ℕ) (beats : Fin n → Fin n → Bool), 0 < n → (∀ a : Fin n, beats a a = false) → (∀ a b : Fin n, a ≠ b → beats a b = !beats b a) → ∃ v : Fin n, ∀ u : Fin n, u = v ∨ beats v u = true ∨ ∃ w : Fin n, beats v w = true ∧ beats w u = true := by
  intro n beats hn hirr hanti
  classical
  set d : Fin n → ℕ :=
    fun v => (Finset.univ.filter (fun u => beats v u = true)).card with hd
  obtain ⟨v, -, hvmax⟩ := Finset.exists_max_image Finset.univ d
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨v, fun u => ?_⟩
  by_cases huv : u = v
  · exact Or.inl huv
  by_cases hvu : beats v u = true
  · exact Or.inr (Or.inl hvu)
  right
  right
  by_contra hnone
  push_neg at hnone
  have huv' : beats u v = true := by
    have h := hanti v u (Ne.symm huv)
    cases hb : beats u v with
    | true => rfl
    | false =>
      rw [hb] at h
      simp only [Bool.not_false] at h
      exact absurd h hvu
  have hsub : Finset.univ.filter (fun w => beats v w = true)
      ⊆ Finset.univ.filter (fun w => beats u w = true) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    by_cases huw : beats u w = true
    · exact huw
    have hwu : beats w u = true := by
      have hwu' : w ≠ u := by
        rintro rfl
        exact hvu hw
      have h := hanti u w (Ne.symm hwu')
      cases hb : beats w u with
      | true => rfl
      | false =>
        rw [hb] at h
        simp only [Bool.not_false] at h
        exact absurd h huw
    exact absurd (hnone w hw) (by simp [hwu])
  have hssub : Finset.univ.filter (fun w => beats v w = true)
      ⊂ Finset.univ.filter (fun w => beats u w = true) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ?_⟩
    have hvmem : v ∈ Finset.univ.filter (fun w => beats u w = true) := by
      simp [huv']
    rw [← heq] at hvmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvmem
    rw [hirr v] at hvmem
    exact Bool.false_ne_true hvmem
  have hlt := Finset.card_lt_card hssub
  have hle := hvmax u (Finset.mem_univ u)
  simp only [hd] at hle
  omega

theorem Conjectures.MolsTen.RegularBipartitePerfectMatching : ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (adj : α → β → Bool) (d : ℕ), Fintype.card α = Fintype.card β → 0 < d → (∀ a : α, (Finset.univ.filter (fun b => adj a b = true)).card = d) → (∀ b : β, (Finset.univ.filter (fun a => adj a b = true)).card = d) → ∃ f : α → β, Function.Bijective f ∧ ∀ a : α, adj a (f a) = true := by
  intro α β _ _ _ _ adj d hcard hd hleft hright
  classical
  set t : α → Finset β := fun a => Finset.univ.filter (fun b => adj a b = true)
    with ht
  have hhall : ∀ s : Finset α, s.card ≤ (s.biUnion t).card := by
    intro s
    have hedge : s.card * d
        = ∑ b ∈ s.biUnion t,
          (s.filter (fun a => adj a b = true)).card := by
      have h1 : s.card * d = ∑ a ∈ s, (t a).card := by
        calc s.card * d = ∑ _a ∈ s, d := by
              simp [Finset.sum_const, Nat.mul_comm]
          _ = ∑ a ∈ s, (t a).card := by
              apply Finset.sum_congr rfl
              intro a _
              show d = (t a).card
              rw [ht]
              exact (hleft a).symm
      rw [h1]
      have h2 : ∀ a ∈ s, (t a).card
          = ∑ b ∈ s.biUnion t, (if adj a b = true then 1 else 0) := by
        intro a ha
        rw [← Finset.card_filter]
        congr 1
        ext b
        simp only [ht, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion]
        constructor
        · intro hb
          exact ⟨⟨a, ha, by simp [ht, hb]⟩, hb⟩
        · rintro ⟨-, hb⟩
          exact hb
      rw [Finset.sum_congr rfl h2, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.card_filter]
    have hbound : ∑ b ∈ s.biUnion t,
          (s.filter (fun a => adj a b = true)).card
        ≤ (s.biUnion t).card * d := by
      calc ∑ b ∈ s.biUnion t, (s.filter (fun a => adj a b = true)).card
          ≤ ∑ _b ∈ s.biUnion t, d := by
            apply Finset.sum_le_sum
            intro b _
            calc (s.filter (fun a => adj a b = true)).card
                ≤ (Finset.univ.filter (fun a => adj a b = true)).card :=
                  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ s))
              _ = d := hright b
        _ = (s.biUnion t).card * d := by
            simp [Finset.sum_const]
    rw [← hedge] at hbound
    exact Nat.le_of_mul_le_mul_right hbound hd
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
  refine ⟨f, ?_, fun a => ?_⟩
  · exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩
  · have h := hf_mem a
    simp only [ht, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h

theorem Conjectures.MolsTen.WelchFrameBound : ∀ (n m : ℕ) (x : Fin m → Fin n → ℝ), (∀ i : Fin m, ∑ t : Fin n, x i t ^ 2 = 1) → (m : ℝ) ^ 2 / (n : ℝ) ≤ ∑ i : Fin m, ∑ j : Fin m, (∑ t : Fin n, x i t * x j t) ^ 2 := by
  intro n m x hx
  classical
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.cast_zero, div_zero]
    exact Finset.sum_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  set A : Fin n → Fin n → ℝ := fun t s => ∑ i : Fin m, x i t * x i s with hA
  have hRHS : ∑ i : Fin m, ∑ j : Fin m, (∑ t : Fin n, x i t * x j t) ^ 2
      = ∑ t : Fin n, ∑ s : Fin n, A t s ^ 2 := by
    have step1 : ∀ i j : Fin m, (∑ t : Fin n, x i t * x j t) ^ 2
        = ∑ t : Fin n, ∑ s : Fin n,
          (x i t * x i s) * (x j t * x j s) := by
      intro i j
      rw [sq, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro s _
      ring
    rw [Finset.sum_congr rfl (fun i _ =>
      Finset.sum_congr rfl (fun j _ => step1 i j))]
    calc ∑ i : Fin m, ∑ j : Fin m, ∑ t : Fin n, ∑ s : Fin n,
          (x i t * x i s) * (x j t * x j s)
        = ∑ i : Fin m, ∑ t : Fin n, ∑ j : Fin m, ∑ s : Fin n,
          (x i t * x i s) * (x j t * x j s) := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
      _ = ∑ t : Fin n, ∑ i : Fin m, ∑ j : Fin m, ∑ s : Fin n,
          (x i t * x i s) * (x j t * x j s) := Finset.sum_comm
      _ = ∑ t : Fin n, ∑ i : Fin m, ∑ s : Fin n, ∑ j : Fin m,
          (x i t * x i s) * (x j t * x j s) := by
          apply Finset.sum_congr rfl
          intro t _
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
      _ = ∑ t : Fin n, ∑ s : Fin n, ∑ i : Fin m, ∑ j : Fin m,
          (x i t * x i s) * (x j t * x j s) := by
          apply Finset.sum_congr rfl
          intro t _
          exact Finset.sum_comm
      _ = ∑ t : Fin n, ∑ s : Fin n, A t s ^ 2 := by
          apply Finset.sum_congr rfl
          intro t _
          apply Finset.sum_congr rfl
          intro s _
          rw [sq, hA, Finset.sum_mul_sum]
  have hdiag : ∑ t : Fin n, A t t ^ 2
      ≤ ∑ t : Fin n, ∑ s : Fin n, A t s ^ 2 := by
    apply Finset.sum_le_sum
    intro t _
    exact Finset.single_le_sum (fun s _ => sq_nonneg (A t s))
      (Finset.mem_univ t)
  have htrace : ∑ t : Fin n, A t t = m := by
    rw [Finset.sum_comm]
    simp only [hA, ← sq]
    rw [Finset.sum_congr rfl (fun i _ => hx i)]
    simp
  have hcauchy : (m : ℝ) ^ 2 ≤ n * ∑ t : Fin n, A t t ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin n => (1 : ℝ)) (fun t => A t t)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    rw [htrace] at h
    exact h
  rw [hRHS]
  have hle : (m : ℝ) ^ 2 / n ≤ ∑ t : Fin n, A t t ^ 2 := by
    rw [div_le_iff₀ hn']
    calc (m : ℝ) ^ 2 ≤ n * ∑ t : Fin n, A t t ^ 2 := hcauchy
      _ = (∑ t : Fin n, A t t ^ 2) * n := by ring
  exact le_trans hle hdiag

theorem Conjectures.MolsTen.SumFreeIntervalBound : ∀ (n : ℕ) (A : Finset ℕ), (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) → (∀ a ∈ A, ∀ b ∈ A, a + b ∉ A) → 2 * A.card ≤ n + 1 := by
  intro n A hA hfree
  classical
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  set m := A.max' hne with hm
  have hmA : m ∈ A := A.max'_mem hne
  have hmle : m ≤ n := (hA m hmA).2
  set B := A.image (fun a => m - a) with hB
  have hBcard : B.card = A.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    simp only [] at hab
    have ha' : a ≤ m := A.le_max' a ha
    have hb' : b ≤ m := A.le_max' b hb
    omega
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [hB, Finset.mem_image] at hxB
    obtain ⟨a, haA, hax⟩ := hxB
    have hsum : x + a = m := by
      have ha' : a ≤ m := A.le_max' a haA
      omega
    exact hfree x hxA a haA (hsum.symm ▸ hmA)
  have hsub : A ∪ B ⊆ Finset.Icc 0 n := by
    intro x hx
    simp only [Finset.mem_union] at hx
    simp only [Finset.mem_Icc, Nat.zero_le, true_and]
    rcases hx with hxA | hxB
    · exact (hA x hxA).2
    · simp only [hB, Finset.mem_image] at hxB
      obtain ⟨a, _, rfl⟩ := hxB
      omega
  calc 2 * A.card = A.card + B.card := by rw [hBcard]; omega
    _ = (A ∪ B).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (Finset.Icc 0 n).card := Finset.card_le_card hsub
    _ = n + 1 := by simp [Nat.card_Icc]

theorem Conjectures.MolsTen.EquiangularLinesAbsoluteBound : ∀ (n m : ℕ) (x : Fin m → Fin n → ℝ) (α : ℝ), 0 ≤ α → α < 1 → (∀ i : Fin m, ∑ t : Fin n, x i t ^ 2 = 1) → (∀ i j : Fin m, i ≠ j → |∑ t : Fin n, x i t * x j t| = α) → m ≤ n * n := by
  intro n m x α hα0 hα1 hx hpair
  classical
  set M : Fin m → Fin n → Fin n → ℝ := fun i t s => x i t * x i s with hM
  have hinner_sq : ∀ i j : Fin m,
      (∑ t : Fin n, x i t * x j t) ^ 2 = if i = j then 1 else α ^ 2 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [if_pos rfl]
      have h : ∑ t : Fin n, x i t * x i t = 1 := by
        rw [Finset.sum_congr rfl (g := fun t => x i t ^ 2)
          (fun t _ => by ring)]
        exact hx i
      rw [h]
      norm_num
    · simp only [if_neg hij]
      rw [← sq_abs, hpair i j hij]
  have hli : LinearIndependent ℝ M := by
    rw [linearIndependent_iff']
    intro s g hg j hj
    set G := ∑ i ∈ s, g i with hG
    have heq : ∀ j ∈ s, (1 - α ^ 2) * g j + α ^ 2 * G = 0 := by
      intro j hj
      have h0 : ∑ t : Fin n, ∑ u : Fin n,
          (x j t * x j u) * (∑ i ∈ s, g i * (x i t * x i u)) = 0 := by
        have hpoint : ∀ t u : Fin n,
            ∑ i ∈ s, g i * (x i t * x i u) = 0 := by
          intro t u
          have h := congrFun (congrFun hg t) u
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hM,
            Pi.zero_apply] at h
          exact h
        simp [hpoint]
      have h1 : ∑ i ∈ s, g i * (∑ t : Fin n, x j t * x i t) ^ 2 = 0 := by
        have step : ∑ t : Fin n, ∑ u : Fin n,
              (x j t * x j u) * (∑ i ∈ s, g i * (x i t * x i u))
            = ∑ i ∈ s, g i * (∑ t : Fin n, x j t * x i t) ^ 2 := by
          rw [Finset.sum_congr rfl (g := fun t => ∑ u : Fin n,
            ∑ i ∈ s, (x j t * x j u) * (g i * (x i t * x i u)))
            (fun t _ => Finset.sum_congr rfl
              (fun u _ => Finset.mul_sum s _ _))]
          calc ∑ t : Fin n, ∑ u : Fin n, ∑ i ∈ s,
                (x j t * x j u) * (g i * (x i t * x i u))
              = ∑ t : Fin n, ∑ i ∈ s, ∑ u : Fin n,
                (x j t * x j u) * (g i * (x i t * x i u)) := by
                apply Finset.sum_congr rfl
                intro t _
                exact Finset.sum_comm
            _ = ∑ i ∈ s, ∑ t : Fin n, ∑ u : Fin n,
                (x j t * x j u) * (g i * (x i t * x i u)) :=
                Finset.sum_comm
            _ = ∑ i ∈ s, g i * (∑ t : Fin n, x j t * x i t) ^ 2 := by
                apply Finset.sum_congr rfl
                intro i _
                rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro t _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro u _
                ring
        rw [step] at h0
        exact h0
      have h2 : ∑ i ∈ s, g i * (if j = i then 1 else α ^ 2) = 0 := by
        rw [← h1]
        apply Finset.sum_congr rfl
        intro i _
        rw [hinner_sq j i]
      have h3 : (∑ i ∈ s, g i * (if j = i then 1 else α ^ 2))
          = g j + α ^ 2 * (G - g j) := by
        have hsplit : g j + ∑ i ∈ s.erase j,
              g i * (if j = i then (1 : ℝ) else α ^ 2)
            = ∑ i ∈ s, g i * (if j = i then (1 : ℝ) else α ^ 2) := by
          have h := Finset.add_sum_erase s
            (fun i => g i * (if j = i then (1 : ℝ) else α ^ 2)) hj
          simpa using h
        have hdiff : ∑ i ∈ s.erase j, g i * (if j = i then (1 : ℝ) else α ^ 2)
            = α ^ 2 * ∑ i ∈ s.erase j, g i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          simp only [Finset.mem_erase] at hi
          rw [if_neg (Ne.symm hi.1)]
          ring
        have hG' : G = g j + ∑ i ∈ s.erase j, g i := by
          rw [hG]
          exact (Finset.add_sum_erase s g hj).symm
        calc (∑ i ∈ s, g i * (if j = i then (1 : ℝ) else α ^ 2))
            = g j + ∑ i ∈ s.erase j,
              g i * (if j = i then (1 : ℝ) else α ^ 2) := hsplit.symm
          _ = g j + α ^ 2 * (G - g j) := by
              rw [hdiff, hG']
              ring
      rw [h3] at h2
      linarith [h2]
    have hG0 : G = 0 := by
      have hsum : ∑ j ∈ s, ((1 - α ^ 2) * g j + α ^ 2 * G) = 0 := by
        rw [Finset.sum_congr rfl heq]
        simp
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul] at hsum
      have hcard : 1 ≤ s.card := Finset.card_pos.mpr ⟨j, hj⟩
      have hcoeff : (1 - α ^ 2) + s.card * α ^ 2 ≠ 0 := by
        have hαsq : α ^ 2 < 1 := by nlinarith [hα0, hα1]
        have hcard' : (1 : ℝ) ≤ s.card := by exact_mod_cast hcard
        have hnn : (0 : ℝ) ≤ α ^ 2 := sq_nonneg α
        nlinarith [mul_le_mul_of_nonneg_right hcard' hnn]
      have : ((1 - α ^ 2) + s.card * α ^ 2) * G = 0 := by
        rw [hG] at hsum ⊢
        linarith [hsum]
      exact (mul_eq_zero.mp this).resolve_left hcoeff
    have hj0 := heq j hj
    simp [hG0] at hj0
    have hαsq : α ^ 2 < 1 := by nlinarith [hα0, hα1]
    exact hj0.resolve_left (by linarith [hαsq])
  have hle := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hle
  refine le_trans hle ?_
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
    Finset.card_univ, Nat.mul_comm]

theorem Conjectures.MolsTen.VanDerWaerdenTwoThreeExact : (∀ c : Fin 9 → Bool, ∃ a d : Fin 9, 0 < d.val ∧ a.val + 2 * d.val < 9 ∧ c a = c ⟨(a.val + d.val) % 9, Nat.mod_lt _ (by norm_num)⟩ ∧ c a = c ⟨(a.val + 2 * d.val) % 9, Nat.mod_lt _ (by norm_num)⟩) ∧ (∃ c : Fin 8 → Bool, ∀ a d : Fin 8, 0 < d.val → a.val + 2 * d.val < 8 → ¬ (c a = c ⟨(a.val + d.val) % 8, Nat.mod_lt _ (by norm_num)⟩ ∧ c a = c ⟨(a.val + 2 * d.val) % 8, Nat.mod_lt _ (by norm_num)⟩)) := by
  constructor
  have key_false_false_false : ∀ t : Fin 6 → Bool, ∃ a d : Fin 9, 0 < d.val ∧ a.val + 2 * d.val < 9 ∧ (fun i : Fin 9 => if i.val = 0 then false else if i.val = 1 then false else if i.val = 2 then false else t ⟨i.val - 3, by omega⟩) a = (fun i : Fin 9 => if i.val = 0 then false else if i.val = 1 then false else if i.val = 2 then false else t ⟨i.val - 3, by omega⟩) ⟨(a.val + d.val) % 9, Nat.mod_lt _ (by norm_num)⟩ ∧ (fun i : Fin 9 => if i.val = 0 then false else if i.val = 1 then false else if i.val = 2 then false else t ⟨i.val - 3, by omega⟩) a = (fun i : Fin 9 => if i.val = 0 then false else if i.val = 1 then false else if i.val = 2 then false else t ⟨i.val - 3, by omega⟩) ⟨(a.val + 2 * d.val) % 9, Nat.mod_lt _ (by norm_num)⟩ := by decide
  have key_false_false_true : ∀ t : Fin 6 → Bool, ∃ a d : Fin 9, 0 < d.val ∧ a.val + 2 * d.val < 9 ∧ (fun i : Fin 9 => if i.val = 0 then false else if i.val = 1 then false else if i.val = 2 then true else t ⟨i.val - 3, by omega⟩) a = (fun i : Fin 9 => if i.val = 0 then false else if i.val = 1 then false else if i.val = 2 then true else t ⟨i.val - 3, by omega⟩) ⟨(a.val + d.val) % 9, Nat.mod_lt _ (by norm_num)⟩ ∧ (fun i : Fin 9 => if i.val = 0 then false else if i.val = 1 then false else if i.val = 2 then true else t ⟨i.val - 3, by omega⟩) a = (fun i : Fin 9 => if i.val = 0 then false else if i.val = 1 then false else if i.val = 2 then true else t ⟨i.val - 3, by omega⟩) ⟨(a.val + 2 * d.val) % 9, Nat.mod_lt _ (by norm_num)⟩ := by decide
  have key_false_true_false : ∀ t : Fin 6 → Bool, ∃ a d : Fin 9, 0 < d.val ∧ a.val + 2 * d.val < 9 ∧ (fun i : Fin 9 => if i.val = 0 then false else if i.val = 1 then true else if i.val = 2 then false else t ⟨i.val - 3, by omega⟩) a = (fun i : Fin 9 => if i.val = 0 then false else if i.val = 1 then true else if i.val = 2 then false else t ⟨i.val - 3, by omega⟩) ⟨(a.val + d.val) % 9, Nat.mod_lt _ (by norm_num)⟩ ∧ (fun i : Fin 9 => if i.val = 0 then false else if i.val = 1 then true else if i.val = 2 then false else t ⟨i.val - 3, by omega⟩) a = (fun i : Fin 9 => if i.val = 0 then false else if i.val = 1 then true else if i.val = 2 then false else t ⟨i.val - 3, by omega⟩) ⟨(a.val + 2 * d.val) % 9, Nat.mod_lt _ (by norm_num)⟩ := by decide
  have key_false_true_true : ∀ t : Fin 6 → Bool, ∃ a d : Fin 9, 0 < d.val ∧ a.val + 2 * d.val < 9 ∧ (fun i : Fin 9 => if i.val = 0 then false else if i.val = 1 then true else if i.val = 2 then true else t ⟨i.val - 3, by omega⟩) a = (fun i : Fin 9 => if i.val = 0 then false else if i.val = 1 then true else if i.val = 2 then true else t ⟨i.val - 3, by omega⟩) ⟨(a.val + d.val) % 9, Nat.mod_lt _ (by norm_num)⟩ ∧ (fun i : Fin 9 => if i.val = 0 then false else if i.val = 1 then true else if i.val = 2 then true else t ⟨i.val - 3, by omega⟩) a = (fun i : Fin 9 => if i.val = 0 then false else if i.val = 1 then true else if i.val = 2 then true else t ⟨i.val - 3, by omega⟩) ⟨(a.val + 2 * d.val) % 9, Nat.mod_lt _ (by norm_num)⟩ := by decide
  have key_true_false_false : ∀ t : Fin 6 → Bool, ∃ a d : Fin 9, 0 < d.val ∧ a.val + 2 * d.val < 9 ∧ (fun i : Fin 9 => if i.val = 0 then true else if i.val = 1 then false else if i.val = 2 then false else t ⟨i.val - 3, by omega⟩) a = (fun i : Fin 9 => if i.val = 0 then true else if i.val = 1 then false else if i.val = 2 then false else t ⟨i.val - 3, by omega⟩) ⟨(a.val + d.val) % 9, Nat.mod_lt _ (by norm_num)⟩ ∧ (fun i : Fin 9 => if i.val = 0 then true else if i.val = 1 then false else if i.val = 2 then false else t ⟨i.val - 3, by omega⟩) a = (fun i : Fin 9 => if i.val = 0 then true else if i.val = 1 then false else if i.val = 2 then false else t ⟨i.val - 3, by omega⟩) ⟨(a.val + 2 * d.val) % 9, Nat.mod_lt _ (by norm_num)⟩ := by decide
  have key_true_false_true : ∀ t : Fin 6 → Bool, ∃ a d : Fin 9, 0 < d.val ∧ a.val + 2 * d.val < 9 ∧ (fun i : Fin 9 => if i.val = 0 then true else if i.val = 1 then false else if i.val = 2 then true else t ⟨i.val - 3, by omega⟩) a = (fun i : Fin 9 => if i.val = 0 then true else if i.val = 1 then false else if i.val = 2 then true else t ⟨i.val - 3, by omega⟩) ⟨(a.val + d.val) % 9, Nat.mod_lt _ (by norm_num)⟩ ∧ (fun i : Fin 9 => if i.val = 0 then true else if i.val = 1 then false else if i.val = 2 then true else t ⟨i.val - 3, by omega⟩) a = (fun i : Fin 9 => if i.val = 0 then true else if i.val = 1 then false else if i.val = 2 then true else t ⟨i.val - 3, by omega⟩) ⟨(a.val + 2 * d.val) % 9, Nat.mod_lt _ (by norm_num)⟩ := by decide
  have key_true_true_false : ∀ t : Fin 6 → Bool, ∃ a d : Fin 9, 0 < d.val ∧ a.val + 2 * d.val < 9 ∧ (fun i : Fin 9 => if i.val = 0 then true else if i.val = 1 then true else if i.val = 2 then false else t ⟨i.val - 3, by omega⟩) a = (fun i : Fin 9 => if i.val = 0 then true else if i.val = 1 then true else if i.val = 2 then false else t ⟨i.val - 3, by omega⟩) ⟨(a.val + d.val) % 9, Nat.mod_lt _ (by norm_num)⟩ ∧ (fun i : Fin 9 => if i.val = 0 then true else if i.val = 1 then true else if i.val = 2 then false else t ⟨i.val - 3, by omega⟩) a = (fun i : Fin 9 => if i.val = 0 then true else if i.val = 1 then true else if i.val = 2 then false else t ⟨i.val - 3, by omega⟩) ⟨(a.val + 2 * d.val) % 9, Nat.mod_lt _ (by norm_num)⟩ := by decide
  have key_true_true_true : ∀ t : Fin 6 → Bool, ∃ a d : Fin 9, 0 < d.val ∧ a.val + 2 * d.val < 9 ∧ (fun i : Fin 9 => if i.val = 0 then true else if i.val = 1 then true else if i.val = 2 then true else t ⟨i.val - 3, by omega⟩) a = (fun i : Fin 9 => if i.val = 0 then true else if i.val = 1 then true else if i.val = 2 then true else t ⟨i.val - 3, by omega⟩) ⟨(a.val + d.val) % 9, Nat.mod_lt _ (by norm_num)⟩ ∧ (fun i : Fin 9 => if i.val = 0 then true else if i.val = 1 then true else if i.val = 2 then true else t ⟨i.val - 3, by omega⟩) a = (fun i : Fin 9 => if i.val = 0 then true else if i.val = 1 then true else if i.val = 2 then true else t ⟨i.val - 3, by omega⟩) ⟨(a.val + 2 * d.val) % 9, Nat.mod_lt _ (by norm_num)⟩ := by decide
  · intro c
    have hrep : c = fun i : Fin 9 => if i.val = 0 then c 0 else if i.val = 1 then c 1 else if i.val = 2 then c 2 else (fun j : Fin 6 => c ⟨j.val + 3, by omega⟩) ⟨i.val - 3, by omega⟩ := by
      funext i
      fin_cases i <;> simp
    rw [hrep]
    cases h0 : c 0 <;> cases h1 : c 1 <;> cases h2 : c 2
    · exact key_false_false_false (fun j : Fin 6 => c ⟨j.val + 3, by omega⟩)
    · exact key_false_false_true (fun j : Fin 6 => c ⟨j.val + 3, by omega⟩)
    · exact key_false_true_false (fun j : Fin 6 => c ⟨j.val + 3, by omega⟩)
    · exact key_false_true_true (fun j : Fin 6 => c ⟨j.val + 3, by omega⟩)
    · exact key_true_false_false (fun j : Fin 6 => c ⟨j.val + 3, by omega⟩)
    · exact key_true_false_true (fun j : Fin 6 => c ⟨j.val + 3, by omega⟩)
    · exact key_true_true_false (fun j : Fin 6 => c ⟨j.val + 3, by omega⟩)
    · exact key_true_true_true (fun j : Fin 6 => c ⟨j.val + 3, by omega⟩)
  · exact ⟨fun i => decide (2 ≤ i.val % 4), by decide⟩

theorem Conjectures.MolsTen.SchurNumberTwoExact : (∀ c : Fin 5 → Bool, ∃ x y : Fin 5, (x.val + 1) + (y.val + 1) ≤ 5 ∧ c x = c y ∧ c x = c ⟨(x.val + y.val + 1) % 5, Nat.mod_lt _ (by norm_num)⟩) ∧ (∃ c : Fin 4 → Bool, ∀ x y : Fin 4, (x.val + 1) + (y.val + 1) ≤ 4 → ¬ (c x = c y ∧ c x = c ⟨(x.val + y.val + 1) % 4, Nat.mod_lt _ (by norm_num)⟩)) := by
  decide
