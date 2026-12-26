import Mathlib


theorem Conjectures.MolsTen.LeCamTwoPointBound : ∀ (n : ℕ) (p q φ : Fin n → ℝ), (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) → ∑ i, p i = 1 → ∑ i, q i = 1 → (∀ i, 0 ≤ φ i ∧ φ i ≤ 1) → 1 - (∑ i, |p i - q i|) / 2 ≤ ∑ i, (p i * φ i + q i * (1 - φ i)) := by
  intro n p q φ hp hq hpsum hqsum hφ
  have hpoint : ∀ i, (p i + q i - |p i - q i|) / 2 ≤ p i * φ i + q i * (1 - φ i) := by
    intro i
    rcases le_total (p i) (q i) with h | h
    · rw [abs_of_nonpos (by linarith : p i - q i ≤ 0)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hφ i).2)]
    · rw [abs_of_nonneg (by linarith : 0 ≤ p i - q i)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (hφ i).1]
  have hsum : ∑ i, (p i + q i - |p i - q i|) / 2 = 1 - (∑ i, |p i - q i|) / 2 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, hpsum, hqsum]
    ring
  rw [← hsum]
  exact Finset.sum_le_sum fun i _ => hpoint i


theorem Conjectures.MolsTen.ChebyshevSumInequality : ∀ (n : ℕ) (a b : Fin n → ℝ), Monotone a → Monotone b → (∑ i, a i) * (∑ i, b i) ≤ n * ∑ i, a i * b i := by
  intro n a b ha hb
  have hnonneg : 0 ≤ ∑ i, ∑ j, (a i - a j) * (b i - b j) := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    rcases le_total i j with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [ha h]) (by linarith [hb h])
    · exact mul_nonneg (by linarith [ha h]) (by linarith [hb h])
  have hident : ∑ i, ∑ j, (a i - a j) * (b i - b j)
      = 2 * ((n : ℝ) * ∑ i, a i * b i - (∑ i, a i) * (∑ i, b i)) := by
    have hinner : ∀ i, ∑ j, (a i - a j) * (b i - b j)
        = (n : ℝ) * (a i * b i) - a i * (∑ j, b j) - b i * (∑ j, a j)
          + ∑ j, a j * b j := by
      intro i
      simp only [mul_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hinner i)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [hident] at hnonneg
  linarith


theorem Conjectures.MolsTen.PaleyZygmundInequality : ∀ (n : ℕ) (p x : Fin n → ℝ) (θ : ℝ), 0 ≤ θ → θ < 1 → (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ x i) → ∑ i, p i = 1 → ((1 - θ) * ∑ i, p i * x i) ^ 2 ≤ (∑ i ∈ Finset.univ.filter (fun i => θ * ∑ j, p j * x j < x i), p i) * ∑ i, p i * x i ^ 2 := by
  intro n p x θ hθ0 hθ1 hp hx hpsum
  set μ := ∑ i, p i * x i with hμdef
  set S := Finset.univ.filter (fun i => θ * μ < x i) with hSdef
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hx i)
  have htail : (1 - θ) * μ ≤ ∑ i ∈ S, p i * x i := by
    have hsplit : μ = (∑ i ∈ S, p i * x i) + ∑ i ∈ Sᶜ, p i * x i := by
      rw [hμdef, ← Finset.sum_add_sum_compl S (fun i => p i * x i)]
    clear_value μ
    have hcompl : ∑ i ∈ Sᶜ, p i * x i ≤ θ * μ := by
      calc ∑ i ∈ Sᶜ, p i * x i ≤ ∑ i ∈ Sᶜ, p i * (θ * μ) := by
            apply Finset.sum_le_sum
            intro i hi
            have hiS : i ∉ S := Finset.mem_compl.mp hi
            have hxi : x i ≤ θ * μ := by
              by_contra hcon
              push_neg at hcon
              exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcon⟩)
            exact mul_le_mul_of_nonneg_left hxi (hp i)
        _ = (θ * μ) * ∑ i ∈ Sᶜ, p i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ θ * μ := by
            have hle : ∑ i ∈ Sᶜ, p i ≤ 1 := by
              rw [← hpsum]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun i _ _ => hp i
            nlinarith [mul_nonneg hθ0 hμ, hle,
              mul_le_mul_of_nonneg_left hle (mul_nonneg hθ0 hμ)]
    linarith [hsplit ▸ hcompl]
  have hcs : (∑ i ∈ S, p i * x i) ^ 2 ≤ (∑ i ∈ S, p i) * ∑ i ∈ S, p i * x i ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (p i))
      (fun i => Real.sqrt (p i) * x i)
    have e1 : ∀ i, Real.sqrt (p i) * (Real.sqrt (p i) * x i) = p i * x i := by
      intro i
      rw [← mul_assoc, Real.mul_self_sqrt (hp i)]
    have e2 : ∀ i, (Real.sqrt (p i)) ^ 2 = p i := fun i => Real.sq_sqrt (hp i)
    have e3 : ∀ i, (Real.sqrt (p i) * x i) ^ 2 = p i * x i ^ 2 := by
      intro i
      rw [mul_pow, Real.sq_sqrt (hp i)]
    simpa only [e1, e2, e3] using h
  have hsub : ∑ i ∈ S, p i * x i ^ 2 ≤ ∑ i, p i * x i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ => mul_nonneg (hp i) (sq_nonneg (x i))
  have hP : 0 ≤ ∑ i ∈ S, p i := Finset.sum_nonneg fun i _ => hp i
  have hsq : ((1 - θ) * μ) ^ 2 ≤ (∑ i ∈ S, p i * x i) ^ 2 := by
    apply pow_le_pow_left₀ _ htail
    exact mul_nonneg (by linarith) hμ
  calc ((1 - θ) * μ) ^ 2 ≤ (∑ i ∈ S, p i) * ∑ i ∈ S, p i * x i ^ 2 :=
        le_trans hsq hcs
    _ ≤ (∑ i ∈ S, p i) * ∑ i, p i * x i ^ 2 :=
        mul_le_mul_of_nonneg_left hsub hP


theorem Conjectures.MolsTen.MarkovKernelTvContraction : ∀ (m n : ℕ) (p q : Fin m → ℝ) (K : Fin m → Fin n → ℝ), (∀ i j, 0 ≤ K i j) → (∀ i, ∑ j, K i j = 1) → ∑ j, |∑ i, (p i - q i) * K i j| ≤ ∑ i, |p i - q i| := by
  intro m n p q K hK hrow
  calc ∑ j, |∑ i, (p i - q i) * K i j|
      ≤ ∑ j, ∑ i, |p i - q i| * K i j := by
        apply Finset.sum_le_sum
        intro j _
        calc |∑ i, (p i - q i) * K i j| ≤ ∑ i, |(p i - q i) * K i j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i, |p i - q i| * K i j := by
              apply Finset.sum_congr rfl
              intro i _
              rw [abs_mul, abs_of_nonneg (hK i j)]
    _ = ∑ i, |p i - q i| := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.mul_sum, hrow i, mul_one]


theorem Conjectures.MolsTen.MaxCutLocalOptimumHalf : ∀ (n : ℕ) (w : Fin n → Fin n → ℝ) (s : Fin n → ℝ), (∀ i j, 0 ≤ w i j) → (∀ i, s i ^ 2 = 1) → (∀ i, s i * (∑ j, w i j * s j) ≤ 0) → ∑ i, ∑ j, w i j ≤ ∑ i, ∑ j, w i j * (1 - s i * s j) := by
  intro n w s hw hs hloc
  have hsum : ∑ i, ∑ j, w i j * (s i * s j) ≤ 0 := by
    have h : ∑ i, s i * (∑ j, w i j * s j) ≤ 0 := Finset.sum_nonpos fun i _ => hloc i
    have heq : ∑ i, s i * (∑ j, w i j * s j) = ∑ i, ∑ j, w i j * (s i * s j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rwa [heq] at h
  have hexpand : ∑ i, ∑ j, w i j * (1 - s i * s j)
      = (∑ i, ∑ j, w i j) - ∑ i, ∑ j, w i j * (s i * s j) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hexpand]
  linarith


theorem Conjectures.MolsTen.LawvereFixedPointTheorem : ∀ (α β : Type) (f : α → α → β), Function.Surjective f → ∀ g : β → β, ∃ b, g b = b := by
  intro α β f hf g
  obtain ⟨a, ha⟩ := hf (fun x => g (f x x))
  exact ⟨f a a, (congrFun ha a).symm⟩


theorem Conjectures.MolsTen.SmithRulePairwiseOptimality : ∀ p₁ p₂ w₁ w₂ : ℝ, 0 < w₁ → 0 < w₂ → 0 ≤ p₁ → 0 ≤ p₂ → p₁ / w₁ ≤ p₂ / w₂ → w₁ * p₁ + w₂ * (p₁ + p₂) ≤ w₂ * p₂ + w₁ * (p₂ + p₁) := by
  intro p₁ p₂ w₁ w₂ hw₁ hw₂ hp₁ hp₂ hratio
  have h1 : p₁ ≤ p₂ / w₂ * w₁ := (div_le_iff₀ hw₁).mp hratio
  rw [div_mul_eq_mul_div] at h1
  have h : p₁ * w₂ ≤ p₂ * w₁ := (le_div_iff₀ hw₂).mp h1
  nlinarith [h]


theorem Conjectures.MolsTen.ReedSolomonAgreementBound : ∀ (F : Type) [Field F] (p q : Polynomial F) (S : Finset F) (k : ℕ), p.natDegree < k → q.natDegree < k → k ≤ S.card → (∀ x ∈ S, p.eval x = q.eval x) → p = q := by
  intro F _ p q S k hp hq hkS hagree
  by_contra hne
  have hsub : S.val ⊆ (p - q).roots := by
    intro x hx
    have hxS : x ∈ S := hx
    have hroot : (p - q).IsRoot x := by
      rw [Polynomial.IsRoot, Polynomial.eval_sub, hagree x hxS, sub_self]
    exact (Polynomial.mem_roots (sub_ne_zero.mpr hne)).mpr hroot
  have hcard : S.card ≤ (p - q).natDegree :=
    Polynomial.card_le_degree_of_subset_roots hsub
  have hdeg : (p - q).natDegree ≤ max p.natDegree q.natDegree :=
    Polynomial.natDegree_sub_le p q
  have hmax : max p.natDegree q.natDegree < k := max_lt hp hq
  omega


theorem Conjectures.MolsTen.GreedyApproximationRecurrenceBound : ∀ (K : ℕ) (F : ℕ → ℝ) (OPT : ℝ), 0 < K → F 0 = 0 → (∀ k < K, (OPT - F k) / K ≤ F (k + 1) - F k) → (1 - (1 - 1 / (K : ℝ)) ^ K) * OPT ≤ F K := by
  intro K F OPT hK hF0 hstep
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hfactor : 0 ≤ 1 - 1 / (K : ℝ) := by
    rw [sub_nonneg, div_le_one (by positivity : (0 : ℝ) < K)]
    exact hK1
  have key : ∀ k ≤ K, OPT - F k ≤ (1 - 1 / (K : ℝ)) ^ k * OPT := by
    intro k
    induction k with
    | zero => intro _; simp [hF0]
    | succ k ih =>
      intro hk
      have hkK : k < K := by omega
      have ih' := ih (by omega)
      have h1 : OPT - F (k + 1) ≤ (1 - 1 / (K : ℝ)) * (OPT - F k) := by
        have hs := hstep k hkK
        have hKne : (K : ℝ) ≠ 0 := by positivity
        field_simp at hs ⊢
        nlinarith [hs]
      calc OPT - F (k + 1) ≤ (1 - 1 / (K : ℝ)) * (OPT - F k) := h1
        _ ≤ (1 - 1 / (K : ℝ)) * ((1 - 1 / (K : ℝ)) ^ k * OPT) :=
            mul_le_mul_of_nonneg_left ih' hfactor
        _ = (1 - 1 / (K : ℝ)) ^ (k + 1) * OPT := by rw [pow_succ]; ring
  have h := key K le_rfl
  linarith [h]


theorem Conjectures.MolsTen.MatroidBasisCardinality : ∀ (α : Type) [DecidableEq α] (I : Finset α → Prop), (∀ A B : Finset α, I A → I B → A.card < B.card → ∃ x ∈ B, x ∉ A ∧ I (insert x A)) → ∀ A B : Finset α, I A → I B → (∀ x ∉ A, ¬ I (insert x A)) → (∀ x ∉ B, ¬ I (insert x B)) → A.card = B.card := by
  intro α _ I haug A B hA hB hmaxA hmaxB
  rcases lt_trichotomy A.card B.card with h | h | h
  · obtain ⟨x, _hxB, hxA, hIx⟩ := haug A B hA hB h
    exact absurd hIx (hmaxA x hxA)
  · exact h
  · obtain ⟨x, _hxA, hxB, hIx⟩ := haug B A hB hA h
    exact absurd hIx (hmaxB x hxB)


theorem Conjectures.MolsTen.PotentialGameNashExistence : ∀ (n : ℕ) (S : Fin n → Type) [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] (Φ : (∀ i, S i) → ℝ) (u : ∀ i, (∀ i, S i) → ℝ), (∀ i s t, u i (Function.update s i t) - u i s = Φ (Function.update s i t) - Φ s) → ∃ s, ∀ i t, u i (Function.update s i t) ≤ u i s := by
  intro n S _ _ Φ u hpot
  obtain ⟨s, _hs, hmax⟩ := Finset.exists_max_image Finset.univ Φ
    ⟨fun i => (inferInstance : Nonempty (S i)).some, Finset.mem_univ _⟩
  refine ⟨s, fun i t => ?_⟩
  have hle : Φ (Function.update s i t) ≤ Φ s := hmax _ (Finset.mem_univ _)
  have h := hpot i s t
  linarith


theorem Conjectures.MolsTen.BellmanOperatorContraction : ∀ (n m : ℕ) (hm : 0 < m) (r : Fin n → Fin m → ℝ) (P : Fin n → Fin m → Fin n → ℝ) (γ B : ℝ) (V W : Fin n → ℝ), 0 ≤ γ → (∀ i a j, 0 ≤ P i a j) → (∀ i a, ∑ j, P i a j = 1) → (∀ j, |V j - W j| ≤ B) → ∀ i, |Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun a => r i a + γ * ∑ j, P i a j * V j) - Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun a => r i a + γ * ∑ j, P i a j * W j)| ≤ γ * B := by
  intro n m hm r P γ B V W hγ hP hrow hB i
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB i)
  have hpoint : ∀ a, |(r i a + γ * ∑ j, P i a j * V j)
      - (r i a + γ * ∑ j, P i a j * W j)| ≤ γ * B := by
    intro a
    have hdiff : (r i a + γ * ∑ j, P i a j * V j)
        - (r i a + γ * ∑ j, P i a j * W j)
        = γ * ∑ j, P i a j * (V j - W j) := by
      simp only [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hdiff, abs_mul, abs_of_nonneg hγ]
    apply mul_le_mul_of_nonneg_left _ hγ
    calc |∑ j, P i a j * (V j - W j)| ≤ ∑ j, P i a j * |V j - W j| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
          apply Finset.sum_congr rfl
          intro j _
          rw [abs_mul, abs_of_nonneg (hP i a j)]
      _ ≤ ∑ j, P i a j * B :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hB j) (hP i a j)
      _ = B := by rw [← Finset.sum_mul, hrow i a, one_mul]
  have hsup1 : Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun a => r i a + γ * ∑ j, P i a j * V j)
      ≤ Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun a => r i a + γ * ∑ j, P i a j * W j) + γ * B := by
    apply Finset.sup'_le
    intro a _
    have h := hpoint a
    have hle := Finset.le_sup' (fun a => r i a + γ * ∑ j, P i a j * W j)
      (Finset.mem_univ a)
    rw [abs_le] at h
    linarith [h.2]
  have hsup2 : Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun a => r i a + γ * ∑ j, P i a j * W j)
      ≤ Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun a => r i a + γ * ∑ j, P i a j * V j) + γ * B := by
    apply Finset.sup'_le
    intro a _
    have h := hpoint a
    have hle := Finset.le_sup' (fun a => r i a + γ * ∑ j, P i a j * V j)
      (Finset.mem_univ a)
    rw [abs_le] at h
    linarith [h.1]
  rw [abs_le]
  constructor <;> linarith
