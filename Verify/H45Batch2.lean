import Mathlib

theorem Conjectures.MolsTen.SchwartzZippelBivariateGrid : ∀ (F : Type) [Field F] [DecidableEq F] (P : Polynomial (Polynomial F)) (d e : ℕ) (S T : Finset F), P ≠ 0 → P.natDegree ≤ d → (∀ i, (P.coeff i).natDegree ≤ e) → ((S ×ˢ T).filter (fun xy => Polynomial.eval xy.2 (Polynomial.map (Polynomial.evalRingHom xy.1) P) = 0)).card ≤ e * T.card + d * S.card := by
  intro F _ _ P d e S T hP hd he
  have hrootbound : ∀ (q : Polynomial F) (U : Finset F), q ≠ 0 →
      (U.filter (fun z => Polynomial.eval z q = 0)).card ≤ q.natDegree := by
    intro q U hq
    calc (U.filter (fun z => Polynomial.eval z q = 0)).card
        ≤ q.roots.toFinset.card := by
          apply Finset.card_le_card
          intro z hz
          rw [Finset.mem_filter] at hz
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hq]
          exact hz.2
      _ ≤ q.roots.card := Multiset.toFinset_card_le _
      _ ≤ q.natDegree := Polynomial.card_roots' q
  obtain ⟨i0, hi0⟩ : ∃ i, P.coeff i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hP (Polynomial.ext fun i => by simp [h i])
  set B := S.filter (fun x => Polynomial.map (Polynomial.evalRingHom x) P = 0) with hB
  have hBcard : B.card ≤ e := by
    calc B.card ≤ (S.filter (fun x => Polynomial.eval x (P.coeff i0) = 0)).card := by
          apply Finset.card_le_card
          intro x hx
          rw [hB, Finset.mem_filter] at hx
          rw [Finset.mem_filter]
          refine ⟨hx.1, ?_⟩
          have hc := congrArg (fun q : Polynomial F => q.coeff i0) hx.2
          simpa [Polynomial.coeff_map] using hc
      _ ≤ (P.coeff i0).natDegree := hrootbound _ _ hi0
      _ ≤ e := he i0
  have hper : ∀ x ∈ S,
      (T.filter (fun y => Polynomial.eval y
        (Polynomial.map (Polynomial.evalRingHom x) P) = 0)).card
        ≤ if Polynomial.map (Polynomial.evalRingHom x) P = 0 then T.card else d := by
    intro x _
    by_cases hx : Polynomial.map (Polynomial.evalRingHom x) P = 0
    · rw [if_pos hx]
      exact Finset.card_filter_le _ _
    · rw [if_neg hx]
      exact le_trans (hrootbound _ _ hx)
        (le_trans Polynomial.natDegree_map_le hd)
  have htotal : ((S ×ˢ T).filter (fun xy => Polynomial.eval xy.2
        (Polynomial.map (Polynomial.evalRingHom xy.1) P) = 0)).card
      = ∑ x ∈ S, (T.filter (fun y => Polynomial.eval y
          (Polynomial.map (Polynomial.evalRingHom x) P) = 0)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.card_filter]
  have hsumif : ∑ x ∈ S, (if Polynomial.map (Polynomial.evalRingHom x) P = 0
        then T.card else d)
      = B.card * T.card + (S.card - B.card) * d := by
    have hsplit := Finset.sum_filter_add_sum_filter_not S
      (fun x => Polynomial.map (Polynomial.evalRingHom x) P = 0)
      (fun x => if Polynomial.map (Polynomial.evalRingHom x) P = 0 then T.card else d)
    have hcard : (S.filter (fun x =>
          Polynomial.map (Polynomial.evalRingHom x) P = 0)).card
        + (S.filter (fun x =>
          ¬ Polynomial.map (Polynomial.evalRingHom x) P = 0)).card = S.card :=
      Finset.card_filter_add_card_filter_not _
    rw [← hsplit]
    have e1 : ∑ x ∈ B, (if Polynomial.map (Polynomial.evalRingHom x) P = 0
        then T.card else d) = B.card * T.card := by
      rw [Finset.sum_congr rfl (g := fun _ => T.card) (fun x hx => by
        rw [hB, Finset.mem_filter] at hx
        rw [if_pos hx.2]), Finset.sum_const, smul_eq_mul]
    have e2 : ∑ x ∈ S.filter (fun x =>
          ¬ Polynomial.map (Polynomial.evalRingHom x) P = 0),
        (if Polynomial.map (Polynomial.evalRingHom x) P = 0 then T.card else d)
        = (S.card - B.card) * d := by
      rw [Finset.sum_congr rfl (g := fun _ => d) (fun x hx => by
        rw [Finset.mem_filter] at hx
        rw [if_neg hx.2]), Finset.sum_const, smul_eq_mul]
      congr 1
      have hBeq : B.card = (S.filter (fun x =>
          Polynomial.map (Polynomial.evalRingHom x) P = 0)).card := rfl
      omega
    rw [e1, e2]
  calc ((S ×ˢ T).filter (fun xy => Polynomial.eval xy.2
          (Polynomial.map (Polynomial.evalRingHom xy.1) P) = 0)).card
      ≤ ∑ x ∈ S, (if Polynomial.map (Polynomial.evalRingHom x) P = 0
          then T.card else d) := by
        rw [htotal]
        exact Finset.sum_le_sum hper
    _ = B.card * T.card + (S.card - B.card) * d := hsumif
    _ ≤ e * T.card + d * S.card := by
        have h1 : B.card * T.card ≤ e * T.card :=
          Nat.mul_le_mul_right _ hBcard
        have h2 : (S.card - B.card) * d ≤ S.card * d :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        calc B.card * T.card + (S.card - B.card) * d
            ≤ e * T.card + S.card * d := Nat.add_le_add h1 h2
          _ = e * T.card + d * S.card := by ring

theorem Conjectures.MolsTen.DataProcessingKlAggregation : ∀ (n m : ℕ) (f : Fin n → Fin m) (p q : Fin n → ℝ), (∀ i, 0 < p i) → (∀ i, 0 < q i) → ∑ j, (∑ i ∈ Finset.univ.filter (fun i => f i = j), p i) * Real.log ((∑ i ∈ Finset.univ.filter (fun i => f i = j), p i) / (∑ i ∈ Finset.univ.filter (fun i => f i = j), q i)) ≤ ∑ i, p i * Real.log (p i / q i) := by
  intro n m f p q hp hq
  have hper : ∀ j, (∑ i ∈ Finset.univ.filter (fun i => f i = j), p i)
        * Real.log ((∑ i ∈ Finset.univ.filter (fun i => f i = j), p i)
          / (∑ i ∈ Finset.univ.filter (fun i => f i = j), q i))
      ≤ ∑ i ∈ Finset.univ.filter (fun i => f i = j), p i * Real.log (p i / q i) := by
    intro j
    set Fj := Finset.univ.filter (fun i => f i = j) with hFj
    set P := ∑ i ∈ Fj, p i with hPdef
    set Q := ∑ i ∈ Fj, q i with hQdef
    rcases Fj.eq_empty_or_nonempty with hempty | hne
    · simp [hempty, hPdef, hQdef]
    · have hP : 0 < P := Finset.sum_pos (fun i _ => hp i) hne
      have hQ : 0 < Q := Finset.sum_pos (fun i _ => hq i) hne
      have hpoint : ∀ i ∈ Fj, p i * Real.log (P / Q)
          ≤ p i * Real.log (p i / q i) + (q i * P / Q - p i) := by
        intro i _
        have hlog : Real.log (P / Q) - Real.log (p i / q i)
            ≤ (q i / p i) * (P / Q) - 1 := by
          have h1 := Real.log_le_sub_one_of_pos
            (show 0 < (q i / p i) * (P / Q) from mul_pos (div_pos (hq i) (hp i)) (div_pos hP hQ))
          rw [Real.log_mul (div_ne_zero (hq i).ne' (hp i).ne')
              (div_ne_zero hP.ne' hQ.ne'),
            Real.log_div (hq i).ne' (hp i).ne',
            Real.log_div hP.ne' hQ.ne'] at h1
          rw [Real.log_div hP.ne' hQ.ne', Real.log_div (hp i).ne' (hq i).ne']
          linarith [h1]
        have hmul := mul_le_mul_of_nonneg_left hlog (hp i).le
        have heq : p i * ((q i / p i) * (P / Q) - 1) = q i * P / Q - p i := by
          field_simp [(hp i).ne', hQ.ne']
        rw [heq] at hmul
        have hdist : p i * (Real.log (P / Q) - Real.log (p i / q i))
            = p i * Real.log (P / Q) - p i * Real.log (p i / q i) := by ring
        rw [hdist] at hmul
        linarith [hmul]
      have hsum := Finset.sum_le_sum hpoint
      have eL : ∑ i ∈ Fj, p i * Real.log (P / Q) = P * Real.log (P / Q) := by
        rw [← Finset.sum_mul]
      have eR : ∑ i ∈ Fj, (p i * Real.log (p i / q i) + (q i * P / Q - p i))
          = ∑ i ∈ Fj, p i * Real.log (p i / q i) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have eq1 : ∑ i ∈ Fj, q i * P / Q = P := by
          have hthis : ∑ i ∈ Fj, q i * P / Q = (∑ i ∈ Fj, q i) * (P / Q) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i _
            ring
          rw [hthis, ← hQdef]
          field_simp [hQ.ne']
        rw [eq1]
        simp [hPdef]
      rw [eL, eR] at hsum
      exact hsum
  calc ∑ j, (∑ i ∈ Finset.univ.filter (fun i => f i = j), p i)
        * Real.log ((∑ i ∈ Finset.univ.filter (fun i => f i = j), p i)
          / (∑ i ∈ Finset.univ.filter (fun i => f i = j), q i))
      ≤ ∑ j, ∑ i ∈ Finset.univ.filter (fun i => f i = j),
          p i * Real.log (p i / q i) :=
        Finset.sum_le_sum fun j _ => hper j
    _ = ∑ i, p i * Real.log (p i / q i) :=
        Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_univ (f i)) _

theorem Conjectures.MolsTen.EntropySubadditivity : ∀ (m n : ℕ) (p : Fin m → Fin n → ℝ), (∀ i j, 0 < p i j) → ∑ i, ∑ j, p i j = 1 → -∑ i, ∑ j, p i j * Real.log (p i j) ≤ -∑ i, (∑ j, p i j) * Real.log (∑ j, p i j) - ∑ j, (∑ i, p i j) * Real.log (∑ i, p i j) := by
  intro m n p hp hsum
  have hm : 0 < m := by
    by_contra h
    interval_cases m
    simp at hsum
  have hn : 0 < n := by
    by_contra h
    interval_cases n
    simp at hsum
  set P : Fin m → ℝ := fun i => ∑ j, p i j with hPdef
  set Q : Fin n → ℝ := fun j => ∑ i, p i j with hQdef
  have hP : ∀ i, 0 < P i := fun i =>
    Finset.sum_pos (fun j _ => hp i j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hQ : ∀ j, 0 < Q j := fun j =>
    Finset.sum_pos (fun i _ => hp i j) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hPsum : ∑ i, P i = 1 := hsum
  have hQsum : ∑ j, Q j = 1 := by
    rw [hQdef]
    simp only []
    rw [Finset.sum_comm]
    exact hsum
  have hpoint : ∀ i j, p i j * (Real.log (P i) + Real.log (Q j)
        - Real.log (p i j)) ≤ P i * Q j - p i j := by
    intro i j
    have h1 := Real.log_le_sub_one_of_pos
      (show 0 < P i * Q j / p i j from div_pos (mul_pos (hP i) (hQ j)) (hp i j))
    rw [Real.log_div (mul_ne_zero (hP i).ne' (hQ j).ne') (hp i j).ne',
      Real.log_mul (hP i).ne' (hQ j).ne'] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (hp i j).le
    have heq : p i j * (P i * Q j / p i j - 1) = P i * Q j - p i j := by
      field_simp [(hp i j).ne']
    rw [heq] at hmul
    have hdist : p i j * (Real.log (P i) + Real.log (Q j) - Real.log (p i j))
        = p i j * (Real.log (P i) + Real.log (Q j) - Real.log (p i j)) := rfl
    exact hmul
  have htot : ∑ i, ∑ j, p i j * (Real.log (P i) + Real.log (Q j)
        - Real.log (p i j)) ≤ 0 := by
    calc ∑ i, ∑ j, p i j * (Real.log (P i) + Real.log (Q j)
          - Real.log (p i j))
        ≤ ∑ i, ∑ j, (P i * Q j - p i j) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpoint i j
      _ = 0 := by
          rw [Finset.sum_congr rfl (g := fun i => (∑ j, P i * Q j) - ∑ j, p i j)
            (fun i _ => Finset.sum_sub_distrib _ _), Finset.sum_sub_distrib]
          have e1 : ∑ i, ∑ j, P i * Q j = 1 := by
            rw [← Finset.sum_mul_sum, hPsum, hQsum, mul_one]
          rw [e1, hsum, sub_self]
  have eP : ∑ i, ∑ j, p i j * Real.log (P i) = ∑ i, P i * Real.log (P i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul]
  have eQ : ∑ i, ∑ j, p i j * Real.log (Q j) = ∑ j, Q j * Real.log (Q j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul]
  have eexpand : ∑ i, ∑ j, p i j * (Real.log (P i) + Real.log (Q j)
        - Real.log (p i j))
      = (∑ i, P i * Real.log (P i)) + (∑ j, Q j * Real.log (Q j))
        - ∑ i, ∑ j, p i j * Real.log (p i j) := by
    have step : ∀ i, ∑ j, p i j * (Real.log (P i) + Real.log (Q j)
          - Real.log (p i j))
        = (∑ j, p i j * Real.log (P i)) + (∑ j, p i j * Real.log (Q j))
          - ∑ j, p i j * Real.log (p i j) := by
      intro i
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [Finset.sum_congr rfl (fun i _ => step i), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, eP, eQ]
  rw [eexpand] at htot
  show -∑ i, ∑ j, p i j * Real.log (p i j)
      ≤ -∑ i, P i * Real.log (P i) - ∑ j, Q j * Real.log (Q j)
  linarith [htot]

theorem Conjectures.MolsTen.ShannonKraftEntropyBound : ∀ (n : ℕ) (p : Fin n → ℝ) (l : Fin n → ℕ), (∀ i, 0 < p i) → ∑ i, p i = 1 → ∑ i, (1 / 2 : ℝ) ^ (l i) ≤ 1 → -∑ i, p i * Real.log (p i) ≤ Real.log 2 * ∑ i, p i * (l i : ℝ) := by
  intro n p l hp hpsum hkraft
  have hpoint : ∀ i, p i * (-(l i : ℝ) * Real.log 2 - Real.log (p i))
      ≤ (1 / 2 : ℝ) ^ (l i) - p i := by
    intro i
    have h1 := Real.log_le_sub_one_of_pos
      (show 0 < (1 / 2 : ℝ) ^ (l i) / p i from div_pos (by positivity) (hp i))
    rw [Real.log_div (by positivity) (hp i).ne', Real.log_pow,
      Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (hp i).le
    have heq : p i * ((1 / 2 : ℝ) ^ (l i) / p i - 1)
        = (1 / 2 : ℝ) ^ (l i) - p i := by
      field_simp [(hp i).ne']
    rw [heq] at hmul
    have hcast : ((l i : ℕ) : ℝ) = (l i : ℝ) := rfl
    rw [hcast] at hmul
    have hdist : p i * (-(l i : ℝ) * Real.log 2 - Real.log (p i))
        = p i * ((l i : ℝ) * (-Real.log 2) - Real.log (p i)) := by ring
    rw [hdist]
    exact hmul
  have htot : ∑ i, p i * (-(l i : ℝ) * Real.log 2 - Real.log (p i)) ≤ 0 := by
    calc ∑ i, p i * (-(l i : ℝ) * Real.log 2 - Real.log (p i))
        ≤ ∑ i, ((1 / 2 : ℝ) ^ (l i) - p i) :=
          Finset.sum_le_sum fun i _ => hpoint i
      _ ≤ 0 := by
          rw [Finset.sum_sub_distrib, hpsum]
          linarith [hkraft]
  have eexpand : ∑ i, p i * (-(l i : ℝ) * Real.log 2 - Real.log (p i))
      = -Real.log 2 * ∑ i, p i * (l i : ℝ) - ∑ i, p i * Real.log (p i) := by
    rw [Finset.sum_congr rfl (g := fun i =>
        (-Real.log 2) * (p i * (l i : ℝ)) - p i * Real.log (p i))
        (fun i _ => by ring), Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [eexpand] at htot
  linarith [htot]

theorem Conjectures.MolsTen.MaxFlowMinCutCertificate : ∀ (n : ℕ) (cap f : Fin n → Fin n → ℝ) (s t : Fin n) (S : Finset (Fin n)), s ∈ S → t ∉ S → (∀ i j, 0 ≤ f i j) → (∀ i j, f i j ≤ cap i j) → (∀ i, i ≠ s → i ≠ t → (∑ j, f i j) - ∑ j, f j i = 0) → (∑ j, f s j) - ∑ j, f j s ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, cap i j := by
  intro n cap f s t S hs ht hf hcap hcons
  have hnet : ∀ i, (∑ j, f i j) - ∑ j, f j i = ∑ j, (f i j - f j i) :=
    fun i => (Finset.sum_sub_distrib _ _).symm
  have hsumS : ∑ i ∈ S, ((∑ j, f i j) - ∑ j, f j i)
      = (∑ j, f s j) - ∑ j, f j s := by
    apply Finset.sum_eq_single s
    · intro i hi his
      exact hcons i his (fun hit => ht (hit ▸ hi))
    · intro hcon
      exact absurd hs hcon
  have hcross : ∑ i ∈ S, ((∑ j, f i j) - ∑ j, f j i)
      = ∑ i ∈ S, ∑ j ∈ Sᶜ, (f i j - f j i) := by
    have hint : ∑ i ∈ S, ∑ j ∈ S, (f i j - f j i) = 0 := by
      rw [Finset.sum_congr rfl (g := fun i => (∑ j ∈ S, f i j) - ∑ j ∈ S, f j i)
        (fun i _ => Finset.sum_sub_distrib _ _), Finset.sum_sub_distrib,
        Finset.sum_comm, sub_self]
    have hsplit : ∀ i ∈ S, ((∑ j, f i j) - ∑ j, f j i)
        = (∑ j ∈ S, (f i j - f j i)) + ∑ j ∈ Sᶜ, (f i j - f j i) := by
      intro i _
      rw [hnet i, ← Finset.sum_add_sum_compl S (fun j => f i j - f j i)]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hint, zero_add]
  rw [← hsumS, hcross]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  linarith [hcap i j, hf j i]

theorem Conjectures.MolsTen.VcShatterCountingBound : ∀ (n : ℕ) (F : Finset (Finset (Fin n))) (S : Finset (Fin n)), (∀ B ⊆ S, ∃ A ∈ F, A ∩ S = B) → 2 ^ S.card ≤ F.card := by
  intro n F S hshatter
  calc 2 ^ S.card = (Finset.powerset S).card := by
        rw [Finset.card_powerset]
    _ ≤ (F.image (fun A => A ∩ S)).card := by
        apply Finset.card_le_card
        intro B hB
        rw [Finset.mem_powerset] at hB
        obtain ⟨A, hA, hAB⟩ := hshatter B hB
        rw [Finset.mem_image]
        exact ⟨A, hA, hAB⟩
    _ ≤ F.card := Finset.card_image_le

theorem Conjectures.MolsTen.FanoDecoderCountingBound : ∀ (M n : ℕ) (e : Fin M → Fin n) (d : Fin n → Fin M), (Finset.univ.filter (fun i => d (e i) = i)).card ≤ n := by
  intro M n e d
  calc (Finset.univ.filter (fun i => d (e i) = i)).card
      ≤ Finset.univ.card := by
        apply Finset.card_le_card_of_injOn e
        · intro a _
          exact Finset.mem_univ (e a)
        · intro a ha b hb hab
          rw [Finset.mem_coe, Finset.mem_filter] at ha
          rw [Finset.mem_coe, Finset.mem_filter] at hb
          calc a = d (e a) := ha.2.symm
            _ = d (e b) := by rw [hab]
            _ = b := hb.2
    _ = n := by simp

theorem Conjectures.MolsTen.RandomWalkHarmonicInvariance : ∀ (n : ℕ) (P : Fin n → Fin n → ℝ) (h : Fin n → ℝ) (p : ℕ → Fin n → ℝ), (∀ i, h i = ∑ j, P i j * h j) → (∀ k j, p (k + 1) j = ∑ i, p k i * P i j) → ∀ k, ∑ j, p k j * h j = ∑ j, p 0 j * h j := by
  intro n P h p hharm hevol k
  induction k with
  | zero => rfl
  | succ k ih =>
    have step : ∑ j, p (k + 1) j * h j = ∑ j, p k j * h j := by
      calc ∑ j, p (k + 1) j * h j
          = ∑ j, ∑ i, p k i * P i j * h j := by
            apply Finset.sum_congr rfl
            intro j _
            rw [hevol k j, Finset.sum_mul]
        _ = ∑ i, p k i * h i := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro i _
            rw [hharm i, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
    rw [step, ih]

theorem Conjectures.MolsTen.BonferroniThirdInequality : ∀ (n m : ℕ) (w : Fin m → ℝ) (e : Fin n → Fin m → ℝ), (∀ x, 0 ≤ w x) → (∀ i x, e i x = 0 ∨ e i x = 1) → ∑ x, w x * (if ∃ i, e i x = 1 then 1 else 0) ≤ (∑ i, ∑ x, w x * e i x) - (∑ A ∈ Finset.powersetCard 2 Finset.univ, ∑ x, w x * ∏ i ∈ A, e i x) + ∑ A ∈ Finset.powersetCard 3 Finset.univ, ∑ x, w x * ∏ i ∈ A, e i x := by
  intro n m w e hw he
  have hprod : ∀ (A : Finset (Fin n)) (x : Fin m),
      (∏ i ∈ A, e i x) = if A ⊆ Finset.univ.filter (fun i => e i x = 1) then 1 else 0 := by
    intro A x
    by_cases hsub : A ⊆ Finset.univ.filter (fun i => e i x = 1)
    · rw [if_pos hsub]
      apply Finset.prod_eq_one
      intro i hi
      have := hsub hi
      rw [Finset.mem_filter] at this
      exact this.2
    · rw [if_neg hsub]
      rw [Finset.not_subset] at hsub
      obtain ⟨i, hiA, hiT⟩ := hsub
      apply Finset.prod_eq_zero hiA
      rcases he i x with h0 | h1
      · exact h0
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩) hiT
  have hcount : ∀ (r : ℕ) (x : Fin m),
      (∑ A ∈ Finset.powersetCard r Finset.univ, ∏ i ∈ A, e i x)
        = (Nat.choose (Finset.univ.filter (fun i => e i x = 1)).card r : ℝ) := by
    intro r x
    rw [Finset.sum_congr rfl (g := fun A =>
      if A ⊆ Finset.univ.filter (fun i => e i x = 1) then (1 : ℝ) else 0)
      (fun A _ => hprod A x)]
    rw [Finset.sum_boole]
    have hfilter : (Finset.powersetCard r Finset.univ).filter
          (fun A => A ⊆ Finset.univ.filter (fun i => e i x = 1))
        = Finset.powersetCard r (Finset.univ.filter (fun i => e i x = 1)) := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and]
      tauto
    rw [hfilter, Finset.card_powersetCard]
  have hsingle : ∀ x, (∑ i, e i x)
      = ((Finset.univ.filter (fun i => e i x = 1)).card : ℝ) := by
    intro x
    rw [← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro i _
    rcases he i x with h0 | h1
    · simp [h0]
    · simp [h1]
  have hpoint : ∀ x, w x * (if ∃ i, e i x = 1 then (1 : ℝ) else 0)
      ≤ w x * ((∑ i, e i x)
        - (∑ A ∈ Finset.powersetCard 2 Finset.univ, ∏ i ∈ A, e i x)
        + ∑ A ∈ Finset.powersetCard 3 Finset.univ, ∏ i ∈ A, e i x) := by
    intro x
    apply mul_le_mul_of_nonneg_left _ (hw x)
    rw [hsingle x, hcount 2 x, hcount 3 x]
    set k := (Finset.univ.filter (fun i => e i x = 1)).card with hk
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · have hempty : ¬ ∃ i, e i x = 1 := by
        rintro ⟨i, hi⟩
        have hmem : i ∈ Finset.univ.filter (fun i => e i x = 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have hpos : 0 < (Finset.univ.filter (fun i => e i x = 1)).card :=
          Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      simp [hk0, hempty]
    · obtain ⟨t, ht⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
      have hex : ∃ i, e i x = 1 := by
        obtain ⟨i, hi⟩ := Finset.card_pos.mp
          (show 0 < (Finset.univ.filter (fun i => e i x = 1)).card by omega)
        exact ⟨i, (Finset.mem_filter.mp hi).2⟩
      rw [if_pos hex, ht]
      have hc2 : Nat.choose (t + 1) 2 = t + Nat.choose t 2 := by
        rw [Nat.choose_succ_succ t 1]
        simp [Nat.choose_one_right]
      have hc3 : Nat.choose (t + 1) 3 = Nat.choose t 2 + Nat.choose t 3 :=
        Nat.choose_succ_succ t 2
      rw [hc2, hc3]
      push_cast
      have hnonneg : (0 : ℝ) ≤ Nat.choose t 3 := by positivity
      linarith [hnonneg]
  calc ∑ x, w x * (if ∃ i, e i x = 1 then (1 : ℝ) else 0)
      ≤ ∑ x, w x * ((∑ i, e i x)
          - (∑ A ∈ Finset.powersetCard 2 Finset.univ, ∏ i ∈ A, e i x)
          + ∑ A ∈ Finset.powersetCard 3 Finset.univ, ∏ i ∈ A, e i x) :=
        Finset.sum_le_sum fun x _ => hpoint x
    _ = (∑ i, ∑ x, w x * e i x)
          - (∑ A ∈ Finset.powersetCard 2 Finset.univ, ∑ x, w x * ∏ i ∈ A, e i x)
          + ∑ A ∈ Finset.powersetCard 3 Finset.univ, ∑ x, w x * ∏ i ∈ A, e i x := by
        have expand : ∀ x, w x * ((∑ i, e i x)
              - (∑ A ∈ Finset.powersetCard 2 Finset.univ, ∏ i ∈ A, e i x)
              + ∑ A ∈ Finset.powersetCard 3 Finset.univ, ∏ i ∈ A, e i x)
            = (∑ i, w x * e i x)
              - (∑ A ∈ Finset.powersetCard 2 Finset.univ, w x * ∏ i ∈ A, e i x)
              + ∑ A ∈ Finset.powersetCard 3 Finset.univ, w x * ∏ i ∈ A, e i x := by
          intro x
          rw [mul_add, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        rw [Finset.sum_congr rfl (fun x _ => expand x), Finset.sum_add_distrib,
          Finset.sum_sub_distrib,
          Finset.sum_comm (f := fun x i => w x * e i x),
          Finset.sum_comm (f := fun x A => w x * ∏ i ∈ A, e i x),
          Finset.sum_comm (f := fun x A => w x * ∏ i ∈ A, e i x)]

