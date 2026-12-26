import Mathlib

theorem Conjectures.MolsTen.HarrisFkgBooleanCorrelation : ∀ (n : ℕ) (f g : (Fin n → Bool) → ℝ), Monotone f → Monotone g → (∑ x, f x) * (∑ x, g x) ≤ (2 : ℝ) ^ n * ∑ x, f x * g x := by
  intro n
  induction n with
  | zero =>
      intro f g _ _
      simp [Fintype.sum_unique]
  | succ n ih =>
      intro f g hf hg
      have hsplit : ∀ h : (Fin (n + 1) → Bool) → ℝ,
          ∑ x, h x = (∑ t, h (Fin.cons false t)) + ∑ t, h (Fin.cons true t) := by
        intro h
        calc ∑ x, h x = ∑ p : Bool × (Fin n → Bool), h (Fin.cons p.1 p.2) := by
              apply Fintype.sum_equiv
                (⟨fun x => (x 0, fun i => x i.succ), fun p => Fin.cons p.1 p.2,
                  fun x => Fin.cons_self_tail x, fun p => by
                    obtain ⟨b, t⟩ := p
                    simp [Fin.cons_zero, Fin.cons_succ]⟩ :
                  (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool))
              intro x
              show h x = h (Fin.cons (x 0) (fun i => x i.succ))
              rw [Fin.cons_self_tail]
          _ = ∑ b : Bool, ∑ t, h (Fin.cons b t) := Fintype.sum_prod_type _
          _ = (∑ t, h (Fin.cons false t)) + ∑ t, h (Fin.cons true t) := by
              simp [add_comm]
      have hmono : ∀ (h : (Fin (n + 1) → Bool) → ℝ), Monotone h → ∀ b : Bool,
          Monotone (fun t => h (Fin.cons b t)) := by
        intro h hh b s t hst
        apply hh
        intro i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro i
          simp [hst i]
      have hdiag : ∀ b : Bool,
          (∑ t, f (Fin.cons b t)) * (∑ t, g (Fin.cons b t)) ≤
            (2 : ℝ) ^ n * ∑ t, f (Fin.cons b t) * g (Fin.cons b t) :=
        fun b => ih _ _ (hmono f hf b) (hmono g hg b)
      have hF : (∑ t, f (Fin.cons false t)) ≤ ∑ t, f (Fin.cons true t) := by
        apply Finset.sum_le_sum
        intro t _
        apply hf
        intro i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro i
          simp
      have hG : (∑ t, g (Fin.cons false t)) ≤ ∑ t, g (Fin.cons true t) := by
        apply Finset.sum_le_sum
        intro t _
        apply hg
        intro i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro i
          simp
      have hcross : 0 ≤ ((∑ t, f (Fin.cons true t)) - ∑ t, f (Fin.cons false t)) *
          ((∑ t, g (Fin.cons true t)) - ∑ t, g (Fin.cons false t))) :=
        mul_nonneg (sub_nonneg.mpr hF) (sub_nonneg.mpr hG)
      rw [hsplit f, hsplit g, hsplit (fun x => f x * g x), pow_succ']
      have hd0 := hdiag false
      have hd1 := hdiag true
      nlinarith [hd0, hd1, hcross]

theorem Conjectures.MolsTen.NesbittInequality : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → 3 / 2 ≤ a / (b + c) + b / (c + a) + c / (a + b) := by
  intro a b c ha hb hc
  have hab : a + b ≠ 0 := ne_of_gt (by positivity)
  have hbc : b + c ≠ 0 := ne_of_gt (by positivity)
  have hca : c + a ≠ 0 := ne_of_gt (by positivity)
  have hnum : 0 ≤ (a - b) ^ 2 * (a + b) + (b - c) ^ 2 * (b + c) + (c - a) ^ 2 * (c + a) := by
    positivity
  have hden : (0 : ℝ) < 2 * (a + b) * (b + c) * (c + a) := by positivity
  have heq : a / (b + c) + b / (c + a) + c / (a + b) - 3 / 2 =
      ((a - b) ^ 2 * (a + b) + (b - c) ^ 2 * (b + c) + (c - a) ^ 2 * (c + a)) /
        (2 * (a + b) * (b + c) * (c + a)) := by
    field_simp
    ring
  have hfrac := div_nonneg hnum hden.le
  linarith [heq ▸ hfrac]

theorem Conjectures.MolsTen.SchurInequalityDegreeOne : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a ^ 2 * b + a ^ 2 * c + b ^ 2 * a + b ^ 2 * c + c ^ 2 * a + c ^ 2 * b ≤ a ^ 3 + b ^ 3 + c ^ 3 + 3 * a * b * c := by
  have aux : ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x →
      x ^ 2 * y + x ^ 2 * z + y ^ 2 * x + y ^ 2 * z + z ^ 2 * x + z ^ 2 * y ≤
        x ^ 3 + y ^ 3 + z ^ 3 + 3 * x * y * z := by
    intro x y z hz hzy hyx
    have h1 : (0 : ℝ) ≤ y - z := sub_nonneg.mpr hzy
    have h2 : (0 : ℝ) ≤ x - y := sub_nonneg.mpr hyx
    have heq : x ^ 3 + y ^ 3 + z ^ 3 + 3 * x * y * z -
        (x ^ 2 * y + x ^ 2 * z + y ^ 2 * x + y ^ 2 * z + z ^ 2 * x + z ^ 2 * y) =
        (y - z) ^ 2 * z + (x - y) ^ 2 * z + (y - z) * (x - y) * z +
          2 * (y - z) * (x - y) ^ 2 + (x - y) ^ 3 := by ring
    have hpos : 0 ≤ (y - z) ^ 2 * z + (x - y) ^ 2 * z + (y - z) * (x - y) * z +
        2 * (y - z) * (x - y) ^ 2 + (x - y) ^ 3 := by positivity
    linarith [heq ▸ hpos]
  intro a b c ha hb hc
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · have h := aux c b a ha hab hbc
      ring_nf at h ⊢
      linarith
    · rcases le_total a c with hac | hca
      · have h := aux b c a ha hac hcb
        ring_nf at h ⊢
        linarith
      · have h := aux b a c hc hca hab
        ring_nf at h ⊢
        linarith
  · rcases le_total a c with hac | hca
    · have h := aux c a b hb hba hac
      ring_nf at h ⊢
      linarith
    · rcases le_total b c with hbc | hcb
      · have h := aux a c b hb hbc hca
        ring_nf at h ⊢
        linarith
      · have h := aux a b c hc hcb hba
        ring_nf at h ⊢
        linarith

theorem Conjectures.MolsTen.GibbsRelativeEntropyNonnegative : ∀ (ι : Type) [Fintype ι] (p q : ι → ℝ), (∀ i, 0 < p i) → (∀ i, 0 < q i) → ∑ i, p i = 1 → ∑ i, q i = 1 → 0 ≤ ∑ i, p i * Real.log (p i / q i) := by
  intro ι _ p q hp hq hp1 hq1
  have hterm : ∀ i, p i - q i ≤ p i * Real.log (p i / q i) := by
    intro i
    have hlog : Real.log (q i / p i) ≤ q i / p i - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (hq i) (hp i))
    have heq : Real.log (p i / q i) = -Real.log (q i / p i) := by
      rw [Real.log_div (ne_of_gt (hp i)) (ne_of_gt (hq i)),
        Real.log_div (ne_of_gt (hq i)) (ne_of_gt (hp i))]
      ring
    have hmul : p i * Real.log (q i / p i) ≤ q i - p i := by
      have h := mul_le_mul_of_nonneg_left hlog (hp i).le
      have hcancel : p i * (q i / p i - 1) = q i - p i := by
        field_simp [ne_of_gt (hp i)]
      linarith [hcancel ▸ h]
    rw [heq]
    linarith
  have hsum : ∑ i, (p i - q i) ≤ ∑ i, p i * Real.log (p i / q i) :=
    Finset.sum_le_sum (fun i _ => hterm i)
  rw [Finset.sum_sub_distrib, hp1, hq1] at hsum
  linarith

theorem Conjectures.MolsTen.MaxCutHalfEdges : ∀ (n : ℕ) (E : Finset (Fin n × Fin n)), (∀ e ∈ E, e.1 ≠ e.2) → ∃ S : Finset (Fin n), E.card ≤ 2 * (E.filter (fun e => (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))).card := by
  intro n E hE
  cases n with
  | zero =>
      refine ⟨∅, ?_⟩
      have hempty : E = ∅ :=
        Finset.eq_empty_of_forall_notMem
          (fun e he => hE e he (Subsingleton.elim e.1 e.2))
      simp [hempty]
  | succ n =>
      have hcount : ∀ e ∈ E,
          (Finset.univ.filter (fun S : Finset (Fin (n + 1)) =>
            (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))).card = 2 ^ n := by
        intro e he
        have hij : e.1 ≠ e.2 := hE e he
        have hflip : ∀ S : Finset (Fin (n + 1)),
            ((e.1 ∈ (if e.1 ∈ S then S.erase e.1 else insert e.1 S) ∧
              e.2 ∉ (if e.1 ∈ S then S.erase e.1 else insert e.1 S)) ∨
            (e.1 ∉ (if e.1 ∈ S then S.erase e.1 else insert e.1 S) ∧
              e.2 ∈ (if e.1 ∈ S then S.erase e.1 else insert e.1 S))) ↔
            ¬ ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S)) := by
          intro S
          by_cases h1 : e.1 ∈ S <;> by_cases h2 : e.2 ∈ S <;>
            simp [h1, h2, hij, Ne.symm hij]
        have hinv : ∀ S : Finset (Fin (n + 1)),
            (if e.1 ∈ (if e.1 ∈ S then S.erase e.1 else insert e.1 S)
              then (if e.1 ∈ S then S.erase e.1 else insert e.1 S).erase e.1
              else insert e.1 (if e.1 ∈ S then S.erase e.1 else insert e.1 S)) = S := by
          intro S
          by_cases h1 : e.1 ∈ S <;> simp [h1]
        have hcard : (Finset.univ.filter (fun S : Finset (Fin (n + 1)) =>
              (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))).card =
            (Finset.univ.filter (fun S : Finset (Fin (n + 1)) =>
              ¬ ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S)))).card := by
          apply Finset.card_nbij' (fun S => if e.1 ∈ S then S.erase e.1 else insert e.1 S)
            (fun S => if e.1 ∈ S then S.erase e.1 else insert e.1 S)
          · intro S hS
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
            exact fun h => (hflip S).mp h hS
          · intro S hS
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
            exact (hflip S).mpr hS
          · intro S _
            exact hinv S
          · intro S _
            exact hinv S
        have htotal := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Finset (Fin (n + 1)))))
          (p := fun S : Finset (Fin (n + 1)) => (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))
        rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, pow_succ'] at htotal
        omega
      have hsum : ∑ S : Finset (Fin (n + 1)),
          (E.filter (fun e => (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))).card =
          E.card * 2 ^ n := by
        calc ∑ S : Finset (Fin (n + 1)),
              (E.filter (fun e => (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))).card
            = ∑ S : Finset (Fin (n + 1)), ∑ e ∈ E,
                if (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S) then 1 else 0 := by
              apply Finset.sum_congr rfl
              intro S _
              rw [Finset.card_filter]
          _ = ∑ e ∈ E, ∑ S : Finset (Fin (n + 1)),
                if (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S) then 1 else 0 :=
              Finset.sum_comm
          _ = ∑ _e ∈ E, 2 ^ n := by
              apply Finset.sum_congr rfl
              intro e he
              rw [← Finset.card_filter]
              exact hcount e he
          _ = E.card * 2 ^ n := by
              rw [Finset.sum_const, smul_eq_mul]
      by_contra hcon
      push_neg at hcon
      have hlt : ∑ S : Finset (Fin (n + 1)),
            2 * (E.filter (fun e => (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))).card <
          ∑ _S : Finset (Fin (n + 1)), E.card :=
        Finset.sum_lt_sum (fun S _ => (hcon S).le) ⟨∅, Finset.mem_univ ∅, hcon ∅⟩
      rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ,
        Fintype.card_finset, Fintype.card_fin, smul_eq_mul, pow_succ'] at hlt
      have hEq : 2 * (E.card * 2 ^ n) = (2 * 2 ^ n) * E.card := by ring
      omega

theorem Conjectures.MolsTen.LoomisWhitneyThreeDimensional : ∀ (α β γ : Type) [DecidableEq α] [DecidableEq β] [DecidableEq γ] (A : Finset (α × β × γ)), A.card ^ 2 ≤ (A.image (fun p => (p.1, p.2.1))).card * (A.image (fun p => (p.1, p.2.2))).card * (A.image (fun p => (p.2.1, p.2.2))).card := by
  intro α β γ _ _ _ A
  classical
  set Pxy := A.image (fun p => (p.1, p.2.1)) with hPxy
  set Pxz := A.image (fun p => (p.1, p.2.2)) with hPxz
  set Pyz := A.image (fun p => (p.2.1, p.2.2)) with hPyz
  set r : α × β → ℕ := fun q => (A.filter (fun p => (p.1, p.2.1) = q)).card with hr
  have hsumr : ∑ q ∈ Pxy, r q = A.card := by
    have h := Finset.card_eq_sum_card_fiberwise (s := A) (t := Pxy)
      (f := fun p : α × β × γ => (p.1, p.2.1))
      (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    rw [← h]
  have hsumsq : ∑ q ∈ Pxy, r q ^ 2 ≤ Pxz.card * Pyz.card := by
    have hsigma : ((Pxy.sigma fun q =>
        (A.filter (fun p => (p.1, p.2.1) = q)) ×ˢ
          (A.filter (fun p => (p.1, p.2.1) = q)))).card =
        ∑ q ∈ Pxy, r q ^ 2 := by
      rw [Finset.card_sigma]
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.card_product, ← pow_two]
    have hle : ((Pxy.sigma fun q =>
        (A.filter (fun p => (p.1, p.2.1) = q)) ×ˢ
          (A.filter (fun p => (p.1, p.2.1) = q)))).card ≤
        (Pxz ×ˢ Pyz).card := by
      apply Finset.card_le_card_of_injOn
        (fun x => ((x.2.1.1, x.2.1.2.2), (x.2.2.2.1, x.2.2.2.2)))
      · intro x hx
        obtain ⟨q, ⟨p, p'⟩⟩ := x
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter] at hx
        obtain ⟨-, ⟨hp, -⟩, ⟨hp', -⟩⟩ := hx
        simp only [Finset.mem_coe, Finset.mem_product]
        constructor
        · exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
        · exact Finset.mem_image.mpr ⟨p', hp', rfl⟩
      · intro x hx y hy hxy
        obtain ⟨q, ⟨⟨a, b, c⟩, ⟨a2, b2, c2⟩⟩⟩ := x
        obtain ⟨q', ⟨⟨a', b', c'⟩, ⟨a2', b2', c2'⟩⟩⟩ := y
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter] at hx hy
        obtain ⟨-, ⟨-, h1⟩, ⟨-, h2⟩⟩ := hx
        obtain ⟨-, ⟨-, h3⟩, ⟨-, h4⟩⟩ := hy
        simp only [Prod.mk.injEq] at h1 h2 h3 h4 hxy
        obtain ⟨⟨ha, hc⟩, hb2, hc2⟩ := hxy
        obtain ⟨h1a, h1b⟩ := h1
        obtain ⟨h2a, h2b⟩ := h2
        obtain ⟨h3a, h3b⟩ := h3
        obtain ⟨h4a, h4b⟩ := h4
        have hqeq : q = (a, b) := Prod.ext h1a.symm h1b.symm
        have hq'eq : q' = (a', b') := Prod.ext h3a.symm h3b.symm
        subst ha
        subst hc
        subst hb2
        subst hc2
        have ea2 : a2 = a := by rw [h2a, ← h1a]
        have eb2 : b2 = b := by rw [h2b, ← h1b]
        have ea2' : a2' = a := by rw [h4a, ← h3a]
        have eb' : b' = b := by rw [h3b, ← h4b, h2b, ← h1b]
        subst ea2
        subst eb2
        subst ea2'
        subst eb'
        subst hqeq
        subst hq'eq
        rfl
    rw [Finset.card_product] at hle
    omega
  have hcauchy : (∑ q ∈ Pxy, (r q : ℝ)) ^ 2 ≤
      Pxy.card * ∑ q ∈ Pxy, (r q : ℝ) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Pxy (fun _ => (1 : ℝ)) (fun q => (r q : ℝ))
    simpa using h
  have hreal : (A.card : ℝ) ^ 2 ≤ Pxy.card * (Pxz.card * Pyz.card) := by
    have h1 : (∑ q ∈ Pxy, (r q : ℝ)) = A.card := by
      rw [← Nat.cast_sum, hsumr]
    have h2 : ∑ q ∈ Pxy, (r q : ℝ) ^ 2 ≤ Pxz.card * Pyz.card := by
      have hcast : ((∑ q ∈ Pxy, r q ^ 2 : ℕ) : ℝ) ≤ ((Pxz.card * Pyz.card : ℕ) : ℝ) := by
        exact_mod_cast hsumsq
      push_cast at hcast
      convert hcast using 2
    calc (A.card : ℝ) ^ 2 = (∑ q ∈ Pxy, (r q : ℝ)) ^ 2 := by rw [h1]
      _ ≤ Pxy.card * ∑ q ∈ Pxy, (r q : ℝ) ^ 2 := hcauchy
      _ ≤ Pxy.card * (Pxz.card * Pyz.card) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have hcast : ((A.card ^ 2 : ℕ) : ℝ) ≤
      ((Pxy.card * Pxz.card * Pyz.card : ℕ) : ℝ) := by
    push_cast
    push_cast at hreal
    linarith [hreal]
  exact_mod_cast hcast

theorem Conjectures.MolsTen.AdditiveEnergyLowerBound : ∀ A : Finset ℤ, A.card ^ 4 ≤ ((A ×ˢ A).image (fun p => p.1 + p.2)).card * ((A ×ˢ A ×ˢ A ×ˢ A).filter (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2)).card := by
  intro A
  set S := (A ×ˢ A).image (fun p => p.1 + p.2) with hS
  set E := (A ×ˢ A ×ˢ A ×ˢ A).filter (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2) with hE
  set r : ℤ → ℕ := fun s => ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card with hr
  have hsumr : ∑ s ∈ S, r s = A.card ^ 2 := by
    have h := Finset.card_eq_sum_card_fiberwise (s := A ×ˢ A) (t := S)
      (f := fun p : ℤ × ℤ => p.1 + p.2)
      (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    rw [Finset.card_product, ← pow_two] at h
    rw [← h]
  have hsumsq : ∑ s ∈ S, r s ^ 2 = E.card := by
    have hsigma : ((S.sigma fun s =>
        ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)) ×ˢ
          ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)))).card =
        ∑ s ∈ S, r s ^ 2 := by
      rw [Finset.card_sigma]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.card_product, ← pow_two]
    rw [← hsigma]
    apply Finset.card_nbij'
      (fun x : Σ _s : ℤ, (ℤ × ℤ) × (ℤ × ℤ) => (x.2.1.1, x.2.1.2, x.2.2.1, x.2.2.2))
      (fun q : ℤ × ℤ × ℤ × ℤ =>
        (⟨q.1 + q.2.1, (q.1, q.2.1), (q.2.2.1, q.2.2.2)⟩ :
          Σ _s : ℤ, (ℤ × ℤ) × (ℤ × ℤ)))
    · intro x hx
      obtain ⟨s, ⟨⟨a, b⟩, ⟨c, d⟩⟩⟩ := x
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter] at hx
      obtain ⟨-, ⟨⟨ha, hb⟩, hab⟩, ⟨⟨hc, hd⟩, hcd⟩⟩ := hx
      simp only [hE, Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨ha, hb, hc, hd⟩, by rw [hab, hcd]⟩
    · intro q hq
      obtain ⟨a, b, c, d⟩ := q
      simp only [hE, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq
      obtain ⟨⟨ha, hb, hc, hd⟩, habcd⟩ := hq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter]
      refine ⟨?_, ⟨⟨ha, hb⟩, rfl⟩, ⟨⟨hc, hd⟩, habcd.symm⟩⟩
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
    · intro x hx
      obtain ⟨s, ⟨⟨a, b⟩, ⟨c, d⟩⟩⟩ := x
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter] at hx
      obtain ⟨-, ⟨-, hab⟩, -⟩ := hx
      simp [hab]
    · intro q _
      obtain ⟨a, b, c, d⟩ := q
      rfl
  have hcauchy : (∑ s ∈ S, (r s : ℝ)) ^ 2 ≤ S.card * ∑ s ∈ S, (r s : ℝ) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun s => (r s : ℝ))
    simpa using h
  have hreal : (A.card : ℝ) ^ 4 ≤ S.card * E.card := by
    have h1 : (∑ s ∈ S, (r s : ℝ)) = (A.card : ℝ) ^ 2 := by
      rw [← Nat.cast_sum, hsumr]
      push_cast
      ring
    have h2 : ∑ s ∈ S, (r s : ℝ) ^ 2 = E.card := by
      have hcast : ((∑ s ∈ S, r s ^ 2 : ℕ) : ℝ) = (E.card : ℝ) := by
        rw [hsumsq]
      push_cast at hcast
      convert hcast using 1
    calc (A.card : ℝ) ^ 4 = ((A.card : ℝ) ^ 2) ^ 2 := by ring
      _ = (∑ s ∈ S, (r s : ℝ)) ^ 2 := by rw [h1]
      _ ≤ S.card * ∑ s ∈ S, (r s : ℝ) ^ 2 := hcauchy
      _ = S.card * E.card := by rw [h2]
  have hcast : ((A.card ^ 4 : ℕ) : ℝ) ≤ ((S.card * E.card : ℕ) : ℝ) := by
    push_cast
    push_cast at hreal
    linarith [hreal]
  exact_mod_cast hcast

theorem Conjectures.MolsTen.GreedyColoringDegreePlusOne : ∀ (n Δ : ℕ) (adj : Fin n → Fin n → Bool), (∀ i, adj i i = false) → (∀ i j, adj i j = adj j i) → (∀ i, (Finset.univ.filter (fun j => adj i j = true)).card ≤ Δ) → ∃ color : Fin n → Fin (Δ + 1), ∀ i j, adj i j = true → color i ≠ color j := by
  intro n
  induction n with
  | zero =>
      intro Δ adj _ _ _
      exact ⟨fun i => ⟨0, Nat.succ_pos Δ⟩, fun i => i.elim0⟩
  | succ n ih =>
      intro Δ adj hir hsym hdeg
      obtain ⟨c, hc⟩ := ih Δ (fun i j => adj i.castSucc j.castSucc)
        (fun i => hir i.castSucc)
        (fun i j => hsym i.castSucc j.castSucc)
        (by
          intro i
          have hle : (Finset.univ.filter
                (fun j : Fin n => adj i.castSucc j.castSucc = true)).card ≤
              (Finset.univ.filter
                (fun j : Fin (n + 1) => adj i.castSucc j = true)).card := by
            apply Finset.card_le_card_of_injOn Fin.castSucc
            · intro j hj
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              exact hj
            · intro a _ b _ h
              exact Fin.castSucc_inj.mp h
          exact le_trans hle (hdeg i.castSucc))
      have hneigh : (Finset.univ.filter
            (fun j : Fin n => adj (Fin.last n) j.castSucc = true)).card ≤ Δ := by
        have hle : (Finset.univ.filter
              (fun j : Fin n => adj (Fin.last n) j.castSucc = true)).card ≤
            (Finset.univ.filter
              (fun j : Fin (n + 1) => adj (Fin.last n) j = true)).card := by
          apply Finset.card_le_card_of_injOn Fin.castSucc
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            exact hj
          · intro a _ b _ h
            exact Fin.castSucc_inj.mp h
        exact le_trans hle (hdeg (Fin.last n))
      have himg : ((Finset.univ.filter
            (fun j : Fin n => adj (Fin.last n) j.castSucc = true)).image c).card < Δ + 1 :=
        lt_of_le_of_lt (le_trans Finset.card_image_le hneigh) (Nat.lt_succ_self Δ)
      obtain ⟨newcolor, -, hnew⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := (Finset.univ.filter
          (fun j : Fin n => adj (Fin.last n) j.castSucc = true)).image c)
        (t := (Finset.univ : Finset (Fin (Δ + 1))))
        (by rw [Finset.card_univ, Fintype.card_fin]; exact himg)
      have hcases : ∀ i : Fin (n + 1), i = Fin.last n ∨ ∃ j : Fin n, i = j.castSucc := by
        intro i
        by_cases h : i.val = n
        · exact Or.inl (Fin.ext (by simp [h]))
        · have hi := i.isLt
          exact Or.inr ⟨⟨i.val, by omega⟩, Fin.ext rfl⟩
      refine ⟨Fin.lastCases newcolor c, ?_⟩
      intro i j hij
      obtain rfl | ⟨i, rfl⟩ := hcases i
      · obtain rfl | ⟨j, rfl⟩ := hcases j
        · rw [hir] at hij
          exact absurd hij (by simp)
        · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
          intro hEq
          apply hnew
          rw [hEq]
          exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩, rfl⟩
      · obtain rfl | ⟨j, rfl⟩ := hcases j
        · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
          intro hEq
          apply hnew
          rw [← hEq]
          have hji : adj (Fin.last n) i.castSucc = true := by
            rw [← hsym]
            exact hij
          exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hji⟩, rfl⟩
        · simp only [Fin.lastCases_castSucc]
          exact hc i j hij
