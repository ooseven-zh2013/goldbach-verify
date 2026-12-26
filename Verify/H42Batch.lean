import Mathlib

theorem Conjectures.MolsTen.RedeiTournamentHamiltonianPath : ∀ (α : Type) (beats : α → α → Prop), (∀ a b, a ≠ b → beats a b ∨ beats b a) → (∀ a b, beats a b → ¬ beats b a) → ∀ l : List α, l.Nodup → ∃ l' : List α, List.Perm l' l ∧ List.Chain' beats l' := by
  intro α beats htot hanti
  classical
  have hinsert : ∀ (x : α) (l : List α), List.Chain' beats l → x ∉ l →
      ∃ l' : List α, List.Perm l' (x :: l) ∧ List.Chain' beats l' ∧
        ∀ c : α, beats c x → (∀ b ∈ l.head?, beats c b) → List.Chain' beats (c :: l') := by
    intro x l
    induction l with
    | nil =>
      intro _ _
      refine ⟨[x], List.Perm.refl _, List.Chain'.singleton x, ?_⟩
      intro c hc _
      rw [List.chain'_cons]
      exact ⟨by simpa using hc, List.Chain'.singleton x⟩
    | cons a l ih =>
      intro hchain hx
      rw [List.mem_cons, not_or] at hx
      obtain ⟨hxane, hxnot⟩ := hx
      rw [List.chain'_cons] at hchain
      obtain ⟨hhead, hchainl⟩ := hchain
      by_cases hxa : beats x a
      · have hchainx : List.Chain' beats (x :: a :: l) :=
          List.chain'_cons.mpr ⟨by simpa using hxa, List.chain'_cons.mpr ⟨hhead, hchainl⟩⟩
        refine ⟨x :: a :: l, List.Perm.refl _, hchainx, ?_⟩
        intro c hc _
        rw [List.chain'_cons]
        exact ⟨by simpa using hc, hchainx⟩
      · have hax : beats a x := by
          rcases htot a x (Ne.symm hxane) with h | h
          · exact h
          · exact absurd h hxa
        obtain ⟨l', hperm, hchain', hprop⟩ := ih hchainl hxnot
        have hchaina : List.Chain' beats (a :: l') := hprop a hax hhead
        refine ⟨a :: l', List.Perm.trans (List.Perm.cons a hperm) (List.Perm.swap x a l),
          hchaina, ?_⟩
        intro c hc hchead
        have hca : beats c a := hchead a (by simp)
        rw [List.chain'_cons]
        exact ⟨by simpa using hca, hchaina⟩
  intro l
  induction l with
  | nil =>
    intro _
    exact ⟨[], List.Perm.refl _, List.Chain'.nil⟩
  | cons x l ih =>
    intro hnd
    rw [List.nodup_cons] at hnd
    obtain ⟨hxnot, hndl⟩ := hnd
    obtain ⟨l', hperm, hchain⟩ := ih hndl
    have hxnot' : x ∉ l' := fun hmem => hxnot (hperm.subset hmem)
    obtain ⟨l'', hperm'', hchain'', -⟩ := hinsert x l' hchain hxnot'
    exact ⟨l'', List.Perm.trans hperm'' (List.Perm.cons x hperm), hchain''⟩

theorem Conjectures.MolsTen.SylvesterRankInequality : ∀ (𝕜 V W U : Type) [Field 𝕜] [AddCommGroup V] [AddCommGroup W] [AddCommGroup U] [Module 𝕜 V] [Module 𝕜 W] [Module 𝕜 U] [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W] [FiniteDimensional 𝕜 U] (f : W →ₗ[𝕜] U) (g : V →ₗ[𝕜] W), Module.finrank 𝕜 (LinearMap.range f) + Module.finrank 𝕜 (LinearMap.range g) ≤ Module.finrank 𝕜 W + Module.finrank 𝕜 (LinearMap.range (f ∘ₗ g)) := by
  intro 𝕜 V W U _ _ _ _ _ _ _ _ _ _ f g
  let h : LinearMap.range g →ₗ[𝕜] U := f.domRestrict (LinearMap.range g)
  have hrange : LinearMap.range h = LinearMap.range (f ∘ₗ g) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨v, hv⟩ := x.2
      exact ⟨v, by simp [h, hv]⟩
    · rintro ⟨v, rfl⟩
      exact ⟨⟨g v, ⟨v, rfl⟩⟩, by simp [h]⟩
  let φ : LinearMap.ker h →ₗ[𝕜] LinearMap.ker f :=
    LinearMap.codRestrict (LinearMap.ker f)
      ((Submodule.subtype (LinearMap.range g)).comp (Submodule.subtype (LinearMap.ker h)))
      (by
        intro y
        have hy : f y.1.1 = 0 := by
          have h2 := y.2
          simpa [h, LinearMap.mem_ker] using h2
        simpa [LinearMap.mem_ker] using hy)
  have hφinj : Function.Injective φ := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    have hval := congrArg Subtype.val hab
    simpa [φ] using hval
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := LinearMap.finrank_range_add_finrank_ker h
  have h3 := finrank_le_finrank_of_injective φ hφinj
  rw [hrange] at h2
  omega

theorem Conjectures.MolsTen.ShermanMorrisonUpdate : ∀ (𝕜 V : Type) [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] (T S : V →ₗ[𝕜] V) (u : V) (φ : V →ₗ[𝕜] 𝕜), T ∘ₗ S = LinearMap.id → S ∘ₗ T = LinearMap.id → 1 + φ (S u) ≠ 0 → (T + φ.smulRight u) ∘ₗ (S - (1 + φ (S u))⁻¹ • (φ.comp S).smulRight (S u)) = LinearMap.id ∧ (S - (1 + φ (S u))⁻¹ • (φ.comp S).smulRight (S u)) ∘ₗ (T + φ.smulRight u) = LinearMap.id := by
  intro 𝕜 V _ _ _ T S u φ hTS hST hd
  have hTS' : ∀ x, T (S x) = x := fun x => by
    have hcongr := LinearMap.congr_fun hTS x
    simpa using hcongr
  have hST' : ∀ x, S (T x) = x := fun x => by
    have hcongr := LinearMap.congr_fun hST x
    simpa using hcongr
  constructor
  · ext x
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.smulRight_apply, LinearMap.id_apply,
      map_add, map_sub, map_smul, smul_eq_mul]
    rw [hTS' x, hTS' u]
    have hcoef : -(1 + φ (S u))⁻¹ * φ (S x) +
        (φ (S x) - (1 + φ (S u))⁻¹ * (φ (S x) * φ (S u))) = 0 := by
      field_simp
      ring
    calc x - (1 + φ (S u))⁻¹ • (φ (S x) • u) +
          (φ (S x) - (1 + φ (S u))⁻¹ * (φ (S x) * φ (S u))) • u
        = x + (-(1 + φ (S u))⁻¹ * φ (S x) +
            (φ (S x) - (1 + φ (S u))⁻¹ * (φ (S x) * φ (S u)))) • u := by
          module
      _ = x := by rw [hcoef, zero_smul, add_zero]
  · ext x
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.smulRight_apply, LinearMap.id_apply,
      map_add, map_sub, map_smul, smul_eq_mul]
    rw [hST' x]
    have hcoef : φ x - (1 + φ (S u))⁻¹ * (φ x + φ x * φ (S u)) = 0 := by
      field_simp
      ring
    calc x + φ x • S u - (1 + φ (S u))⁻¹ • ((φ x + φ x * φ (S u)) • S u)
        = x + (φ x - (1 + φ (S u))⁻¹ * (φ x + φ x * φ (S u))) • S u := by
          module
      _ = x := by rw [hcoef, zero_smul, add_zero]

theorem Conjectures.MolsTen.MetropolisDetailedBalance : ∀ (ι : Type) (π : ι → ℝ) (q : ι → ι → ℝ), (∀ i, 0 < π i) → (∀ i j, q i j = q j i) → ∀ i j, π i * (q i j * min 1 (π j / π i)) = π j * (q j i * min 1 (π i / π j)) := by
  intro ι π q hπ hq i j
  rw [hq j i]
  have hπi : π i ≠ 0 := ne_of_gt (hπ i)
  have hπj : π j ≠ 0 := ne_of_gt (hπ j)
  rcases le_total (π j) (π i) with h | h
  · have h1 : min 1 (π j / π i) = π j / π i :=
      min_eq_right ((div_le_one (hπ i)).mpr h)
    have h2 : min 1 (π i / π j) = 1 :=
      min_eq_left (by rw [le_div_iff₀ (hπ j)]; simpa using h)
    rw [h1, h2]
    field_simp
    ring
  · have h1 : min 1 (π j / π i) = 1 :=
      min_eq_left (by rw [le_div_iff₀ (hπ i)]; simpa using h)
    have h2 : min 1 (π i / π j) = π i / π j :=
      min_eq_right ((div_le_one (hπ j)).mpr h)
    rw [h1, h2]
    field_simp
    ring

theorem Conjectures.MolsTen.LmsrBoundedLoss : ∀ (n : ℕ) (b : ℝ) (q : Fin n → ℝ) (i : Fin n), 0 < b → q i - (b * Real.log (∑ j, Real.exp (q j / b)) - b * Real.log n) ≤ b * Real.log n := by
  intro n b q i hb
  have hexple : Real.exp (q i / b) ≤ ∑ j, Real.exp (q j / b) :=
    Finset.single_le_sum (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)
  have hlog : q i / b ≤ Real.log (∑ j, Real.exp (q j / b)) := by
    have h := Real.log_le_log (Real.exp_pos _) hexple
    rwa [Real.log_exp] at h
  have hqi : q i ≤ b * Real.log (∑ j, Real.exp (q j / b)) := by
    have h := (div_le_iff₀ hb).mp hlog
    linarith [h]
  have hn : (1 : ℝ) ≤ n := by
    have hi := i.2
    exact_mod_cast (by omega : 1 ≤ n)
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn
  have hprod : 0 ≤ b * Real.log n := mul_nonneg hb.le hlogn
  linarith

theorem Conjectures.MolsTen.NeymanPearsonLemma : ∀ (ι : Type) (s : Finset ι) (p q φ : ι → ℝ) (k : ℝ), (∀ i ∈ s, 0 ≤ φ i) → (∀ i ∈ s, φ i ≤ 1) → ∑ i ∈ s, φ i * q i - k * ∑ i ∈ s, φ i * p i ≤ ∑ i ∈ s, (if k * p i < q i then q i else 0) - k * ∑ i ∈ s, (if k * p i < q i then p i else 0) := by
  intro ι s p q φ k hφ0 hφ1
  have hterm : ∀ i ∈ s, φ i * q i - k * (φ i * p i) ≤
      (if k * p i < q i then q i else 0) - k * (if k * p i < q i then p i else 0) := by
    intro i hi
    by_cases h : k * p i < q i
    · rw [if_pos h, if_pos h]
      have hpos : 0 ≤ q i - k * p i := by linarith
      have hmul := mul_nonneg (sub_nonneg.mpr (hφ1 i hi)) hpos
      nlinarith [hmul]
    · rw [if_neg h, if_neg h]
      push_neg at h
      have hmul : φ i * (q i - k * p i) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hφ0 i hi) (by linarith)
      nlinarith [hmul]
  calc ∑ i ∈ s, φ i * q i - k * ∑ i ∈ s, φ i * p i
      = ∑ i ∈ s, (φ i * q i - k * (φ i * p i)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    _ ≤ ∑ i ∈ s, ((if k * p i < q i then q i else 0) -
          k * (if k * p i < q i then p i else 0)) :=
        Finset.sum_le_sum hterm
    _ = ∑ i ∈ s, (if k * p i < q i then q i else 0) -
          k * ∑ i ∈ s, (if k * p i < q i then p i else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]

theorem Conjectures.MolsTen.HopfieldEnergyDescent : ∀ (n : ℕ) (w : Fin n → Fin n → ℝ) (s : Fin n → ℝ) (i : Fin n), (∀ j k, w j k = w k j) → (∀ j, w j j = 0) → s i * (∑ j, w i j * s j) ≤ 0 → -(1 / 2) * ∑ j, ∑ k, w j k * (Function.update s i (-s i)) j * (Function.update s i (-s i)) k ≤ -(1 / 2) * ∑ j, ∑ k, w j k * s j * s k := by
  intro n w s i hsymm hdiag hfield
  set B : ℝ := ∑ k ∈ Finset.univ.erase i, w i k * s k with hB
  set A : ℝ := ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i, w j k * s j * s k with hA
  have hfieldB : ∑ j, w i j * s j = B := by
    rw [← Finset.add_sum_erase Finset.univ (fun j => w i j * s j) (Finset.mem_univ i)]
    simp [hdiag i, hB]
  have htot : ∀ u : Fin n → ℝ, (∀ j ≠ i, u j = s j) →
      ∑ j, ∑ k, w j k * u j * u k = A + 2 * (u i) * B := by
    intro u hu
    have hi : ∑ k, w i k * u i * u k = u i * B := by
      rw [← Finset.add_sum_erase Finset.univ (fun k => w i k * u i * u k) (Finset.mem_univ i)]
      have herase : ∑ k ∈ Finset.univ.erase i, w i k * u i * u k = u i * B := by
        rw [hB, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k hk => by
          rw [hu k (Finset.mem_erase.mp hk).1]; ring)
      rw [herase]
      simp [hdiag i]
    have hrest : ∑ j ∈ Finset.univ.erase i, ∑ k, w j k * u j * u k = A + u i * B := by
      have hstep : ∀ j ∈ Finset.univ.erase i, ∑ k, w j k * u j * u k =
          w j i * s j * u i + ∑ k ∈ Finset.univ.erase i, w j k * s j * s k := by
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        rw [← Finset.add_sum_erase Finset.univ (fun k => w j k * u j * u k) (Finset.mem_univ i),
          hu j hji]
        congr 1
        exact Finset.sum_congr rfl (fun k hk => by
          rw [hu k (Finset.mem_erase.mp hk).1])
      have hfirst : ∑ j ∈ Finset.univ.erase i, w j i * s j * u i = u i * B := by
        rw [hB, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by
          rw [hsymm j i]; ring)
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← hA, hfirst]
      ring
    rw [← Finset.add_sum_erase Finset.univ (fun j => ∑ k, w j k * u j * u k)
      (Finset.mem_univ i), hi, hrest]
    ring
  have hs_tot := htot s (fun j _ => rfl)
  have ht_tot := htot (Function.update s i (-s i)) (fun j hj => Function.update_noteq hj _ _)
  have hti : Function.update s i (-s i) i = -s i := Function.update_self i _ _
  rw [hti] at ht_tot
  rw [hfieldB] at hfield
  rw [hs_tot, ht_tot]
  linarith [hfield]

theorem Conjectures.MolsTen.MultiplicativeWeightsRegret : ∀ (n T : ℕ) (ε : ℝ) (ℓ : ℕ → Fin n → Bool) (w : ℕ → Fin n → ℝ), 0 < ε → ε < 1 → (∀ i, w 0 i = 1) → (∀ t i, w (t + 1) i = w t i * (if ℓ t i then 1 - ε else 1)) → ∀ i : Fin n, ε * ∑ t ∈ Finset.range T, (∑ j, w t j * (if ℓ t j then 1 else 0)) / (∑ j, w t j) ≤ Real.log n - (∑ t ∈ Finset.range T, (if ℓ t i then (1 : ℝ) else 0)) * Real.log (1 - ε) := by
  intro n T ε ℓ w hε0 hε1 hw0 hstep i
  have hwpos : ∀ t j, 0 < w t j := by
    intro t
    induction t with
    | zero => intro j; rw [hw0 j]; exact one_pos
    | succ t ih =>
      intro j
      rw [hstep t j]
      apply mul_pos (ih j)
      by_cases h : ℓ t j <;> simp [h, sub_pos.mpr hε1]
  set Φ : ℕ → ℝ := fun t => ∑ j, w t j with hΦ
  set F : ℕ → ℝ := fun t => (∑ j, w t j * (if ℓ t j then 1 else 0)) / Φ t with hF
  have hΦpos : ∀ t, 0 < Φ t :=
    fun t => Finset.sum_pos (fun j _ => hwpos t j) ⟨i, Finset.mem_univ i⟩
  have hFbounds : ∀ t, 0 ≤ F t ∧ F t ≤ 1 := by
    intro t
    have hnum_nonneg : 0 ≤ ∑ j, w t j * (if ℓ t j then (1 : ℝ) else 0) :=
      Finset.sum_nonneg (fun j _ => by
        by_cases h : ℓ t j <;> simp [h, (hwpos t j).le])
    have hnum_le : ∑ j, w t j * (if ℓ t j then (1 : ℝ) else 0) ≤ Φ t :=
      Finset.sum_le_sum (fun j _ => by
        by_cases h : ℓ t j <;> simp [h, (hwpos t j).le])
    constructor
    · exact div_nonneg hnum_nonneg (hΦpos t).le
    · rw [hF]
      exact (div_le_one (hΦpos t)).mpr hnum_le
  have hΦstep : ∀ t, Φ (t + 1) = Φ t * (1 - ε * F t) := by
    intro t
    have hsum : Φ (t + 1) = Φ t - ε * ∑ j, w t j * (if ℓ t j then (1 : ℝ) else 0) := by
      rw [hΦ]
      simp only []
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by
        rw [hstep t j]
        by_cases h : ℓ t j <;> simp [h] <;> ring)
    rw [hsum, hF]
    have hΦne : Φ t ≠ 0 := ne_of_gt (hΦpos t)
    field_simp
    ring
  have hlogstep : ∀ t, Real.log (Φ (t + 1)) ≤ Real.log (Φ t) - ε * F t := by
    intro t
    obtain ⟨hF0, hF1⟩ := hFbounds t
    have hεF : ε * F t < 1 := by
      calc ε * F t ≤ ε * 1 := by
            apply mul_le_mul_of_nonneg_left hF1 hε0.le
        _ < 1 := by simpa using hε1
    have hfactor : 0 < 1 - ε * F t := by linarith
    rw [hΦstep t, Real.log_mul (ne_of_gt (hΦpos t)) (ne_of_gt hfactor)]
    have hlogle : Real.log (1 - ε * F t) ≤ -(ε * F t) := by
      have h := Real.log_le_sub_one_of_pos hfactor
      linarith [h]
    linarith [hlogle]
  have htelescope : ∀ T' : ℕ, Real.log (Φ T') + ε * ∑ t ∈ Finset.range T', F t ≤
      Real.log n := by
    intro T'
    induction T' with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
      have hΦ0 : Φ 0 = n := by
        rw [hΦ]
        simp [hw0]
      rw [hΦ0]
    | succ T' ih =>
      rw [Finset.sum_range_succ, mul_add]
      have h := hlogstep T'
      linarith [ih, h]
  have hwT : w T i = (1 - ε) ^ (∑ t ∈ Finset.range T, (if ℓ t i then 1 else 0)) := by
    induction T with
    | zero => simp [hw0 i]
    | succ T ih =>
      rw [Finset.sum_range_succ, hstep T i, ih]
      by_cases h : ℓ T i <;> simp [h, pow_succ] <;> ring
  have hΦlower : Real.log ((1 - ε) ^
        (∑ t ∈ Finset.range T, (if ℓ t i then 1 else 0))) ≤ Real.log (Φ T) := by
    apply Real.log_le_log (pow_pos (sub_pos.mpr hε1) _)
    rw [← hwT, hΦ]
    exact Finset.single_le_sum (fun j _ => (hwpos T j).le) (Finset.mem_univ i)
  rw [Real.log_pow] at hΦlower
  have hcast : ((∑ t ∈ Finset.range T, (if ℓ t i then 1 else 0) : ℕ) : ℝ) =
      ∑ t ∈ Finset.range T, (if ℓ t i then (1 : ℝ) else 0) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl (fun t _ => by by_cases h : ℓ t i <;> simp [h])
  have htele := htelescope T
  have hsumF : ∑ t ∈ Finset.range T, F t =
      ∑ t ∈ Finset.range T, (∑ j, w t j * (if ℓ t j then (1 : ℝ) else 0)) / (∑ j, w t j) :=
    Finset.sum_congr rfl (fun t _ => rfl)
  rw [hsumF] at htele
  rw [hcast] at hΦlower
  linarith [htele, hΦlower]
