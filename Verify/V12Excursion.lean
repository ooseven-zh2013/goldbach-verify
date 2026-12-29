import Mathlib

theorem auxProj {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {p q : Submodule K V} (h : IsCompl p q) :
    ∃ P : Module.End K V, P * P = P ∧ LinearMap.range P = p ∧
      LinearMap.ker P = q ∧ (∀ x ∈ p, P x = x) ∧ (∀ x ∈ q, P x = 0) ∧
      ∀ S : Module.End K V, (∀ x ∈ p, S x ∈ p) → (∀ x ∈ q, S x ∈ q) →
        Commute P S := by
  refine ⟨p.subtype.comp (p.projectionOnto q h), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hfix : ∀ x ∈ p, (p.subtype.comp (p.projectionOnto q h)) x = x := by
      intro x hx
      have h1 := Submodule.projectionOnto_apply_left h ⟨x, hx⟩
      exact congrArg Subtype.val h1
    ext x
    show (p.subtype.comp (p.projectionOnto q h))
        ((p.subtype.comp (p.projectionOnto q h)) x) =
      (p.subtype.comp (p.projectionOnto q h)) x
    apply hfix
    exact (p.projectionOnto q h x).2
  · apply le_antisymm
    · rintro y ⟨x, rfl⟩
      exact (p.projectionOnto q h x).2
    · intro x hx
      refine ⟨x, ?_⟩
      have h1 := Submodule.projectionOnto_apply_left h ⟨x, hx⟩
      exact congrArg Subtype.val h1
  · ext x
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype]
    constructor
    · intro hx
      have h1 : p.projectionOnto q h x = 0 := Subtype.ext hx
      have h2 : x ∈ LinearMap.ker (p.projectionOnto q h) := h1
      rwa [Submodule.ker_projectionOnto h] at h2
    · intro hx
      have h1 := Submodule.projectionOnto_apply_right h ⟨x, hx⟩
      have h2 := congrArg Subtype.val h1
      exact h2
  · intro x hx
    have h1 := Submodule.projectionOnto_apply_left h ⟨x, hx⟩
    exact congrArg Subtype.val h1
  · intro x hx
    have h1 := Submodule.projectionOnto_apply_right h ⟨x, hx⟩
    have h2 := congrArg Subtype.val h1
    simpa using h2
  · intro S hp hq
    have hfix : ∀ x ∈ p, (p.subtype.comp (p.projectionOnto q h)) x = x := by
      intro x hx
      have h1 := Submodule.projectionOnto_apply_left h ⟨x, hx⟩
      exact congrArg Subtype.val h1
    have hkill : ∀ x ∈ q, (p.subtype.comp (p.projectionOnto q h)) x = 0 := by
      intro x hx
      have h1 := Submodule.projectionOnto_apply_right h ⟨x, hx⟩
      have h2 := congrArg Subtype.val h1
      exact h2
    ext x
    show (p.subtype.comp (p.projectionOnto q h)) (S x) =
      S ((p.subtype.comp (p.projectionOnto q h)) x)
    set P := p.subtype.comp (p.projectionOnto q h) with hPdef
    have hPx : P x ∈ p := (p.projectionOnto q h x).2
    have hdiff : x - P x ∈ q := by
      have h1 : P (x - P x) = 0 := by
        rw [map_sub, hfix (P x) hPx, sub_self]
      have h2 : x - P x ∈ LinearMap.ker P := h1
      have hker : LinearMap.ker P = q := by
        ext y
        simp only [LinearMap.mem_ker, hPdef, LinearMap.comp_apply,
          Submodule.coe_subtype]
        constructor
        · intro hy
          have h3 : p.projectionOnto q h y = 0 := Subtype.ext hy
          have h4 : y ∈ LinearMap.ker (p.projectionOnto q h) := h3
          rwa [Submodule.ker_projectionOnto h] at h4
        · intro hy
          have h3 := Submodule.projectionOnto_apply_right h ⟨y, hy⟩
          have h4 := congrArg Subtype.val h3
          exact h4
      rwa [hker] at h2
    calc P (S x) = P (S (P x) + S (x - P x)) := by
          congr 1
          rw [← map_add]
          congr 1
          abel
      _ = S (P x) := by
          rw [map_add, hfix (S (P x)) (hp (P x) hPx),
            hkill (S (x - P x)) (hq (x - P x) hdiff), add_zero]

theorem auxFitting {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) :
    IsCompl (LinearMap.ker (f ^ (Module.finrank K V)))
      (LinearMap.range (f ^ (Module.finrank K V))) := by
  set d := Module.finrank K V with hddef
  have hdisj : Disjoint (LinearMap.ker (f ^ d)) (LinearMap.range (f ^ d)) := by
    rw [Submodule.disjoint_def]
    intro x hxker hxrange
    obtain ⟨y, hy⟩ := hxrange
    have hx0 : (f ^ d) x = 0 := hxker
    have h2d : (f ^ (2 * d)) y = 0 := by
      have h1 : (f ^ d) ((f ^ d) y) = 0 := by
        rw [hy]
        exact hx0
      have h2 : (f ^ (d + d)) y = 0 := by
        rw [pow_add]
        show ((f ^ d) * (f ^ d)) y = 0
        rw [Module.End.mul_apply]
        exact h1
      rwa [show d + d = 2 * d by ring] at h2
    have hstable : ∀ n : ℕ, LinearMap.ker (f ^ n) = LinearMap.ker (f ^ (n + 1)) →
        LinearMap.ker (f ^ (n + 1)) = LinearMap.ker (f ^ (n + 2)) := by
      intro n hn
      apply le_antisymm
      · intro x hx
        show (f ^ (n + 2)) x = 0
        have hx0 : (f ^ (n + 1)) x = 0 := hx
        have h1 : (f ^ (n + 2)) x = f ((f ^ (n + 1)) x) := by
          rw [pow_succ']
          simp [Module.End.mul_apply]
        rw [h1, hx0, map_zero]
      · intro x hx
        have hx0 : (f ^ (n + 2)) x = 0 := hx
        have hfx : f x ∈ LinearMap.ker (f ^ (n + 1)) := by
          show (f ^ (n + 1)) (f x) = 0
          have h1 : (f ^ (n + 1)) (f x) = (f ^ (n + 2)) x := by
            have h2 : f ^ (n + 1) * f = f ^ (n + 2) :=
              (pow_succ f (n + 1)).symm
            have h3 := congrFun (congrArg DFunLike.coe h2) x
            simpa [Module.End.mul_apply] using h3
          rw [h1]
          exact hx0
        rw [← hn] at hfx
        show (f ^ (n + 1)) x = 0
        have h1 : (f ^ (n + 1)) x = (f ^ n) (f x) := by
          rw [pow_succ]
          simp [Module.End.mul_apply]
        rw [h1]
        exact hfx
    have hker_d : LinearMap.ker (f ^ d) = LinearMap.ker (f ^ (d + 1)) := by
      by_contra hne
      have hstrict : ∀ i : ℕ, i ≤ d →
          Module.finrank K ↥(LinearMap.ker (f ^ i)) <
            Module.finrank K ↥(LinearMap.ker (f ^ (i + 1))) := by
        intro i hi
        apply Submodule.finrank_lt_finrank_of_lt
        constructor
        · intro x hx
          show (f ^ (i + 1)) x = 0
          have hx0 : (f ^ i) x = 0 := hx
          have h1 : (f ^ (i + 1)) x = f ((f ^ i) x) := by
            rw [pow_succ']
            simp [Module.End.mul_apply]
          rw [h1, hx0, map_zero]
        · intro hle
          apply hne
          have hEq : LinearMap.ker (f ^ i) = LinearMap.ker (f ^ (i + 1)) :=
            le_antisymm (by
              intro x hx
              show (f ^ (i + 1)) x = 0
              have hx0 : (f ^ i) x = 0 := hx
              have h1 : (f ^ (i + 1)) x = f ((f ^ i) x) := by
                rw [pow_succ']
                simp [Module.End.mul_apply]
              rw [h1, hx0, map_zero]) hle
          have hprop : ∀ n : ℕ,
              LinearMap.ker (f ^ (i + n)) = LinearMap.ker (f ^ (i + n + 1)) := by
            intro n
            induction n with
            | zero => simpa using hEq
            | succ n ih =>
              have h1 := hstable (i + n) ih
              have h2 : i + (n + 1) = i + n + 1 := by ring
              rw [h2]
              exact h1
          have h3 := hprop (d - i)
          have h4 : i + (d - i) = d := by omega
          rw [h4] at h3
          exact h3
      have hge : ∀ i : ℕ, i ≤ d + 1 →
          i ≤ Module.finrank K ↥(LinearMap.ker (f ^ i)) := by
        intro i
        induction i with
        | zero => intro _; exact Nat.zero_le _
        | succ i ih =>
          intro hi
          have h1 := ih (by omega)
          have h2 := hstrict i (by omega)
          omega
      have hle : Module.finrank K ↥(LinearMap.ker (f ^ (d + 1))) ≤ d :=
        Submodule.finrank_le _
      have hge2 := hge (d + 1) le_rfl
      omega
    have hker_eq : LinearMap.ker (f ^ (2 * d)) = LinearMap.ker (f ^ d) := by
      have hprop : ∀ n : ℕ,
          LinearMap.ker (f ^ (d + n)) = LinearMap.ker (f ^ d) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hstable_d : ∀ m : ℕ,
              LinearMap.ker (f ^ (d + m)) = LinearMap.ker (f ^ (d + m + 1)) := by
            intro m
            induction m with
            | zero => simpa using hker_d
            | succ m ihm =>
              have h1 := hstable (d + m) ihm
              have h2 : d + (m + 1) = d + m + 1 := by ring
              rw [h2]
              exact h1
          have h1 := hstable_d n
          have h2 : d + (n + 1) = d + n + 1 := by ring
          rw [h2, ← h1]
          exact ih
      have h3 := hprop d
      have h4 : d + d = 2 * d := by ring
      rw [h4] at h3
      exact h3
    have hyker : y ∈ LinearMap.ker (f ^ d) := by
      rw [← hker_eq]
      exact h2d
    have : (f ^ d) y = 0 := hyker
    rw [← hy]
    exact this
  refine ⟨hdisj, codisjoint_iff.mpr ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  have hdim := LinearMap.finrank_range_add_finrank_ker (f ^ d)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (f ^ d)) (LinearMap.range (f ^ d))
  have hinf : LinearMap.ker (f ^ d) ⊓ LinearMap.range (f ^ d) = ⊥ :=
    eq_bot_iff.mpr (disjoint_iff_inf_le.mp hdisj)
  rw [hinf, finrank_bot] at hsup
  omega

theorem auxCommuteN {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
    {T : I → Module.End K V} {χ : I → K} {S : Module.End K V} {i : I}
    (h : Commute S (T i)) :
    Commute S (T i - χ i • (1 : Module.End K V)) := by
  apply Commute.sub_right h
  rw [Commute, SemiconjBy, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

theorem auxFamily {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [DecidableEq I] (T : I → Module.End K V) (χ : I → K)
    (hcomm : ∀ i j, Commute (T i) (T j)) (F : Finset I) :
    ∃ P : Module.End K V, P * P = P ∧
      LinearMap.range P = ⨅ i ∈ F,
        LinearMap.ker ((T i - χ i • (1 : Module.End K V)) ^
          (Module.finrank K V)) ∧
      LinearMap.ker P = ⨆ i ∈ F,
        LinearMap.range ((T i - χ i • (1 : Module.End K V)) ^
          (Module.finrank K V)) ∧
      ∀ S : Module.End K V, (∀ i ∈ F, Commute S (T i)) → Commute P S := by
  induction F using Finset.induction with
  | empty =>
    refine ⟨1, mul_one 1, ?_, ?_, ?_⟩
    · ext x
      simp [LinearMap.mem_range]
    · ext x
      simp
    · intro S _
      exact Commute.one_left S
  | insert a F ha ih =>
    obtain ⟨PF, hPFidem, hPFrange, hPFker, hPFcomm⟩ := ih
    obtain ⟨Q, hQidem, hQrange, hQker, hQfix, hQkill, hQcomm⟩ :=
      auxProj (auxFitting (T a - χ a • (1 : Module.End K V)))
    have hQcommT : ∀ i, Commute Q (T i) := by
      intro i
      apply hQcomm (T i)
      · intro x hx
        have hx0 : ((T a - χ a • (1 : Module.End K V)) ^
            (Module.finrank K V)) x = 0 := hx
        show T i x ∈ LinearMap.ker ((T a - χ a • (1 : Module.End K V)) ^
          (Module.finrank K V))
        rw [LinearMap.mem_ker]
        have hcom : Commute (T i)
            ((T a - χ a • (1 : Module.End K V)) ^ (Module.finrank K V)) :=
          (auxCommuteN (hcomm i a)).pow_right _
        have h1 := congrFun (congrArg DFunLike.coe hcom.eq) x
        simp only [Module.End.mul_apply] at h1
        rw [← h1, hx0, map_zero]
      · intro x hx
        obtain ⟨y, hy⟩ := hx
        refine ⟨T i y, ?_⟩
        have hcom : Commute (T i)
            ((T a - χ a • (1 : Module.End K V)) ^ (Module.finrank K V)) :=
          (auxCommuteN (hcomm i a)).pow_right _
        have h1 := congrFun (congrArg DFunLike.coe hcom.eq) y
        simp only [Module.End.mul_apply] at h1
        rw [← hy]
        exact h1.symm
    have hPQ : Commute PF Q :=
      hPFcomm Q (fun i _ => hQcommT i)
    have hfixPF : ∀ y ∈ LinearMap.range PF, PF y = y := by
      rintro y ⟨x, rfl⟩
      have h1 : PF (PF x) = PF x := by
        have h2 := congrFun (congrArg DFunLike.coe hPFidem) x
        simpa [Module.End.mul_apply] using h2
      exact h1
    have hfixQ : ∀ y ∈ LinearMap.range Q, Q y = y := by
      rintro y ⟨x, rfl⟩
      have h1 : Q (Q x) = Q x := by
        have h2 := congrFun (congrArg DFunLike.coe hQidem) x
        simpa [Module.End.mul_apply] using h2
      exact h1
    refine ⟨PF * Q, ?_, ?_, ?_, ?_⟩
    · calc (PF * Q) * (PF * Q) = PF * (Q * PF) * Q := by
            simp only [mul_assoc]
        _ = PF * (PF * Q) * Q := by rw [← hPQ.eq]
        _ = (PF * PF) * (Q * Q) := by simp only [mul_assoc]
        _ = PF * Q := by rw [hPFidem, hQidem]
    · have hrange : LinearMap.range (PF * Q) =
          LinearMap.range PF ⊓ LinearMap.range Q := by
        ext y
        constructor
        · rintro ⟨x, rfl⟩
          constructor
          · exact ⟨Q x, by simp [Module.End.mul_apply]⟩
          · refine ⟨PF x, ?_⟩
            have h1 := congrFun (congrArg DFunLike.coe hPQ.eq) x
            simpa [Module.End.mul_apply] using h1.symm
        · intro hy
          refine ⟨y, ?_⟩
          show (PF * Q) y = y
          rw [Module.End.mul_apply, hfixQ y hy.2, hfixPF y hy.1]
      rw [hrange, hPFrange, hQrange]
      ext x
      simp only [Submodule.mem_inf, Submodule.mem_iInf, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩ i (rfl | hi)
        · exact h2
        · exact (Submodule.mem_iInf _).mp h1 i hi
      · intro h
        constructor
        · apply (Submodule.mem_iInf _).mpr
          intro i hi
          exact h i (Or.inr hi)
        · exact h a (Or.inl rfl)
    · have hker : LinearMap.ker (PF * Q) =
          LinearMap.ker PF ⊔ LinearMap.ker Q := by
        ext x
        constructor
        · intro hx
          have hx0 : (PF * Q) x = 0 := hx
          rw [Submodule.mem_sup]
          refine ⟨Q x, ?_, x - Q x, ?_, by abel⟩
          · show PF (Q x) = 0
            have h1 : (PF * Q) x = PF (Q x) := by
              simp [Module.End.mul_apply]
            rw [← h1]
            exact hx0
          · show Q (x - Q x) = 0
            rw [map_sub, hfixQ (Q x) ⟨x, rfl⟩, sub_self]
        · intro hx
          rw [Submodule.mem_sup] at hx
          obtain ⟨y, hy, z, hz, rfl⟩ := hx
          have hy0 : PF y = 0 := hy
          have hz0 : Q z = 0 := hz
          show (PF * Q) (y + z) = 0
          rw [map_add]
          have h1 : (PF * Q) y = 0 := by
            have h2 := congrFun (congrArg DFunLike.coe hPQ.eq) y
            simp only [Module.End.mul_apply] at h2
            show PF (Q y) = 0
            rw [h2, hy0, map_zero]
          have h3 : (PF * Q) z = 0 := by
            show PF (Q z) = 0
            rw [hz0, map_zero]
          rw [h1, h3, add_zero]
      rw [hker, hPFker, hQker]
      apply le_antisymm
      · apply sup_le
        · apply iSup_le
          intro i
          apply iSup_le
          intro hi
          apply le_iSup_of_le i
          exact le_iSup (fun _ : _ => _) (Finset.mem_insert.mpr (Or.inr hi))
        · apply le_iSup_of_le a
          exact le_iSup (fun _ : _ => _) (Finset.mem_insert.mpr (Or.inl rfl))
      · apply iSup_le
        intro i
        apply iSup_le
        intro hi
        rw [Finset.mem_insert] at hi
        rcases hi with rfl | hi
        · exact le_sup_right
        · apply le_trans _ le_sup_left
          apply le_iSup_of_le i
          exact le_iSup (fun _ : _ => _) hi
    · intro S hS
      apply Commute.mul_left
      · apply hPFcomm
        intro i hi
        exact hS i (Finset.mem_insert_of_mem hi)
      · apply hQcomm S
        · intro x hx
          have hx0 : ((T a - χ a • (1 : Module.End K V)) ^
              (Module.finrank K V)) x = 0 := hx
          show S x ∈ LinearMap.ker ((T a - χ a • (1 : Module.End K V)) ^
            (Module.finrank K V))
          rw [LinearMap.mem_ker]
          have hcom : Commute S
              ((T a - χ a • (1 : Module.End K V)) ^ (Module.finrank K V)) :=
            (auxCommuteN (hS a (Finset.mem_insert_self a F))).pow_right _
          have h1 := congrFun (congrArg DFunLike.coe hcom.eq) x
          simp only [Module.End.mul_apply] at h1
          rw [← h1, hx0, map_zero]
        · intro x hx
          obtain ⟨y, hy⟩ := hx
          refine ⟨S y, ?_⟩
          have hcom : Commute S
              ((T a - χ a • (1 : Module.End K V)) ^ (Module.finrank K V)) :=
            (auxCommuteN (hS a (Finset.mem_insert_self a F))).pow_right _
          have h1 := congrFun (congrArg DFunLike.coe hcom.eq) y
          simp only [Module.End.mul_apply] at h1
          rw [← hy]
          exact h1.symm

theorem Conjectures.Liuxiv.ExcursionFitting : (∀ (K V I : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (T : I → Module.End K V) (χ : I → K) (L : V →ₗ[K] K),
  (∀ i j, Commute (T i) (T j)) → L ≠ 0 →
  (∀ i v, L (T i v) = χ i * L v) →
  let N := fun i => T i - χ i • (1 : Module.End K V)
  let d := Module.finrank K V
  ∃ P : Module.End K V, P * P = P ∧ (∀ i, Commute P (T i)) ∧ L.comp P = L ∧
    LinearMap.range P = (⨅ i, LinearMap.ker (N i ^ d)) ∧
    LinearMap.ker P = (⨆ i, LinearMap.range (N i ^ d)) ∧
    ∃ v : V, v ≠ 0 ∧ P v = v ∧ ∀ i, T i v = χ i • v) := by
  intro K V I _ _ _ _ T χ L hcomm hLne hL
  classical
  dsimp only
  set d := Module.finrank K V with hddef
  set N : I → Module.End K V := fun i => T i - χ i • (1 : Module.End K V) with hNdef
  have hNcomm : ∀ i j, Commute (N i) (N j) := by
    intro i j
    show Commute (T i - χ i • (1 : Module.End K V))
      (T j - χ j • (1 : Module.End K V))
    exact auxCommuteN (auxCommuteN (hcomm j i)).symm
  have hLN : ∀ i z, L (N i z) = 0 := by
    intro i z
    show L ((T i - χ i • (1 : Module.End K V)) z) = 0
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      map_sub, map_smul, hL i z, smul_eq_mul, sub_self]
  obtain ⟨v0, hv0⟩ : ∃ v, L v ≠ 0 := by
    by_contra h
    push_neg at h
    exact hLne (LinearMap.ext h)
  have hv0ne : v0 ≠ 0 := fun h => hv0 (by rw [h, map_zero])
  have hdpos : 0 < d := by
    haveI : Nontrivial V := ⟨v0, 0, hv0ne⟩
    exact Module.finrank_pos
  obtain ⟨FW, hFW⟩ : ∃ F : Finset I,
      (⨅ i ∈ F, LinearMap.ker (N i ^ d)) = ⨅ i, LinearMap.ker (N i ^ d) := by
    have hne : {n : ℕ | ∃ F : Finset I,
        Module.finrank K ↥(⨅ i ∈ F, LinearMap.ker (N i ^ d)) = n}.Nonempty :=
      ⟨_, ∅, rfl⟩
    obtain ⟨F, hF⟩ := Nat.sInf_mem hne
    have hmin : ∀ G : Finset I,
        Module.finrank K ↥(⨅ i ∈ F, LinearMap.ker (N i ^ d)) ≤
          Module.finrank K ↥(⨅ i ∈ G, LinearMap.ker (N i ^ d)) := by
      intro G
      rw [hF]
      exact Nat.sInf_le ⟨G, rfl⟩
    refine ⟨F, le_antisymm ?_ ?_⟩
    · apply le_iInf
      intro i
      have h1 : (⨅ j ∈ F, LinearMap.ker (N j ^ d)) ⊓ LinearMap.ker (N i ^ d) =
          ⨅ j ∈ insert i F, LinearMap.ker (N j ^ d) := by
        ext x
        simp only [Submodule.mem_inf, Submodule.mem_iInf, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩ j (rfl | hj)
          · exact h2
          · exact (Submodule.mem_iInf _).mp h1 j hj
        · intro h
          constructor
          · apply (Submodule.mem_iInf _).mpr
            intro j hj
            exact h j (Or.inr hj)
          · exact h i (Or.inl rfl)
      have hle : (⨅ j ∈ F, LinearMap.ker (N j ^ d)) ⊓ LinearMap.ker (N i ^ d) ≤
          ⨅ j ∈ F, LinearMap.ker (N j ^ d) := inf_le_left
      have hfin : Module.finrank K ↥((⨅ j ∈ F, LinearMap.ker (N j ^ d)) ⊓ LinearMap.ker (N i ^ d)) =
          Module.finrank K ↥(⨅ j ∈ F, LinearMap.ker (N j ^ d)) := by
        apply le_antisymm
        · exact Submodule.finrank_mono hle
        · rw [h1]
          exact hmin (insert i F)
      have heq := Submodule.eq_of_le_of_finrank_eq hle hfin
      exact inf_eq_left.mp heq
    · apply le_iInf
      intro i
      apply le_iInf
      intro _
      exact iInf_le _ i
  obtain ⟨GU, hGU⟩ : ∃ G : Finset I,
      (⨆ i ∈ G, LinearMap.range (N i ^ d)) = ⨆ i, LinearMap.range (N i ^ d) := by
    have hne : {n : ℕ | ∃ G : Finset I,
        Module.finrank K ↥(⨆ i ∈ G, LinearMap.range (N i ^ d)) = n}.Nonempty :=
      ⟨_, ∅, rfl⟩
    have hbdd : BddAbove {n : ℕ | ∃ G : Finset I,
        Module.finrank K ↥(⨆ i ∈ G, LinearMap.range (N i ^ d)) = n} := by
      refine ⟨d, ?_⟩
      rintro n ⟨G, rfl⟩
      exact Submodule.finrank_le _
    obtain ⟨G, hG⟩ := Nat.sSup_mem hne hbdd
    have hmax : ∀ H : Finset I,
        Module.finrank K ↥(⨆ i ∈ H, LinearMap.range (N i ^ d)) ≤
          Module.finrank K ↥(⨆ i ∈ G, LinearMap.range (N i ^ d)) := by
      intro H
      rw [hG]
      exact le_csSup hbdd ⟨H, rfl⟩
    refine ⟨G, le_antisymm ?_ ?_⟩
    · apply iSup_le
      intro i
      apply iSup_le
      intro _
      exact le_iSup (fun i => LinearMap.range (N i ^ d)) i
    · apply iSup_le
      intro i
      have h1 : (⨆ j ∈ G, LinearMap.range (N j ^ d)) ⊔
            LinearMap.range (N i ^ d) =
          ⨆ j ∈ insert i G, LinearMap.range (N j ^ d) := by
        apply le_antisymm
        · apply sup_le
          · apply iSup_le
            intro j
            apply iSup_le
            intro hj
            apply le_iSup_of_le j
            exact le_iSup (fun _ : _ => _) (Finset.mem_insert.mpr (Or.inr hj))
          · apply le_iSup_of_le i
            exact le_iSup (fun _ : _ => _) (Finset.mem_insert.mpr (Or.inl rfl))
        · apply iSup_le
          intro j
          apply iSup_le
          intro hj
          rw [Finset.mem_insert] at hj
          rcases hj with rfl | hj
          · exact le_sup_right
          · apply le_trans _ le_sup_left
            apply le_iSup_of_le j
            exact le_iSup (fun _ : _ => _) hj
      have hle : (⨆ j ∈ G, LinearMap.range (N j ^ d)) ≤
          (⨆ j ∈ G, LinearMap.range (N j ^ d)) ⊔ LinearMap.range (N i ^ d) :=
        le_sup_left
      have hfin : Module.finrank K ↥((⨆ j ∈ G, LinearMap.range (N j ^ d)) ⊔
              LinearMap.range (N i ^ d)) =
          Module.finrank K ↥(⨆ j ∈ G, LinearMap.range (N j ^ d)) := by
        apply le_antisymm
        · rw [h1]
          exact hmax (insert i G)
        · exact Submodule.finrank_mono hle
      have heq := Submodule.eq_of_le_of_finrank_eq hle hfin.symm
      exact sup_eq_left.mp heq.symm
  set F := FW ∪ GU with hFdef
  have hWF : (⨅ i ∈ F, LinearMap.ker (N i ^ d)) =
      ⨅ i, LinearMap.ker (N i ^ d) := by
    apply le_antisymm
    · calc (⨅ i ∈ F, LinearMap.ker (N i ^ d)) ≤
            ⨅ i ∈ FW, LinearMap.ker (N i ^ d) := by
            apply le_iInf
            intro i
            apply le_iInf
            intro hi
            apply iInf_le_of_le i
            apply iInf_le
            exact Finset.mem_union_left GU hi
        _ = ⨅ i, LinearMap.ker (N i ^ d) := hFW
    · apply le_iInf
      intro i
      apply le_iInf
      intro _
      exact iInf_le _ i
  have hUF : (⨆ i ∈ F, LinearMap.range (N i ^ d)) =
      ⨆ i, LinearMap.range (N i ^ d) := by
    apply le_antisymm
    · apply iSup_le
      intro i
      apply iSup_le
      intro _
      exact le_iSup (fun i => LinearMap.range (N i ^ d)) i
    · calc (⨆ i, LinearMap.range (N i ^ d)) =
            ⨆ i ∈ GU, LinearMap.range (N i ^ d) := hGU.symm
        _ ≤ ⨆ i ∈ F, LinearMap.range (N i ^ d) := by
            apply iSup_le
            intro i
            apply iSup_le
            intro hi
            apply le_iSup_of_le i
            exact le_iSup (fun _ : _ => _) (Finset.mem_union_right FW hi)
  obtain ⟨P, hPidem, hPrange, hPker, hPcomm⟩ := auxFamily T χ hcomm F
  have hPrange' : LinearMap.range P = ⨅ i, LinearMap.ker (N i ^ d) := by
    rw [hPrange]
    exact hWF
  have hPker' : LinearMap.ker P = ⨆ i, LinearMap.range (N i ^ d) := by
    rw [hPker]
    exact hUF
  have hLkerU : (⨆ i, LinearMap.range (N i ^ d)) ≤ LinearMap.ker L := by
    apply iSup_le
    intro i
    rintro x ⟨y, rfl⟩
    show L ((N i ^ d) y) = 0
    obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [hd', pow_succ']
    show L ((N i * N i ^ d') y) = 0
    rw [Module.End.mul_apply]
    exact hLN i _
  have hLP : L.comp P = L := by
    ext v
    show L (P v) = L v
    have hdiff : v - P v ∈ LinearMap.ker L := by
      apply hLkerU
      rw [← hPker']
      show P (v - P v) = 0
      rw [map_sub]
      have hfix : P (P v) = P v := by
        have h1 := congrFun (congrArg DFunLike.coe hPidem) v
        simpa [Module.End.mul_apply] using h1
      rw [hfix, sub_self]
    have h1 : L (v - P v) = 0 := hdiff
    rw [map_sub, sub_eq_zero] at h1
    exact h1.symm
  have hWne : (⨅ i, LinearMap.ker (N i ^ d)) ≠ ⊥ := by
    intro hW
    apply hLne
    rw [← hLP]
    ext v
    show L (P v) = 0
    have hPv : P v ∈ (⨅ i, LinearMap.ker (N i ^ d)) := by
      rw [← hPrange']
      exact ⟨v, rfl⟩
    rw [hW] at hPv
    have : P v = 0 := hPv
    rw [this, map_zero]
  obtain ⟨FK, hFKmin⟩ : ∃ F : Finset I, ∀ G : Finset I,
      Module.finrank K ↥((⨅ i, LinearMap.ker (N i ^ d)) ⊓
        ⨅ i ∈ F, LinearMap.ker (N i)) ≤
      Module.finrank K ↥((⨅ i, LinearMap.ker (N i ^ d)) ⊓
        ⨅ i ∈ G, LinearMap.ker (N i)) := by
    have hne : {n : ℕ | ∃ F : Finset I,
        Module.finrank K ↥((⨅ i, LinearMap.ker (N i ^ d)) ⊓
          ⨅ i ∈ F, LinearMap.ker (N i)) = n}.Nonempty :=
      ⟨_, ∅, rfl⟩
    obtain ⟨F, hF⟩ := Nat.sInf_mem hne
    refine ⟨F, fun G => ?_⟩
    rw [hF]
    exact Nat.sInf_le ⟨G, rfl⟩
  set Ksub := (⨅ i, LinearMap.ker (N i ^ d)) ⊓
    ⨅ i ∈ FK, LinearMap.ker (N i) with hKdef
  have hKle : ∀ i, Ksub ≤ LinearMap.ker (N i) := by
    intro i
    have h1 : Ksub ⊓ LinearMap.ker (N i) =
        (⨅ j, LinearMap.ker (N j ^ d)) ⊓
          ⨅ j ∈ insert i FK, LinearMap.ker (N j) := by
      ext x
      simp only [hKdef, Submodule.mem_inf, Submodule.mem_iInf, Finset.mem_insert]
      constructor
      · rintro ⟨⟨hW, hF⟩, hi⟩
        exact ⟨hW, fun j hj => by
          rcases hj with rfl | hj
          · exact hi
          · exact (Submodule.mem_iInf _).mp hF j hj⟩
      · rintro ⟨hW, hF⟩
        exact ⟨⟨hW, fun j hj => hF j (Or.inr hj)⟩, hF i (Or.inl rfl)⟩
    have hle : Ksub ⊓ LinearMap.ker (N i) ≤ Ksub := inf_le_left
    have hfin : Module.finrank K ↥(Ksub ⊓ LinearMap.ker (N i)) =
        Module.finrank K ↥Ksub := by
      apply le_antisymm
      · exact Submodule.finrank_mono hle
      · rw [h1]
        exact hFKmin (insert i FK)
    have heq := Submodule.eq_of_le_of_finrank_eq hle hfin
    exact inf_eq_left.mp heq
  have hKne : ∀ G : Finset I,
      ((⨅ i, LinearMap.ker (N i ^ d)) ⊓
        ⨅ i ∈ G, LinearMap.ker (N i)) ≠ ⊥ := by
    intro G
    induction G using Finset.induction with
    | empty =>
      have hempty : (⨅ i ∈ (∅ : Finset I), LinearMap.ker (N i)) = ⊤ := by
        ext x
        simp [Submodule.mem_iInf]
      rw [hempty, inf_top_eq]
      exact hWne
    | insert a G ha ih =>
      intro hbot
      set K := (⨅ i, LinearMap.ker (N i ^ d)) ⊓
        ⨅ i ∈ G, LinearMap.ker (N i) with hK2def
      have hKbot : K ⊓ LinearMap.ker (N a) = ⊥ := by
        have h1 : (⨅ i, LinearMap.ker (N i ^ d)) ⊓
              ⨅ i ∈ insert a G, LinearMap.ker (N i) =
            K ⊓ LinearMap.ker (N a) := by
          ext x
          simp only [hK2def, Submodule.mem_inf, Submodule.mem_iInf, Finset.mem_insert]
          constructor
          · rintro ⟨hW, hF⟩
            exact ⟨⟨hW, fun j hj => hF j (Or.inr hj)⟩, hF a (Or.inl rfl)⟩
          · rintro ⟨⟨hW, hF⟩, ha⟩
            exact ⟨hW, fun j hj => by
              rcases hj with rfl | hj
              · exact ha
              · exact (Submodule.mem_iInf _).mp hF j hj⟩
        rw [← h1]
        exact hbot
      have hKinv : ∀ x ∈ K, N a x ∈ K := by
        intro x hx
        constructor
        · apply (Submodule.mem_iInf _).mpr
          intro i
          have hxW : x ∈ LinearMap.ker (N i ^ d) :=
            (Submodule.mem_iInf _).mp hx.1 i
          show (N i ^ d) (N a x) = 0
          have hcom : Commute (N a) (N i ^ d) := (hNcomm a i).pow_right _
          have h1 := congrFun (congrArg DFunLike.coe hcom.eq) x
          simp only [Module.End.mul_apply] at h1
          rw [← h1]
          have hx0 : (N i ^ d) x = 0 := hxW
          rw [hx0, map_zero]
        · apply (Submodule.mem_iInf _).mpr
          intro j
          apply (Submodule.mem_iInf _).mpr
          intro hj
          have hxj : x ∈ LinearMap.ker (N j) :=
            (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hx.2 j) hj
          show N j (N a x) = 0
          have hcom := hNcomm a j
          have h1 := congrFun (congrArg DFunLike.coe hcom.eq) x
          simp only [Module.End.mul_apply] at h1
          rw [← h1]
          have hx0 : N j x = 0 := hxj
          rw [hx0, map_zero]
      have hinj : ∀ x ∈ K, N a x = 0 → x = 0 := by
        intro x hx hx0
        have h1 : x ∈ K ⊓ LinearMap.ker (N a) := ⟨hx, hx0⟩
        rw [hKbot] at h1
        exact h1
      have hiter : ∀ n : ℕ, ∀ x ∈ K, (N a ^ n) x = 0 → x = 0 := by
        intro n
        induction n with
        | zero =>
          intro x _ hx
          simpa using hx
        | succ n ih =>
          intro x hx hx0
          have h1 : (N a ^ n) (N a x) = 0 := by
            have h2 : (N a ^ (n + 1)) x = (N a ^ n) (N a x) := by
              rw [pow_succ]
              simp [Module.End.mul_apply]
            rw [← h2]
            exact hx0
          have h2 : N a x = 0 := ih (N a x) (hKinv x hx) h1
          exact hinj x hx h2
      obtain ⟨x, hxK, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ih
      apply hxne
      apply hiter d x hxK
      have hxW : x ∈ LinearMap.ker (N a ^ d) := (Submodule.mem_iInf _).mp hxK.1 a
      exact hxW
  obtain ⟨v, hvK, hvne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (hKne FK)
  refine ⟨P, hPidem, fun i => hPcomm (T i) (fun j _ => hcomm i j), hLP,
    hPrange', hPker', v, hvne, ?_, ?_⟩
  · have hvW : v ∈ LinearMap.range P := by
      rw [hPrange']
      exact hvK.1
    obtain ⟨x, hx⟩ := hvW
    rw [← hx]
    have h1 := congrFun (congrArg DFunLike.coe hPidem) x
    simpa [Module.End.mul_apply] using h1
  · intro i
    have hv0 : N i v = 0 := hKle i hvK
    show T i v = χ i • v
    have h1 : (T i - χ i • (1 : Module.End K V)) v = 0 := hv0
    simp only [LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, sub_eq_zero] at h1
    exact h1
