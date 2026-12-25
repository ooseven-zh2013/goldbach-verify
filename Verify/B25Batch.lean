import Mathlib


theorem giugaFactorDeepAux :
    (∑ x ∈ ({2, 3, 7, 43, 2053, 15011} : Finset ℕ), (x : ℚ)⁻¹) -
      (∏ x ∈ ({2, 3, 7, 43, 2053, 15011} : Finset ℕ), (x : ℚ))⁻¹ = 1 := by
  norm_num [Finset.sum_insert, Finset.sum_singleton,
    Finset.prod_insert, Finset.prod_singleton]

theorem Conjectures.PaperProblems.GiugaPrescribedFactorDeepValues : (∀ n : ℕ, n ∈ ({2053, 15011} : Finset ℕ) → ∃ (S : Finset ℕ) (v : ℕ), 0 < v ∧ (∀ x ∈ S, 1 < x) ∧ (∑ x ∈ S, (x : ℚ)⁻¹) - (∏ x ∈ S, (x : ℚ))⁻¹ = (v : ℚ) ∧ n ∈ S) := by
  have h1 : (∀ x ∈ ({2, 3, 7, 43, 2053, 15011} : Finset ℕ), 1 < x) ∧
      (∑ x ∈ ({2, 3, 7, 43, 2053, 15011} : Finset ℕ), (x : ℚ)⁻¹) -
        (∏ x ∈ ({2, 3, 7, 43, 2053, 15011} : Finset ℕ), (x : ℚ))⁻¹ = 1 := by
    constructor
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · exact giugaFactorDeepAux
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl <;>
    exact ⟨{2, 3, 7, 43, 2053, 15011}, 1, one_pos, h1.1,
      by simpa only [Nat.cast_one] using h1.2, by decide⟩


theorem giugaFactorPairAux :
    (∑ x ∈ ({2, 3, 7, 43, 1825, 173471} : Finset ℕ), (x : ℚ)⁻¹) -
      (∏ x ∈ ({2, 3, 7, 43, 1825, 173471} : Finset ℕ), (x : ℚ))⁻¹ = 1 := by
  norm_num [Finset.sum_insert, Finset.sum_singleton,
    Finset.prod_insert, Finset.prod_singleton]

theorem Conjectures.PaperProblems.GiugaPrescribedFactorPairValues : (∀ n : ℕ, n ∈ ({1825, 173471} : Finset ℕ) → ∃ (S : Finset ℕ) (v : ℕ), 0 < v ∧ (∀ x ∈ S, 1 < x) ∧ (∑ x ∈ S, (x : ℚ)⁻¹) - (∏ x ∈ S, (x : ℚ))⁻¹ = (v : ℚ) ∧ n ∈ S) := by
  have h1 : (∀ x ∈ ({2, 3, 7, 43, 1825, 173471} : Finset ℕ), 1 < x) ∧
      (∑ x ∈ ({2, 3, 7, 43, 1825, 173471} : Finset ℕ), (x : ℚ)⁻¹) -
        (∏ x ∈ ({2, 3, 7, 43, 1825, 173471} : Finset ℕ), (x : ℚ))⁻¹ = 1 := by
    constructor
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · exact giugaFactorPairAux
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl <;>
    exact ⟨{2, 3, 7, 43, 1825, 173471}, 1, one_pos, h1.1,
      by simpa only [Nat.cast_one] using h1.2, by decide⟩


theorem giugaFactorWideAux :
    (∑ x ∈ ({2, 3, 7, 43, 1945, 25271} : Finset ℕ), (x : ℚ)⁻¹) -
      (∏ x ∈ ({2, 3, 7, 43, 1945, 25271} : Finset ℕ), (x : ℚ))⁻¹ = 1 := by
  norm_num [Finset.sum_insert, Finset.sum_singleton,
    Finset.prod_insert, Finset.prod_singleton]

theorem Conjectures.PaperProblems.GiugaPrescribedFactorWideValues : (∀ n : ℕ, n ∈ ({1945, 25271} : Finset ℕ) → ∃ (S : Finset ℕ) (v : ℕ), 0 < v ∧ (∀ x ∈ S, 1 < x) ∧ (∑ x ∈ S, (x : ℚ)⁻¹) - (∏ x ∈ S, (x : ℚ))⁻¹ = (v : ℚ) ∧ n ∈ S) := by
  have h1 : (∀ x ∈ ({2, 3, 7, 43, 1945, 25271} : Finset ℕ), 1 < x) ∧
      (∑ x ∈ ({2, 3, 7, 43, 1945, 25271} : Finset ℕ), (x : ℚ)⁻¹) -
        (∏ x ∈ ({2, 3, 7, 43, 1945, 25271} : Finset ℕ), (x : ℚ))⁻¹ = 1 := by
    constructor
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · exact giugaFactorWideAux
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl <;>
    exact ⟨{2, 3, 7, 43, 1945, 25271}, 1, one_pos, h1.1,
      by simpa only [Nat.cast_one] using h1.2, by decide⟩


theorem Conjectures.PaperProblems.MarkelDistinctDerivedSquareConjugate : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ (p : ℕ) (z : G), p.Prime ∧ Odd p ∧ orderOf z = p ∧ z ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ∧ z ^ 2 ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ∧ IsConj z (z ^ 2) ∧ z ^ 2 ≠ z) := by
  intro G _ _ hdist ⟨z0, hz0⟩
  have hder : ∃ (p : ℕ) (z : G), p.Prime ∧ Odd p ∧ z ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ∧ orderOf z = p := by
    have hodd : ∃ (z : G) (p : ℕ), p.Prime ∧ Odd p ∧ orderOf z = p := by
      classical
      have hcore : ∃ z : G, z ≠ z⁻¹ := by
        by_cases hex : ∃ z : G, z ≠ z⁻¹
        · exact hex
        exfalso
        push_neg at hex
        have hcomm : ∀ a b : G, a * b = b * a := by
          intro a b
          calc a * b = (a * b)⁻¹ := hex _
            _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
            _ = b * a := by rw [← hex a, ← hex b]
        have hone : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 := by
          have key1 : (ConjClasses.mk (1 : G)).carrier = {1} := by
            ext h
            constructor
            · intro hh
              have hmk : ConjClasses.mk h = ConjClasses.mk (1 : G) :=
                ConjClasses.mem_carrier_iff_mk_eq.mp hh
              have hconj : IsConj h (1 : G) := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
              exact Set.mem_singleton_iff.mpr (isConj_one_left.mp hconj)
            · intro hh
              rw [Set.mem_singleton_iff] at hh
              subst hh
              exact ConjClasses.mem_carrier_mk
          rw [key1]
          simp
        have hsing : (ConjClasses.mk z0).carrier = {z0} := by
          ext x
          constructor
          · intro hx
            have hmk : ConjClasses.mk x = ConjClasses.mk z0 :=
              ConjClasses.mem_carrier_iff_mk_eq.mp hx
            have hconj : IsConj x z0 := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
            obtain ⟨c, hc⟩ := isConj_iff.mp hconj
            apply Set.mem_singleton_iff.mpr
            calc x = c * x * c⁻¹ := by rw [hcomm c x]; group
              _ = z0 := hc
          · intro hx
            rw [Set.mem_singleton_iff] at hx
            subst hx
            exact ConjClasses.mem_carrier_mk
        have hcard : Nat.card (ConjClasses.mk z0).carrier = 1 := by
          rw [hsing]
          simp
        have hmk : ConjClasses.mk z0 = ConjClasses.mk (1 : G) :=
          hdist _ _ (by rw [hcard, hone])
        exact hz0 (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hmk))
      have heven : Even (Nat.card G) := by
        obtain ⟨z, hz⟩ := hcore
        have key : ∀ x y : G, x ∈ (ConjClasses.mk y).carrier →
            x⁻¹ ∈ (ConjClasses.mk y⁻¹).carrier := by
          intro x y hx
          rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hx ⊢
          obtain ⟨c, hc⟩ := isConj_iff.mp hx
          rw [isConj_iff]
          exact ⟨c, by rw [← hc]; group⟩
        have hsize : Nat.card (ConjClasses.mk z⁻¹).carrier =
            Nat.card (ConjClasses.mk z).carrier :=
          Nat.card_congr
            { toFun := fun x => ⟨x.1⁻¹, by
                have h := key x.1 z⁻¹ x.2
                simpa using h⟩
              invFun := fun x => ⟨x.1⁻¹, key x.1 z x.2⟩
              left_inv := fun x => by ext; simp
              right_inv := fun x => by ext; simp }
        have hmk : ConjClasses.mk z⁻¹ = ConjClasses.mk z := hdist _ _ hsize
        have hconj : IsConj z z⁻¹ := ConjClasses.mk_eq_mk_iff_isConj.mp hmk.symm
        obtain ⟨c, hc⟩ := isConj_iff.mp hconj
        have hc2 : c ^ 2 * z = z * c ^ 2 := by
          have h1 : c * z = z⁻¹ * c := by
            have h := congrArg (fun w => w * c) hc
            simpa [mul_assoc] using h
          have h2 : c * z⁻¹ = z * c := by
            have e : c * z⁻¹ * c⁻¹ = z := by
              have ee : c * z⁻¹ * c⁻¹ = (c * z * c⁻¹)⁻¹ := by group
              rw [ee, hc, inv_inv]
            have h := congrArg (fun w => w * c) e
            simpa [mul_assoc] using h
          calc c ^ 2 * z = c * (c * z) := by rw [sq, mul_assoc]
            _ = c * (z⁻¹ * c) := by rw [h1]
            _ = (c * z⁻¹) * c := by rw [mul_assoc]
            _ = (z * c) * c := by rw [h2]
            _ = z * c ^ 2 := by rw [sq, mul_assoc]
        by_cases hev : Even (orderOf c)
        · obtain ⟨k, hk⟩ := hev
          obtain ⟨m, hm⟩ := orderOf_dvd_natCard c
          exact ⟨k * m, by rw [hm, hk]; ring⟩
        · exfalso
          have hcop : Nat.Coprime 2 (orderOf c) :=
            (Nat.prime_two.coprime_iff_not_dvd).mpr
              (fun hdvd => hev (even_iff_two_dvd.mpr hdvd))
          obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
          have hcomm : c * z = z * c := by
            have h := (show Commute (c ^ 2) z from hc2).pow_left m
            rw [hm] at h
            exact h
          have hzz : z⁻¹ = z := by
            calc z⁻¹ = c * z * c⁻¹ := hc.symm
              _ = z := by rw [hcomm]; group
          exact hz hzz.symm
      obtain ⟨c, hcne, hodd⟩ : ∃ c : ConjClasses G, c ≠ ConjClasses.mk (1 : G) ∧ Odd (Nat.card c.carrier) := by
        by_contra hcon
        push_neg at hcon
        have hone : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 := by
          have key1 : (ConjClasses.mk (1 : G)).carrier = {1} := by
            ext h
            constructor
            · intro hh
              have hmk : ConjClasses.mk h = ConjClasses.mk (1 : G) :=
                ConjClasses.mem_carrier_iff_mk_eq.mp hh
              have hconj : IsConj h (1 : G) := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
              exact Set.mem_singleton_iff.mpr (isConj_one_left.mp hconj)
            · intro hh
              rw [Set.mem_singleton_iff] at hh
              subst hh
              exact ConjClasses.mem_carrier_mk
          rw [key1]
          simp
        have hsum := sum_conjClasses_card_eq_card G
        have hconv : ∀ c : ConjClasses G, c.carrier.toFinset.card = Nat.card c.carrier := by
          intro c
          rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
        have hsum2 : (∑ c : ConjClasses G, Nat.card c.carrier) = Fintype.card G := by
          rw [← hsum]
          exact Finset.sum_congr rfl (fun c _ => (hconv c).symm)
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun c : ConjClasses G => Nat.card c.carrier) (Finset.mem_univ (ConjClasses.mk (1 : G)))
        rw [hsum2] at hsplit
        have hevsum : Even (∑ c ∈ Finset.univ.erase (ConjClasses.mk (1 : G)),
            Nat.card c.carrier) := by
          apply Finset.even_sum
          intro c hc
          rw [Finset.mem_erase] at hc
          exact hcon c hc.1
        obtain ⟨k, hk⟩ := heven
        obtain ⟨m, hm⟩ := hevsum
        rw [hone, hm] at hsplit
        have hcard : Fintype.card G = Nat.card G := (Nat.card_eq_fintype_card).symm
        rw [hcard, hk] at hsplit
        omega

      have hone : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 := by
        have key1 : (ConjClasses.mk (1 : G)).carrier = {1} := by
          ext h
          constructor
          · intro hh
            have hmk : ConjClasses.mk h = ConjClasses.mk (1 : G) :=
              ConjClasses.mem_carrier_iff_mk_eq.mp hh
            have hconj : IsConj h (1 : G) := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
            exact Set.mem_singleton_iff.mpr (isConj_one_left.mp hconj)
          · intro hh
            rw [Set.mem_singleton_iff] at hh
            subst hh
            exact ConjClasses.mem_carrier_mk
        rw [key1]
        simp
      have hcard_ne_one : Nat.card c.carrier ≠ 1 := by
        intro h
        apply hcne
        apply hdist
        rw [h, hone]
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hcard_ne_one
      have hoddp : Odd p := by
        rcases hp.eq_two_or_odd with rfl | hoddp
        · exfalso
          obtain ⟨k, hk⟩ := hodd
          obtain ⟨m, hm⟩ := hpdvd
          omega
        · exact Nat.odd_iff.mpr hoddp
      have hpdvdG : p ∣ Nat.card G := by
        apply dvd_trans hpdvd
        obtain ⟨x, rfl⟩ := ConjClasses.exists_rep c
        have h : Nat.card (MulAction.orbit (ConjAct G) x) *
            Nat.card (MulAction.stabilizer (ConjAct G) x) = Nat.card (ConjAct G) := by
          rw [← Nat.card_prod]
          exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (ConjAct G) x)
        rw [ConjAct.orbit_eq_carrier_conjClasses] at h
        refine ⟨Nat.card (MulAction.stabilizer (ConjAct G) x), ?_⟩
        rw [h]
        exact Nat.card_congr ConjAct.toConjAct.toEquiv
      haveI : Fact p.Prime := ⟨hp⟩
      obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hpdvdG
      exact ⟨z, p, hp, hoddp, hz⟩
    have hinv : ∀ z : G, ∃ c : G, c * z * c⁻¹ = z⁻¹ ∧ c ^ 2 * z = z * c ^ 2 := by
      intro z
      have key : ∀ x y : G, x ∈ (ConjClasses.mk y).carrier →
          x⁻¹ ∈ (ConjClasses.mk y⁻¹).carrier := by
        intro x y hx
        rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hx ⊢
        obtain ⟨c, hc⟩ := isConj_iff.mp hx
        rw [isConj_iff]
        exact ⟨c, by rw [← hc]; group⟩
      have hsize : Nat.card (ConjClasses.mk z⁻¹).carrier =
          Nat.card (ConjClasses.mk z).carrier :=
        Nat.card_congr
          { toFun := fun x => ⟨x.1⁻¹, by
              have h := key x.1 z⁻¹ x.2
              simpa using h⟩
            invFun := fun x => ⟨x.1⁻¹, key x.1 z x.2⟩
            left_inv := fun x => by ext; simp
            right_inv := fun x => by ext; simp }
      have hmk : ConjClasses.mk z⁻¹ = ConjClasses.mk z := hdist _ _ hsize
      have hconj : IsConj z z⁻¹ := ConjClasses.mk_eq_mk_iff_isConj.mp hmk.symm
      obtain ⟨c, hc⟩ := isConj_iff.mp hconj
      refine ⟨c, hc, ?_⟩
      have h1 : c * z = z⁻¹ * c := by
        have h := congrArg (fun w => w * c) hc
        simpa [mul_assoc] using h
      have h2 : c * z⁻¹ = z * c := by
        have e : c * z⁻¹ * c⁻¹ = z := by
          have ee : c * z⁻¹ * c⁻¹ = (c * z * c⁻¹)⁻¹ := by group
          rw [ee, hc, inv_inv]
        have h := congrArg (fun w => w * c) e
        simpa [mul_assoc] using h
      calc c ^ 2 * z = c * (c * z) := by rw [sq, mul_assoc]
        _ = c * (z⁻¹ * c) := by rw [h1]
        _ = (c * z⁻¹) * c := by rw [mul_assoc]
        _ = (z * c) * c := by rw [h2]
        _ = z * c ^ 2 := by rw [sq, mul_assoc]
    obtain ⟨w, p, hp, hpodd, hword⟩ := hodd
    obtain ⟨c, hc, -⟩ := hinv w
    have hxmem : c * w * c⁻¹ * w⁻¹ ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top c) (Subgroup.mem_top w)
    have hxeq : c * w * c⁻¹ * w⁻¹ = w⁻¹ * w⁻¹ := by rw [hc]
    have hwsq : w ^ 2 ≠ 1 := by
      intro h
      have hdvd : orderOf w ∣ 2 := orderOf_dvd_of_pow_eq_one h
      rw [hword] at hdvd
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      obtain ⟨k, hk⟩ := hpodd
      have h2 := hp.two_le
      omega
    have hx1 : c * w * c⁻¹ * w⁻¹ ≠ 1 := by
      intro h
      apply hwsq
      calc w ^ 2 = (w⁻¹ * w⁻¹)⁻¹ := by group
        _ = 1 := by rw [← hxeq, h, inv_one]
    have hxpow : (c * w * c⁻¹ * w⁻¹) ^ p = 1 := by
      rw [hxeq]
      calc (w⁻¹ * w⁻¹) ^ p = ((w ^ 2)⁻¹) ^ p := by congr 1; group
        _ = ((w ^ 2) ^ p)⁻¹ := by rw [inv_pow]
        _ = ((w ^ p) ^ 2)⁻¹ := by rw [← pow_mul, mul_comm 2 p, pow_mul]
        _ = 1 := by rw [← hword, pow_orderOf_eq_one]; norm_num
    have hdvd : orderOf (c * w * c⁻¹ * w⁻¹) ∣ p := orderOf_dvd_of_pow_eq_one hxpow
    have hord : orderOf (c * w * c⁻¹ * w⁻¹) = p := by
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h
      · exfalso
        apply hx1
        have hpow := pow_orderOf_eq_one (c * w * c⁻¹ * w⁻¹)
        rw [h, pow_one] at hpow
        exact hpow
      · exact h
    exact ⟨p, c * w * c⁻¹ * w⁻¹, hp, hpodd, hxmem, hord⟩
  have hcop : ∀ (z : G) (k : ℕ), Nat.Coprime k (orderOf z) →
      IsConj z (z ^ k) := by
    intro z k hk
    classical
    obtain ⟨l, hl⟩ := exists_pow_eq_self_of_coprime hk
    have hpow : ∀ (c x : G) (n : ℕ), c * x ^ n * c⁻¹ = (c * x * c⁻¹) ^ n := by
      intro c x n
      induction n with
      | zero => simp
      | succ n ih =>
        calc c * x ^ (n + 1) * c⁻¹ = (c * x ^ n * c⁻¹) * (c * x * c⁻¹) := by
              rw [pow_succ]; group
          _ = (c * x * c⁻¹) ^ (n + 1) := by rw [ih, pow_succ]
    have hmem : ∀ {x y : G}, x ∈ (ConjClasses.mk y).carrier ↔
        ∃ c : G, c * x * c⁻¹ = y := by
      intro x y
      rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
      exact isConj_iff
    -- power map from the class of z to the class of z ^ k is surjective
    have hsurj1 : Function.Surjective
        (fun x : (ConjClasses.mk z).carrier =>
          (⟨x.1 ^ k, by
            obtain ⟨c, hc⟩ := hmem.mp x.2
            exact hmem.mpr ⟨c, by rw [hpow, hc]⟩⟩ :
            (ConjClasses.mk (z ^ k)).carrier)) := by
      intro ⟨y, hy⟩
      obtain ⟨c, hc⟩ := hmem.mp hy
      refine ⟨⟨c⁻¹ * z * c, hmem.mpr ⟨c, by group⟩⟩, ?_⟩
      apply Subtype.ext
      show (c⁻¹ * z * c) ^ k = y
      have h := hpow c⁻¹ z k
      simp only [inv_inv] at h
      rw [← h, ← hc]
      group
    -- l-th power map back is surjective since (z ^ k) ^ l = z
    have hsurj2 : Function.Surjective
        (fun y : (ConjClasses.mk (z ^ k)).carrier =>
          (⟨y.1 ^ l, by
            obtain ⟨c, hc⟩ := hmem.mp y.2
            exact hmem.mpr ⟨c, by rw [hpow, hc, hl]⟩⟩ :
            (ConjClasses.mk z).carrier)) := by
      intro ⟨x, hx⟩
      obtain ⟨c, hc⟩ := hmem.mp hx
      refine ⟨⟨c⁻¹ * (z ^ k) * c, hmem.mpr ⟨c, by group⟩⟩, ?_⟩
      apply Subtype.ext
      show (c⁻¹ * (z ^ k) * c) ^ l = x
      have h := hpow c⁻¹ (z ^ k) l
      simp only [inv_inv] at h
      rw [← h, hl, ← hc]
      group
    have hsize : Nat.card (ConjClasses.mk z).carrier =
        Nat.card (ConjClasses.mk (z ^ k)).carrier :=
      le_antisymm (Nat.card_le_card_of_surjective _ hsurj2)
        (Nat.card_le_card_of_surjective _ hsurj1)
    exact ConjClasses.mk_eq_mk_iff_isConj.mp (hdist _ _ hsize)
  obtain ⟨p, z, hp, hpodd, hzmem, hzord⟩ := hder
  have hcop2 : Nat.Coprime 2 (orderOf z) := by
    rw [hzord]
    exact (Nat.coprime_primes (by norm_num) hp).mpr (by
      intro h
      obtain ⟨k, hk⟩ := hpodd
      omega)
  have hz1 : z ≠ 1 := by
    intro h
    rw [h] at hzord
    simp at hzord
    have h2 := hp.two_le
    omega
  have hne : z ^ 2 ≠ z := by
    intro h
    apply hz1
    have h2 := congrArg (fun y => y * z⁻¹) h
    simp only [pow_two, mul_assoc, mul_inv_cancel, mul_one] at h2
    exact h2
  exact ⟨p, z, hp, hpodd, hzord, hzmem, pow_mem hzmem 2, hcop z 2 hcop2, hne⟩


theorem Conjectures.PaperProblems.MarkelDistinctInvolutionClassGeThree : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ z : G, orderOf z = 2 ∧ Odd (Nat.card (ConjClasses.mk z).carrier) ∧ 3 ≤ Nat.card (ConjClasses.mk z).carrier) := by
  intro G _ _ hdist ⟨z0, hz0⟩
  have hinvol : ∃ z : G, orderOf z = 2 ∧
      Odd (Nat.card (ConjClasses.mk z).carrier) := by
    have heven : Even (Nat.card G) := by
      classical
      have hcore : ∃ z : G, z ≠ z⁻¹ := by
        by_cases hex : ∃ z : G, z ≠ z⁻¹
        · exact hex
        exfalso
        push_neg at hex
        have hcomm : ∀ a b : G, a * b = b * a := by
          intro a b
          calc a * b = (a * b)⁻¹ := hex _
            _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
            _ = b * a := by rw [← hex a, ← hex b]
        have hone : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 := by
          have key1 : (ConjClasses.mk (1 : G)).carrier = {1} := by
            ext h
            constructor
            · intro hh
              have hmk : ConjClasses.mk h = ConjClasses.mk (1 : G) :=
                ConjClasses.mem_carrier_iff_mk_eq.mp hh
              have hconj : IsConj h (1 : G) := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
              exact Set.mem_singleton_iff.mpr (isConj_one_left.mp hconj)
            · intro hh
              rw [Set.mem_singleton_iff] at hh
              subst hh
              exact ConjClasses.mem_carrier_mk
          rw [key1]
          simp
        have hsing : (ConjClasses.mk z0).carrier = {z0} := by
          ext x
          constructor
          · intro hx
            have hmk : ConjClasses.mk x = ConjClasses.mk z0 :=
              ConjClasses.mem_carrier_iff_mk_eq.mp hx
            have hconj : IsConj x z0 := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
            obtain ⟨c, hc⟩ := isConj_iff.mp hconj
            apply Set.mem_singleton_iff.mpr
            calc x = c * x * c⁻¹ := by rw [hcomm c x]; group
              _ = z0 := hc
          · intro hx
            rw [Set.mem_singleton_iff] at hx
            subst hx
            exact ConjClasses.mem_carrier_mk
        have hcard : Nat.card (ConjClasses.mk z0).carrier = 1 := by
          rw [hsing]
          simp
        have hmk : ConjClasses.mk z0 = ConjClasses.mk (1 : G) :=
          hdist _ _ (by rw [hcard, hone])
        exact hz0 (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hmk))
      have heven : Even (Nat.card G) := by
        obtain ⟨z, hz⟩ := hcore
        have key : ∀ x y : G, x ∈ (ConjClasses.mk y).carrier →
            x⁻¹ ∈ (ConjClasses.mk y⁻¹).carrier := by
          intro x y hx
          rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hx ⊢
          obtain ⟨c, hc⟩ := isConj_iff.mp hx
          rw [isConj_iff]
          exact ⟨c, by rw [← hc]; group⟩
        have hsize : Nat.card (ConjClasses.mk z⁻¹).carrier =
            Nat.card (ConjClasses.mk z).carrier :=
          Nat.card_congr
            { toFun := fun x => ⟨x.1⁻¹, by
                have h := key x.1 z⁻¹ x.2
                simpa using h⟩
              invFun := fun x => ⟨x.1⁻¹, key x.1 z x.2⟩
              left_inv := fun x => by ext; simp
              right_inv := fun x => by ext; simp }
        have hmk : ConjClasses.mk z⁻¹ = ConjClasses.mk z := hdist _ _ hsize
        have hconj : IsConj z z⁻¹ := ConjClasses.mk_eq_mk_iff_isConj.mp hmk.symm
        obtain ⟨c, hc⟩ := isConj_iff.mp hconj
        have hc2 : c ^ 2 * z = z * c ^ 2 := by
          have h1 : c * z = z⁻¹ * c := by
            have h := congrArg (fun w => w * c) hc
            simpa [mul_assoc] using h
          have h2 : c * z⁻¹ = z * c := by
            have e : c * z⁻¹ * c⁻¹ = z := by
              have ee : c * z⁻¹ * c⁻¹ = (c * z * c⁻¹)⁻¹ := by group
              rw [ee, hc, inv_inv]
            have h := congrArg (fun w => w * c) e
            simpa [mul_assoc] using h
          calc c ^ 2 * z = c * (c * z) := by rw [sq, mul_assoc]
            _ = c * (z⁻¹ * c) := by rw [h1]
            _ = (c * z⁻¹) * c := by rw [mul_assoc]
            _ = (z * c) * c := by rw [h2]
            _ = z * c ^ 2 := by rw [sq, mul_assoc]
        by_cases hev : Even (orderOf c)
        · obtain ⟨k, hk⟩ := hev
          obtain ⟨m, hm⟩ := orderOf_dvd_natCard c
          exact ⟨k * m, by rw [hm, hk]; ring⟩
        · exfalso
          have hcop : Nat.Coprime 2 (orderOf c) :=
            (Nat.prime_two.coprime_iff_not_dvd).mpr
              (fun hdvd => hev (even_iff_two_dvd.mpr hdvd))
          obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
          have hcomm : c * z = z * c := by
            have h := (show Commute (c ^ 2) z from hc2).pow_left m
            rw [hm] at h
            exact h
          have hzz : z⁻¹ = z := by
            calc z⁻¹ = c * z * c⁻¹ := hc.symm
              _ = z := by rw [hcomm]; group
          exact hz hzz.symm
      exact heven
    classical
    by_contra hcon
    push_neg at hcon
    set A : Finset G := Finset.univ.filter (fun x => orderOf x = 2) with hA
    have hAodd : Odd A.card := by
      have hBeven : Even (Finset.univ.filter (fun x : G => x ≠ x⁻¹)).card := by
        have hsum : (∑ _x ∈ Finset.univ.filter (fun x : G => x ≠ x⁻¹), (1 : ZMod 2)) = 0 := by
          apply Finset.sum_involution (fun x _ => x⁻¹)
          · intro x _
            decide
          · intro x hx _
            rw [Finset.mem_filter] at hx
            exact fun h => hx.2 h.symm
          · intro x _
            simp
          · intro x hx
            rw [Finset.mem_filter] at hx ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            intro h
            apply hx.2
            calc x = (x⁻¹)⁻¹ := (inv_inv x).symm
              _ = x⁻¹ := h.symm
        have hzmod : ((Finset.univ.filter (fun x : G => x ≠ x⁻¹)).card : ZMod 2) = 0 := by
          simpa using hsum
        exact ZMod.natCast_eq_zero_iff_even.mp hzmod
      have hsplit : (Finset.univ.filter (fun x : G => x = x⁻¹)).card +
          (Finset.univ.filter (fun x : G => ¬ x = x⁻¹)).card =
          (Finset.univ : Finset G).card :=
        Finset.card_filter_add_card_filter_not _
      have hFeq : Finset.univ.filter (fun x : G => x = x⁻¹) = insert 1 A := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hA]
        constructor
        · intro hx
          by_cases hx1 : x = 1
          · exact Or.inl hx1
          · right
            have hsq : x ^ 2 = 1 := by
              calc x ^ 2 = x * x := pow_two x
                _ = x * x⁻¹ := congrArg (fun y => x * y) hx
                _ = 1 := mul_inv_cancel x
            have hdvd : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
            have hle : orderOf x ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
            have hpos : 0 < orderOf x := (isOfFinOrder_of_finite x).orderOf_pos
            have hne1 : orderOf x ≠ 1 := by
              intro h
              exact hx1 (orderOf_eq_one_iff.mp h)
            omega
        · rintro (rfl | hx)
          · simp
          · have hsq : x * x = 1 := by
              have h := pow_orderOf_eq_one x
              rw [hx, pow_two] at h
              exact h
            exact eq_inv_of_mul_eq_one_left hsq
      have h1A : (1 : G) ∉ A := by
        rw [hA]
        simp
      rw [hFeq, Finset.card_insert_of_notMem h1A] at hsplit
      have hcardG : Fintype.card G = Nat.card G := (Nat.card_eq_fintype_card).symm
      have huniv : (Finset.univ : Finset G).card = Nat.card G := by
        rw [Finset.card_univ, hcardG]
      obtain ⟨k, hk⟩ := heven
      have hBeven2 : Even (Finset.univ.filter (fun x : G => ¬ x = x⁻¹)).card := hBeven
      obtain ⟨m, hm⟩ := hBeven2
      rw [huniv, hk] at hsplit
      exact ⟨k - m - 1, by omega⟩
    have hfiber : A.card = ∑ c ∈ A.image (fun x => ConjClasses.mk x),
        (A.filter (fun x => ConjClasses.mk x = c)).card :=
      Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem _ hx)
    have hevensum : Even A.card := by
      rw [hfiber]
      apply Finset.even_sum
      intro c hc
      rw [Finset.mem_image] at hc
      obtain ⟨a, ha, rfl⟩ := hc
      rw [hA, Finset.mem_filter] at ha
      have hfibereq : A.filter (fun x => ConjClasses.mk x = ConjClasses.mk a) =
          (ConjClasses.mk a).carrier.toFinset := by
        ext x
        simp only [Finset.mem_filter, Set.mem_toFinset]
        constructor
        · intro hx
          exact ConjClasses.mem_carrier_iff_mk_eq.mpr hx.2
        · intro hx
          refine ⟨?_, ConjClasses.mem_carrier_iff_mk_eq.mp hx⟩
          rw [hA, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hmk : ConjClasses.mk x = ConjClasses.mk a :=
            ConjClasses.mem_carrier_iff_mk_eq.mp hx
          have hconj : IsConj x a := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
          obtain ⟨g, hg⟩ := isConj_iff.mp hconj
          have hxeq : x = g⁻¹ * a * g := by
            calc x = g⁻¹ * (g * x * g⁻¹) * g := by group
              _ = g⁻¹ * a * g := by rw [hg]
          have ha2 : a ^ 2 = 1 := by
            have h := pow_orderOf_eq_one a
            rwa [ha.2] at h
          have ha1 : a ≠ 1 := by
            intro h
            rw [h] at ha
            simp at ha
          have hsq : x ^ 2 = 1 := by
            calc x ^ 2 = g⁻¹ * a ^ 2 * g := by rw [hxeq, pow_two, pow_two]; group
              _ = 1 := by rw [ha2]; group
          have hx1 : x ≠ 1 := by
            intro h
            apply ha1
            calc a = g * x * g⁻¹ := hg.symm
              _ = 1 := by rw [h]; group
          have hdvd : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
          have hle : orderOf x ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
          have hpos : 0 < orderOf x := (isOfFinOrder_of_finite x).orderOf_pos
          have hne1 : orderOf x ≠ 1 := fun h => hx1 (orderOf_eq_one_iff.mp h)
          omega
      rw [hfibereq]
      have hconv : (ConjClasses.mk a).carrier.toFinset.card =
          Nat.card (ConjClasses.mk a).carrier := by
        rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
      rw [hconv]
      exact hcon a ha.2
    obtain ⟨k, hk⟩ := hAodd
    obtain ⟨m, hm⟩ := hevensum
    omega
  have hge3 : ∃ z : G, orderOf z = 2 ∧ Odd (Nat.card (ConjClasses.mk z).carrier) ∧
      3 ≤ Nat.card (ConjClasses.mk z).carrier := by
    obtain ⟨z, hzord, hzodd⟩ := hinvol
    have hz1 : z ≠ 1 := by
      intro h
      rw [h] at hzord
      simp at hzord
    have hone : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 := by
      have key1 : (ConjClasses.mk (1 : G)).carrier = {1} := by
        ext h
        constructor
        · intro hh
          have hmk : ConjClasses.mk h = ConjClasses.mk (1 : G) :=
            ConjClasses.mem_carrier_iff_mk_eq.mp hh
          have hconj : IsConj h (1 : G) := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
          exact Set.mem_singleton_iff.mpr (isConj_one_left.mp hconj)
        · intro hh
          rw [Set.mem_singleton_iff] at hh
          subst hh
          exact ConjClasses.mem_carrier_mk
      rw [key1]
      simp
    have hpos : 0 < Nat.card (ConjClasses.mk z).carrier := by
      haveI : Nonempty (ConjClasses.mk z).carrier :=
        ⟨⟨z, ConjClasses.mem_carrier_mk⟩⟩
      exact Nat.card_pos
    have hne1 : Nat.card (ConjClasses.mk z).carrier ≠ 1 := by
      intro h
      have hmk : ConjClasses.mk z = ConjClasses.mk (1 : G) :=
        hdist _ _ (by rw [h, hone])
      exact hz1 (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hmk))
    obtain ⟨k, hk⟩ := hzodd
    exact ⟨z, hzord, ⟨k, hk⟩, by omega⟩
  exact hge3


theorem Conjectures.PaperProblems.MarkelDistinctNormalIndexPowTwo : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ H : Subgroup G, H.Normal ∧ H ≠ ⊥ ∧ ¬ H ≤ Subgroup.center G ∧ ∃ k : ℕ, H.index = 2 ^ k) := by
  intro G _ _ hdist ⟨z0, hz0⟩
  have hder : ∃ (p : ℕ) (z : G), p.Prime ∧ Odd p ∧ z ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ∧ orderOf z = p := by
    have hodd : ∃ (z : G) (p : ℕ), p.Prime ∧ Odd p ∧ orderOf z = p := by
      classical
      have hcore : ∃ z : G, z ≠ z⁻¹ := by
        by_cases hex : ∃ z : G, z ≠ z⁻¹
        · exact hex
        exfalso
        push_neg at hex
        have hcomm : ∀ a b : G, a * b = b * a := by
          intro a b
          calc a * b = (a * b)⁻¹ := hex _
            _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
            _ = b * a := by rw [← hex a, ← hex b]
        have hone : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 := by
          have key1 : (ConjClasses.mk (1 : G)).carrier = {1} := by
            ext h
            constructor
            · intro hh
              have hmk : ConjClasses.mk h = ConjClasses.mk (1 : G) :=
                ConjClasses.mem_carrier_iff_mk_eq.mp hh
              have hconj : IsConj h (1 : G) := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
              exact Set.mem_singleton_iff.mpr (isConj_one_left.mp hconj)
            · intro hh
              rw [Set.mem_singleton_iff] at hh
              subst hh
              exact ConjClasses.mem_carrier_mk
          rw [key1]
          simp
        have hsing : (ConjClasses.mk z0).carrier = {z0} := by
          ext x
          constructor
          · intro hx
            have hmk : ConjClasses.mk x = ConjClasses.mk z0 :=
              ConjClasses.mem_carrier_iff_mk_eq.mp hx
            have hconj : IsConj x z0 := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
            obtain ⟨c, hc⟩ := isConj_iff.mp hconj
            apply Set.mem_singleton_iff.mpr
            calc x = c * x * c⁻¹ := by rw [hcomm c x]; group
              _ = z0 := hc
          · intro hx
            rw [Set.mem_singleton_iff] at hx
            subst hx
            exact ConjClasses.mem_carrier_mk
        have hcard : Nat.card (ConjClasses.mk z0).carrier = 1 := by
          rw [hsing]
          simp
        have hmk : ConjClasses.mk z0 = ConjClasses.mk (1 : G) :=
          hdist _ _ (by rw [hcard, hone])
        exact hz0 (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hmk))
      have heven : Even (Nat.card G) := by
        obtain ⟨z, hz⟩ := hcore
        have key : ∀ x y : G, x ∈ (ConjClasses.mk y).carrier →
            x⁻¹ ∈ (ConjClasses.mk y⁻¹).carrier := by
          intro x y hx
          rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hx ⊢
          obtain ⟨c, hc⟩ := isConj_iff.mp hx
          rw [isConj_iff]
          exact ⟨c, by rw [← hc]; group⟩
        have hsize : Nat.card (ConjClasses.mk z⁻¹).carrier =
            Nat.card (ConjClasses.mk z).carrier :=
          Nat.card_congr
            { toFun := fun x => ⟨x.1⁻¹, by
                have h := key x.1 z⁻¹ x.2
                simpa using h⟩
              invFun := fun x => ⟨x.1⁻¹, key x.1 z x.2⟩
              left_inv := fun x => by ext; simp
              right_inv := fun x => by ext; simp }
        have hmk : ConjClasses.mk z⁻¹ = ConjClasses.mk z := hdist _ _ hsize
        have hconj : IsConj z z⁻¹ := ConjClasses.mk_eq_mk_iff_isConj.mp hmk.symm
        obtain ⟨c, hc⟩ := isConj_iff.mp hconj
        have hc2 : c ^ 2 * z = z * c ^ 2 := by
          have h1 : c * z = z⁻¹ * c := by
            have h := congrArg (fun w => w * c) hc
            simpa [mul_assoc] using h
          have h2 : c * z⁻¹ = z * c := by
            have e : c * z⁻¹ * c⁻¹ = z := by
              have ee : c * z⁻¹ * c⁻¹ = (c * z * c⁻¹)⁻¹ := by group
              rw [ee, hc, inv_inv]
            have h := congrArg (fun w => w * c) e
            simpa [mul_assoc] using h
          calc c ^ 2 * z = c * (c * z) := by rw [sq, mul_assoc]
            _ = c * (z⁻¹ * c) := by rw [h1]
            _ = (c * z⁻¹) * c := by rw [mul_assoc]
            _ = (z * c) * c := by rw [h2]
            _ = z * c ^ 2 := by rw [sq, mul_assoc]
        by_cases hev : Even (orderOf c)
        · obtain ⟨k, hk⟩ := hev
          obtain ⟨m, hm⟩ := orderOf_dvd_natCard c
          exact ⟨k * m, by rw [hm, hk]; ring⟩
        · exfalso
          have hcop : Nat.Coprime 2 (orderOf c) :=
            (Nat.prime_two.coprime_iff_not_dvd).mpr
              (fun hdvd => hev (even_iff_two_dvd.mpr hdvd))
          obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
          have hcomm : c * z = z * c := by
            have h := (show Commute (c ^ 2) z from hc2).pow_left m
            rw [hm] at h
            exact h
          have hzz : z⁻¹ = z := by
            calc z⁻¹ = c * z * c⁻¹ := hc.symm
              _ = z := by rw [hcomm]; group
          exact hz hzz.symm
      obtain ⟨c, hcne, hodd⟩ : ∃ c : ConjClasses G, c ≠ ConjClasses.mk (1 : G) ∧ Odd (Nat.card c.carrier) := by
        by_contra hcon
        push_neg at hcon
        have hone : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 := by
          have key1 : (ConjClasses.mk (1 : G)).carrier = {1} := by
            ext h
            constructor
            · intro hh
              have hmk : ConjClasses.mk h = ConjClasses.mk (1 : G) :=
                ConjClasses.mem_carrier_iff_mk_eq.mp hh
              have hconj : IsConj h (1 : G) := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
              exact Set.mem_singleton_iff.mpr (isConj_one_left.mp hconj)
            · intro hh
              rw [Set.mem_singleton_iff] at hh
              subst hh
              exact ConjClasses.mem_carrier_mk
          rw [key1]
          simp
        have hsum := sum_conjClasses_card_eq_card G
        have hconv : ∀ c : ConjClasses G, c.carrier.toFinset.card = Nat.card c.carrier := by
          intro c
          rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
        have hsum2 : (∑ c : ConjClasses G, Nat.card c.carrier) = Fintype.card G := by
          rw [← hsum]
          exact Finset.sum_congr rfl (fun c _ => (hconv c).symm)
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun c : ConjClasses G => Nat.card c.carrier) (Finset.mem_univ (ConjClasses.mk (1 : G)))
        rw [hsum2] at hsplit
        have hevsum : Even (∑ c ∈ Finset.univ.erase (ConjClasses.mk (1 : G)),
            Nat.card c.carrier) := by
          apply Finset.even_sum
          intro c hc
          rw [Finset.mem_erase] at hc
          exact hcon c hc.1
        obtain ⟨k, hk⟩ := heven
        obtain ⟨m, hm⟩ := hevsum
        rw [hone, hm] at hsplit
        have hcard : Fintype.card G = Nat.card G := (Nat.card_eq_fintype_card).symm
        rw [hcard, hk] at hsplit
        omega

      have hone : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 := by
        have key1 : (ConjClasses.mk (1 : G)).carrier = {1} := by
          ext h
          constructor
          · intro hh
            have hmk : ConjClasses.mk h = ConjClasses.mk (1 : G) :=
              ConjClasses.mem_carrier_iff_mk_eq.mp hh
            have hconj : IsConj h (1 : G) := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
            exact Set.mem_singleton_iff.mpr (isConj_one_left.mp hconj)
          · intro hh
            rw [Set.mem_singleton_iff] at hh
            subst hh
            exact ConjClasses.mem_carrier_mk
        rw [key1]
        simp
      have hcard_ne_one : Nat.card c.carrier ≠ 1 := by
        intro h
        apply hcne
        apply hdist
        rw [h, hone]
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hcard_ne_one
      have hoddp : Odd p := by
        rcases hp.eq_two_or_odd with rfl | hoddp
        · exfalso
          obtain ⟨k, hk⟩ := hodd
          obtain ⟨m, hm⟩ := hpdvd
          omega
        · exact Nat.odd_iff.mpr hoddp
      have hpdvdG : p ∣ Nat.card G := by
        apply dvd_trans hpdvd
        obtain ⟨x, rfl⟩ := ConjClasses.exists_rep c
        have h : Nat.card (MulAction.orbit (ConjAct G) x) *
            Nat.card (MulAction.stabilizer (ConjAct G) x) = Nat.card (ConjAct G) := by
          rw [← Nat.card_prod]
          exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (ConjAct G) x)
        rw [ConjAct.orbit_eq_carrier_conjClasses] at h
        refine ⟨Nat.card (MulAction.stabilizer (ConjAct G) x), ?_⟩
        rw [h]
        exact Nat.card_congr ConjAct.toConjAct.toEquiv
      haveI : Fact p.Prime := ⟨hp⟩
      obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hpdvdG
      exact ⟨z, p, hp, hoddp, hz⟩
    have hinv : ∀ z : G, ∃ c : G, c * z * c⁻¹ = z⁻¹ ∧ c ^ 2 * z = z * c ^ 2 := by
      intro z
      have key : ∀ x y : G, x ∈ (ConjClasses.mk y).carrier →
          x⁻¹ ∈ (ConjClasses.mk y⁻¹).carrier := by
        intro x y hx
        rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hx ⊢
        obtain ⟨c, hc⟩ := isConj_iff.mp hx
        rw [isConj_iff]
        exact ⟨c, by rw [← hc]; group⟩
      have hsize : Nat.card (ConjClasses.mk z⁻¹).carrier =
          Nat.card (ConjClasses.mk z).carrier :=
        Nat.card_congr
          { toFun := fun x => ⟨x.1⁻¹, by
              have h := key x.1 z⁻¹ x.2
              simpa using h⟩
            invFun := fun x => ⟨x.1⁻¹, key x.1 z x.2⟩
            left_inv := fun x => by ext; simp
            right_inv := fun x => by ext; simp }
      have hmk : ConjClasses.mk z⁻¹ = ConjClasses.mk z := hdist _ _ hsize
      have hconj : IsConj z z⁻¹ := ConjClasses.mk_eq_mk_iff_isConj.mp hmk.symm
      obtain ⟨c, hc⟩ := isConj_iff.mp hconj
      refine ⟨c, hc, ?_⟩
      have h1 : c * z = z⁻¹ * c := by
        have h := congrArg (fun w => w * c) hc
        simpa [mul_assoc] using h
      have h2 : c * z⁻¹ = z * c := by
        have e : c * z⁻¹ * c⁻¹ = z := by
          have ee : c * z⁻¹ * c⁻¹ = (c * z * c⁻¹)⁻¹ := by group
          rw [ee, hc, inv_inv]
        have h := congrArg (fun w => w * c) e
        simpa [mul_assoc] using h
      calc c ^ 2 * z = c * (c * z) := by rw [sq, mul_assoc]
        _ = c * (z⁻¹ * c) := by rw [h1]
        _ = (c * z⁻¹) * c := by rw [mul_assoc]
        _ = (z * c) * c := by rw [h2]
        _ = z * c ^ 2 := by rw [sq, mul_assoc]
    obtain ⟨w, p, hp, hpodd, hword⟩ := hodd
    obtain ⟨c, hc, -⟩ := hinv w
    have hxmem : c * w * c⁻¹ * w⁻¹ ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top c) (Subgroup.mem_top w)
    have hxeq : c * w * c⁻¹ * w⁻¹ = w⁻¹ * w⁻¹ := by rw [hc]
    have hwsq : w ^ 2 ≠ 1 := by
      intro h
      have hdvd : orderOf w ∣ 2 := orderOf_dvd_of_pow_eq_one h
      rw [hword] at hdvd
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      obtain ⟨k, hk⟩ := hpodd
      have h2 := hp.two_le
      omega
    have hx1 : c * w * c⁻¹ * w⁻¹ ≠ 1 := by
      intro h
      apply hwsq
      calc w ^ 2 = (w⁻¹ * w⁻¹)⁻¹ := by group
        _ = 1 := by rw [← hxeq, h, inv_one]
    have hxpow : (c * w * c⁻¹ * w⁻¹) ^ p = 1 := by
      rw [hxeq]
      calc (w⁻¹ * w⁻¹) ^ p = ((w ^ 2)⁻¹) ^ p := by congr 1; group
        _ = ((w ^ 2) ^ p)⁻¹ := by rw [inv_pow]
        _ = ((w ^ p) ^ 2)⁻¹ := by rw [← pow_mul, mul_comm 2 p, pow_mul]
        _ = 1 := by rw [← hword, pow_orderOf_eq_one]; norm_num
    have hdvd : orderOf (c * w * c⁻¹ * w⁻¹) ∣ p := orderOf_dvd_of_pow_eq_one hxpow
    have hord : orderOf (c * w * c⁻¹ * w⁻¹) = p := by
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h
      · exfalso
        apply hx1
        have hpow := pow_orderOf_eq_one (c * w * c⁻¹ * w⁻¹)
        rw [h, pow_one] at hpow
        exact hpow
      · exact h
    exact ⟨p, c * w * c⁻¹ * w⁻¹, hp, hpodd, hxmem, hord⟩
  have hnotle : ¬ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤ Subgroup.center G := by
    intro hle
    have hcenter : ∀ z ∈ Subgroup.center G, z = 1 := by
      intro z hz
      rw [Subgroup.mem_center_iff] at hz
      have key : (ConjClasses.mk z).carrier = {z} := by
        ext h
        constructor
        · intro hh
          have hmk : ConjClasses.mk h = ConjClasses.mk z :=
            ConjClasses.mem_carrier_iff_mk_eq.mp hh
          have hconj : IsConj h z := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
          obtain ⟨c, hc⟩ := isConj_iff.mp hconj
          have h1 : c * h = z * c := by
            calc c * h = c * h * c⁻¹ * c := by simp [mul_assoc]
            _ = z * c := by rw [hc]
          have h2 : c * h = c * z := by rw [h1, ← hz c]
          exact Set.mem_singleton_iff.mpr (mul_left_cancel h2)
        · intro hh
          rw [Set.mem_singleton_iff] at hh
          subst hh
          exact ConjClasses.mem_carrier_mk
      have key1 : (ConjClasses.mk (1 : G)).carrier = {1} := by
        ext h
        constructor
        · intro hh
          have hmk : ConjClasses.mk h = ConjClasses.mk (1 : G) :=
            ConjClasses.mem_carrier_iff_mk_eq.mp hh
          have hconj : IsConj h (1 : G) := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
          exact Set.mem_singleton_iff.mpr (isConj_one_left.mp hconj)
        · intro hh
          rw [Set.mem_singleton_iff] at hh
          subst hh
          exact ConjClasses.mem_carrier_mk
      have heq : ConjClasses.mk z = ConjClasses.mk (1 : G) := by
        apply hdist
        rw [key, key1]
        simp
      exact isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp heq)
    have hcommne : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≠ ⊥ := by
      intro hbot
      have hcomm : ∀ a b : G, a * b = b * a := by
        intro a b
        have hmem := Subgroup.commutator_mem_commutator
          (Subgroup.mem_top a) (Subgroup.mem_top b)
        rw [hbot] at hmem
        have h1 : a * b * a⁻¹ * b⁻¹ = 1 := Subgroup.mem_bot.mp hmem
        calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
          _ = b * a := by rw [h1, one_mul]
      have hzcenter : ∀ g : G, g * z0 = z0 * g := fun g => hcomm g z0
      have key : (ConjClasses.mk z0).carrier = {z0} := by
        ext h
        constructor
        · intro hh
          have hmk : ConjClasses.mk h = ConjClasses.mk z0 :=
            ConjClasses.mem_carrier_iff_mk_eq.mp hh
          have hconj : IsConj h z0 := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
          obtain ⟨c, hc⟩ := isConj_iff.mp hconj
          have h1 : c * h = z0 * c := by
            calc c * h = c * h * c⁻¹ * c := by simp [mul_assoc]
            _ = z0 * c := by rw [hc]
          have h2 : c * h = c * z0 := by rw [h1, ← hzcenter c]
          exact Set.mem_singleton_iff.mpr (mul_left_cancel h2)
        · intro hh
          rw [Set.mem_singleton_iff] at hh
          subst hh
          exact ConjClasses.mem_carrier_mk
      have key1 : (ConjClasses.mk (1 : G)).carrier = {1} := by
        ext h
        constructor
        · intro hh
          have hmk : ConjClasses.mk h = ConjClasses.mk (1 : G) :=
            ConjClasses.mem_carrier_iff_mk_eq.mp hh
          have hconj : IsConj h (1 : G) := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
          exact Set.mem_singleton_iff.mpr (isConj_one_left.mp hconj)
        · intro hh
          rw [Set.mem_singleton_iff] at hh
          subst hh
          exact ConjClasses.mem_carrier_mk
      have heq : ConjClasses.mk z0 = ConjClasses.mk (1 : G) := by
        apply hdist
        rw [key, key1]
        simp
      exact hz0 (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp heq))
    apply hcommne
    refine le_antisymm ?_ bot_le
    intro x hx
    exact Subgroup.mem_bot.mpr (hcenter x (hle hx))
  have hindex : ∃ k : ℕ, (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆).index = 2 ^ k := by
    have hsq : ∀ x : G, x ^ 2 ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ := by
      intro x
      have hinv : ∀ z : G, IsConj z z⁻¹ := by
        intro z
        have key : ∀ x y : G, x ∈ (ConjClasses.mk y).carrier →
            x⁻¹ ∈ (ConjClasses.mk y⁻¹).carrier := by
          intro x y hx
          rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hx ⊢
          obtain ⟨c, hc⟩ := isConj_iff.mp hx
          rw [isConj_iff]
          exact ⟨c, by rw [← hc]; group⟩
        have hsize : Nat.card (ConjClasses.mk z⁻¹).carrier =
            Nat.card (ConjClasses.mk z).carrier :=
          Nat.card_congr
            { toFun := fun x => ⟨x.1⁻¹, by
                have h := key x.1 z⁻¹ x.2
                simpa using h⟩
              invFun := fun x => ⟨x.1⁻¹, key x.1 z x.2⟩
              left_inv := fun x => by ext; simp
              right_inv := fun x => by ext; simp }
        have hmk : ConjClasses.mk z⁻¹ = ConjClasses.mk z := hdist _ _ hsize
        exact ConjClasses.mk_eq_mk_iff_isConj.mp hmk.symm
      obtain ⟨c, hc⟩ := isConj_iff.mp (hinv x)
      have hmem : c * x * c⁻¹ * x⁻¹ ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top c) (Subgroup.mem_top x)
      have heq : c * x * c⁻¹ * x⁻¹ = (x ^ 2)⁻¹ := by rw [hc]; group
      have h2 := inv_mem hmem
      rwa [heq, inv_inv] at h2
    have hquot : ∀ q : G ⧸ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆, q ^ 2 = 1 := by
      intro q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ q
      rw [← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
      exact hsq x
    have hprime : ∀ p : ℕ, p.Prime → p ∣ Nat.card (G ⧸ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆) → p = 2 := by
      intro p hp hdvd
      haveI : Fact p.Prime := ⟨hp⟩
      obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card' p hdvd
      have hdvd2 : p ∣ 2 := by
        rw [← hq]
        exact orderOf_dvd_of_pow_eq_one (hquot q)
      exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hdvd2
    set n := Nat.card (G ⧸ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆) with hn
    have hn0 : n ≠ 0 := Nat.card_pos.ne'
    have hsupp : n.factorization.support ⊆ {2} := by
      intro p hp
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
      have hp2 : p = 2 := hprime p hp.1 hp.2.1
      simp [hp2]
    refine ⟨n.factorization 2, ?_⟩
    rw [Subgroup.index_eq_card, ← hn]
    apply Nat.eq_of_factorization_eq hn0 (by positivity)
    intro p
    by_cases hp2 : p = 2
    · subst hp2
      simp [Nat.factorization_pow, Nat.prime_two.factorization]
    · have hnotmem : p ∉ n.factorization.support := by
        intro hmem
        have := hsupp hmem
        rw [Finset.mem_singleton] at this
        exact hp2 this
      have hnotmem' : n.factorization p = 0 := by
        simpa [Finsupp.mem_support_iff] using hnotmem
      simp [hnotmem', Nat.factorization_pow, Nat.prime_two.factorization,
        Finsupp.single_apply, hp2]

  obtain ⟨p, z, hp, hpodd, hzmem, hzord⟩ := hder
  obtain ⟨k, hk⟩ := hindex
  have hz1 : z ≠ 1 := by
    intro h
    rw [h] at hzord
    simp at hzord
    have h2 := hp.two_le
    omega
  refine ⟨commutator G, inferInstance, ?_, ?_, k, ?_⟩
  · intro hbot
    apply hz1
    have hzmem2 : z ∈ commutator G := by
      rw [commutator_def]
      exact hzmem
    rw [hbot] at hzmem2
    exact Subgroup.mem_bot.mp hzmem2
  · rw [commutator_def]
    exact hnotle
  · rw [commutator_def]
    exact hk


theorem Conjectures.PaperProblems.MarkelDistinctSubgroupOrderTwoNotNormal : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ H : Subgroup G, Nat.card ↥H = 2 ∧ ¬ H.Normal) := by
  intro G _ _ hdist ⟨z0, hz0⟩
  have hinvol : ∃ z : G, orderOf z = 2 ∧
      Odd (Nat.card (ConjClasses.mk z).carrier) := by
    have heven : Even (Nat.card G) := by
      classical
      have hcore : ∃ z : G, z ≠ z⁻¹ := by
        by_cases hex : ∃ z : G, z ≠ z⁻¹
        · exact hex
        exfalso
        push_neg at hex
        have hcomm : ∀ a b : G, a * b = b * a := by
          intro a b
          calc a * b = (a * b)⁻¹ := hex _
            _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
            _ = b * a := by rw [← hex a, ← hex b]
        have hone : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 := by
          have key1 : (ConjClasses.mk (1 : G)).carrier = {1} := by
            ext h
            constructor
            · intro hh
              have hmk : ConjClasses.mk h = ConjClasses.mk (1 : G) :=
                ConjClasses.mem_carrier_iff_mk_eq.mp hh
              have hconj : IsConj h (1 : G) := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
              exact Set.mem_singleton_iff.mpr (isConj_one_left.mp hconj)
            · intro hh
              rw [Set.mem_singleton_iff] at hh
              subst hh
              exact ConjClasses.mem_carrier_mk
          rw [key1]
          simp
        have hsing : (ConjClasses.mk z0).carrier = {z0} := by
          ext x
          constructor
          · intro hx
            have hmk : ConjClasses.mk x = ConjClasses.mk z0 :=
              ConjClasses.mem_carrier_iff_mk_eq.mp hx
            have hconj : IsConj x z0 := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
            obtain ⟨c, hc⟩ := isConj_iff.mp hconj
            apply Set.mem_singleton_iff.mpr
            calc x = c * x * c⁻¹ := by rw [hcomm c x]; group
              _ = z0 := hc
          · intro hx
            rw [Set.mem_singleton_iff] at hx
            subst hx
            exact ConjClasses.mem_carrier_mk
        have hcard : Nat.card (ConjClasses.mk z0).carrier = 1 := by
          rw [hsing]
          simp
        have hmk : ConjClasses.mk z0 = ConjClasses.mk (1 : G) :=
          hdist _ _ (by rw [hcard, hone])
        exact hz0 (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hmk))
      have heven : Even (Nat.card G) := by
        obtain ⟨z, hz⟩ := hcore
        have key : ∀ x y : G, x ∈ (ConjClasses.mk y).carrier →
            x⁻¹ ∈ (ConjClasses.mk y⁻¹).carrier := by
          intro x y hx
          rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hx ⊢
          obtain ⟨c, hc⟩ := isConj_iff.mp hx
          rw [isConj_iff]
          exact ⟨c, by rw [← hc]; group⟩
        have hsize : Nat.card (ConjClasses.mk z⁻¹).carrier =
            Nat.card (ConjClasses.mk z).carrier :=
          Nat.card_congr
            { toFun := fun x => ⟨x.1⁻¹, by
                have h := key x.1 z⁻¹ x.2
                simpa using h⟩
              invFun := fun x => ⟨x.1⁻¹, key x.1 z x.2⟩
              left_inv := fun x => by ext; simp
              right_inv := fun x => by ext; simp }
        have hmk : ConjClasses.mk z⁻¹ = ConjClasses.mk z := hdist _ _ hsize
        have hconj : IsConj z z⁻¹ := ConjClasses.mk_eq_mk_iff_isConj.mp hmk.symm
        obtain ⟨c, hc⟩ := isConj_iff.mp hconj
        have hc2 : c ^ 2 * z = z * c ^ 2 := by
          have h1 : c * z = z⁻¹ * c := by
            have h := congrArg (fun w => w * c) hc
            simpa [mul_assoc] using h
          have h2 : c * z⁻¹ = z * c := by
            have e : c * z⁻¹ * c⁻¹ = z := by
              have ee : c * z⁻¹ * c⁻¹ = (c * z * c⁻¹)⁻¹ := by group
              rw [ee, hc, inv_inv]
            have h := congrArg (fun w => w * c) e
            simpa [mul_assoc] using h
          calc c ^ 2 * z = c * (c * z) := by rw [sq, mul_assoc]
            _ = c * (z⁻¹ * c) := by rw [h1]
            _ = (c * z⁻¹) * c := by rw [mul_assoc]
            _ = (z * c) * c := by rw [h2]
            _ = z * c ^ 2 := by rw [sq, mul_assoc]
        by_cases hev : Even (orderOf c)
        · obtain ⟨k, hk⟩ := hev
          obtain ⟨m, hm⟩ := orderOf_dvd_natCard c
          exact ⟨k * m, by rw [hm, hk]; ring⟩
        · exfalso
          have hcop : Nat.Coprime 2 (orderOf c) :=
            (Nat.prime_two.coprime_iff_not_dvd).mpr
              (fun hdvd => hev (even_iff_two_dvd.mpr hdvd))
          obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
          have hcomm : c * z = z * c := by
            have h := (show Commute (c ^ 2) z from hc2).pow_left m
            rw [hm] at h
            exact h
          have hzz : z⁻¹ = z := by
            calc z⁻¹ = c * z * c⁻¹ := hc.symm
              _ = z := by rw [hcomm]; group
          exact hz hzz.symm
      exact heven
    classical
    by_contra hcon
    push_neg at hcon
    set A : Finset G := Finset.univ.filter (fun x => orderOf x = 2) with hA
    have hAodd : Odd A.card := by
      have hBeven : Even (Finset.univ.filter (fun x : G => x ≠ x⁻¹)).card := by
        have hsum : (∑ _x ∈ Finset.univ.filter (fun x : G => x ≠ x⁻¹), (1 : ZMod 2)) = 0 := by
          apply Finset.sum_involution (fun x _ => x⁻¹)
          · intro x _
            decide
          · intro x hx _
            rw [Finset.mem_filter] at hx
            exact fun h => hx.2 h.symm
          · intro x _
            simp
          · intro x hx
            rw [Finset.mem_filter] at hx ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            intro h
            apply hx.2
            calc x = (x⁻¹)⁻¹ := (inv_inv x).symm
              _ = x⁻¹ := h.symm
        have hzmod : ((Finset.univ.filter (fun x : G => x ≠ x⁻¹)).card : ZMod 2) = 0 := by
          simpa using hsum
        exact ZMod.natCast_eq_zero_iff_even.mp hzmod
      have hsplit : (Finset.univ.filter (fun x : G => x = x⁻¹)).card +
          (Finset.univ.filter (fun x : G => ¬ x = x⁻¹)).card =
          (Finset.univ : Finset G).card :=
        Finset.card_filter_add_card_filter_not _
      have hFeq : Finset.univ.filter (fun x : G => x = x⁻¹) = insert 1 A := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hA]
        constructor
        · intro hx
          by_cases hx1 : x = 1
          · exact Or.inl hx1
          · right
            have hsq : x ^ 2 = 1 := by
              calc x ^ 2 = x * x := pow_two x
                _ = x * x⁻¹ := congrArg (fun y => x * y) hx
                _ = 1 := mul_inv_cancel x
            have hdvd : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
            have hle : orderOf x ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
            have hpos : 0 < orderOf x := (isOfFinOrder_of_finite x).orderOf_pos
            have hne1 : orderOf x ≠ 1 := by
              intro h
              exact hx1 (orderOf_eq_one_iff.mp h)
            omega
        · rintro (rfl | hx)
          · simp
          · have hsq : x * x = 1 := by
              have h := pow_orderOf_eq_one x
              rw [hx, pow_two] at h
              exact h
            exact eq_inv_of_mul_eq_one_left hsq
      have h1A : (1 : G) ∉ A := by
        rw [hA]
        simp
      rw [hFeq, Finset.card_insert_of_notMem h1A] at hsplit
      have hcardG : Fintype.card G = Nat.card G := (Nat.card_eq_fintype_card).symm
      have huniv : (Finset.univ : Finset G).card = Nat.card G := by
        rw [Finset.card_univ, hcardG]
      obtain ⟨k, hk⟩ := heven
      have hBeven2 : Even (Finset.univ.filter (fun x : G => ¬ x = x⁻¹)).card := hBeven
      obtain ⟨m, hm⟩ := hBeven2
      rw [huniv, hk] at hsplit
      exact ⟨k - m - 1, by omega⟩
    have hfiber : A.card = ∑ c ∈ A.image (fun x => ConjClasses.mk x),
        (A.filter (fun x => ConjClasses.mk x = c)).card :=
      Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem _ hx)
    have hevensum : Even A.card := by
      rw [hfiber]
      apply Finset.even_sum
      intro c hc
      rw [Finset.mem_image] at hc
      obtain ⟨a, ha, rfl⟩ := hc
      rw [hA, Finset.mem_filter] at ha
      have hfibereq : A.filter (fun x => ConjClasses.mk x = ConjClasses.mk a) =
          (ConjClasses.mk a).carrier.toFinset := by
        ext x
        simp only [Finset.mem_filter, Set.mem_toFinset]
        constructor
        · intro hx
          exact ConjClasses.mem_carrier_iff_mk_eq.mpr hx.2
        · intro hx
          refine ⟨?_, ConjClasses.mem_carrier_iff_mk_eq.mp hx⟩
          rw [hA, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hmk : ConjClasses.mk x = ConjClasses.mk a :=
            ConjClasses.mem_carrier_iff_mk_eq.mp hx
          have hconj : IsConj x a := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
          obtain ⟨g, hg⟩ := isConj_iff.mp hconj
          have hxeq : x = g⁻¹ * a * g := by
            calc x = g⁻¹ * (g * x * g⁻¹) * g := by group
              _ = g⁻¹ * a * g := by rw [hg]
          have ha2 : a ^ 2 = 1 := by
            have h := pow_orderOf_eq_one a
            rwa [ha.2] at h
          have ha1 : a ≠ 1 := by
            intro h
            rw [h] at ha
            simp at ha
          have hsq : x ^ 2 = 1 := by
            calc x ^ 2 = g⁻¹ * a ^ 2 * g := by rw [hxeq, pow_two, pow_two]; group
              _ = 1 := by rw [ha2]; group
          have hx1 : x ≠ 1 := by
            intro h
            apply ha1
            calc a = g * x * g⁻¹ := hg.symm
              _ = 1 := by rw [h]; group
          have hdvd : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
          have hle : orderOf x ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
          have hpos : 0 < orderOf x := (isOfFinOrder_of_finite x).orderOf_pos
          have hne1 : orderOf x ≠ 1 := fun h => hx1 (orderOf_eq_one_iff.mp h)
          omega
      rw [hfibereq]
      have hconv : (ConjClasses.mk a).carrier.toFinset.card =
          Nat.card (ConjClasses.mk a).carrier := by
        rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
      rw [hconv]
      exact hcon a ha.2
    obtain ⟨k, hk⟩ := hAodd
    obtain ⟨m, hm⟩ := hevensum
    omega
  have hge3 : ∃ z : G, orderOf z = 2 ∧ Odd (Nat.card (ConjClasses.mk z).carrier) ∧
      3 ≤ Nat.card (ConjClasses.mk z).carrier := by
    obtain ⟨z, hzord, hzodd⟩ := hinvol
    have hz1 : z ≠ 1 := by
      intro h
      rw [h] at hzord
      simp at hzord
    have hone : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 := by
      have key1 : (ConjClasses.mk (1 : G)).carrier = {1} := by
        ext h
        constructor
        · intro hh
          have hmk : ConjClasses.mk h = ConjClasses.mk (1 : G) :=
            ConjClasses.mem_carrier_iff_mk_eq.mp hh
          have hconj : IsConj h (1 : G) := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
          exact Set.mem_singleton_iff.mpr (isConj_one_left.mp hconj)
        · intro hh
          rw [Set.mem_singleton_iff] at hh
          subst hh
          exact ConjClasses.mem_carrier_mk
      rw [key1]
      simp
    have hpos : 0 < Nat.card (ConjClasses.mk z).carrier := by
      haveI : Nonempty (ConjClasses.mk z).carrier :=
        ⟨⟨z, ConjClasses.mem_carrier_mk⟩⟩
      exact Nat.card_pos
    have hne1 : Nat.card (ConjClasses.mk z).carrier ≠ 1 := by
      intro h
      have hmk : ConjClasses.mk z = ConjClasses.mk (1 : G) :=
        hdist _ _ (by rw [h, hone])
      exact hz1 (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hmk))
    obtain ⟨k, hk⟩ := hzodd
    exact ⟨z, hzord, ⟨k, hk⟩, by omega⟩
  obtain ⟨z, hzord, -, hzge3⟩ := hge3
  have hz1 : z ≠ 1 := by
    intro h
    rw [h] at hzord
    simp at hzord
  obtain ⟨w, hwmem, hwz⟩ : ∃ w ∈ (ConjClasses.mk z).carrier, w ≠ z := by
    by_contra hcon
    push_neg at hcon
    have hsing : (ConjClasses.mk z).carrier = {z} := by
      ext x
      constructor
      · intro hx
        exact Set.mem_singleton_iff.mpr (hcon x hx)
      · intro hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ConjClasses.mem_carrier_mk
    rw [hsing] at hzge3
    simp at hzge3
  have hconj : IsConj w z :=
    ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hwmem)
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  have hw1 : w ≠ 1 := by
    intro h
    rw [h] at hc
    simp at hc
    exact hz1 hc.symm
  have hword : orderOf w = 2 := by
    have hz2 : z ^ (2 : ℕ) = 1 := by
      rw [← hzord]
      exact pow_orderOf_eq_one z
    have hconj2 : c * w ^ 2 * c⁻¹ = 1 := by
      have h := congrArg (· ^ 2) hc
      rw [hz2] at h
      have heq : (c * w * c⁻¹) ^ 2 = c * w ^ 2 * c⁻¹ := by
        rw [pow_two, pow_two]
        group
      rwa [heq] at h
    have hw2 : w ^ 2 = 1 := by
      have h := congrArg (fun y => c⁻¹ * y * c) hconj2
      simpa [mul_assoc] using h
    rcases (Nat.dvd_prime (by norm_num)).mp
        (orderOf_dvd_of_pow_eq_one hw2) with h1 | h2
    · exact absurd (orderOf_eq_one_iff.mp h1) hw1
    · exact h2
  have hwnotmem : w ∉ Subgroup.zpowers z := by
    intro hmem
    rw [Subgroup.mem_zpowers_iff] at hmem
    obtain ⟨k, hk⟩ := hmem
    have hz2 : z ^ (2 : ℕ) = 1 := by
      rw [← hzord]
      exact pow_orderOf_eq_one z
    have hcases : w = 1 ∨ w = z := by
      rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · left
        rw [← hk, hm]
        have h2m : m + m = 2 * m := by ring
        rw [h2m, zpow_mul]
        have : z ^ (2 : ℤ) = 1 := by
          rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast]
          exact hz2
        rw [this]
        simp
      · right
        rw [← hk, hm, zpow_add, zpow_mul]
        have hzz : z ^ (2 : ℤ) = 1 := by
          rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast]
          exact hz2
        rw [hzz]
        simp
    rcases hcases with h | h
    · exact hw1 h
    · exact hwz h
  refine ⟨Subgroup.zpowers z, by rw [Nat.card_zpowers, hzord], ?_⟩
  intro hnorm
  have hmem : c⁻¹ * z * (c⁻¹)⁻¹ ∈ Subgroup.zpowers z :=
    hnorm.conj_mem z (Subgroup.mem_zpowers z) c⁻¹
  have heq : c⁻¹ * z * (c⁻¹)⁻¹ = w := by
    rw [← hc]
    group
  rw [heq] at hmem
  exact hwnotmem hmem


theorem Conjectures.PaperProblems.MarkelDistinctTwoSubgroupsOrderTwo : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ H K : Subgroup G, Nat.card ↥H = 2 ∧ Nat.card ↥K = 2 ∧ H ≠ K) := by
  intro G _ _ hdist ⟨z0, hz0⟩
  have hinvol : ∃ z : G, orderOf z = 2 ∧
      Odd (Nat.card (ConjClasses.mk z).carrier) := by
    have heven : Even (Nat.card G) := by
      classical
      have hcore : ∃ z : G, z ≠ z⁻¹ := by
        by_cases hex : ∃ z : G, z ≠ z⁻¹
        · exact hex
        exfalso
        push_neg at hex
        have hcomm : ∀ a b : G, a * b = b * a := by
          intro a b
          calc a * b = (a * b)⁻¹ := hex _
            _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
            _ = b * a := by rw [← hex a, ← hex b]
        have hone : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 := by
          have key1 : (ConjClasses.mk (1 : G)).carrier = {1} := by
            ext h
            constructor
            · intro hh
              have hmk : ConjClasses.mk h = ConjClasses.mk (1 : G) :=
                ConjClasses.mem_carrier_iff_mk_eq.mp hh
              have hconj : IsConj h (1 : G) := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
              exact Set.mem_singleton_iff.mpr (isConj_one_left.mp hconj)
            · intro hh
              rw [Set.mem_singleton_iff] at hh
              subst hh
              exact ConjClasses.mem_carrier_mk
          rw [key1]
          simp
        have hsing : (ConjClasses.mk z0).carrier = {z0} := by
          ext x
          constructor
          · intro hx
            have hmk : ConjClasses.mk x = ConjClasses.mk z0 :=
              ConjClasses.mem_carrier_iff_mk_eq.mp hx
            have hconj : IsConj x z0 := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
            obtain ⟨c, hc⟩ := isConj_iff.mp hconj
            apply Set.mem_singleton_iff.mpr
            calc x = c * x * c⁻¹ := by rw [hcomm c x]; group
              _ = z0 := hc
          · intro hx
            rw [Set.mem_singleton_iff] at hx
            subst hx
            exact ConjClasses.mem_carrier_mk
        have hcard : Nat.card (ConjClasses.mk z0).carrier = 1 := by
          rw [hsing]
          simp
        have hmk : ConjClasses.mk z0 = ConjClasses.mk (1 : G) :=
          hdist _ _ (by rw [hcard, hone])
        exact hz0 (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hmk))
      have heven : Even (Nat.card G) := by
        obtain ⟨z, hz⟩ := hcore
        have key : ∀ x y : G, x ∈ (ConjClasses.mk y).carrier →
            x⁻¹ ∈ (ConjClasses.mk y⁻¹).carrier := by
          intro x y hx
          rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hx ⊢
          obtain ⟨c, hc⟩ := isConj_iff.mp hx
          rw [isConj_iff]
          exact ⟨c, by rw [← hc]; group⟩
        have hsize : Nat.card (ConjClasses.mk z⁻¹).carrier =
            Nat.card (ConjClasses.mk z).carrier :=
          Nat.card_congr
            { toFun := fun x => ⟨x.1⁻¹, by
                have h := key x.1 z⁻¹ x.2
                simpa using h⟩
              invFun := fun x => ⟨x.1⁻¹, key x.1 z x.2⟩
              left_inv := fun x => by ext; simp
              right_inv := fun x => by ext; simp }
        have hmk : ConjClasses.mk z⁻¹ = ConjClasses.mk z := hdist _ _ hsize
        have hconj : IsConj z z⁻¹ := ConjClasses.mk_eq_mk_iff_isConj.mp hmk.symm
        obtain ⟨c, hc⟩ := isConj_iff.mp hconj
        have hc2 : c ^ 2 * z = z * c ^ 2 := by
          have h1 : c * z = z⁻¹ * c := by
            have h := congrArg (fun w => w * c) hc
            simpa [mul_assoc] using h
          have h2 : c * z⁻¹ = z * c := by
            have e : c * z⁻¹ * c⁻¹ = z := by
              have ee : c * z⁻¹ * c⁻¹ = (c * z * c⁻¹)⁻¹ := by group
              rw [ee, hc, inv_inv]
            have h := congrArg (fun w => w * c) e
            simpa [mul_assoc] using h
          calc c ^ 2 * z = c * (c * z) := by rw [sq, mul_assoc]
            _ = c * (z⁻¹ * c) := by rw [h1]
            _ = (c * z⁻¹) * c := by rw [mul_assoc]
            _ = (z * c) * c := by rw [h2]
            _ = z * c ^ 2 := by rw [sq, mul_assoc]
        by_cases hev : Even (orderOf c)
        · obtain ⟨k, hk⟩ := hev
          obtain ⟨m, hm⟩ := orderOf_dvd_natCard c
          exact ⟨k * m, by rw [hm, hk]; ring⟩
        · exfalso
          have hcop : Nat.Coprime 2 (orderOf c) :=
            (Nat.prime_two.coprime_iff_not_dvd).mpr
              (fun hdvd => hev (even_iff_two_dvd.mpr hdvd))
          obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
          have hcomm : c * z = z * c := by
            have h := (show Commute (c ^ 2) z from hc2).pow_left m
            rw [hm] at h
            exact h
          have hzz : z⁻¹ = z := by
            calc z⁻¹ = c * z * c⁻¹ := hc.symm
              _ = z := by rw [hcomm]; group
          exact hz hzz.symm
      exact heven
    classical
    by_contra hcon
    push_neg at hcon
    set A : Finset G := Finset.univ.filter (fun x => orderOf x = 2) with hA
    have hAodd : Odd A.card := by
      have hBeven : Even (Finset.univ.filter (fun x : G => x ≠ x⁻¹)).card := by
        have hsum : (∑ _x ∈ Finset.univ.filter (fun x : G => x ≠ x⁻¹), (1 : ZMod 2)) = 0 := by
          apply Finset.sum_involution (fun x _ => x⁻¹)
          · intro x _
            decide
          · intro x hx _
            rw [Finset.mem_filter] at hx
            exact fun h => hx.2 h.symm
          · intro x _
            simp
          · intro x hx
            rw [Finset.mem_filter] at hx ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            intro h
            apply hx.2
            calc x = (x⁻¹)⁻¹ := (inv_inv x).symm
              _ = x⁻¹ := h.symm
        have hzmod : ((Finset.univ.filter (fun x : G => x ≠ x⁻¹)).card : ZMod 2) = 0 := by
          simpa using hsum
        exact ZMod.natCast_eq_zero_iff_even.mp hzmod
      have hsplit : (Finset.univ.filter (fun x : G => x = x⁻¹)).card +
          (Finset.univ.filter (fun x : G => ¬ x = x⁻¹)).card =
          (Finset.univ : Finset G).card :=
        Finset.card_filter_add_card_filter_not _
      have hFeq : Finset.univ.filter (fun x : G => x = x⁻¹) = insert 1 A := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hA]
        constructor
        · intro hx
          by_cases hx1 : x = 1
          · exact Or.inl hx1
          · right
            have hsq : x ^ 2 = 1 := by
              calc x ^ 2 = x * x := pow_two x
                _ = x * x⁻¹ := congrArg (fun y => x * y) hx
                _ = 1 := mul_inv_cancel x
            have hdvd : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
            have hle : orderOf x ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
            have hpos : 0 < orderOf x := (isOfFinOrder_of_finite x).orderOf_pos
            have hne1 : orderOf x ≠ 1 := by
              intro h
              exact hx1 (orderOf_eq_one_iff.mp h)
            omega
        · rintro (rfl | hx)
          · simp
          · have hsq : x * x = 1 := by
              have h := pow_orderOf_eq_one x
              rw [hx, pow_two] at h
              exact h
            exact eq_inv_of_mul_eq_one_left hsq
      have h1A : (1 : G) ∉ A := by
        rw [hA]
        simp
      rw [hFeq, Finset.card_insert_of_notMem h1A] at hsplit
      have hcardG : Fintype.card G = Nat.card G := (Nat.card_eq_fintype_card).symm
      have huniv : (Finset.univ : Finset G).card = Nat.card G := by
        rw [Finset.card_univ, hcardG]
      obtain ⟨k, hk⟩ := heven
      have hBeven2 : Even (Finset.univ.filter (fun x : G => ¬ x = x⁻¹)).card := hBeven
      obtain ⟨m, hm⟩ := hBeven2
      rw [huniv, hk] at hsplit
      exact ⟨k - m - 1, by omega⟩
    have hfiber : A.card = ∑ c ∈ A.image (fun x => ConjClasses.mk x),
        (A.filter (fun x => ConjClasses.mk x = c)).card :=
      Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem _ hx)
    have hevensum : Even A.card := by
      rw [hfiber]
      apply Finset.even_sum
      intro c hc
      rw [Finset.mem_image] at hc
      obtain ⟨a, ha, rfl⟩ := hc
      rw [hA, Finset.mem_filter] at ha
      have hfibereq : A.filter (fun x => ConjClasses.mk x = ConjClasses.mk a) =
          (ConjClasses.mk a).carrier.toFinset := by
        ext x
        simp only [Finset.mem_filter, Set.mem_toFinset]
        constructor
        · intro hx
          exact ConjClasses.mem_carrier_iff_mk_eq.mpr hx.2
        · intro hx
          refine ⟨?_, ConjClasses.mem_carrier_iff_mk_eq.mp hx⟩
          rw [hA, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hmk : ConjClasses.mk x = ConjClasses.mk a :=
            ConjClasses.mem_carrier_iff_mk_eq.mp hx
          have hconj : IsConj x a := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
          obtain ⟨g, hg⟩ := isConj_iff.mp hconj
          have hxeq : x = g⁻¹ * a * g := by
            calc x = g⁻¹ * (g * x * g⁻¹) * g := by group
              _ = g⁻¹ * a * g := by rw [hg]
          have ha2 : a ^ 2 = 1 := by
            have h := pow_orderOf_eq_one a
            rwa [ha.2] at h
          have ha1 : a ≠ 1 := by
            intro h
            rw [h] at ha
            simp at ha
          have hsq : x ^ 2 = 1 := by
            calc x ^ 2 = g⁻¹ * a ^ 2 * g := by rw [hxeq, pow_two, pow_two]; group
              _ = 1 := by rw [ha2]; group
          have hx1 : x ≠ 1 := by
            intro h
            apply ha1
            calc a = g * x * g⁻¹ := hg.symm
              _ = 1 := by rw [h]; group
          have hdvd : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
          have hle : orderOf x ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
          have hpos : 0 < orderOf x := (isOfFinOrder_of_finite x).orderOf_pos
          have hne1 : orderOf x ≠ 1 := fun h => hx1 (orderOf_eq_one_iff.mp h)
          omega
      rw [hfibereq]
      have hconv : (ConjClasses.mk a).carrier.toFinset.card =
          Nat.card (ConjClasses.mk a).carrier := by
        rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
      rw [hconv]
      exact hcon a ha.2
    obtain ⟨k, hk⟩ := hAodd
    obtain ⟨m, hm⟩ := hevensum
    omega
  have hge3 : ∃ z : G, orderOf z = 2 ∧ Odd (Nat.card (ConjClasses.mk z).carrier) ∧
      3 ≤ Nat.card (ConjClasses.mk z).carrier := by
    obtain ⟨z, hzord, hzodd⟩ := hinvol
    have hz1 : z ≠ 1 := by
      intro h
      rw [h] at hzord
      simp at hzord
    have hone : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 := by
      have key1 : (ConjClasses.mk (1 : G)).carrier = {1} := by
        ext h
        constructor
        · intro hh
          have hmk : ConjClasses.mk h = ConjClasses.mk (1 : G) :=
            ConjClasses.mem_carrier_iff_mk_eq.mp hh
          have hconj : IsConj h (1 : G) := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
          exact Set.mem_singleton_iff.mpr (isConj_one_left.mp hconj)
        · intro hh
          rw [Set.mem_singleton_iff] at hh
          subst hh
          exact ConjClasses.mem_carrier_mk
      rw [key1]
      simp
    have hpos : 0 < Nat.card (ConjClasses.mk z).carrier := by
      haveI : Nonempty (ConjClasses.mk z).carrier :=
        ⟨⟨z, ConjClasses.mem_carrier_mk⟩⟩
      exact Nat.card_pos
    have hne1 : Nat.card (ConjClasses.mk z).carrier ≠ 1 := by
      intro h
      have hmk : ConjClasses.mk z = ConjClasses.mk (1 : G) :=
        hdist _ _ (by rw [h, hone])
      exact hz1 (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hmk))
    obtain ⟨k, hk⟩ := hzodd
    exact ⟨z, hzord, ⟨k, hk⟩, by omega⟩
  obtain ⟨z, hzord, -, hzge3⟩ := hge3
  have hz1 : z ≠ 1 := by
    intro h
    rw [h] at hzord
    simp at hzord
  obtain ⟨w, hwmem, hwz⟩ : ∃ w ∈ (ConjClasses.mk z).carrier, w ≠ z := by
    by_contra hcon
    push_neg at hcon
    have hsing : (ConjClasses.mk z).carrier = {z} := by
      ext x
      constructor
      · intro hx
        exact Set.mem_singleton_iff.mpr (hcon x hx)
      · intro hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ConjClasses.mem_carrier_mk
    rw [hsing] at hzge3
    simp at hzge3
  have hconj : IsConj w z :=
    ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hwmem)
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  have hw1 : w ≠ 1 := by
    intro h
    rw [h] at hc
    simp at hc
    exact hz1 hc.symm
  have hword : orderOf w = 2 := by
    have hz2 : z ^ (2 : ℕ) = 1 := by
      rw [← hzord]
      exact pow_orderOf_eq_one z
    have hconj2 : c * w ^ 2 * c⁻¹ = 1 := by
      have h := congrArg (· ^ 2) hc
      rw [hz2] at h
      have heq : (c * w * c⁻¹) ^ 2 = c * w ^ 2 * c⁻¹ := by
        rw [pow_two, pow_two]
        group
      rwa [heq] at h
    have hw2 : w ^ 2 = 1 := by
      have h := congrArg (fun y => c⁻¹ * y * c) hconj2
      simpa [mul_assoc] using h
    rcases (Nat.dvd_prime (by norm_num)).mp
        (orderOf_dvd_of_pow_eq_one hw2) with h1 | h2
    · exact absurd (orderOf_eq_one_iff.mp h1) hw1
    · exact h2
  have hwnotmem : w ∉ Subgroup.zpowers z := by
    intro hmem
    rw [Subgroup.mem_zpowers_iff] at hmem
    obtain ⟨k, hk⟩ := hmem
    have hz2 : z ^ (2 : ℕ) = 1 := by
      rw [← hzord]
      exact pow_orderOf_eq_one z
    have hcases : w = 1 ∨ w = z := by
      rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · left
        rw [← hk, hm]
        have h2m : m + m = 2 * m := by ring
        rw [h2m, zpow_mul]
        have : z ^ (2 : ℤ) = 1 := by
          rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast]
          exact hz2
        rw [this]
        simp
      · right
        rw [← hk, hm, zpow_add, zpow_mul]
        have hzz : z ^ (2 : ℤ) = 1 := by
          rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast]
          exact hz2
        rw [hzz]
        simp
    rcases hcases with h | h
    · exact hw1 h
    · exact hwz h
  refine ⟨Subgroup.zpowers z, Subgroup.zpowers w,
    by rw [Nat.card_zpowers, hzord], by rw [Nat.card_zpowers, hword], ?_⟩
  intro heq
  apply hwnotmem
  rw [heq]
  exact Subgroup.mem_zpowers w
