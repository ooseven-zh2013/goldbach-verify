import Mathlib

theorem Conjectures.PaperProblems.MarkelDistinctExistsEvenNonidentityClass : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ c : ConjClasses G, c ≠ ConjClasses.mk (1 : G) ∧ Even (Nat.card c.carrier)) := by
  intro G _ _ hdist ⟨z0, hz0⟩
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
  obtain ⟨z, hz⟩ := hcore
  have hz1 : z ≠ 1 := by
    intro h
    apply hz
    rw [h]
    simp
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
  refine ⟨ConjClasses.mk z, ?_, ?_⟩
  · intro h
    exact hz1 (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h))
  · have hmaps : ∀ x ∈ (ConjClasses.mk z).carrier.toFinset,
        x⁻¹ ∈ (ConjClasses.mk z).carrier.toFinset := by
      intro x hx
      rw [Set.mem_toFinset] at hx ⊢
      have hxmk : ConjClasses.mk x = ConjClasses.mk z :=
        ConjClasses.mem_carrier_iff_mk_eq.mp hx
      have hconj : IsConj x z := ConjClasses.mk_eq_mk_iff_isConj.mp hxmk
      obtain ⟨c, hc⟩ := isConj_iff.mp hconj
      have hconj2 : IsConj x⁻¹ z⁻¹ := by
        rw [isConj_iff]
        refine ⟨c, ?_⟩
        calc c * x⁻¹ * c⁻¹ = (c * x * c⁻¹)⁻¹ := by group
          _ = z⁻¹ := by rw [hc]
      have hmk2 : ConjClasses.mk x⁻¹ = ConjClasses.mk z⁻¹ :=
        ConjClasses.mk_eq_mk_iff_isConj.mpr hconj2
      rw [hmk] at hmk2
      exact ConjClasses.mem_carrier_iff_mk_eq.mpr hmk2
    have hfix : ∀ x ∈ (ConjClasses.mk z).carrier.toFinset, x ≠ x⁻¹ := by
      intro x hx hxx
      rw [Set.mem_toFinset] at hx
      have hxmk : ConjClasses.mk x = ConjClasses.mk z :=
        ConjClasses.mem_carrier_iff_mk_eq.mp hx
      have hconj : IsConj x z := ConjClasses.mk_eq_mk_iff_isConj.mp hxmk
      obtain ⟨c, hc⟩ := isConj_iff.mp hconj
      apply hz
      calc z = c * x * c⁻¹ := hc.symm
        _ = c * x⁻¹ * c⁻¹ := by rw [hxx]
        _ = (c * x * c⁻¹)⁻¹ := by group
        _ = z⁻¹ := by rw [hc]
    have hsum : (∑ _x ∈ (ConjClasses.mk z).carrier.toFinset, (1 : ZMod 2)) = 0 := by
      apply Finset.sum_involution (fun x => x⁻¹)
      · intro x _
        decide
      · intro x hx _
        exact fun h => hfix x hx h.symm
      · intro x hx
        exact hmaps x hx
      · intro x _
        simp
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    have hdvd : 2 ∣ (ConjClasses.mk z).carrier.toFinset.card :=
      (ZMod.natCast_zmod_eq_zero_iff_dvd _ 2).mp hsum
    have heven : Even (ConjClasses.mk z).carrier.toFinset.card :=
      even_iff_two_dvd.mpr hdvd
    rwa [Set.toFinset_card, ← Nat.card_eq_fintype_card] at heven


theorem Conjectures.PaperProblems.MarkelDistinctExistsProperNontrivialSubgroup : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ H : Subgroup G, H ≠ ⊥ ∧ H ≠ ⊤) := by
  intro G _ _ hdist ⟨z0, hz0⟩
  classical
  have key : ∀ z : G, z ≠ 1 → (∀ a : G, a * z = z * a) → False := by
    intro z hz hcomm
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
    have hsing : (ConjClasses.mk z).carrier = {z} := by
      ext x
      constructor
      · intro hx
        have hmk : ConjClasses.mk x = ConjClasses.mk z :=
          ConjClasses.mem_carrier_iff_mk_eq.mp hx
        have hconj : IsConj x z := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
        obtain ⟨c, hc⟩ := isConj_iff.mp hconj
        apply Set.mem_singleton_iff.mpr
        calc x = c⁻¹ * (c * x * c⁻¹) * c := by group
          _ = c⁻¹ * z * c := by rw [hc]
          _ = z := by rw [hcomm c⁻¹]; group
      · intro hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ConjClasses.mem_carrier_mk
    have hcard : Nat.card (ConjClasses.mk z).carrier = 1 := by
      rw [hsing]
      simp
    have hmk : ConjClasses.mk z = ConjClasses.mk (1 : G) :=
      hdist _ _ (by rw [hcard, hone])
    exact hz (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hmk))
  refine ⟨Subgroup.centralizer ({z0} : Set G), ?_, ?_⟩
  · intro hbot
    apply hz0
    have hzmem : z0 ∈ Subgroup.centralizer ({z0} : Set G) :=
      Subgroup.mem_centralizer_singleton_iff.mpr rfl
    rw [hbot] at hzmem
    exact Subgroup.mem_bot.mp hzmem
  · intro htop
    apply key z0 hz0
    intro a
    have ha : a ∈ Subgroup.centralizer ({z0} : Set G) := by
      rw [htop]
      exact Subgroup.mem_top a
    exact Subgroup.mem_centralizer_singleton_iff.mp ha


theorem Conjectures.PaperProblems.MarkelDistinctExistsOddPrimeDvd : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ Nat.card G) := by
  intro G _ _ hdist ⟨z0, hz0⟩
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
  refine ⟨p, hp, ?_, dvd_trans hpdvd ?_⟩
  · rcases hp.eq_two_or_odd with rfl | hoddp
    · exfalso
      obtain ⟨k, hk⟩ := hodd
      obtain ⟨m, hm⟩ := hpdvd
      omega
    · exact hoddp
  · obtain ⟨x, rfl⟩ := ConjClasses.exists_rep c
    have h : Nat.card (MulAction.orbit (ConjAct G) x) *
        Nat.card (MulAction.stabilizer (ConjAct G) x) = Nat.card (ConjAct G) := by
      rw [← Nat.card_prod]
      exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (ConjAct G) x)
    rw [ConjAct.orbit_eq_carrier_conjClasses] at h
    refine ⟨Nat.card (MulAction.stabilizer (ConjAct G) x), ?_⟩
    rw [h]
    exact Nat.card_congr ConjAct.toConjAct.toEquiv
