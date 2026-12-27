import Mathlib

/- Auxiliary lemmas mul_eq_zero_of_castHom and castHom_inv adapted from
   Conjectures.Goldbach.Wolstenholme1862BinomialCongruenceModP3
   (Carles Marin, Apache 2.0). Product identity adapted from the
   A005809 prime-power reduction formalization. -/

namespace A005809ThreePowerAux

open Finset

private theorem coprime_pow_of_not_dvd (p k m : ℕ) (hp : p.Prime) (h : ¬ p ∣ k) :
    k.Coprime (p ^ m) :=
  (((Nat.Prime.coprime_iff_not_dvd hp).mpr h).symm).pow_right m

private theorem mul_eq_zero_of_castHom (m n c : ℕ) [NeZero n] (hmn : m ∣ n) (hc : n ∣ m * c)
    (x : ZMod n) (hx : ZMod.castHom hmn (ZMod m) x = 0) : (c : ZMod n) * x = 0 := by
  have h1 : ((x.val : ℕ) : ZMod n) = x := ZMod.natCast_zmod_val x
  have h2 : ((x.val : ℕ) : ZMod m) = 0 := by
    have h := map_natCast (ZMod.castHom hmn (ZMod m)) x.val
    rw [h1, hx] at h
    exact h.symm
  obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h2
  have h3 : (c : ZMod n) * x = ((c * x.val : ℕ) : ZMod n) := by rw [Nat.cast_mul, h1]
  rw [h3, ZMod.natCast_eq_zero_iff]
  obtain ⟨s, hs⟩ := hc
  refine ⟨s * t, ?_⟩
  rw [ht]
  calc c * (m * t) = (m * c) * t := by ring
    _ = n * s * t := by rw [hs]
    _ = n * (s * t) := by ring

private theorem castHom_inv (m n k : ℕ) (hmn : m ∣ n) (hk : k.Coprime n) :
    ZMod.castHom hmn (ZMod m) ((k : ZMod n)⁻¹) = (k : ZMod m)⁻¹ := by
  have hk' : k.Coprime m := hk.coprime_dvd_right hmn
  have h1 := ZMod.coe_mul_inv_eq_one k hk
  have h2 := ZMod.coe_mul_inv_eq_one k hk'
  have h3 := congrArg (ZMod.castHom hmn (ZMod m)) h1
  rw [map_mul, map_one, map_natCast] at h3
  linear_combination (-(ZMod.castHom hmn (ZMod m) ((k : ZMod n)⁻¹))) * h2 + (k : ZMod m)⁻¹ * h3

private def S (p m : ℕ) : Finset ℕ := (Icc 1 (p * m)).filter (fun k => ¬ p ∣ k)

private theorem mem_S {p m k : ℕ} : k ∈ S p m ↔ 1 ≤ k ∧ k ≤ p * m ∧ ¬ p ∣ k := by
  simp [S, and_assoc]

private theorem prod_Icc_one (f : ℕ → ℕ) (n : ℕ) :
    ∏ k ∈ Icc 1 n, f k = ∏ i ∈ range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_Icc_succ_top (by omega : 1 ≤ n + 1), ih, prod_range_succ]

private theorem prod_Icc_id (n : ℕ) : ∏ k ∈ Icc 1 n, k = n.factorial := by
  rw [prod_Icc_one (fun k => k) n, ← prod_range_add_one_eq_factorial]

private theorem prod_Icc_shift (n : ℕ) :
    ∏ k ∈ Icc 1 n, (2 * n + k) = n.factorial * Nat.choose (3 * n) n := by
  have hasc := Nat.ascFactorial_eq_factorial_mul_choose (2 * n) n
  rw [Nat.ascFactorial_eq_prod_range] at hasc
  have e : 2 * n + n = 3 * n := by ring
  rw [e] at hasc
  rw [prod_Icc_one (fun k => 2 * n + k) n, ← hasc]
  refine prod_congr rfl (fun i _ => by ring)

private theorem prod_multiples (p m : ℕ) (hp : 0 < p) (f : ℕ → ℕ) :
    ∏ k ∈ (Icc 1 (p * m)).filter (fun k => p ∣ k), f k
      = ∏ j ∈ Icc 1 m, f (p * j) := by
  refine (Finset.prod_bij (fun j _ => p * j) ?_ ?_ ?_ ?_).symm
  · intro j hj
    simp only [mem_Icc] at hj
    simp only [mem_filter, mem_Icc]
    exact ⟨⟨Nat.mul_pos hp hj.1, Nat.mul_le_mul_left p hj.2⟩, dvd_mul_right p j⟩
  · intro j _ j' _ h
    exact Nat.mul_left_cancel hp h
  · intro k hk
    simp only [mem_filter, mem_Icc] at hk
    obtain ⟨j, hj⟩ := hk.2
    refine ⟨j, mem_Icc.mpr ⟨?_, ?_⟩, hj.symm⟩
    · by_contra h0
      push_neg at h0
      have hj0 : j = 0 := by omega
      subst hj0
      simp at hj
      omega
    · have hle : p * j ≤ p * m := by rw [← hj]; exact hk.1.2
      exact Nat.le_of_mul_le_mul_left hle hp
  · intro j _
    rfl

private theorem choose_identity (p m : ℕ) (hp : 0 < p) :
    (∏ k ∈ S p m, k) * Nat.choose (3 * (p * m)) (p * m)
      = Nat.choose (3 * m) m * ∏ k ∈ S p m, (k + 2 * (p * m)) := by
  have hsplit_id : (p * m).factorial
      = (p ^ m * m.factorial) * ∏ k ∈ S p m, k := by
    have h := prod_filter_mul_prod_filter_not (Icc 1 (p * m)) (fun k => p ∣ k) (fun k => k)
    rw [prod_Icc_id] at h
    rw [← h, prod_multiples p m hp]
    have hprod : ∏ j ∈ Icc 1 m, p * j = p ^ m * m.factorial := by
      rw [prod_mul_distrib, prod_const, Nat.card_Icc, prod_Icc_id]
      simp
    rw [hprod]
    rfl
  have hsplit_shift : ∏ k ∈ Icc 1 (p * m), (2 * (p * m) + k)
      = (p ^ m * (m.factorial * Nat.choose (3 * m) m))
        * ∏ k ∈ S p m, (k + 2 * (p * m)) := by
    have h := prod_filter_mul_prod_filter_not (Icc 1 (p * m)) (fun k => p ∣ k)
      (fun k => 2 * (p * m) + k)
    rw [← h, prod_multiples p m hp]
    have hprod : ∏ j ∈ Icc 1 m, (2 * (p * m) + p * j)
        = p ^ m * (m.factorial * Nat.choose (3 * m) m) := by
      have e : ∀ j ∈ Icc 1 m, 2 * (p * m) + p * j = p * (2 * m + j) := by
        intro j _; ring
      rw [prod_congr rfl e, prod_mul_distrib, prod_const, Nat.card_Icc, prod_Icc_shift]
      simp only [Nat.add_sub_cancel]
    rw [hprod]
    refine congrArg₂ (· * ·) rfl ?_
    refine prod_congr rfl (fun k _ => by ring)
  have key : (p ^ m * m.factorial)
        * ((∏ k ∈ S p m, k) * Nat.choose (3 * (p * m)) (p * m))
      = (p ^ m * m.factorial)
        * (Nat.choose (3 * m) m * ∏ k ∈ S p m, (k + 2 * (p * m))) := by
    calc (p ^ m * m.factorial)
          * ((∏ k ∈ S p m, k) * Nat.choose (3 * (p * m)) (p * m))
        = (p * m).factorial * Nat.choose (3 * (p * m)) (p * m) := by
          rw [hsplit_id]; ring
      _ = ∏ k ∈ Icc 1 (p * m), (2 * (p * m) + k) := by
          have h := prod_Icc_shift (p * m)
          rw [h]
      _ = (p ^ m * (m.factorial * Nat.choose (3 * m) m))
            * ∏ k ∈ S p m, (k + 2 * (p * m)) := hsplit_shift
      _ = (p ^ m * m.factorial)
            * (Nat.choose (3 * m) m * ∏ k ∈ S p m, (k + 2 * (p * m))) := by ring
  exact Nat.mul_left_cancel (by positivity) key

private theorem prod_one_add_of_sq_eq_zero {R ι : Type*} [CommRing R]
    [DecidableEq ι] (t : R) (ht : t ^ 2 = 0) (x : ι → R) (s : Finset ι) :
    ∏ i ∈ s, (1 + t * x i) = 1 + t * ∑ i ∈ s, x i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ih]
    linear_combination (x a * ∑ i ∈ s, x i) * ht

private theorem inv_eq_of_mul_eq_one_coprime (n x : ℕ) (y : ZMod n)
    (hx : x.Coprime n) (h : (x : ZMod n) * y = 1) :
    ((x : ZMod n))⁻¹ = y := by
  have hw := ZMod.coe_mul_inv_eq_one (n := n) x hx
  linear_combination y * hw - ((x : ZMod n))⁻¹ * h

private theorem sum_inv_eq_zero_mod27 (m : ℕ) (hm : 9 ∣ m) :
    ∑ k ∈ S 3 m, ((k : ZMod 27))⁻¹ = 0 := by
  obtain ⟨s, hs⟩ := hm
  have h27 : (27 : ℕ) ∣ 3 * m := ⟨s, by rw [hs]; ring⟩
  refine Finset.sum_involution (fun k _ => 3 * m - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_S] at hk
    have hcast : ((3 * m - k : ℕ) : ZMod 27) = -(k : ZMod 27) := by
      have hsum : ((3 * m - k : ℕ) : ZMod 27) + (k : ZMod 27) = 0 := by
        have h1 : (3 * m - k) + k = 3 * m := by omega
        have h2 := congrArg (fun n : ℕ => (n : ZMod 27)) h1
        rw [Nat.cast_add] at h2
        rw [h2]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr h27
      exact eq_neg_of_add_eq_zero_left hsum
    have hcopk : k.Coprime 27 := by
      have h := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hk.2.2).symm
      have h3 := h.pow_right 3
      norm_num at h3
      exact h3
    have hcopg : (3 * m - k).Coprime 27 := by
      have hnd : ¬ 3 ∣ (3 * m - k) := by
        intro hdvd
        apply hk.2.2
        obtain ⟨t, ht⟩ := hdvd
        exact ⟨m - t, by omega⟩
      have h := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnd).symm
      have h3 := h.pow_right 3
      norm_num at h3
      exact h3
    have hu := ZMod.coe_mul_inv_eq_one (n := 27) k hcopk
    have hmul : ((3 * m - k : ℕ) : ZMod 27) * (-((k : ZMod 27))⁻¹) = 1 := by
      rw [hcast, neg_mul_neg]
      exact hu
    rw [inv_eq_of_mul_eq_one_coprime 27 (3 * m - k) _ hcopg hmul, add_neg_cancel]
  · intro k hk _
    rw [mem_S] at hk
    intro hkm
    apply hk.2.2
    omega
  · intro k hk
    rw [mem_S] at hk ⊢
    refine ⟨?_, by omega, ?_⟩
    · by_contra h0
      push_neg at h0
      have : 3 * m - k = 0 := by omega
      have hkeq : k = 3 * m := by omega
      apply hk.2.2
      rw [hkeq]
      exact dvd_mul_right 3 m
    · intro hdvd
      apply hk.2.2
      obtain ⟨t, ht⟩ := hdvd
      exact ⟨m - t, by omega⟩
  · intro k hk
    rw [mem_S] at hk
    omega

private theorem prod_S_eq_one (m : ℕ) (hm : 9 ∣ m) :
    ∏ k ∈ S 3 m, (1 + (6 * (m : ZMod 243)) * ((k : ZMod 243))⁻¹) = 1 := by
  have : NeZero 243 := ⟨by norm_num⟩
  obtain ⟨s, hs⟩ := hm
  have hm_cast : (m : ZMod 243) = 9 * (s : ZMod 243) := by
    rw [hs]; push_cast; ring
  have ht2 : (6 * (m : ZMod 243)) ^ 2 = 0 := by
    rw [hm_cast]
    have h2916 : (2916 : ZMod 243) = 0 := by decide
    linear_combination ((s : ZMod 243) ^ 2) * h2916
  rw [prod_one_add_of_sq_eq_zero _ ht2]
  have hcast : ZMod.castHom (by norm_num : (27 : ℕ) ∣ 243) (ZMod 27)
      (∑ k ∈ S 3 m, ((k : ZMod 243))⁻¹) = 0 := by
    rw [map_sum]
    rw [← sum_inv_eq_zero_mod27 m ⟨s, hs⟩]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [mem_S] at hk
    have hcop : k.Coprime 243 := by
      have h := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hk.2.2).symm
      have h5 := h.pow_right 5
      norm_num at h5
      exact h5
    exact castHom_inv 27 243 k (by norm_num) hcop
  have h9 : (9 : ZMod 243) * ∑ k ∈ S 3 m, ((k : ZMod 243))⁻¹ = 0 :=
    mul_eq_zero_of_castHom 27 243 9 (by norm_num) (by norm_num) _ hcast
  have ht : (6 * (m : ZMod 243)) * ∑ k ∈ S 3 m, ((k : ZMod 243))⁻¹ = 0 := by
    rw [hm_cast]
    linear_combination (6 * (s : ZMod 243)) * h9
  rw [ht, add_zero]

private theorem isUnit_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ZMod 243) (h : ∀ k ∈ s, IsUnit (f k)) :
    IsUnit (∏ k ∈ s, f k) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact IsUnit.mul (h a (mem_insert_self a s))
      (ih (fun k hk => h k (mem_insert_of_mem hk)))

theorem step_three (m : ℕ) (hm : 9 ∣ m) :
    Nat.ModEq 243 (Nat.choose (3 * (3 * m)) (3 * m)) (Nat.choose (3 * m) m) := by
  have : NeZero 243 := ⟨by norm_num⟩
  have hid := choose_identity 3 m (by norm_num)
  have hid' := congrArg (fun n : ℕ => (n : ZMod 243)) hid
  simp only [Nat.cast_mul] at hid'
  rw [Nat.cast_prod] at hid'
  have hcop : ∀ k ∈ S 3 m, k.Coprime 243 := by
    intro k hk
    rw [mem_S] at hk
    have h := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hk.2.2).symm
    have h5 := h.pow_right 5
    norm_num at h5
    exact h5
  have hB : ((∏ k ∈ S 3 m, (k + 2 * (3 * m)) : ℕ) : ZMod 243)
      = (∏ k ∈ S 3 m, (k : ZMod 243)) := by
    rw [Nat.cast_prod]
    have hfactor : ∀ k ∈ S 3 m,
        ((k + 2 * (3 * m) : ℕ) : ZMod 243)
          = (k : ZMod 243)
            * (1 + (6 * (m : ZMod 243)) * ((k : ZMod 243))⁻¹) := by
      intro k hk
      have hu := ZMod.coe_mul_inv_eq_one (n := 243) k (hcop k hk)
      push_cast
      linear_combination (-(6 * (m : ZMod 243))) * hu
    rw [prod_congr rfl hfactor, prod_mul_distrib, prod_S_eq_one m hm, mul_one]
  rw [hB] at hid'
  have hunit : IsUnit (∏ k ∈ S 3 m, (k : ZMod 243)) :=
    isUnit_prod (S 3 m) (fun k => (k : ZMod 243))
      (fun k hk => (ZMod.isUnit_iff_coprime k 243).mpr (hcop k hk))
  have hcast : ((Nat.choose (3 * (3 * m)) (3 * m) : ℕ) : ZMod 243)
      = ((Nat.choose (3 * m) m : ℕ) : ZMod 243) := by
    refine hunit.mul_left_cancel ?_
    rw [mul_comm (∏ k ∈ S 3 m, (k : ZMod 243))
      ((Nat.choose (3 * m) m : ℕ) : ZMod 243)]
    exact hid'
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast

end A005809ThreePowerAux

theorem Conjectures.Oeis.A005809ThreePowerExclusion : (∀ a : ℕ, 2 ≤ a → ¬ Nat.ModEq ((3 ^ a) ^ 3) (Nat.choose (3 * 3 ^ a) (3 ^ a)) 3) := by
  intro a ha
  have h84 : Nat.ModEq 243 (Nat.choose (3 * 3 ^ a) (3 ^ a)) 84 := by
    induction a, ha using Nat.le_induction with
    | base => decide
    | succ a ha ih =>
      have hm : 9 ∣ 3 ^ a := by
        have h := pow_dvd_pow 3 ha
        norm_num at h
        exact h
      have h := A005809ThreePowerAux.step_three (3 ^ a) hm
      rw [show 3 ^ (a + 1) = 3 * 3 ^ a from pow_succ' 3 a]
      exact h.trans (ih (by omega))
  intro hcon
  have hdvd : (243 : ℕ) ∣ (3 ^ a) ^ 3 := by
    rw [← pow_mul]
    show 3 ^ 5 ∣ 3 ^ (a * 3)
    exact pow_dvd_pow 3 (by omega)
  have h243 := hcon.of_dvd hdvd
  exact (by decide : ¬ Nat.ModEq 243 84 3) (h84.symm.trans h243)
