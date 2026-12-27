import Mathlib

/- Auxiliary lemmas coprime_pow, mul_eq_zero_of_castHom, castHom_inv,
   pair_inv_add, sum_inv_sq_zmodp and harmonic_sum_eq_zero are adapted from
   Conjectures.Goldbach.Wolstenholme1862BinomialCongruenceModP3
   (Carles Marín, Apache 2.0), itself adapted from
   https://github.com/karlesmarin/formalizations (Wolstenholme.lean). -/

namespace A005809Aux

open Finset

private theorem coprime_pow (p k m : ℕ) (hp : p.Prime) (h0 : 0 < k) (hk : k < p) :
    k.Coprime (p ^ m) := by
  have h : ¬ p ∣ k := fun h => by have := Nat.le_of_dvd h0 h; omega
  exact (((Nat.Prime.coprime_iff_not_dvd hp).mpr h).symm).pow_right m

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

private theorem pair_inv_add {R : Type*} [CommRing R] (p k u v : R) (hp : p ^ 2 = 0)
    (hu : k * u = 1) (hv : (p - k) * v = 1) : u + v = -(p * u ^ 2) := by
  linear_combination (1 + p * u) * (-u * hv - v * hu) + u ^ 2 * v * hp

private theorem two_mul_prod {R ι : Type*} [CommRing R] (t : R) (ht : t ^ 3 = 0)
    (x : ι → R) (s : Finset ι) :
    2 * ∏ i ∈ s, (1 + t * x i) = 2 + 2 * t * (∑ i ∈ s, x i)
      + t ^ 2 * ((∑ i ∈ s, x i) ^ 2 - ∑ i ∈ s, (x i) ^ 2) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, sum_insert ha]
    linear_combination (1 + t * x a) * ih
      + x a * ((∑ i ∈ s, x i) ^ 2 - ∑ i ∈ s, (x i) ^ 2) * ht

private theorem sum_inv_sq_zmodp (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∑ i ∈ range (p - 1), ((((i + 1 : ℕ) : ZMod p)⁻¹)) ^ 2 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hsq : ∑ x : ZMod p, x ^ 2 = 0 :=
    FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) 2 (by rw [ZMod.card]; omega)
  have hinv : ∑ x : ZMod p, (x⁻¹) ^ 2 = ∑ x : ZMod p, x ^ 2 :=
    Equiv.sum_comp (inv_involutive (G := ZMod p)).toPerm (fun x => x ^ 2)
  have hrange : ∀ g : ZMod p → ZMod p,
      ∑ x : ZMod p, g x = ∑ i ∈ range p, g (i : ZMod p) := by
    intro g
    have : NeZero p := ⟨hp.ne_zero⟩
    exact Finset.sum_nbij' (fun x => x.val) (fun n => (n : ZMod p))
      (fun x _ => mem_range.mpr (ZMod.val_lt x)) (fun n _ => mem_univ _)
      (fun x _ => ZMod.natCast_zmod_val x)
      (fun n hn => ZMod.val_natCast_of_lt (mem_range.mp hn))
      (fun x _ => by rw [ZMod.natCast_zmod_val])
  have h := hrange (fun x => (x⁻¹) ^ 2)
  rw [hinv, hsq] at h
  have e : p - 1 + 1 = p := by omega
  have h3 := sum_range_succ' (fun i : ℕ => (((i : ℕ) : ZMod p)⁻¹) ^ 2) (p - 1)
  rw [e, ← h] at h3
  simpa using h3.symm

private theorem harmonic_sum_eq_zero (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∑ i ∈ range (p - 1), (((i + 1 : ℕ) : ZMod (p ^ 2))⁻¹) = 0 := by
  have : NeZero (p ^ 2) := ⟨(pow_pos hp.pos 2).ne'⟩
  set f : ℕ → ZMod (p ^ 2) := fun j => (((j + 1 : ℕ) : ZMod (p ^ 2))⁻¹) with hf
  have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    have h0 : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self _
    rwa [Nat.cast_pow] at h0
  have key : ∀ i ∈ range (p - 1),
      f i + f (p - 1 - 1 - i) = -((p : ZMod (p ^ 2)) * (f i) ^ 2) := by
    intro i hi
    have hi' := mem_range.mp hi
    have hu := ZMod.coe_mul_inv_eq_one (n := p ^ 2) (i + 1)
      (coprime_pow p (i + 1) 2 hp (by omega) (by omega))
    have hv := ZMod.coe_mul_inv_eq_one (n := p ^ 2) (p - 1 - 1 - i + 1)
      (coprime_pow p _ 2 hp (by omega) (by omega))
    have e : ((p - 1 - 1 - i + 1 : ℕ) : ZMod (p ^ 2))
        = (p : ZMod (p ^ 2)) - ((i + 1 : ℕ) : ZMod (p ^ 2)) := by
      have : p - 1 - 1 - i + 1 = p - (i + 1) := by omega
      rw [this, Nat.cast_sub (by omega)]
    have hv' : ((p : ZMod (p ^ 2)) - ((i + 1 : ℕ) : ZMod (p ^ 2))) * f (p - 1 - 1 - i) = 1 := by
      rw [← e]
      exact hv
    exact pair_inv_add (p : ZMod (p ^ 2)) _ _ _ hp2 hu hv'
  have hr := sum_range_reflect f (p - 1)
  have h2 : 2 * ∑ i ∈ range (p - 1), f i
      = -((p : ZMod (p ^ 2)) * ∑ i ∈ range (p - 1), (f i) ^ 2) := by
    calc 2 * ∑ i ∈ range (p - 1), f i
        = ∑ i ∈ range (p - 1), (f i + f (p - 1 - 1 - i)) := by
          rw [sum_add_distrib, hr]; ring
      _ = ∑ i ∈ range (p - 1), -((p : ZMod (p ^ 2)) * (f i) ^ 2) := sum_congr rfl key
      _ = _ := by rw [sum_neg_distrib, mul_sum]
  have hdvd : p ∣ p ^ 2 := dvd_pow_self p (by norm_num)
  have hQ : ZMod.castHom hdvd (ZMod p) (∑ i ∈ range (p - 1), (f i) ^ 2) = 0 := by
    rw [map_sum, ← sum_inv_sq_zmodp p hp h5]
    refine sum_congr rfl (fun i hi => ?_)
    have hi' := mem_range.mp hi
    rw [map_pow, hf]
    simp only
    rw [castHom_inv p (p ^ 2) (i + 1) hdvd (coprime_pow p (i + 1) 2 hp (by omega) (by omega))]
  have hpQ := mul_eq_zero_of_castHom p (p ^ 2) p hdvd (dvd_of_eq (by ring)) _ hQ
  rw [hpQ, neg_zero] at h2
  have hu2 : IsUnit (2 : ZMod (p ^ 2)) := by
    have hc : Nat.Coprime 2 (p ^ 2) := by
      refine Nat.Coprime.pow_right 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ?_)
      intro h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
      omega
    simpa using (ZMod.isUnit_iff_coprime 2 (p ^ 2)).mpr hc
  exact (hu2.mul_right_eq_zero).mp h2

/-- The set of integers in `[1, pm]` not divisible by `p`. -/
private def S (p m : ℕ) : Finset ℕ := (Icc 1 (p * m)).filter (fun k => ¬ p ∣ k)

private theorem mem_S {p m k : ℕ} : k ∈ S p m ↔ 1 ≤ k ∧ k ≤ p * m ∧ ¬ p ∣ k := by
  simp [S, and_assoc]

private theorem not_dvd_block {p q i : ℕ} (hi : i < p - 1) (hp : 5 ≤ p) :
    ¬ p ∣ q * p + (i + 1) := by
  intro h
  have hmod : (q * p + (i + 1)) % p = i + 1 := by
    have e : q * p + (i + 1) = (i + 1) + q * p := by ring
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [Nat.dvd_iff_mod_eq_zero] at h
  omega

private theorem sum_S {M : Type*} [AddCommMonoid M] (p m : ℕ) (hp : 5 ≤ p) (f : ℕ → M) :
    ∑ k ∈ S p m, f k = ∑ q ∈ range m, ∑ i ∈ range (p - 1), f (q * p + (i + 1)) := by
  have hset : S p m = ((range m) ×ˢ (range (p - 1))).image
      (fun x : ℕ × ℕ => x.1 * p + (x.2 + 1)) := by
    ext k
    simp only [mem_image, mem_product, mem_range, Prod.exists]
    constructor
    · intro hk
      rw [mem_S] at hk
      obtain ⟨hk1, hk2, hk3⟩ := hk
      have hmodlt : k % p < p := Nat.mod_lt k (by omega)
      have hmodne : k % p ≠ 0 := by
        intro h; exact hk3 (Nat.dvd_iff_mod_eq_zero.mpr h)
      have hdiv : k = p * (k / p) + k % p := (Nat.div_add_mod k p).symm
      refine ⟨k / p, k % p - 1, ⟨?_, by omega⟩, ?_⟩
      · by_contra hqm
        push_neg at hqm
        have hle : p * m ≤ p * (k / p) := Nat.mul_le_mul_left p hqm
        omega
      · have e1 : k % p - 1 + 1 = k % p := by omega
        rw [e1, mul_comm (k / p) p]
        exact hdiv.symm
    · rintro ⟨q, i, ⟨hq, hi⟩, rfl⟩
      rw [mem_S]
      refine ⟨by omega, ?_, not_dvd_block hi hp⟩
      have hle : (q + 1) * p ≤ m * p := Nat.mul_le_mul_right p (by omega)
      have e : (q + 1) * p = q * p + p := by ring
      rw [e] at hle
      have : p * m = m * p := by ring
      omega
  have hinj : ∀ x ∈ (range m) ×ˢ (range (p - 1)),
      ∀ y ∈ (range m) ×ˢ (range (p - 1)),
      (fun x : ℕ × ℕ => x.1 * p + (x.2 + 1)) x
        = (fun x : ℕ × ℕ => x.1 * p + (x.2 + 1)) y → x = y := by
    rintro ⟨q, i⟩ hqi ⟨q', i'⟩ hqi' heq
    simp only [mem_product, mem_range] at hqi hqi'
    simp only at heq
    have hmod : ∀ q i : ℕ, i < p - 1 → (q * p + (i + 1)) % p = i + 1 := by
      intro q i hi
      have e : q * p + (i + 1) = (i + 1) + q * p := by ring
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hi_eq : i = i' := by
      have h := congrArg (· % p) heq
      rw [hmod q i hqi.2, hmod q' i' hqi'.2] at h
      omega
    subst hi_eq
    have hq_eq : q = q' := by
      have h : q * p = q' * p := by omega
      exact Nat.mul_right_cancel (by omega) h
    simp [hq_eq]
  calc ∑ k ∈ S p m, f k
      = ∑ x ∈ (range m) ×ˢ (range (p - 1)), f (x.1 * p + (x.2 + 1)) := by
        rw [hset]
        exact sum_image hinj
    _ = ∑ q ∈ range m, ∑ i ∈ range (p - 1), f (q * p + (i + 1)) := sum_product

private theorem inv_block (p q i : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hi : i < p - 1) :
    (((q * p + (i + 1) : ℕ) : ZMod (p ^ 2))⁻¹)
      = ((i + 1 : ℕ) : ZMod (p ^ 2))⁻¹
        - (q : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (((i + 1 : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2 := by
  have : NeZero (p ^ 2) := ⟨(pow_pos hp.pos 2).ne'⟩
  have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    have h0 : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self _
    rwa [Nat.cast_pow] at h0
  set u : ZMod (p ^ 2) := ((i + 1 : ℕ) : ZMod (p ^ 2))⁻¹ with hu_def
  set v : ZMod (p ^ 2) := ((q * p + (i + 1) : ℕ) : ZMod (p ^ 2))⁻¹ with hv_def
  have hu : ((i + 1 : ℕ) : ZMod (p ^ 2)) * u = 1 :=
    ZMod.coe_mul_inv_eq_one (n := p ^ 2) (i + 1)
      (coprime_pow p (i + 1) 2 hp (by omega) (by omega))
  have hv : ((q : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) + ((i + 1 : ℕ) : ZMod (p ^ 2))) * v = 1 := by
    have h := ZMod.coe_mul_inv_eq_one (n := p ^ 2) (q * p + (i + 1))
      (coprime_pow_of_not_dvd p _ 2 hp (not_dvd_block hi h5))
    have e : ((q * p + (i + 1) : ℕ) : ZMod (p ^ 2))
        = (q : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) + ((i + 1 : ℕ) : ZMod (p ^ 2)) := by
      push_cast; ring
    rw [e] at h
    exact h
  linear_combination
    (u - (q : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * u ^ 2) * hv
    + (-v + (q : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * u ^ 2
      - (q : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * u * (u - v)) * hu
    + ((q : ZMod (p ^ 2)) ^ 2 * u ^ 2 * v) * hp2

private theorem sum_inv_S (p m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∑ k ∈ S p m, ((k : ZMod (p ^ 2))⁻¹) = 0 := by
  have : NeZero (p ^ 2) := ⟨(pow_pos hp.pos 2).ne'⟩
  rw [sum_S p m h5]
  have hA := harmonic_sum_eq_zero p hp h5
  have hdvd : p ∣ p ^ 2 := dvd_pow_self p (by norm_num)
  have hB : (p : ZMod (p ^ 2))
      * ∑ i ∈ range (p - 1), (((i + 1 : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2 = 0 := by
    refine mul_eq_zero_of_castHom p (p ^ 2) p hdvd (dvd_of_eq (by ring)) _ ?_
    rw [map_sum, ← sum_inv_sq_zmodp p hp h5]
    refine sum_congr rfl (fun i hi => ?_)
    have hi' := mem_range.mp hi
    rw [map_pow, castHom_inv p (p ^ 2) (i + 1) hdvd
      (coprime_pow p (i + 1) 2 hp (by omega) (by omega))]
  calc ∑ q ∈ range m, ∑ i ∈ range (p - 1),
        (((q * p + (i + 1) : ℕ) : ZMod (p ^ 2))⁻¹)
      = ∑ q ∈ range m, ((∑ i ∈ range (p - 1), ((i + 1 : ℕ) : ZMod (p ^ 2))⁻¹)
          - ((q : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)))
            * ∑ i ∈ range (p - 1), (((i + 1 : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2) := by
        refine sum_congr rfl (fun q _ => ?_)
        calc ∑ i ∈ range (p - 1), (((q * p + (i + 1) : ℕ) : ZMod (p ^ 2))⁻¹)
            = ∑ i ∈ range (p - 1), (((i + 1 : ℕ) : ZMod (p ^ 2))⁻¹
                - (q : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))
                  * (((i + 1 : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2) :=
              sum_congr rfl (fun i hi => inv_block p q i hp h5 (mem_range.mp hi))
          _ = (∑ i ∈ range (p - 1), ((i + 1 : ℕ) : ZMod (p ^ 2))⁻¹)
                - ((q : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)))
                  * ∑ i ∈ range (p - 1), (((i + 1 : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2 := by
              rw [sum_sub_distrib, ← mul_sum]
    _ = (m : ZMod (p ^ 2)) * (∑ i ∈ range (p - 1), ((i + 1 : ℕ) : ZMod (p ^ 2))⁻¹)
          - ((∑ q ∈ range m, (q : ZMod (p ^ 2))) * (p : ZMod (p ^ 2)))
            * ∑ i ∈ range (p - 1), (((i + 1 : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2 := by
        rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul]
        congr 1
        rw [← sum_mul]
        refine sum_congr rfl (fun q _ => by ring)
    _ = 0 := by
        rw [hA, mul_zero, zero_sub, neg_eq_zero]
        calc ((∑ q ∈ range m, (q : ZMod (p ^ 2))) * (p : ZMod (p ^ 2)))
              * ∑ i ∈ range (p - 1), (((i + 1 : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2
            = (∑ q ∈ range m, (q : ZMod (p ^ 2)))
              * ((p : ZMod (p ^ 2))
                * ∑ i ∈ range (p - 1), (((i + 1 : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2) := by ring
          _ = 0 := by rw [hB, mul_zero]

private theorem sum_inv_sq_S (p m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∑ k ∈ S p m, ((k : ZMod p)⁻¹) ^ 2 = 0 := by
  rw [sum_S p m h5]
  have hterm : ∀ q ∈ range m, ∀ i ∈ range (p - 1),
      (((q * p + (i + 1) : ℕ) : ZMod p)⁻¹) ^ 2
        = (((i + 1 : ℕ) : ZMod p)⁻¹) ^ 2 := by
    intro q _ i _
    have e : ((q * p + (i + 1) : ℕ) : ZMod p) = ((i + 1 : ℕ) : ZMod p) := by
      push_cast
      rw [ZMod.natCast_self, mul_zero, zero_add]
    rw [e]
  have hsum := sum_congr rfl (fun q hq => sum_congr rfl (fun i hi => hterm q hq i hi))
  rw [hsum, sum_const, card_range, nsmul_eq_mul, sum_inv_sq_zmodp p hp h5, mul_zero]

private theorem prod_S_eq_one (p m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∏ k ∈ S p m, (1 + (p : ZMod (p ^ 3)) * (2 * (m : ZMod (p ^ 3)) * ((k : ZMod (p ^ 3))⁻¹)))
      = 1 := by
  have : NeZero (p ^ 3) := ⟨(pow_pos hp.pos 3).ne'⟩
  have hp3 : (p : ZMod (p ^ 3)) ^ 3 = 0 := by
    have h0 : ((p ^ 3 : ℕ) : ZMod (p ^ 3)) = 0 := ZMod.natCast_self _
    rwa [Nat.cast_pow] at h0
  set x : ℕ → ZMod (p ^ 3) := fun k => 2 * (m : ZMod (p ^ 3)) * ((k : ZMod (p ^ 3))⁻¹) with hx
  have hcop : ∀ k ∈ S p m, k.Coprime (p ^ 3) := by
    intro k hk
    rw [mem_S] at hk
    exact coprime_pow_of_not_dvd p k 3 hp hk.2.2
  have hdvd2 : p ^ 2 ∣ p ^ 3 := pow_dvd_pow p (by norm_num)
  have hdvd1 : p ∣ p ^ 3 := dvd_pow_self p (by norm_num)
  have hS : (p : ZMod (p ^ 3)) * ∑ k ∈ S p m, x k = 0 := by
    have hsum : ∑ k ∈ S p m, x k
        = 2 * (m : ZMod (p ^ 3)) * ∑ k ∈ S p m, ((k : ZMod (p ^ 3))⁻¹) := by
      rw [mul_sum]
      refine sum_congr rfl (fun k _ => by dsimp only [hx]; ring)
    rw [hsum]
    have h0 : (p : ZMod (p ^ 3)) * ∑ k ∈ S p m, ((k : ZMod (p ^ 3))⁻¹) = 0 := by
      refine mul_eq_zero_of_castHom (p ^ 2) (p ^ 3) p hdvd2 (dvd_of_eq (by ring)) _ ?_
      rw [map_sum, ← sum_inv_S p m hp h5]
      refine sum_congr rfl (fun k hk => castHom_inv (p ^ 2) (p ^ 3) k hdvd2 (hcop k hk))
    calc (p : ZMod (p ^ 3)) * (2 * (m : ZMod (p ^ 3))
          * ∑ k ∈ S p m, ((k : ZMod (p ^ 3))⁻¹))
        = 2 * (m : ZMod (p ^ 3))
          * ((p : ZMod (p ^ 3)) * ∑ k ∈ S p m, ((k : ZMod (p ^ 3))⁻¹)) := by ring
      _ = 0 := by rw [h0, mul_zero]
  have hQ : (p : ZMod (p ^ 3)) ^ 2 * ∑ k ∈ S p m, (x k) ^ 2 = 0 := by
    have hsum : ∑ k ∈ S p m, (x k) ^ 2
        = (2 * (m : ZMod (p ^ 3))) ^ 2 * ∑ k ∈ S p m, (((k : ZMod (p ^ 3))⁻¹)) ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl (fun k _ => by dsimp only [hx]; ring)
    rw [hsum]
    have h0 : ((p ^ 2 : ℕ) : ZMod (p ^ 3))
        * ∑ k ∈ S p m, (((k : ZMod (p ^ 3))⁻¹)) ^ 2 = 0 := by
      refine mul_eq_zero_of_castHom p (p ^ 3) (p ^ 2) hdvd1 (dvd_of_eq (by ring)) _ ?_
      rw [map_sum, ← sum_inv_sq_S p m hp h5]
      refine sum_congr rfl (fun k hk => ?_)
      rw [map_pow, castHom_inv p (p ^ 3) k hdvd1 (hcop k hk)]
    rw [Nat.cast_pow] at h0
    calc (p : ZMod (p ^ 3)) ^ 2 * ((2 * (m : ZMod (p ^ 3))) ^ 2
          * ∑ k ∈ S p m, (((k : ZMod (p ^ 3))⁻¹)) ^ 2)
        = (2 * (m : ZMod (p ^ 3))) ^ 2
          * ((p : ZMod (p ^ 3)) ^ 2 * ∑ k ∈ S p m, (((k : ZMod (p ^ 3))⁻¹)) ^ 2) := by ring
      _ = 0 := by rw [h0, mul_zero]
  have h := two_mul_prod (p : ZMod (p ^ 3)) hp3 x (S p m)
  have h2 : 2 * ∏ k ∈ S p m, (1 + (p : ZMod (p ^ 3)) * x k) = 2 * 1 := by
    linear_combination h + 2 * hS + ((p : ZMod (p ^ 3)) * ∑ k ∈ S p m, x k) * hS - hQ
  have hu2 : IsUnit (2 : ZMod (p ^ 3)) := by
    have hc : Nat.Coprime 2 (p ^ 3) := by
      refine Nat.Coprime.pow_right 3 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ?_)
      intro h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
      omega
    simpa using (ZMod.isUnit_iff_coprime 2 (p ^ 3)).mpr hc
  exact hu2.mul_left_cancel h2

private theorem prod_Icc_id (n : ℕ) : ∏ k ∈ Icc 1 n, k = n.factorial := by
  rw [prod_Icc_eq_prod_range]
  simp only [Nat.add_sub_cancel]
  rw [← prod_range_add_one_eq_factorial]
  refine prod_congr rfl (fun i _ => by ring)

private theorem prod_Icc_shift (n : ℕ) :
    ∏ k ∈ Icc 1 n, (2 * n + k) = n.factorial * Nat.choose (3 * n) n := by
  have hasc := Nat.ascFactorial_eq_factorial_mul_choose (2 * n + 1) n
  have e : 2 * n + 1 + n - 1 = 3 * n := by omega
  rw [e, Nat.ascFactorial_eq_prod_range] at hasc
  rw [prod_Icc_eq_prod_range]
  simp only [Nat.add_sub_cancel]
  rw [← hasc]
  refine prod_congr rfl (fun i _ => by ring)

private theorem prod_multiples (p m : ℕ) (hp : 0 < p) (f : ℕ → ℕ) :
    ∏ k ∈ (Icc 1 (p * m)).filter (fun k => p ∣ k), f k
      = ∏ j ∈ Icc 1 m, f (p * j) := by
  refine Finset.prod_bij (fun j _ => p * j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_Icc] at hj
    simp only [mem_filter, mem_Icc]
    exact ⟨⟨by positivity, Nat.mul_le_mul_left p hj.2⟩, dvd_mul_right p j⟩
  · intro j _ j' _ h
    exact Nat.mul_left_cancel hp h
  · intro k hk
    simp only [mem_filter, mem_Icc] at hk
    obtain ⟨j, hj⟩ := hk.2
    refine ⟨j, ?_, hj.symm⟩
    simp only [mem_Icc]
    constructor
    · by_contra h0
      push_neg at h0
      interval_cases j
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

private theorem isUnit_prod {ι : Type*} (p : ℕ) (s : Finset ι) (f : ι → ZMod (p ^ 3))
    (h : ∀ k ∈ s, IsUnit (f k)) : IsUnit (∏ k ∈ s, f k) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact IsUnit.mul (h a (mem_insert_self a s))
      (ih (fun k hk => h k (mem_insert_of_mem hk)))

/-- Jacobsthal descent for `C(3n, n)`, proved in `ZMod (p^3)`. -/
theorem jacobsthal (p m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    Nat.ModEq (p ^ 3) (Nat.choose (3 * (p * m)) (p * m)) (Nat.choose (3 * m) m) := by
  have : NeZero (p ^ 3) := ⟨(pow_pos hp.pos 3).ne'⟩
  have hid := choose_identity p m hp.pos
  have hid' := congrArg (fun n : ℕ => (n : ZMod (p ^ 3))) hid
  simp only [Nat.cast_mul] at hid'
  rw [Nat.cast_prod] at hid'
  have hB : ((∏ k ∈ S p m, (k + 2 * (p * m)) : ℕ) : ZMod (p ^ 3))
      = (∏ k ∈ S p m, (k : ZMod (p ^ 3))) := by
    rw [Nat.cast_prod]
    have hfactor : ∀ k ∈ S p m,
        ((k + 2 * (p * m) : ℕ) : ZMod (p ^ 3))
          = (k : ZMod (p ^ 3))
            * (1 + (p : ZMod (p ^ 3))
              * (2 * (m : ZMod (p ^ 3)) * ((k : ZMod (p ^ 3))⁻¹))) := by
      intro k hk
      rw [mem_S] at hk
      have hu := ZMod.coe_mul_inv_eq_one (n := p ^ 3) k
        (coprime_pow_of_not_dvd p k 3 hp hk.2.2)
      push_cast
      linear_combination (-(2 * (p : ZMod (p ^ 3)) * (m : ZMod (p ^ 3)))) * hu
    rw [prod_congr rfl hfactor, ← prod_mul_distrib, prod_S_eq_one p m hp h5, mul_one]
  rw [hB] at hid'
  have hunit : IsUnit (∏ k ∈ S p m, (k : ZMod (p ^ 3))) := by
    refine isUnit_prod p (S p m) (fun k => (k : ZMod (p ^ 3))) (fun k hk => ?_)
    rw [mem_S] at hk
    exact (ZMod.isUnit_iff_coprime k (p ^ 3)).mpr
      (coprime_pow_of_not_dvd p k 3 hp hk.2.2)
  have hcast : ((Nat.choose (3 * (p * m)) (p * m) : ℕ) : ZMod (p ^ 3))
      = ((Nat.choose (3 * m) m : ℕ) : ZMod (p ^ 3)) := by
    refine hunit.mul_left_cancel ?_
    rw [mul_comm (∏ k ∈ S p m, (k : ZMod (p ^ 3)))
      ((Nat.choose (3 * m) m : ℕ) : ZMod (p ^ 3))]
    exact hid'
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast

end A005809Aux

theorem Conjectures.Oeis.A005809JacobsthalDescent :
    (∀ p m : ℕ, Nat.Prime p → 5 ≤ p →
      Nat.ModEq (p ^ 3) (Nat.choose (3 * (p * m)) (p * m)) (Nat.choose (3 * m) m)) :=
  fun p m hp h5 => A005809Aux.jacobsthal p m hp h5

theorem Conjectures.Oeis.A005809MixedSmallCofactor : (∀ a q : ℕ, (a = 1 ∨ a = 2 ∨ a = 3) → Nat.Prime q → 5 ≤ q → ¬ Nat.ModEq ((2 ^ a * q) ^ 3) (Nat.choose (3 * (2 ^ a * q)) (2 ^ a * q)) 3) := by
  intro a q ha hq hq5 hcon
  have hdvd3 : q ^ 3 ∣ (2 ^ a * q) ^ 3 :=
    pow_dvd_pow_of_dvd (dvd_mul_left q (2 ^ a)) 3
  have hmod : Nat.ModEq (q ^ 3) (Nat.choose (3 * (2 ^ a * q)) (2 ^ a * q)) 3 :=
    hcon.of_dvd hdvd3
  have hdesc := Conjectures.Oeis.A005809JacobsthalDescent q (2 ^ a) hq hq5
  rw [mul_comm q (2 ^ a)] at hdesc
  have hm : Nat.ModEq (q ^ 3) (Nat.choose (3 * 2 ^ a) (2 ^ a)) 3 :=
    hdesc.symm.trans hmod
  have h125 : 125 ≤ q ^ 3 := by
    calc 125 = 5 ^ 3 := by norm_num
    _ ≤ q ^ 3 := Nat.pow_le_pow_left hq5 3
  rcases ha with rfl | rfl | rfl
  · have e : Nat.choose (3 * 2 ^ 1) (2 ^ 1) = 15 := by decide
    rw [e] at hm
    have hdvd : q ^ 3 ∣ 12 := by
      have h := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 15)).mp hm.symm
      norm_num at h
      exact h
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    omega
  · have e : Nat.choose (3 * 2 ^ 2) (2 ^ 2) = 495 := by decide
    rw [e] at hm
    have hdvd : q ^ 3 ∣ 492 := by
      have h := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 495)).mp hm.symm
      norm_num at h
      exact h
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have hq7 : q ≤ 7 := by
      by_contra h
      push_neg at h
      have h8 : 8 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left h 3
      norm_num at h8
      omega
    have hcert : ∀ t : ℕ, t < 8 → 5 ≤ t → ¬ t ^ 3 ∣ 492 := by decide +kernel
    exact hcert q (by omega) hq5 hdvd
  · have e : Nat.choose (3 * 2 ^ 3) (2 ^ 3) = 735471 := by decide
    rw [e] at hm
    have hdvd : q ^ 3 ∣ 735468 := by
      have h := (Nat.modEq_iff_dvd' (by norm_num : 3 ≤ 735471)).mp hm.symm
      norm_num at h
      exact h
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have hq90 : q ≤ 90 := by
      by_contra h
      push_neg at h
      have h91 : 91 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left h 3
      norm_num at h91
      omega
    have hcert : ∀ t : ℕ, t < 91 → 5 ≤ t → ¬ t ^ 3 ∣ 735468 := by decide +kernel
    exact hcert q (by omega) hq5 hdvd
