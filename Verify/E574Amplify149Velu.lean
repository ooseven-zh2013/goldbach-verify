import Mathlib

theorem velu_two_isogeny_dual_landing {K : Type*} [Field K] (a b x y : K)
    (hx : x ≠ 0) (h : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x) :
    (y * (b - x ^ 2) / x ^ 2) ^ 2
      = (y ^ 2 / x ^ 2) ^ 3 - 2 * a * (y ^ 2 / x ^ 2) ^ 2
        + (a ^ 2 - 4 * b) * (y ^ 2 / x ^ 2) := by
  have h' : y ^ 2 - (x ^ 3 + a * x ^ 2 + b * x) = 0 := by
    rw [h]; ring
  have key : x ^ 6 * ((y * (b - x ^ 2) / x ^ 2) ^ 2
        - ((y ^ 2 / x ^ 2) ^ 3 - 2 * a * (y ^ 2 / x ^ 2) ^ 2
          + (a ^ 2 - 4 * b) * (y ^ 2 / x ^ 2)))
      = -(y ^ 2 * (y ^ 2 + x ^ 3 - a * x ^ 2 + b * x))
        * (y ^ 2 - (x ^ 3 + a * x ^ 2 + b * x)) := by
    field_simp
    ring
  rw [h', mul_zero] at key
  have hx6 : x ^ 6 ≠ 0 := pow_ne_zero 6 hx
  have := (mul_eq_zero.mp key).resolve_left hx6
  exact sub_eq_zero.mp this

theorem velu_dual_composite_eq_duplication_x {K : Type*} [Field K] (a b x y : K)
    (hy : y ≠ 0) (h2 : (2 : K) ≠ 0) (h : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x) :
    (x ^ 2 - b) ^ 2 / (4 * y ^ 2)
      = ((3 * x ^ 2 + 2 * a * x + b) / (2 * y)) ^ 2 - a - 2 * x := by
  have h' : y ^ 2 - (x ^ 3 + a * x ^ 2 + b * x) = 0 := by
    rw [h]; ring
  have key : (4 * y ^ 2) * ((x ^ 2 - b) ^ 2 / (4 * y ^ 2)
        - (((3 * x ^ 2 + 2 * a * x + b) / (2 * y)) ^ 2 - a - 2 * x))
      = 4 * (a + 2 * x) * (y ^ 2 - (x ^ 3 + a * x ^ 2 + b * x)) := by
    have h4 : (4 : K) ≠ 0 := by
      have h44 : (4 : K) = 2 * 2 := by norm_num
      rw [h44]
      exact mul_ne_zero h2 h2
    field_simp
    ring
  rw [h', mul_zero] at key
  have h4 : (4 : K) * y ^ 2 ≠ 0 := by
    apply mul_ne_zero _ (pow_ne_zero 2 hy)
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  have := (mul_eq_zero.mp key).resolve_left h4
  exact sub_eq_zero.mp this

theorem velu_discriminant_transform {K : Type*} [Field K] (a b : K) :
    16 * (a ^ 2 - 4 * b) ^ 2 * ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b))
      = 256 * b * (a ^ 2 - 4 * b) ^ 2 := by
  ring
