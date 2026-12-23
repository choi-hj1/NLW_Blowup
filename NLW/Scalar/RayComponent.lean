module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Scalar ray components

The null radial symbol splits into a radial square and a weighted angular square. Here `ηNorm` is
the scalar magnitude of the fixed angular momentum in (7.10).
-/

public section

namespace NLW

/-- The normalized radial component has absolute value at most one. -/
theorem ray_abs_radial_ratio_le_one {k ρ C ηNorm : ℝ} (hk : 0 < k) (hC : 0 < C)
    (hsq : k ^ 2 = ρ ^ 2 + C * ηNorm ^ 2) : |ρ / k| ≤ 1 := by
  rw [abs_div, abs_of_pos hk, div_le_iff₀ hk, one_mul]
  apply (sq_le_sq₀ (abs_nonneg ρ) hk.le).1
  rw [sq_abs, hsq]
  exact le_add_of_nonneg_right (mul_nonneg hC.le (sq_nonneg ηNorm))

/-- The deficit of the squared radial component is the weighted angular fraction. -/
theorem ray_one_sub_radial_ratio_sq {k ρ C ηNorm : ℝ} (hk : 0 < k)
    (hsq : k ^ 2 = ρ ^ 2 + C * ηNorm ^ 2) :
    1 - (ρ / k) ^ 2 = C * ηNorm ^ 2 / k ^ 2 := by
  calc
    1 - (ρ / k) ^ 2 = (k ^ 2 - ρ ^ 2) / k ^ 2 := by
      field_simp [hk.ne']
    _ = C * ηNorm ^ 2 / k ^ 2 := by rw [hsq, add_sub_cancel_left]

/-- The radial bound is attained exactly when the angular momentum vanishes. -/
theorem ray_abs_radial_ratio_eq_one_iff {k ρ C ηNorm : ℝ} (hk : 0 < k) (hC : 0 < C)
    (hsq : k ^ 2 = ρ ^ 2 + C * ηNorm ^ 2) : |ρ / k| = 1 ↔ ηNorm = 0 := by
  calc
    |ρ / k| = 1 ↔ |ρ / k| ^ 2 = 1 ^ 2 := (sq_eq_sq₀ (abs_nonneg _) zero_le_one).symm
    _ ↔ 1 - (ρ / k) ^ 2 = 0 := by rw [sq_abs, one_pow, sub_eq_zero, eq_comm]
    _ ↔ ηNorm = 0 := by
      rw [ray_one_sub_radial_ratio_sq hk hsq]
      simp [hk.ne', hC.ne']

/-- The normalized angular magnitude is bounded by the reciprocal square root of the weight. -/
theorem ray_angular_ratio_le_inv_sqrt {k ρ C ηNorm : ℝ} (hk : 0 < k) (hC : 0 < C)
    (hη : 0 ≤ ηNorm) (hsq : k ^ 2 = ρ ^ 2 + C * ηNorm ^ 2) :
    ηNorm / k ≤ 1 / Real.sqrt C := by
  rw [div_le_div_iff₀ hk (Real.sqrt_pos.2 hC), one_mul]
  apply (sq_le_sq₀ (mul_nonneg hη (Real.sqrt_nonneg C)) hk.le).1
  rw [mul_pow, Real.sq_sqrt hC.le, mul_comm, hsq]
  exact le_add_of_nonneg_left (sq_nonneg ρ)

/-- The angular bound is attained exactly when the radial momentum vanishes. -/
theorem ray_angular_ratio_eq_inv_sqrt_iff {k ρ C ηNorm : ℝ} (hk : 0 < k) (hC : 0 < C)
    (hη : 0 ≤ ηNorm) (hsq : k ^ 2 = ρ ^ 2 + C * ηNorm ^ 2) :
    ηNorm / k = 1 / Real.sqrt C ↔ ρ = 0 := by
  rw [div_eq_div_iff hk.ne' (Real.sqrt_pos.2 hC).ne', one_mul,
    ← sq_eq_sq₀ (mul_nonneg hη (Real.sqrt_nonneg C)) hk.le,
    mul_pow, Real.sq_sqrt hC.le, mul_comm, hsq]
  constructor
  · intro h
    have hρ : ρ ^ 2 = 0 := by linarith only [h]
    simpa using hρ
  · intro h
    simp [h]

open Filter Topology in
/-- Along a base curve with fixed momenta, the positive branch of the ray symbol is
differentiable and its derivative has radial drift and angular weight contributions. -/
theorem ray_hasDerivAt_k {m C k : ℝ → ℝ} {x τ ηNorm m' C' : ℝ}
    (hm : HasDerivAt m m' x) (hC : HasDerivAt C C' x)
    (hk : ContinuousAt k x) (hk_pos : 0 < k x)
    (hsq : ∀ᶠ t in 𝓝 x, k t ^ 2 = (2 * τ - m t) ^ 2 + C t * ηNorm ^ 2) :
    HasDerivAt k (-((2 * τ - m x) / k x) * m' + C' * ηNorm ^ 2 / (2 * k x)) x := by
  have hrad : HasDerivAt (fun t ↦ (2 * τ - m t) ^ 2) (2 * (2 * τ - m x) * (-m')) x := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      HasDerivAt.fun_pow (HasDerivAt.const_sub (2 * τ) hm) 2
  have hradicand : (2 * τ - m x) ^ 2 + C x * ηNorm ^ 2 = k x ^ 2 :=
    (mem_of_mem_nhds hsq).symm
  have hne : (2 * τ - m x) ^ 2 + C x * ηNorm ^ 2 ≠ 0 := by
    rw [hradicand]
    exact pow_ne_zero _ hk_pos.ne'
  have hroot : Real.sqrt ((2 * τ - m x) ^ 2 + C x * ηNorm ^ 2) = k x := by
    rw [hradicand, Real.sqrt_sq hk_pos.le]
  have hd := HasDerivAt.sqrt (HasDerivAt.add hrad (HasDerivAt.mul_const hC (ηNorm ^ 2))) hne
  refine HasDerivAt.congr_deriv (HasDerivAt.congr_of_eventuallyEq hd ?_) ?_
  · filter_upwards [hsq, hk.eventually_const_lt hk_pos] with t ht hpos
    change k t = Real.sqrt ((2 * τ - m t) ^ 2 + C t * ηNorm ^ 2)
    rw [← ht, Real.sqrt_sq hpos.le]
  · change (2 * (2 * τ - m x) * (-m') + C' * ηNorm ^ 2) /
        (2 * Real.sqrt ((2 * τ - m x) ^ 2 + C x * ηNorm ^ 2)) = _
    rw [hroot]
    field_simp [hk_pos.ne']

end NLW
