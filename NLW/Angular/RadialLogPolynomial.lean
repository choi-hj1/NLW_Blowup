module

public import NLW.Angular.ProfileCoefficient
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Coeff

import Mathlib.Tactic.Ring

/-! # Stationary logarithm of a finite radial profile

The radial polynomial defect determines the stationary logarithm coefficients
through the same degree. The argument uses only finite polynomials.
-/

public section

open Finset Polynomial

namespace NLW

/-- Multiplying a polynomial with zero coefficients through degree `N`
preserves the vanishing through degree `N`. -/
theorem coeff_mul_eq_zero_through {A : Type*} [Semiring A] {p q : A[X]} {N : ℕ}
    (hq : ∀ i ≤ N, q.coeff i = 0) {i : ℕ} (hi : i ≤ N) : (p * q).coeff i = 0 := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_eq_zero
  intro j _
  rw [hq _ ((Nat.sub_le i j).trans hi), mul_zero]

/-- A polynomial with constant coefficient one cancels from a product
whose coefficients vanish through degree `N`. -/
theorem coeff_eq_zero_through_of_mul {A : Type*} [Semiring A] {p q : A[X]} {N : ℕ}
    (hp : p.coeff 0 = 1) (h : ∀ i ≤ N, (p * q).coeff i = 0)
    {i : ℕ} (hi : i ≤ N) : q.coeff i = 0 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hm := h i hi
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_eq_single_of_mem 0 (mem_range.mpr (Nat.zero_lt_succ i))] at hm
    · simpa only [hp, one_mul, Nat.sub_zero] using hm
    · intro j hj hj₀
      have hj' : i - j < i := by have := mem_range.mp hj; omega
      rw [ih _ hj' (hj'.le.trans hi), mul_zero]

/-- The formal derivative of the finite stationary logarithm is the reciprocal
defect times the derivative of its argument. -/
theorem derivative_profileLogPolynomial {A : Type*} [CommRing A] [Algebra ℚ A]
    (N : ℕ) (u : A[X]) :
    (profileLogPolynomial N u).derivative = profileReciprocalDefect N u * u.derivative := by
  rw [profileLogPolynomial, profileReciprocalDefect, derivative_sum, sum_mul]
  apply sum_congr rfl
  intro l hl
  have hl₀ : (l : ℚ) ≠ 0 := by
    have hl₂ := (mem_Ico.mp hl).1
    exact_mod_cast (show l ≠ 0 by omega)
  have hweight :
      algebraMap ℚ A ((-1 : ℚ) ^ l / (l : ℚ)) * (l : A) = (-1 : A) ^ l := by
    rw [← map_natCast (algebraMap ℚ A), ← map_mul, div_mul_cancel₀ _ hl₀, map_pow,
      map_neg, map_one]
  rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow,
    ← mul_assoc, ← mul_assoc, ← C_mul, hweight, map_pow, map_neg, map_one]

/-- Through degree `N`, multiplication by `P` turns the formal derivative of
the stationary logarithm of `P - 1` into `(P - 1) * P.derivative`. -/
theorem coeff_mul_derivative_profileLogPolynomial {P : ℝ[X]} (hP : P.coeff 0 = 1)
    {N i : ℕ} (hi : i ≤ N) :
    (P * (profileLogPolynomial (N + 1) (P - 1)).derivative).coeff i =
      ((P - 1) * P.derivative).coeff i := by
  have hu : (P - 1).coeff 0 = 0 := by
    rw [coeff_sub, hP, coeff_one, ite_eq_left (show (0 : ℕ) = 0 from rfl), sub_self]
  have hrec (j : ℕ) (hj : j ≤ N) :
      (P * (1 - profileReciprocalDefect (N + 1) (P - 1))).coeff j =
        (1 : ℝ[X]).coeff j := by
    have h := coeff_profileReciprocal_mul_eq_one (u := P - 1)
      (Nat.succ_le_succ (Nat.zero_le N)) (Nat.lt_succ_of_le hj) hu
    rwa [show 1 + (P - 1) = P by ring] at h
  have hvanish (j : ℕ) (hj : j ≤ N) :
      (1 - P * (1 - profileReciprocalDefect (N + 1) (P - 1))).coeff j = 0 := by
    rw [coeff_sub, hrec j hj, sub_self]
  have hmul := coeff_mul_eq_zero_through (p := P.derivative) hvanish hi
  rw [mul_comm P.derivative,
    show (1 - P * (1 - profileReciprocalDefect (N + 1) (P - 1))) * P.derivative =
      P * (profileReciprocalDefect (N + 1) (P - 1) * P.derivative) -
        (P - 1) * P.derivative by ring, coeff_sub] at hmul
  rw [derivative_profileLogPolynomial, derivative_sub, derivative_one, sub_zero]
  exact sub_eq_zero.mp hmul

/-- The coefficient residual for the stationary logarithm agrees through
degree `N` with the negative radial defect after multiplication by `P`. -/
theorem coeff_radialLogPolynomial_mul_residual {P : ℝ[X]} (hP : P.coeff 0 = 1)
    {N i : ℕ} (hi : i ≤ N) :
    (P * (X * (profileLogPolynomial (N + 1) (P - 1)).derivative -
      (P - 1) + 2 * X)).coeff i =
      -((P - 1) * (P - X * P.derivative) - 2 * X * P).coeff i := by
  let H := profileLogPolynomial (N + 1) (P - 1)
  change (P * (X * H.derivative - (P - 1) + 2 * X)).coeff i =
    -((P - 1) * (P - X * P.derivative) - 2 * X * P).coeff i
  have hshift :
      (X * (P * H.derivative - (P - 1) * P.derivative)).coeff i = 0 := by
    cases i with
    | zero => exact coeff_X_mul_zero _
    | succ i =>
      rw [coeff_X_mul, coeff_sub]
      exact sub_eq_zero.mpr
        (coeff_mul_derivative_profileLogPolynomial hP ((Nat.le_succ i).trans hi))
  rw [← add_eq_zero_iff_eq_neg, ← coeff_add]
  refine (congrArg (fun p : ℝ[X] => p.coeff i) ?_).trans hshift
  ring

/-- The radial defect determines the stationary logarithm coefficients through degree
`N`. Extracting from `P - 1` also gives the identity at degree zero. -/
theorem mul_coeff_radialLogPolynomial_eq_coeff_sub_one {P : ℝ[X]} (hP : P.eval 0 = 1)
    {N : ℕ} (hE : ∀ i ≤ N, ((P - 1) * (P - X * P.derivative) - 2 * X * P).coeff i = 0)
    {n : ℕ} (hn : n ≤ N) :
    (n : ℝ) * (profileLogPolynomial (N + 1) (P - 1)).coeff n =
      (P - 1).coeff n - (if n = 1 then 2 else 0) := by
  have hP₀ : P.coeff 0 = 1 := (coeff_zero_eq_eval_zero P).trans hP
  let H := profileLogPolynomial (N + 1) (P - 1)
  have hprod (i : ℕ) (hi : i ≤ N) :
      (P * (X * H.derivative - (P - 1) + 2 * X)).coeff i = 0 := by
    exact (coeff_radialLogPolynomial_mul_residual hP₀ hi).trans (by rw [hE i hi, neg_zero])
  have hres := coeff_eq_zero_through_of_mul hP₀ hprod hn
  have hEuler : (X * H.derivative).coeff n = (n : ℝ) * H.coeff n := by
    cases n with
    | zero => rw [coeff_X_mul_zero, Nat.cast_zero, zero_mul]
    | succ n => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]
  have htwo : ((2 : ℝ[X]) * X).coeff n = if n = 1 then 2 else 0 := by
    have hC : C (2 : ℝ) = (2 : ℝ[X]) := map_ofNat C 2
    rw [← hC, coeff_C_mul, coeff_X]
    split
    · rw [mul_one]
    · rw [mul_zero]
  rw [coeff_add, coeff_sub, hEuler, htwo] at hres
  rw [sub_add_eq_add_sub] at hres
  exact eq_sub_iff_add_eq.mpr (sub_eq_zero.mp hres)

/-- If the finite radial defect vanishes through degree `N`, then for
`1 ≤ n ≤ N` the stationary logarithm satisfies `n τₙ = Pₙ - 2 [n = 1]`. -/
theorem mul_coeff_radialLogPolynomial {P : ℝ[X]} (hP : P.eval 0 = 1)
    {N : ℕ} (hE : ∀ i ≤ N, ((P - 1) * (P - X * P.derivative) - 2 * X * P).coeff i = 0)
    {n : ℕ} (hn₀ : 0 < n) (hn : n ≤ N) :
    (n : ℝ) * (profileLogPolynomial (N + 1) (P - 1)).coeff n =
      P.coeff n - (if n = 1 then 2 else 0) := by
  simpa only [coeff_sub, coeff_one, ite_eq_right (Nat.ne_of_gt hn₀), sub_zero] using
    mul_coeff_radialLogPolynomial_eq_coeff_sub_one hP hE hn

end NLW
