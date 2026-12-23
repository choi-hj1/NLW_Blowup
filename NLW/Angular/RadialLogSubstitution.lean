module

public import NLW.Angular.ProfileCoefficient

import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-! # Substitution in the stationary logarithm of the radial profile

Substitute `X = ℓ * κ * ε²` in the finite stationary logarithm of the common
radial Taylor polynomial. This gives the radial coefficients in the formal
variable `ε` and their slow derivatives.
-/

public section

open Polynomial

namespace NLW

/-- The positive-order scalar radial velocity obtained by differentiating the normalized potential. -/
@[expose] noncomputable def radialProfileVelocity (c : ℕ → ℝ) (ℓ κ : ℝ) (i : ℕ) : ℝ :=
  if 2 ≤ i then 2 * deriv (radialProfilePotentialCoeff c ℓ (i - 2)) κ else 0

/-- The first two indices have no contribution from the radial potential. -/
theorem radialProfileVelocity_eq_zero_of_lt_two (c : ℕ → ℝ) (ℓ κ : ℝ) {i : ℕ} (hi : i < 2) :
    radialProfileVelocity c ℓ κ i = 0 := by
  rw [radialProfileVelocity, ite_eq_right (Nat.not_le.mpr hi)]

/-- The radial velocity at a positive even order is the corresponding differentiated Taylor term. -/
theorem radialProfileVelocity_even (c : ℕ → ℝ) (ℓ κ : ℝ) {n : ℕ} (hn : 0 < n) :
    radialProfileVelocity c ℓ κ (2 * n) = c n * ℓ ^ n * κ ^ (n - 1) := by
  have hdiv : (2 * n - 2) / 2 = n - 1 := by omega
  rw [radialProfileVelocity, ite_eq_left (show 2 ≤ 2 * n by omega),
    (hasDerivAt_radialProfilePotentialCoeff c ℓ (2 * n - 2) κ).deriv,
    ite_eq_left (show (2 * n - 2) % 2 = 0 by omega), hdiv,
    show n - 1 + 1 = n by omega]
  ring

/-- The radial velocity vanishes at every odd order. -/
theorem radialProfileVelocity_odd (c : ℕ → ℝ) (ℓ κ : ℝ) (n : ℕ) :
    radialProfileVelocity c ℓ κ (2 * n + 1) = 0 := by
  by_cases hi : 2 ≤ 2 * n + 1
  · rw [radialProfileVelocity, ite_eq_left hi,
      (hasDerivAt_radialProfilePotentialCoeff c ℓ (2 * n + 1 - 2) κ).deriv,
      ite_eq_right (show (2 * n + 1 - 2) % 2 ≠ 0 by omega), mul_zero]
  · exact radialProfileVelocity_eq_zero_of_lt_two c ℓ κ (Nat.lt_of_not_ge hi)

private theorem coeff_comp_radial_scale (p : ℝ[X]) (a : ℝ) (i : ℕ) :
    (p.comp (C a * X ^ 2)).coeff i =
      if i % 2 = 0 then a ^ (i / 2) * p.coeff (i / 2) else 0 := by
  rw [← show (C a * X).comp (X ^ 2) = C a * X ^ 2 by rw [C_mul_comp, X_comp],
    ← comp_assoc, ← expand_eq_comp_X_pow, coeff_expand (by omega : 0 < 2)]
  simp only [Nat.dvd_iff_mod_eq_zero, comp_C_mul_X_coeff]
  rw [mul_comm (p.coeff (i / 2))]

private theorem profileLogPolynomial_comp (M : ℕ) (u q : ℝ[X]) :
    (profileLogPolynomial M u).comp q = profileLogPolynomial M (u.comp q) := by
  simp only [profileLogPolynomial, sum_comp, C_mul_comp, pow_comp]

private theorem coeff_profileLogPolynomial_eq_of_zero_const {u : ℝ[X]} (hu : u.coeff 0 = 0)
    {M N i : ℕ} (hM : i ≤ M) (hN : i ≤ N) :
    (profileLogPolynomial M u).coeff i = (profileLogPolynomial N u).coeff i := by
  have h (j : ℕ) (_ : j ≤ i) : u.coeff j = (1 : ℝ) * u.coeff j := (one_mul _).symm
  rw [coeff_profileLogPolynomial hM 1 u.coeff hu h,
    coeff_profileLogPolynomial hN 1 u.coeff hu h]

private theorem logCoeff_radialProfileVelocity_subst (c : ℕ → ℝ) (ℓ κ : ℝ)
    {N i : ℕ} (hi : i / 2 ≤ N) :
    logCoeff κ (radialProfileVelocity c ℓ κ) i =
      if i % 2 = 0 then
        (ℓ * κ) ^ (i / 2) *
          (profileLogPolynomial (N + 1) (profilePolynomial (N + 1) c - C (c 0))).coeff (i / 2)
      else 0 := by
  let u : ℝ[X] := profilePolynomial (N + 1) c - C (c 0)
  let q : ℝ[X] := C (ℓ * κ) * X ^ 2
  have hu₀ : u.coeff 0 = 0 := by
    dsimp only [u]
    rw [coeff_sub, coeff_profilePolynomial, ite_eq_left (Nat.zero_lt_succ N), coeff_C_zero, sub_self]
  have hR₀ : radialProfileVelocity c ℓ κ 0 = 0 :=
    radialProfileVelocity_eq_zero_of_lt_two c ℓ κ (by omega)
  have hsub (j : ℕ) (hj : j ≤ i) : (u.comp q).coeff j = κ * radialProfileVelocity c ℓ κ j := by
    change (u.comp (C (ℓ * κ) * X ^ 2)).coeff j = _
    rw [coeff_comp_radial_scale]
    by_cases he : j % 2 = 0
    · rw [ite_eq_left he]
      by_cases hzero : j = 0
      · rw [hzero, Nat.zero_div, hu₀, hR₀, mul_zero, mul_zero]
      · have hdiv : 0 < j / 2 := by omega
        have hcut : j / 2 ≤ N := by omega
        have hcoeff : u.coeff (j / 2) = c (j / 2) := by
          dsimp only [u]
          rw [coeff_sub, coeff_profilePolynomial, ite_eq_left (Nat.lt_succ_of_le hcut),
            coeff_C, ite_eq_right (Nat.ne_of_gt hdiv), sub_zero]
        have hder := two_mul_radialProfilePotentialCoeff_deriv c ℓ κ
          (j := j - 2) (N := N) (by omega)
        rw [show j - 2 + 2 = j by omega, coeff_radialProfileTaylorPolynomial c ℓ κ hcut,
          ite_eq_left he] at hder
        rw [hcoeff, radialProfileVelocity, ite_eq_left (show 2 ≤ j by omega),
          mul_comm ((ℓ * κ) ^ (j / 2)), ← hder]
        ring
    · obtain ⟨n, rfl⟩ : ∃ n, j = 2 * n + 1 := ⟨j / 2, by omega⟩
      rw [ite_eq_right he, radialProfileVelocity_odd, mul_zero]
  rw [← coeff_profileLogPolynomial le_rfl κ _ hR₀ hsub, ← profileLogPolynomial_comp]
  change ((profileLogPolynomial i u).comp (C (ℓ * κ) * X ^ 2)).coeff i = _
  rw [coeff_comp_radial_scale]
  by_cases he : i % 2 = 0
  · rw [ite_eq_left he, ite_eq_left he, coeff_profileLogPolynomial_eq_of_zero_const hu₀
      (by omega : i / 2 ≤ i) (by omega : i / 2 ≤ N + 1)]
  · rw [ite_eq_right he, ite_eq_right he]

/-- The radial stationary logarithm has zero constant coefficient. -/
theorem logCoeff_radialProfileVelocity_zero (c : ℕ → ℝ) (ℓ κ : ℝ) :
    logCoeff κ (radialProfileVelocity c ℓ κ) 0 = 0 :=
  logCoeff_eq_zero_of_lt_two κ _ (by omega)

/-- At even order `2*n`, the radial logarithm coefficient is the degree-`n`
stationary logarithm coefficient of the common Taylor polynomial, scaled by `(ℓ * κ)^n`. -/
theorem logCoeff_radialProfileVelocity_even (c : ℕ → ℝ) (hc : c 0 = 1) (ℓ κ : ℝ)
    {N n : ℕ} (hn : n ≤ N) :
    logCoeff κ (radialProfileVelocity c ℓ κ) (2 * n) =
      (ℓ * κ) ^ n *
        (profileLogPolynomial (N + 1) (profilePolynomial (N + 1) c - 1)).coeff n := by
  rw [logCoeff_radialProfileVelocity_subst c ℓ κ (show (2 * n) / 2 ≤ N by omega),
    ite_eq_left (show (2 * n) % 2 = 0 by omega), show (2 * n) / 2 = n by omega, hc, C_1]

/-- The radial stationary logarithm has no coefficient at any odd order. -/
theorem logCoeff_radialProfileVelocity_odd (c : ℕ → ℝ) (ℓ κ : ℝ) (n : ℕ) :
    logCoeff κ (radialProfileVelocity c ℓ κ) (2 * n + 1) = 0 := by
  rw [logCoeff_radialProfileVelocity_subst c ℓ κ (show (2 * n + 1) / 2 ≤ n by omega),
    ite_eq_right (show (2 * n + 1) % 2 ≠ 0 by omega)]

/-- Differentiating the even-order substitution identity in the slow coordinate `κ`. -/
theorem hasDerivAt_logCoeff_radialProfileVelocity_even (c : ℕ → ℝ) (hc : c 0 = 1) (ℓ κ : ℝ)
    {N n : ℕ} (hn : n ≤ N) :
    HasDerivAt (fun k => logCoeff k (radialProfileVelocity c ℓ k) (2 * n))
      ((n : ℝ) * (profileLogPolynomial (N + 1) (profilePolynomial (N + 1) c - 1)).coeff n *
        ℓ ^ n * κ ^ (n - 1)) κ := by
  let τ := (profileLogPolynomial (N + 1) (profilePolynomial (N + 1) c - 1)).coeff n
  have hfun : (fun k => logCoeff k (radialProfileVelocity c ℓ k) (2 * n)) =
      fun k => (ℓ ^ n * τ) * k ^ n := by
    funext k
    rw [logCoeff_radialProfileVelocity_even c hc ℓ k hn, mul_pow]
    change ℓ ^ n * k ^ n * τ = _
    ring
  rw [hfun]
  convert (hasDerivAt_pow n κ).const_mul (ℓ ^ n * τ) using 1
  change (n : ℝ) * τ * ℓ ^ n * κ ^ (n - 1) = _
  ring

/-- The slow derivative of every odd radial logarithm coefficient vanishes. -/
theorem hasDerivAt_logCoeff_radialProfileVelocity_odd (c : ℕ → ℝ) (ℓ κ : ℝ) (n : ℕ) :
    HasDerivAt (fun k => logCoeff k (radialProfileVelocity c ℓ k) (2 * n + 1)) 0 κ := by
  simp only [logCoeff_radialProfileVelocity_odd]
  exact hasDerivAt_const κ 0

end NLW
