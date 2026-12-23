module

public import NLW.Angular.BurgersWave

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

/-! # The angular Jacobian along an incoming Burgers characteristic -/

public section

namespace NLW

/-- The Burgers characteristic through `(1, y₀, θ₀)`, with amplitude `a₀` at `y₀`. -/
@[expose] noncomputable def burgCharacteristic (b n a₀ : ℝ) (v y₀ : ℝ × ℝ)
    (θ₀ κ : ℝ) : ℝ × (ℝ × ℝ) × ℝ :=
  (κ, y₀ + (κ - 1) • v, θ₀ + n * a₀ * burgIntegral b κ * Real.cos θ₀)

/-- The derivative of the characteristic angle with respect to its initial angle. -/
@[expose] noncomputable def burgJacobian (b n a₀ θ₀ κ : ℝ) : ℝ :=
  1 - n * a₀ * burgIntegral b κ * Real.sin θ₀

/-- At the normalization point the angular Jacobian is one. -/
@[simp] theorem burgJacobian_one (b n a₀ θ₀ : ℝ) : burgJacobian b n a₀ θ₀ 1 = 1 := by
  simp only [burgJacobian, burgIntegral_one, mul_zero, zero_mul, sub_zero]

/-- The characteristic's angular component has derivative `burgJacobian` in its initial angle. -/
theorem hasDerivAt_burgCharacteristic_angle (b n a₀ : ℝ) (v y₀ : ℝ × ℝ) (θ₀ κ : ℝ) :
    HasDerivAt (fun θ => (burgCharacteristic b n a₀ v y₀ θ κ).2.2)
      (burgJacobian b n a₀ θ₀ κ) θ₀ := by
  simpa only [burgCharacteristic, burgJacobian, Pi.add_def, id_eq, mul_neg, sub_eq_add_neg] using
    (hasDerivAt_id θ₀).add ((Real.hasDerivAt_cos θ₀).const_mul (n * a₀ * burgIntegral b κ))

/-- The Jacobian is positive before angular crossing. -/
theorem burgJacobian_pos {b n a₀ κ : ℝ}
    (h : |n * a₀ * burgIntegral b κ| < 1) (θ₀ : ℝ) :
    0 < burgJacobian b n a₀ θ₀ κ :=
  burg_jacobian_pos h θ₀

/-- Evaluating the wave along the characteristic gives the damped initial value. -/
theorem burgWave_burgCharacteristic {b n κ : ℝ} {v y₀ : ℝ × ℝ} {a : (ℝ × ℝ) → ℝ}
    (h : |n * a y₀ * burgIntegral b κ| < 1) (θ₀ : ℝ) :
    burgWave b n v a (burgCharacteristic b n (a y₀) v y₀ θ₀ κ) =
      a y₀ * Real.cos θ₀ * Real.exp (-b * (κ - 1)) := by
  simp only [burgWave, burgCharacteristic, add_sub_cancel_right, burg_inverse_left h]

/-- The radial derivative of the prescribed path is the Burgers characteristic velocity. -/
theorem hasDerivAt_burgCharacteristic {b n κ : ℝ} {v y₀ : ℝ × ℝ} {a : (ℝ × ℝ) → ℝ}
    (hb : 0 < b) (h : |n * a y₀ * burgIntegral b κ| < 1) (θ₀ : ℝ) :
    HasDerivAt (burgCharacteristic b n (a y₀) v y₀ θ₀)
      (1, v, n * b ^ 2 * κ ^ 2 *
        burgWave b n v a (burgCharacteristic b n (a y₀) v y₀ θ₀ κ)) κ := by
  rw [burgWave_burgCharacteristic h]
  have hspace : HasDerivAt (fun s => y₀ + (s - 1) • v) v κ := by
    simpa only [one_smul] using (((hasDerivAt_id' κ).sub_const 1).smul_const v).const_add y₀
  have hangle : HasDerivAt (fun s => θ₀ + n * a y₀ * burgIntegral b s * Real.cos θ₀)
      (n * b ^ 2 * κ ^ 2 * (a y₀ * Real.cos θ₀ * Real.exp (-b * (κ - 1)))) κ := by
    refine ((((hasDerivAt_burgIntegral hb κ).const_mul (n * a y₀)).mul_const
      (Real.cos θ₀)).const_add θ₀).congr_deriv ?_
    ring
  exact (hasDerivAt_id' κ).prodMk (hspace.prodMk hangle)

/-- At a point on a characteristic, the angular wave derivative is the damped
derivative of the initial wave divided by the angular Jacobian. -/
theorem hasDerivAt_burgWave_angle_characteristic {b n κ : ℝ} {v y₀ : ℝ × ℝ}
    {a : (ℝ × ℝ) → ℝ} (h : |n * a y₀ * burgIntegral b κ| < 1) (θ₀ : ℝ) :
    HasDerivAt (fun z => burgWave b n v a (κ, y₀ + (κ - 1) • v, z))
      ((-(a y₀ * Real.sin θ₀) * Real.exp (-b * (κ - 1))) /
        burgJacobian b n (a y₀) θ₀ κ)
      (burgCharacteristic b n (a y₀) v y₀ θ₀ κ).2.2 := by
  let t := n * a y₀ * burgIntegral b κ
  let z₀ := θ₀ + t * Real.cos θ₀
  have hin : HasDerivAt (fun z => (t, z)) (0, 1) z₀ :=
    (hasDerivAt_const z₀ t).prodMk (hasDerivAt_id' z₀)
  have hinv : HasDerivAt (fun z => burgInverse (t, z))
      (1 / burgJacobian b n (a y₀) θ₀ κ) z₀ := by
    have hcomp := (has_fderiv_at_burg_inverse (p := (t, z₀)) h).comp_hasDerivAt z₀ hin
    rw [burg_inverse_fderiv_apply] at hcomp
    simpa only [Function.comp_def, Prod.fst, Prod.snd, z₀, burg_inverse_left h, mul_zero,
      sub_zero, burgJacobian, t] using hcomp
  have hcos := (Real.hasDerivAt_cos (burgInverse (t, z₀))).scomp z₀ hinv
  have hd := (hcos.const_mul (a y₀)).mul_const (Real.exp (-b * (κ - 1)))
  simp only [burgWave, burgCharacteristic, add_sub_cancel_right]
  refine hd.congr_deriv ?_
  rw [show burgInverse (t, z₀) = θ₀ from burg_inverse_left h θ₀]
  simp only [smul_eq_mul, div_eq_mul_inv]
  ring

/-- The angular Jacobian solves the variational equation along the characteristic.
The angular derivative on the right is taken at fixed radial and spatial coordinates. -/
theorem hasDerivAt_burgJacobian {b n κ : ℝ} {v y₀ : ℝ × ℝ} {a : (ℝ × ℝ) → ℝ}
    (hb : 0 < b) (h : |n * a y₀ * burgIntegral b κ| < 1) (θ₀ : ℝ) :
    HasDerivAt (burgJacobian b n (a y₀) θ₀)
      (n * b ^ 2 * κ ^ 2 *
        deriv (fun z => burgWave b n v a (κ, y₀ + (κ - 1) • v, z))
          (burgCharacteristic b n (a y₀) v y₀ θ₀ κ).2.2 *
        burgJacobian b n (a y₀) θ₀ κ) κ := by
  rw [(hasDerivAt_burgWave_angle_characteristic (v := v) h θ₀).deriv,
    mul_assoc (n * b ^ 2 * κ ^ 2), div_mul_cancel₀ _ (burgJacobian_pos h θ₀).ne']
  refine ((((hasDerivAt_burgIntegral hb κ).const_mul (n * a y₀)).mul_const
    (Real.sin θ₀)).const_sub 1).congr_deriv ?_
  ring

end NLW
