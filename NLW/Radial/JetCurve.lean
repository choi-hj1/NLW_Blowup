module

public import NLW.Radial.JetField
public import NLW.Radial.Scaled

import NLW.Radial.JetAlgebra
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The radial curve for higher derivative estimates -/

public section

namespace NLW

/-- The radial variables `t`, `α / t`, and `(κ * R - 1) / t` as a curve in the
original radial coordinate. -/
@[expose] noncomputable def radialJetCurve (α L : ℝ) (v : ℝ → ℝ) (ξ : ℝ) : ℝ × ℝ × ℝ :=
  let κ := radialKappa α L ξ
  let t := L * κ
  let y := κ * radialRatio α L v ξ
  (t, α / t, (y - 1) / t)

/-- The first and third coordinates recover the product of scaled coordinate and ratio. -/
theorem radial_kappa_mul_ratio_eq_one_add_jet {α L : ℝ} (hα : 0 < α) (hL : 0 < L)
    (v : ℝ → ℝ) (ξ : ℝ) :
    radialKappa α L ξ * radialRatio α L v ξ =
      1 + (radialJetCurve α L v ξ).1 * (radialJetCurve α L v ξ).2.2 := by
  let t := L * radialKappa α L ξ
  let y := radialKappa α L ξ * radialRatio α L v ξ
  have ht : 0 < t := mul_pos hL (radial_kappa_pos hα hL)
  change y = 1 + t * ((y - 1) / t)
  rw [mul_div_cancel₀ _ ht.ne', add_comm, sub_add_cancel]

/-- A differentiable admissible slope solving the radial equation follows the
jet field after multiplication of its radius derivative by `L * κ`. -/
theorem radial_jet_curve_equation {α L ξ : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hξ : 0 < ξ) (hv : DifferentiableAt ℝ v ξ)
    (hv₀ : 0 < v ξ) (hv₁ : v ξ < 1 - α)
    (heq : ((1 - (1 + 2 * α) * (v ξ) ^ 2) / (1 - (v ξ) ^ 2)) * deriv v ξ =
      2 * (1 - α) - 2 * v ξ * (Real.cosh ξ / Real.sinh ξ)) :
    DifferentiableAt ℝ (radialJetCurve α L v) ξ ∧
      HasDerivAt (fun x => L * radialKappa α L x) (-2 * (L * radialKappa α L ξ)) ξ ∧
      (L * radialKappa α L ξ) • deriv (radialJetCurve α L v) ξ =
        radialJetField (radialJetCurve α L v ξ) := by
  let κ := radialKappa α L
  let R := radialRatio α L v
  let t := fun x => L * κ x
  let b := fun x => α / t x
  let y := fun x => κ x * R x
  let z := fun x => (y x - 1) / t x
  have hκ : 0 < κ ξ := radial_kappa_pos hα hL
  have ht : 0 < t ξ := mul_pos hL hκ
  obtain ⟨hR, hRd, hP, _, _, hbalance, _, _⟩ :=
    radial_scaled_clock hα hL hξ hv hv₀ hv₁ heq
  have htD : HasDerivAt t (-2 * t ξ) ξ := by
    refine ((hasDerivAt_radial_kappa α L ξ).const_mul L).congr_deriv ?_
    change L * (-2 * κ ξ) = -2 * (L * κ ξ)
    ring
  have hbD : HasDerivAt b (2 * b ξ) ξ := by
    refine ((hasDerivAt_const ξ α).fun_div htD ht.ne').congr_deriv ?_
    change (0 * t ξ - α * (-2 * t ξ)) / t ξ ^ 2 = 2 * (α / t ξ)
    field_simp [ht.ne']
    ring
  have hyD : HasDerivAt y (radialJetSpeed (t ξ) (b ξ) (z ξ)) ξ := by
    have hs : -2 * y ξ + κ ξ * deriv R ξ = radialJetSpeed (t ξ) (b ξ) (z ξ) := by
      have hspeed := radial_jet_derivative hL hκ hR hP hbalance
      have hy : y ξ = 1 + t ξ * z ξ := radial_kappa_mul_ratio_eq_one_add_jet hα hL v ξ
      unfold radialJetSpeed
      rw [← hy]
      exact hspeed
    rw [← hs]
    refine ((hasDerivAt_radial_kappa α L ξ).fun_mul hRd.hasDerivAt).congr_deriv ?_
    change (-2 * κ ξ) * R ξ + κ ξ * deriv R ξ = -2 * (κ ξ * R ξ) + κ ξ * deriv R ξ
    ring
  let speed := radialJetSpeed (t ξ) (b ξ) (z ξ)
  have hzD : HasDerivAt z ((speed + 2 * t ξ * z ξ) / t ξ) ξ := by
    refine ((hyD.sub_const 1).fun_div htD ht.ne').congr_deriv ?_
    change (speed * t ξ - (y ξ - 1) * (-2 * t ξ)) / t ξ ^ 2 =
      (speed + 2 * t ξ * ((y ξ - 1) / t ξ)) / t ξ
    field_simp [ht.ne']
    ring
  have hcurve : HasDerivAt (radialJetCurve α L v)
      (-2 * t ξ, 2 * b ξ, (speed + 2 * t ξ * z ξ) / t ξ) ξ :=
    htD.prodMk (hbD.prodMk hzD)
  refine ⟨hcurve.differentiableAt, htD, ?_⟩
  rw [hcurve.deriv]
  change (t ξ * (-2 * t ξ), t ξ * (2 * b ξ), t ξ * ((speed + 2 * t ξ * z ξ) / t ξ)) =
    (-2 * t ξ ^ 2, 2 * t ξ * b ξ, speed + 2 * t ξ * z ξ)
  rw [mul_div_cancel₀ _ ht.ne']
  congr 1
  · ring
  · congr 1
    ring

end NLW
