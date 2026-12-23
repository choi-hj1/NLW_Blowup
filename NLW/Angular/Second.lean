module

public import NLW.Angular.Potential

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-! # Second directional derivatives of the angular potential -/

public section

open scoped BigOperators ContDiff

namespace NLW

/-- The second derivative of a potential along a fixed angular direction. -/
@[expose] noncomputable def angularSecond (Q : ℝ × ℝ → ℝ) (z θ : ℝ × ℝ) : ℝ :=
  fderiv ℝ (fun q => fderiv ℝ Q q z) θ z

/-- Twice differentiating a sine multiplies it by minus the squared frequency
in the chosen direction. -/
theorem angularSecond_angularPotential (N : ℕ) (a : ℝ) (z θ : ℝ × ℝ) :
    angularSecond (angularPotential N a) z θ =
      ∑ i : AngularIndex N, -(a / angularTemporal N i) * angularSin N i θ *
        (((angularLabel N i).1 : ℝ) * z.1 + ((angularLabel N i).2 : ℝ) * z.2) ^ 2 := by
  let p := fun i : AngularIndex N => ((angularLabel N i).1 : ℝ) * z.1 +
    ((angularLabel N i).2 : ℝ) * z.2
  let b := fun i => a / angularTemporal N i * p i
  have hfirst : (fun q => fderiv ℝ (angularPotential N a) q z) =
      fun q => ∑ i : AngularIndex N, b i * angularCos N i q := by
    funext q
    rw [fderiv_angularPotential_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change a / angularTemporal N i * angularCos N i q * p i = b i * angularCos N i q
    exact mul_right_comm _ _ _
  have hd (i : AngularIndex N) : DifferentiableAt ℝ (angularCos N i) θ :=
    (contDiff_angularCos N i).differentiable (by simp) θ
  rw [angularSecond, hfirst, fderiv_fun_sum (fun i _ => (hd i).const_mul (b i))]
  change (ContinuousLinearMap.apply ℝ ℝ z) (∑ i : AngularIndex N,
    fderiv ℝ (fun q => b i * angularCos N i q) θ) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [((hd i).hasFDerivAt.const_mul (b i)).fderiv]
  change b i * fderiv ℝ (angularCos N i) θ z = _
  rw [fderiv_angularCos_apply]
  change b i * (-angularSin N i θ * p i) = -(a / angularTemporal N i) * angularSin N i θ * p i ^ 2
  dsimp only [b]
  ring

/-- Adding the two spatial second derivatives gives the prescribed
angular Laplacian, with the radial frequencies providing its weights. -/
theorem angularSecond_angularPotential_planar (N : ℕ) (Λ a : ℝ) (θ : ℝ × ℝ) :
    angularSecond (angularPotential N a) (angularX N Λ) θ +
      angularSecond (angularPotential N a) (angularY N Λ) θ =
        angularLaplacian N Λ a (fun i => angularSin N i θ) := by
  simp only [angularSecond_angularPotential, angular_label_pair_x, angular_label_pair_y,
    ← Finset.sum_add_distrib, angularLaplacian]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold angularRadial radialFrequency planarNormSq
  ring

end NLW
