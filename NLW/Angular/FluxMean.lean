module

public import NLW.Angular.Potential

import NLW.Angular.MeanSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # The mean flux of the angular potential

Cosine orthogonality evaluates the two components of the flux in (3.35).
-/

public section

open scoped BigOperators

namespace NLW

/-- The time derivative paired with a cosine expansion weighted by `w` has only
diagonal contributions to its angular mean. -/
theorem angularMean_angularPotential_time_mul_weighted_cos {N : ℕ} (hN : 1 ≤ N)
    (a : ℝ) (w : AngularIndex N → ℝ) :
    angularMean (fun θ => fderiv ℝ (angularPotential N a) θ (angularTime N) *
      ∑ j, (a / angularTemporal N j * angularCos N j θ) * w j) =
      a ^ 2 / 2 * ∑ i, w i / angularTemporal N i := by
  calc
    _ = angularMean (fun θ => ∑ i, ∑ j,
          (a * (a / angularTemporal N j * w j)) * (angularCos N i θ * angularCos N j θ)) := by
      congr 1
      funext θ
      rw [fderiv_angularPotential_time hN, angularSource, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = ∑ i, ∑ j, (a * (a / angularTemporal N j * w j)) *
          angularMean (fun θ => angularCos N i θ * angularCos N j θ) :=
      angularMean_weighted_double_sum _ fun i j =>
        (continuous_angularCos N i).mul (continuous_angularCos N j)
    _ = ∑ i, (a * (a / angularTemporal N i * w i)) * (1 / 2) := by
      simp only [angularMean_angularCos_mul_angularCos hN, mul_ite, mul_zero, Fintype.sum_ite_eq]
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring

/-- The first component of the mean flux is the sum of the first spatial
frequency components divided by their temporal frequencies, scaled by `a² / 2`. -/
theorem angularMean_angularPotential_time_mul_x {N : ℕ} (hN : 1 ≤ N) (Λ a : ℝ) :
    angularMean (fun θ => fderiv ℝ (angularPotential N a) θ (angularTime N) *
      fderiv ℝ (angularPotential N a) θ (angularX N Λ)) =
      a ^ 2 / 2 * ∑ i, (angularWaveVector N Λ i).1 / angularTemporal N i := by
  have hx (θ : ℝ × ℝ) := fderiv_angularPotential_apply N a θ (angularX N Λ)
  simp only [angular_label_pair_x] at hx
  simp_rw [hx]
  exact angularMean_angularPotential_time_mul_weighted_cos hN a
    (fun i => (angularWaveVector N Λ i).1)

/-- The second component of the mean flux is the sum of the second spatial
frequency components divided by their temporal frequencies, scaled by `a² / 2`. -/
theorem angularMean_angularPotential_time_mul_y {N : ℕ} (hN : 1 ≤ N) (Λ a : ℝ) :
    angularMean (fun θ => fderiv ℝ (angularPotential N a) θ (angularTime N) *
      fderiv ℝ (angularPotential N a) θ (angularY N Λ)) =
      a ^ 2 / 2 * ∑ i, (angularWaveVector N Λ i).2 / angularTemporal N i := by
  have hy (θ : ℝ × ℝ) := fderiv_angularPotential_apply N a θ (angularY N Λ)
  simp only [angular_label_pair_y] at hy
  simp_rw [hy]
  exact angularMean_angularPotential_time_mul_weighted_cos hN a
    (fun i => (angularWaveVector N Λ i).2)

end NLW
