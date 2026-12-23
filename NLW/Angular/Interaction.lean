module

public import NLW.Angular.Orthogonality
public import NLW.Angular.Profiles
public import NLW.Angular.Negative

import NLW.Angular.MeanSum
import NLW.Angular.Permutation
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The torus average of the angular interaction -/

public section

open scoped BigOperators

namespace NLW

/-- The quadratic and cubic integrand evaluated on the prescribed angular modes. -/
@[expose] noncomputable def angularIntegrand (N : ℕ) (Λ a : ℝ) (θ : ℝ × ℝ) : ℝ :=
  let c := fun i => angularCos N i θ
  let s := fun i => angularSin N i θ
  (1 / 4) * planarNormSq (angularGradient N Λ a c) +
    (1 / 4) * angularLaplacian N Λ a s *
      (angularSource N a c ^ 2 - (1 / 4) * planarNormSq (angularGradient N Λ a c))

/-- Orthogonality reduces the quadratic mean to diagonal weights and the cubic
mean to the signed sum triples in the interaction. -/
theorem angularMean_angularIntegrand {N : ℕ} (hN : 1 ≤ N) {Λ : ℝ} (hΛ : 0 < Λ) (a : ℝ) :
    angularMean (angularIntegrand N Λ a) = angularInteraction N Λ a := by
  classical
  let F := fun θ => ∑ i, ∑ j,
    angularPairWeight N Λ a i j * (angularCos N i θ * angularCos N j θ)
  let G := fun θ => ∑ i, ∑ j, ∑ k,
    angularTripleWeight N Λ a i j k * (angularSin N i θ * angularCos N j θ * angularCos N k θ)
  have hF (i j : AngularIndex N) :
      Continuous (fun θ => angularCos N i θ * angularCos N j θ) :=
    (continuous_angularCos N i).mul (continuous_angularCos N j)
  have hG (i j k : AngularIndex N) :
      Continuous (fun θ => angularSin N i θ * angularCos N j θ * angularCos N k θ) :=
    ((continuous_angularSin N i).mul (continuous_angularCos N j)).mul (continuous_angularCos N k)
  have hFG : angularIntegrand N Λ a = fun θ => F θ + G θ := by
    funext θ
    unfold angularIntegrand
    dsimp only
    rw [angular_cubic_profile, quarter_planar_norm_sq_angular_gradient]
  have hQuad : angularMean F = a ^ 2 / 2 * ∑ i, angularDamping N Λ i := by
    rw [show angularMean F = _ from angularMean_weighted_double_sum (angularPairWeight N Λ a) hF]
    simp_rw [angularMean_angularCos_mul_angularCos hN, mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, angular_pair_weight_diag, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hCubic : angularMean G = ∑ i : Fin N, ∑ j : Fin N,
      threeWaveCoefficient a Λ (angularWaveVector N Λ (.inl i))
        (angularWaveVector N Λ (.inr (.inl j))) := by
    rw [show angularMean G = _ from angularMean_weighted_triple_sum (angularTripleWeight N Λ a) hG]
    simp_rw [angularMean_angularSin_mul_angularCos_mul_angularCos hN]
    exact sum_angular_cubic_weight_signed_indicators_eq_sum_three_wave_coefficient hN a hΛ
  rw [hFG, angularMean_add (continuous_weighted_double_sum (angularPairWeight N Λ a) hF)
    (continuous_weighted_triple_sum (angularTripleWeight N Λ a) hG), hQuad, hCubic]
  rfl

/-- The torus mean is negative at the specified full amplitude. -/
theorem angularMean_angularIntegrand_negative {N : ℕ} (hN : 1 ≤ N) {Λ : ℝ} (hΛ : 4 ≤ Λ) :
    angularMean (angularIntegrand N Λ (245760 / (Λ ^ 2 * (N : ℝ)))) ≤
      -(1 / (Λ ^ 2 * (N : ℝ))) := by
  rw [angularMean_angularIntegrand hN ((by norm_num : (0 : ℝ) < 4).trans_le hΛ)]
  exact angular_interaction_negative hN hΛ

end NLW
