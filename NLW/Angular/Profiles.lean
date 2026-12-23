module

public import NLW.Angular.Cubic

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Ring

/-! # Finite expansions of the angular profiles -/

public section

open scoped BigOperators

namespace NLW

/-- The cosine profile of the angular source. -/
@[expose] noncomputable def angularSource (N : ℕ) (a : ℝ) (c : AngularIndex N → ℝ) : ℝ :=
  ∑ i, a * c i

/-- The planar gradient of the potential corresponding to the angular source. -/
@[expose] noncomputable def angularGradient (N : ℕ) (Λ a : ℝ)
    (c : AngularIndex N → ℝ) : ℝ × ℝ :=
  ∑ i, (a / angularTemporal N i * c i) • angularWaveVector N Λ i

/-- The planar Laplacian of the potential on the sine profiles. -/
@[expose] noncomputable def angularLaplacian (N : ℕ) (Λ a : ℝ)
    (s : AngularIndex N → ℝ) : ℝ :=
  ∑ i, (-4 * a * angularRadial N Λ i) * s i

/-- The weight of two cosine factors in one quarter of the squared gradient. -/
@[expose] noncomputable def angularPairWeight (N : ℕ) (Λ a : ℝ)
    (i j : AngularIndex N) : ℝ :=
  a ^ 2 * planarDot (angularWaveVector N Λ i) (angularWaveVector N Λ j) /
    (4 * angularTemporal N i * angularTemporal N j)

/-- The weight of a sine factor and two cosine factors in the cubic profile. -/
@[expose] noncomputable def angularTripleWeight (N : ℕ) (Λ a : ℝ)
    (i j k : AngularIndex N) : ℝ :=
  angularCubicWeight a (angularWaveVector N Λ i) (angularWaveVector N Λ j)
    (angularWaveVector N Λ k) (angularTemporal N i) (angularTemporal N j) (angularTemporal N k)

/-- The squared gradient is an ordered sum over cosine pairs. -/
theorem quarter_planar_norm_sq_angular_gradient (N : ℕ) (Λ a : ℝ) (c : AngularIndex N → ℝ) :
    1 / 4 * planarNormSq (angularGradient N Λ a c) =
      ∑ i, ∑ j, angularPairWeight N Λ a i j * (c i * c j) := by
  simp only [planarNormSq, angularGradient, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, pow_two]
  simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold angularPairWeight planarDot
  ring

/-- The diagonal pair weight is the squared amplitude times the damping. -/
theorem angular_pair_weight_diag (N : ℕ) (Λ a : ℝ) (i : AngularIndex N) :
    angularPairWeight N Λ a i i = a ^ 2 * angularDamping N Λ i := by
  unfold angularPairWeight angularDamping angularRadial radialFrequency planarDot planarNormSq
  rw [div_div]
  ring

/-- The squared source is an ordered sum over cosine pairs. -/
theorem angular_source_sq (N : ℕ) (a : ℝ) (c : AngularIndex N → ℝ) :
    angularSource N a c ^ 2 = ∑ i, ∑ j, a ^ 2 * (c i * c j) := by
  rw [angularSource, pow_two, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Expanding the cubic profile gives one sine and two cosine factors
with the corresponding ordered triple weight. -/
theorem angular_cubic_profile (N : ℕ) (Λ a : ℝ) (s c : AngularIndex N → ℝ) :
    (1 / 4) * angularLaplacian N Λ a s *
        (angularSource N a c ^ 2 - (1 / 4) * planarNormSq (angularGradient N Λ a c)) =
      ∑ i, ∑ j, ∑ k, angularTripleWeight N Λ a i j k * (s i * c j * c k) := by
  rw [angular_source_sq, quarter_planar_norm_sq_angular_gradient, angularLaplacian]
  let p := fun i => (-4 * a * angularRadial N Λ i) * s i
  rw [show (1 / 4 : ℝ) * (∑ i, p i) = ∑ i, (1 / 4 : ℝ) * p i from Finset.mul_sum ..,
    Finset.sum_mul]
  simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  unfold p angularTripleWeight angularCubicWeight angularPairWeight angularRadial
  ring

end NLW
