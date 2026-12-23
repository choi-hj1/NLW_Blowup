module

public import NLW.Angular.LegendreODE
public import NLW.Angular.Moment

import NLW.Angular.ZonalLaw
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! # Legendre means and orthogonality on a unit axis -/

public section

open MeasureTheory Set
open scoped BigOperators ContDiff

namespace NLW

/-- Only the constant Legendre mode has nonzero spherical mean. -/
theorem integral_legendre_zonal (u : Space) (hu : ‖u‖ = 1) (n : ℕ) :
    (∫ w : UnitSphere, legendre n (inner ℝ u (w : Space)) ∂sphereProb) =
      if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    simp
  · rw [ite_eq_right hn]
    have h := integral_zonal_laplacian_eq_zero (contDiff_legendre n) u hu
    simp_rw [legendre_ode, integral_const_mul] at h
    have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    exact (mul_eq_zero.mp h).resolve_left
      (neg_ne_zero.mpr (mul_pos hpos (add_pos hpos zero_lt_one)).ne')

/-- The total mass of the finite weighted zonal sum is its constant coefficient. -/
theorem integral_legendre_zonal_sum (u : Space) (hu : ‖u‖ = 1) {L : ℕ}
    (hL : 0 < L) (a : ℕ → ℝ) :
    (∫ w : UnitSphere,
      (∑ n ∈ Finset.range L, (2 * (n : ℝ) + 1) * a n * legendre n (inner ℝ u (w : Space)))
        ∂sphereProb) = a 0 := by
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  have hproj : Continuous (fun w : UnitSphere => inner ℝ u (w : Space)) :=
    (innerSL ℝ u).continuous.comp continuous_subtypeVal
  have hIntegrable (n : ℕ) : Integrable (fun w : UnitSphere =>
      (2 * (n : ℝ) + 1) * a n * legendre n (inner ℝ u (w : Space))) sphereProb :=
    ((contDiff_legendre n).continuous.comp hproj).const_mul _ |>.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ (fun n _ => hIntegrable n)]
  simp_rw [integral_const_mul, integral_legendre_zonal u hu]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro n _ hn
    simp [hn]
  · intro h
    exact (h (Finset.mem_range.mpr hL)).elim

private theorem hasDerivAt_legendre_weighted_wronskian (n m : ℕ) (x : ℝ) :
    HasDerivAt (fun t => (1 - t ^ 2) *
      (legendre n t * deriv (legendre m) t - legendre m t * deriv (legendre n) t))
      (((n : ℝ) * ((n : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1)) *
        (legendre n x * legendre m x)) x := by
  let P := legendre n
  let Q := legendre m
  have hP : HasDerivAt P (deriv P x) x :=
    ((contDiff_legendre n).differentiable (by simp) x).hasDerivAt
  have hQ : HasDerivAt Q (deriv Q x) x :=
    ((contDiff_legendre m).differentiable (by simp) x).hasDerivAt
  have hPd : HasDerivAt (deriv P) (deriv (deriv P) x) x :=
    ((contDiff_infty_iff_deriv.mp (contDiff_legendre n)).2.differentiable (by simp) x).hasDerivAt
  have hQd : HasDerivAt (deriv Q) (deriv (deriv Q) x) x :=
    ((contDiff_infty_iff_deriv.mp (contDiff_legendre m)).2.differentiable (by simp) x).hasDerivAt
  have hWeight : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x := by
    refine (((hasDerivAt_id' x).fun_pow 2).const_sub 1).congr_deriv ?_
    simp
  refine (hWeight.fun_mul ((hP.fun_mul hQd).sub (hQ.fun_mul hPd))).congr_deriv ?_
  change (-2 * x) * (P x * deriv Q x - Q x * deriv P x) +
    (1 - x ^ 2) * ((deriv P x * deriv Q x + P x * deriv (deriv Q) x) -
      (deriv Q x * deriv P x + Q x * deriv (deriv P) x)) = _
  linear_combination P x * legendre_ode m x - Q x * legendre_ode n x

/-- Different Legendre degrees are orthogonal with respect to uniform
measure on the scalar interval. -/
theorem integral_legendre_mul_legendre_eq_zero {n m : ℕ} (hnm : n ≠ m) :
    (∫ x in (-1 : ℝ)..1, legendre n x * legendre m x) = 0 := by
  let c := (n : ℝ) * ((n : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1)
  have hinj : Function.Injective (fun k : ℕ => (k : ℝ) * ((k : ℝ) + 1)) :=
    (show StrictMono (fun k : ℕ => (k : ℝ) * ((k : ℝ) + 1)) from by
      intro i j hij
      have h : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
      have hpos : 0 < (i : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg i) zero_lt_one
      calc
        (i : ℝ) * ((i : ℝ) + 1) < (j : ℝ) * ((i : ℝ) + 1) := mul_lt_mul_of_pos_right h hpos
        _ ≤ (j : ℝ) * ((j : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add h.le le_rfl) (Nat.cast_nonneg j)).injective
  have hc : c ≠ 0 := sub_ne_zero.mpr fun h => hnm (hinj h)
  have hcont : Continuous (fun x => c * (legendre n x * legendre m x)) :=
    ((contDiff_legendre n).continuous.mul (contDiff_legendre m).continuous).const_mul _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (-1 : ℝ)) (b := 1) (fun x _ => hasDerivAt_legendre_weighted_wronskian n m x)
    (hcont.intervalIntegrable _ _)
  norm_num only [one_pow, neg_one_sq, sub_self, zero_mul] at h
  rw [intervalIntegral.integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hc

/-- Different Legendre degrees are orthogonal after projection onto any unit axis. -/
theorem integral_legendre_zonal_mul_eq_zero (u : Space) (hu : ‖u‖ = 1)
    {n m : ℕ} (hnm : n ≠ m) :
    (∫ w : UnitSphere,
      legendre n (inner ℝ u (w : Space)) * legendre m (inner ℝ u (w : Space)) ∂sphereProb) = 0 := by
  let proj := fun w : UnitSphere => inner ℝ u (w : Space)
  let f := fun x => legendre n x * legendre m x
  have hproj : Continuous proj := (innerSL ℝ u).continuous.comp continuous_subtypeVal
  have hf : Continuous f := (contDiff_legendre n).continuous.mul (contDiff_legendre m).continuous
  change (∫ w, f (proj w) ∂sphereProb) = 0
  rw [← integral_map hproj.measurable.aemeasurable hf.aestronglyMeasurable]
  change (∫ x, f x ∂Measure.map (fun w : UnitSphere => inner ℝ u (w : Space)) sphereProb) = 0
  rw [map_inner_sphereProb_eq_uniform u hu, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  change (1 / 2 : ℝ) • (∫ x in (-1 : ℝ)..1, legendre n x * legendre m x) = 0
  rw [integral_legendre_mul_legendre_eq_zero hnm, smul_zero]

end NLW
