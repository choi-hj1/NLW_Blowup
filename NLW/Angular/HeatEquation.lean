module

public import NLW.Angular.HeatProfile
public import NLW.Angular.LegendreODE

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The differential equation for the zonal heat profile -/

public section

open Set

namespace NLW

private theorem summable_heatProfile_spatialTerms {r t x : ℝ}
    (hr : 0 < r) (ht : 0 < t) (hx : |x| ≤ 1) (k : ℕ) :
    Summable (fun l : ℕ =>
      (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen r l) * t) * iteratedDeriv k (legendre l) x) :=
  Summable.of_norm_bounded (summable_heatProfile_spatial_majorant hr ht k) fun l => by
    simpa only [Real.norm_eq_abs, iteratedDeriv_const_mul_field] using
      abs_iteratedDeriv_heatProfile_term_le (r := r) (s := t) le_rfl hx k l

/-- The time derivative of the heat profile is obtained by differentiating
each heat coefficient. -/
theorem hasDerivAt_heatProfile_series {r t x : ℝ} (hr : 0 < r) (ht : 0 < t) (hx : |x| ≤ 1) :
    HasDerivAt (fun y => heatProfile r y x)
      (∑' l : ℕ, -(zonalEigen r l) *
        ((2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen r l) * t) * legendre l x)) t := by
  let F (l : ℕ) (y : ℝ) :=
    (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen r l) * y) * legendre l x
  let D (l : ℕ) (y : ℝ) := -(zonalEigen r l) * F l y
  let W (l : ℕ) :=
    (2 * (l : ℝ) + 1) * zonalEigen r l * Real.exp (-(zonalEigen r l) * (t / 2))
  have hW : Summable W := by
    simpa only [pow_one, pow_zero, mul_one] using summable_zonalHeat_weighted hr (half_pos ht) 1 0
  have hD (l : ℕ) (y : ℝ) : HasDerivAt (F l) (D l y) y := by
    have h := (((hasDerivAt_id' y).const_mul (-(zonalEigen r l))).exp.const_mul
      (2 * (l : ℝ) + 1)).mul_const (legendre l x)
    refine h.congr_deriv ?_
    dsimp only [D, F]
    ring
  have hbound (l : ℕ) (y : ℝ) (hy : y ∈ Ioi (t / 2)) : ‖D l y‖ ≤ W l := by
    have hc : |(2 * (l : ℝ) + 1) * zonalEigen r l * Real.exp (-(zonalEigen r l) * y)| ≤ W l := by
      simpa only [pow_one, pow_zero, mul_one, W] using
        abs_zonalHeat_weighted_le_at_start (r := r) (mem_Ioi.mp hy).le 1 0 l
    rw [Real.norm_eq_abs]
    dsimp only [D, F]
    rw [show -(zonalEigen r l) * ((2 * (l : ℝ) + 1) *
      Real.exp (-(zonalEigen r l) * y) * legendre l x) =
        -(((2 * (l : ℝ) + 1) * zonalEigen r l *
          Real.exp (-(zonalEigen r l) * y)) * legendre l x) by ring,
      abs_neg, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_legendre_le_one l hx)).trans hc
  have hmem : t ∈ Ioi (t / 2) := mem_Ioi.mpr (by linarith only [ht])
  have hsum : Summable (fun l => F l t) := by
    simpa only [F, iteratedDeriv_zero] using summable_heatProfile_spatialTerms hr ht hx 0
  exact hasDerivAt_tsum_of_isPreconnected hW isOpen_Ioi (convex_Ioi _).isPreconnected
    (fun l y _ => hD l y) hbound hmem hsum hmem

/-- At positive time the zonal heat profile solves the heat equation in the
inner product coordinate. The spatial derivatives are taken within the closed
interval, so the identity includes its endpoints. -/
theorem hasDerivAt_heatProfile {r t x : ℝ} (hr : 0 < r) (ht : 0 < t) (hx : |x| ≤ 1) :
    HasDerivAt (fun y => heatProfile r y x)
      (r ^ 2 * ((1 - x ^ 2) * iteratedDerivWithin 2 (heatProfile r t) (Icc (-1) 1) x -
        2 * x * iteratedDerivWithin 1 (heatProfile r t) (Icc (-1) 1) x)) t := by
  refine (hasDerivAt_heatProfile_series hr ht hx).congr_deriv ?_
  have hxmem : x ∈ Icc (-1) 1 := abs_le.mp hx
  rw [iteratedDerivWithin_heatProfile hr ht 2 hxmem, iteratedDerivWithin_heatProfile hr ht 1 hxmem,
    ← (summable_heatProfile_spatialTerms hr ht hx 2).tsum_mul_left (1 - x ^ 2),
    ← (summable_heatProfile_spatialTerms hr ht hx 1).tsum_mul_left (2 * x)]
  let A := fun l : ℕ => (1 - x ^ 2) * ((2 * (l : ℝ) + 1) *
    Real.exp (-(zonalEigen r l) * t) * iteratedDeriv 2 (legendre l) x)
  let B := fun l : ℕ => (2 * x) * ((2 * (l : ℝ) + 1) *
    Real.exp (-(zonalEigen r l) * t) * iteratedDeriv 1 (legendre l) x)
  have hA : Summable A := (summable_heatProfile_spatialTerms hr ht hx 2).mul_left _
  have hB : Summable B := (summable_heatProfile_spatialTerms hr ht hx 1).mul_left _
  change _ = r ^ 2 * ((∑' l, A l) - ∑' l, B l)
  rw [← hA.tsum_sub hB, ← (hA.sub hB).tsum_mul_left (r ^ 2)]
  refine tsum_congr fun l => ?_
  have htwo : iteratedDeriv 2 (legendre l) x = deriv (deriv (legendre l)) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  calc
    _ = r ^ 2 * ((2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen r l) * t)) *
        (-((l : ℝ) * ((l : ℝ) + 1)) * legendre l x) := by
      simp only [zonalEigen]
      ring
    _ = _ := by
      rw [← legendre_ode l x]
      simp only [A, B, htwo, iteratedDeriv_one]
      ring

end NLW
