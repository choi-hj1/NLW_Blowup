module

public import NLW.Angular.HeatMajorant
public import NLW.Angular.LegendreJets
public import NLW.Angular.LegendreSeries

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The smooth zonal heat profile at positive time -/

public section

open Set
open scoped ContDiff

namespace NLW

/-- The zonal heat kernel as a scalar function of the inner product coordinate. -/
@[expose] noncomputable def heatProfile (r t x : ℝ) : ℝ :=
  ∑' l : ℕ, (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen r l) * t) * legendre l x

/-- Each differentiated term is bounded uniformly at all times at least `s`
and throughout the closed interval of inner product coordinates. -/
theorem abs_iteratedDeriv_heatProfile_term_le {r s t x : ℝ} (hst : s ≤ t) (hx : |x| ≤ 1)
    (k l : ℕ) :
    |iteratedDeriv k (fun y =>
      (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen r l) * t) * legendre l y) x| ≤
      (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen r l) * s) * ((l : ℝ) + 1) ^ (2 * k) := by
  have hmult : 0 ≤ 2 * (l : ℝ) + 1 := by positivity
  have heig : 0 ≤ zonalEigen r l := by unfold zonalEigen; positivity
  have hdecay : Real.exp (-(zonalEigen r l) * t) ≤ Real.exp (-(zonalEigen r l) * s) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hst (neg_nonpos.mpr heig))
  rw [iteratedDeriv_const_mul_field, abs_mul,
    abs_of_nonneg (mul_nonneg hmult (Real.exp_pos _).le)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hdecay hmult) (abs_iteratedDeriv_legendre_le k l hx)
    (abs_nonneg _) (mul_nonneg hmult (Real.exp_pos _).le)

/-- The common majorant at any positive starting time is summable in the degree. -/
theorem summable_heatProfile_spatial_majorant {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (k : ℕ) :
    Summable (fun l : ℕ =>
      (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen r l) * s) * ((l : ℝ) + 1) ^ (2 * k)) := by
  simpa only [pow_zero, mul_one, mul_right_comm] using summable_zonalHeat_weighted hr hs 0 (2 * k)

/-- The zonal heat profile is smooth on the closed interval and its derivatives
within the interval are obtained by termwise differentiation. -/
theorem heatProfile_spatial_derivatives {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ContDiffOn ℝ ∞ (heatProfile r t) (Icc (-1) 1) ∧
      ∀ k : ℕ, EqOn (iteratedDerivWithin k (heatProfile r t) (Icc (-1) 1))
        (fun x => ∑' l : ℕ,
          (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen r l) * t) * iteratedDeriv k (legendre l) x)
        (Icc (-1) 1) := by
  let F := fun (l : ℕ) (x : ℝ) =>
    (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen r l) * t) * legendre l x
  have hF (l : ℕ) : ContDiff ℝ ∞ (F l) := contDiff_const.mul (contDiff_legendre l)
  obtain ⟨hsmooth, hderiv⟩ := contDiffOn_tsum_and_iteratedDerivWithin_eq
    (a := -1) (b := 1) (by norm_num) hF (fun k =>
      ⟨_, summable_heatProfile_spatial_majorant hr ht k,
        fun l x hx => abs_iteratedDeriv_heatProfile_term_le le_rfl (abs_le.mpr hx) k l⟩)
  refine ⟨hsmooth, fun k x hx => ?_⟩
  change iteratedDerivWithin k (fun y => ∑' l, F l y) (Icc (-1) 1) x = _
  rw [hderiv k hx]
  apply tsum_congr
  intro l
  exact iteratedDeriv_const_mul_field _ (legendre l)

theorem contDiffOn_heatProfile {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ContDiffOn ℝ ∞ (heatProfile r t) (Icc (-1) 1) :=
  (heatProfile_spatial_derivatives hr ht).1

theorem iteratedDerivWithin_heatProfile {r t x : ℝ} (hr : 0 < r) (ht : 0 < t)
    (k : ℕ) (hx : x ∈ Icc (-1) 1) :
    iteratedDerivWithin k (heatProfile r t) (Icc (-1) 1) x =
      ∑' l : ℕ, (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen r l) * t) * iteratedDeriv k (legendre l) x :=
  (heatProfile_spatial_derivatives hr ht).2 k hx

end NLW
