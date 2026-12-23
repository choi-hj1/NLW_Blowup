module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import NLW.Radial.IntegralODE
import NLW.Radial.LocalFamily
import NLW.Radial.Original

/-! # The smooth odd radial solution near the origin -/

public section

open Set
open scoped ContDiff Topology

namespace NLW

/-- The regular radial equation has a smooth odd slope in a neighborhood of
the origin. The initial derivative is fixed by the three-dimensional radial
average. The original equation holds at every nonzero point of this neighborhood. -/
theorem exists_local_regular_radial_solution (α : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∃ v : ℝ → ℝ,
      ContDiffOn ℝ ∞ v (Ioo (-r) r) ∧
      v 0 = 0 ∧ deriv v 0 = 2 * (1 - α) / 3 ∧
      (∀ x : ℝ, |x| < r → v (-x) = -v x) ∧
      (∀ x : ℝ, |x| < r → |v x| < 1) ∧
      ∀ x : ℝ, 0 < |x| → |x| < r →
        (1 - (1 + 2 * α) * (v x) ^ 2) / (1 - (v x) ^ 2) * deriv v x =
          2 * (1 - α) - 2 * v x * (Real.cosh x / Real.sinh x) := by
  obtain ⟨d, hd, y, hy₀, hy, hres, heven, hdilate⟩ := exists_local_radial_family α
  let F : ℝ → ℝ := fun x => y x 1
  let V : ℝ → ℝ := fun x => radialAverage (y x) 1
  let v : ℝ → ℝ := fun x => x * V x
  let eval := ContinuousMap.evalCLM ℝ (M := ℝ) (1 : unitInterval)
  have hF : ContDiffOn ℝ ∞ F (Ioo (-d) d) := eval.contDiff.comp_contDiffOn hy
  have hV : ContDiffOn ℝ ∞ V (Ioo (-d) d) :=
    eval.contDiff.comp_contDiffOn (radialAverage.contDiff.comp_contDiffOn hy)
  have hv : ContDiffOn ℝ ∞ v (Ioo (-d) d) := contDiffOn_id.mul hV
  have hVdiff : DifferentiableOn ℝ V (Ioo (-d) d) := hV.differentiableOn (by simp)
  have hVdiffAt (x : ℝ) (hx : |x| < d) : DifferentiableAt ℝ V x :=
    (hVdiff x (abs_lt.mp hx)).differentiableAt (isOpen_Ioo.mem_nhds (abs_lt.mp hx))
  have hVint (x : ℝ) (hx : |x| < d) :
      V x = ∫ t in (0 : ℝ)..1, t ^ 2 * F (x * t) := by
    change radialAverage (y x) 1 = _
    rw [radialAverage_apply]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hdil := congrArg (fun z : C(unitInterval, ℝ) => z 1) (hdilate x hx ⟨t, ht⟩)
    have hvalue : F (x * t) = y x ⟨t, ht⟩ := by
      simpa only [F, radialDilate_apply, mul_one] using hdil
    simp only [one_mul, projIcc_of_mem _ ht, hvalue]
  have hdensity := mul_deriv_add_three_mul_eq_of_radial_integral hd hF.continuousOn
    hV.continuousOn hVdiff hVint
  have hv₀ : v 0 = 0 := zero_mul _
  have hV₀ : V 0 = 2 * (1 - α) / 3 := by
    change radialAverage (y 0) 1 = _
    rw [hy₀, radialAverage_const, ContinuousMap.const_apply]
  have hvderiv₀ : deriv v 0 = 2 * (1 - α) / 3 :=
    (deriv_radial_slope_zero (hVdiffAt 0 (by simpa only [abs_zero] using hd))).trans hV₀
  have hV_even (x : ℝ) (hx : |x| < d) : V (-x) = V x :=
    congrArg (fun z : C(unitInterval, ℝ) => radialAverage z 1) (heven x hx)
  have hv_cont : ContinuousAt v 0 :=
    (hv.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hd, hd⟩)).continuousAt
  have hnear : ∀ᶠ x in 𝓝 (0 : ℝ), |v x| < 1 :=
    hv_cont.abs.eventually_lt continuousAt_const (by simpa only [hv₀, abs_zero] using zero_lt_one)
  obtain ⟨e, he, hsmall⟩ := Metric.eventually_nhds_iff.mp hnear
  let r := min d e
  have hr : 0 < r := lt_min hd he
  have hrd : r ≤ d := min_le_left _ _
  have hre : r ≤ e := min_le_right _ _
  have hv_small (x : ℝ) (hx : |x| < r) : |v x| < 1 :=
    hsmall (by rw [Real.dist_eq, sub_zero]; exact hx.trans_le hre)
  have hv_smooth : ContDiffOn ℝ ∞ v (Ioo (-r) r) :=
    hv.mono fun _ hx => abs_lt.mp ((abs_lt.mpr hx).trans_le hrd)
  refine ⟨r, hr, v, hv_smooth, hv₀, hvderiv₀, ?_, hv_small, ?_⟩
  · intro x hx
    exact radial_slope_odd_on hV_even x (hx.trans_le hrd)
  · intro x hxpos hx
    have hxd : |x| < d := hx.trans_le hrd
    have hpoint := congrArg (fun z : C(unitInterval, ℝ) => z 1) (hres x hxd)
    have hone : ((1 : unitInterval) : ℝ) = 1 := rfl
    simp only [radialResidual_apply, zero_apply, hone, mul_one] at hpoint
    change (1 - (1 + 2 * α) * (x * V x) ^ 2) * (F x - 2 * V x) -
      2 * ((1 - α) - radialCoth x * V x) * (1 - (x * V x) ^ 2) = 0 at hpoint
    rw [← hdensity x hxd] at hpoint
    exact radial_ode_of_regularized (abs_pos.mp hxpos) (hVdiffAt x hxd) (hv_small x hx) hpoint

end NLW
