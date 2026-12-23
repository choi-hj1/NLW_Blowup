module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! # Logarithmic rate along a ray

A positive magnitude satisfying the scalar ray equation has logarithmic rate
`(δ + e) * v`. Adding the time coordinate with weight `δ` leaves the rate `e * v`.
The corresponding endpoint formulas also hold for absolutely continuous curves.
-/

public section

open MeasureTheory Set

namespace NLW

variable {k a e v : ℝ → ℝ} {δ s t x : ℝ}

/-- The multiplicative ray equation gives the derivative of the logarithmic magnitude. -/
theorem hasDerivAt_ray_log (hk : HasDerivAt k ((δ + e x) * v x * k x) x)
    (hpos : 0 < k x) :
    HasDerivAt (fun y ↦ Real.log (k y)) ((δ + e x) * v x) x := by
  simpa only [mul_div_cancel_right₀ _ hpos.ne'] using hk.log hpos.ne'

/-- The derivative of the logarithmic magnitude corrected by the time coordinate. -/
theorem hasDerivAt_ray_log_add_time (hk : HasDerivAt k ((δ + e x) * v x * k x) x)
    (ha : HasDerivAt a (-v x) x) (hpos : 0 < k x) :
    HasDerivAt (fun y ↦ Real.log (k y) + δ * a y) (e x * v x) x := by
  have hrate : (δ + e x) * v x + δ * (-v x) = e x * v x := by ring
  rw [← hrate]
  exact (hasDerivAt_ray_log hk hpos).add (ha.const_mul δ)

/-- The integrated logarithmic rate gives the logarithm of the endpoint magnitude ratio. -/
theorem ray_log_ratio_eq_integral (hpos : ∀ y ∈ uIcc s t, 0 < k y)
    (hk : ∀ y ∈ uIcc s t, HasDerivAt k ((δ + e y) * v y * k y) y)
    (he : ContinuousOn e (uIcc s t)) (hv : ContinuousOn v (uIcc s t)) :
    Real.log (k t / k s) = ∫ y in s..t, (δ + e y) * v y := by
  rw [Real.log_div (hpos t right_mem_uIcc).ne' (hpos s left_mem_uIcc).ne']
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy ↦ hasDerivAt_ray_log (hk y hy) (hpos y hy))
    ((continuousOn_const.add he).mul hv).intervalIntegrable).symm

/-- The weighted time increment cancels the constant part of the integrated log-rate. -/
theorem ray_log_ratio_add_time_eq_integral (hpos : ∀ y ∈ uIcc s t, 0 < k y)
    (hk : ∀ y ∈ uIcc s t, HasDerivAt k ((δ + e y) * v y * k y) y)
    (ha : ∀ y ∈ uIcc s t, HasDerivAt a (-v y) y)
    (he : ContinuousOn e (uIcc s t)) (hv : ContinuousOn v (uIcc s t)) :
    Real.log (k t / k s) + δ * (a t - a s) = ∫ y in s..t, e y * v y := by
  rw [Real.log_div (hpos t right_mem_uIcc).ne' (hpos s left_mem_uIcc).ne']
  calc
    _ = (Real.log (k t) + δ * a t) - (Real.log (k s) + δ * a s) := by ring
    _ = _ := (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ hasDerivAt_ray_log_add_time (hk y hy) (ha y hy) (hpos y hy))
      (he.mul hv).intervalIntegrable).symm

private theorem absolutelyContinuousOnInterval_ray_log
    (hk : AbsolutelyContinuousOnInterval k s t) (hpos : ∀ y ∈ uIcc s t, 0 < k y) :
    AbsolutelyContinuousOnInterval (fun y ↦ Real.log (k y)) s t := by
  obtain ⟨z, hz, hmin⟩ := isCompact_uIcc.exists_isMinOn ⟨s, left_mem_uIcc⟩ hk.continuousOn
  have hzpos := hpos z hz
  have hmaps : MapsTo k (uIcc s t) (Ici (k z)) := isMinOn_iff.mp hmin
  have hlip : LipschitzOnWith ⟨(k z)⁻¹, inv_nonneg.mpr hzpos.le⟩ Real.log (Ici (k z)) := by
    refine (convex_Ici (k z)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun y hy ↦ (Real.hasDerivAt_log (hzpos.trans_le hy).ne').hasDerivWithinAt) ?_
    intro y hy
    change ‖y⁻¹‖ ≤ (k z)⁻¹
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hzpos.trans_le hy).le)]
    exact inv_le_inv₀ (hzpos.trans_le hy) hzpos |>.mpr hy
  exact hlip.comp_absolutelyContinuousOnInterval hmaps hk

private theorem integral_eq_sub_of_ae_hasDerivAt {f g : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f s t)
    (hd : ∀ᵐ y ∂volume.restrict (uIcc s t), HasDerivAt f (g y) y) :
    (∫ y in s..t, g y) = f t - f s := by
  have hEq : deriv f =ᵐ[volume.restrict (uIoc s t)] g :=
    (ae_restrict_of_ae_restrict_of_subset uIoc_subset_uIcc hd).mono fun _ hy ↦ hy.deriv
  rw [← intervalIntegral.integral_congr_ae_restrict hEq, hf.integral_deriv_eq_sub]

/-- The integrated log-rate for an absolutely continuous positive magnitude whose ray equation
holds almost everywhere. -/
theorem ray_log_ratio_eq_integral_of_absolutelyContinuousOnInterval
    (hk : AbsolutelyContinuousOnInterval k s t) (hpos : ∀ y ∈ uIcc s t, 0 < k y)
    (hkd : ∀ᵐ y ∂volume.restrict (uIcc s t), HasDerivAt k ((δ + e y) * v y * k y) y) :
    Real.log (k t / k s) = ∫ y in s..t, (δ + e y) * v y := by
  rw [Real.log_div (hpos t right_mem_uIcc).ne' (hpos s left_mem_uIcc).ne']
  refine (integral_eq_sub_of_ae_hasDerivAt (absolutelyContinuousOnInterval_ray_log hk hpos) ?_).symm
  filter_upwards [hkd, ae_restrict_mem (μ := volume) measurableSet_uIcc] with y hy hymem
  exact hasDerivAt_ray_log hy (hpos y hymem)

/-- The corrected endpoint identity for absolutely continuous curves satisfying the two
ray equations almost everywhere. -/
theorem ray_log_ratio_add_time_eq_integral_of_absolutelyContinuousOnInterval
    (hk : AbsolutelyContinuousOnInterval k s t) (ha : AbsolutelyContinuousOnInterval a s t)
    (hpos : ∀ y ∈ uIcc s t, 0 < k y)
    (hkd : ∀ᵐ y ∂volume.restrict (uIcc s t), HasDerivAt k ((δ + e y) * v y * k y) y)
    (had : ∀ᵐ y ∂volume.restrict (uIcc s t), HasDerivAt a (-v y) y) :
    Real.log (k t / k s) + δ * (a t - a s) = ∫ y in s..t, e y * v y := by
  rw [Real.log_div (hpos t right_mem_uIcc).ne' (hpos s left_mem_uIcc).ne']
  calc
    _ = (Real.log (k t) + δ * a t) - (Real.log (k s) + δ * a s) := by ring
    _ = _ := by
      refine (integral_eq_sub_of_ae_hasDerivAt
        ((absolutelyContinuousOnInterval_ray_log hk hpos).add (ha.const_mul δ)) ?_).symm
      filter_upwards [hkd, had, ae_restrict_mem (μ := volume) measurableSet_uIcc]
        with y hyk hya hymem
      exact hasDerivAt_ray_log_add_time hyk hya (hpos y hymem)

end NLW
