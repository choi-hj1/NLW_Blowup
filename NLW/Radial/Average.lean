module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.NormNum

/-! # Dilation and radial averaging on the unit interval -/

public section

open MeasureTheory Set
open scoped Interval

namespace NLW

/-- Multiplication of two unit-interval parameters is jointly continuous. -/
theorem continuous_unitInterval_mul : Continuous (fun q : unitInterval × unitInterval => q.1 * q.2) := by
  change Continuous (fun q : unitInterval × unitInterval =>
    (⟨(q.1 : ℝ) * (q.2 : ℝ), unitInterval.mul_mem q.1.property q.2.property⟩ : unitInterval))
  exact ((continuous_subtypeVal.comp continuous_fst).mul
    (continuous_subtypeVal.comp continuous_snd)).subtype_mk _

/-- Pull back a continuous function by multiplication by a unit-interval scale. -/
@[expose] noncomputable def radialDilate (s : unitInterval) :
    C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ) :=
  ContinuousMap.compCLM ℝ ℝ ⟨(s * ·), continuous_unitInterval_mul.comp (Continuous.prodMk_right s)⟩

/-- Evaluation of the dilation at a point of the unit interval. -/
@[simp] theorem radialDilate_apply (s : unitInterval) (f : C(unitInterval, ℝ)) (x : unitInterval) :
    radialDilate s f x = f (s * x) := rfl

/-- Dilation is nonexpansive in the supremum norm. -/
theorem norm_radialDilate_le (s : unitInterval) : ‖radialDilate s‖ ≤ 1 := by
  refine (radialDilate s).opNorm_le_bound zero_le_one fun f => ?_
  rw [one_mul]
  exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x => by
    rw [radialDilate_apply]
    exact f.norm_coe_le_norm _

private noncomputable def radialKernel (f : C(unitInterval, ℝ)) (x : unitInterval) (t : ℝ) : ℝ :=
  t ^ 2 * f (x * projIcc 0 1 zero_le_one t)

private theorem continuous_radialKernel (f : C(unitInterval, ℝ)) :
    Continuous (Function.uncurry (radialKernel f)) :=
  (continuous_snd.pow 2).mul (f.continuous.comp (continuous_unitInterval_mul.comp
    (continuous_fst.prodMk ((continuous_projIcc (h := zero_le_one)).comp continuous_snd))))

private theorem intervalIntegrable_radialKernel (f : C(unitInterval, ℝ)) (x : unitInterval) :
    IntervalIntegrable (radialKernel f x) volume 0 1 :=
  ((continuous_radialKernel f).uncurry_left x).intervalIntegrable 0 1

private theorem continuous_radial_integral (f : C(unitInterval, ℝ)) :
    Continuous (fun x => ∫ t in (0 : ℝ)..1, radialKernel f x t) := by
  simpa only [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc] using
    continuous_parametric_integral_of_continuous (μ := volume) (f := radialKernel f)
      (continuous_radialKernel f) (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))

private noncomputable def radialAverageLinear : C(unitInterval, ℝ) →ₗ[ℝ] C(unitInterval, ℝ) where
  toFun f := ⟨fun x => ∫ t in (0 : ℝ)..1, radialKernel f x t, continuous_radial_integral f⟩
  map_add' f g := by
    ext x
    change (∫ t in (0 : ℝ)..1, radialKernel (f + g) x t) =
      (∫ t in (0 : ℝ)..1, radialKernel f x t) + ∫ t in (0 : ℝ)..1, radialKernel g x t
    rw [← intervalIntegral.integral_add (intervalIntegrable_radialKernel f x)
      (intervalIntegrable_radialKernel g x)]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [radialKernel, add_apply, mul_add]
  map_smul' c f := by
    ext x
    change (∫ t in (0 : ℝ)..1, radialKernel (c • f) x t) =
      c * (∫ t in (0 : ℝ)..1, radialKernel f x t)
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [radialKernel, smul_apply, smul_eq_mul, mul_left_comm]

private theorem norm_radialAverageLinear_le (f : C(unitInterval, ℝ)) :
    ‖radialAverageLinear f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul]
  refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x => ?_
  change ‖∫ t in (0 : ℝ)..1, radialKernel f x t‖ ≤ ‖f‖
  calc
    _ ≤ ‖f‖ * |(1 : ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [uIoc_of_le zero_le_one] at ht
      rw [radialKernel, norm_mul, Real.norm_of_nonneg (sq_nonneg t)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1.le ht.2)).trans
        (f.norm_coe_le_norm _)
    _ = ‖f‖ := by simp

/-- The three-dimensional radial average with weight `t²`. -/
noncomputable def radialAverage : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ) :=
  radialAverageLinear.mkContinuous 1 norm_radialAverageLinear_le

/-- The integral formula for the radial average. The projection is the identity
on the integration interval and specifies the integrand at all real arguments. -/
theorem radialAverage_apply (f : C(unitInterval, ℝ)) (x : unitInterval) :
    radialAverage f x = ∫ t in (0 : ℝ)..1, t ^ 2 * f (x * projIcc 0 1 zero_le_one t) := by
  unfold radialAverage radialAverageLinear radialKernel
  rfl

/-- The radial average has operator norm at most one. -/
theorem norm_radialAverage_le : ‖radialAverage‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one norm_radialAverageLinear_le

/-- Radial averaging a constant multiplies it by the integral of `t²`. -/
theorem radialAverage_const (c : ℝ) :
    radialAverage (ContinuousMap.const unitInterval c) = ContinuousMap.const unitInterval (c / 3) := by
  ext x
  rw [radialAverage_apply]
  simp only [ContinuousMap.const_apply]
  rw [intervalIntegral.integral_mul_const, integral_pow]
  norm_num [div_eq_inv_mul]

/-- Radial averaging commutes with pullback by each radial dilation. -/
theorem radialAverage_dilate_apply (s : unitInterval) (f : C(unitInterval, ℝ)) (x : unitInterval) :
    radialAverage (radialDilate s f) x = radialAverage f (s * x) := by
  simp only [radialAverage_apply, radialDilate_apply, mul_assoc]

end NLW

end
