module

public import NLW.Scalar.CompleteFlow
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

/-! # Volterra integration on the unit interval

The indefinite integral acts on the space of continuous Banach-valued paths
with operator norm at most one. Rescaling an autonomous trajectory to the unit
interval gives a fixed point equation in this space.
-/

public section

open Set
open scoped Topology Interval

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Banach

variable [CompleteSpace E]

private noncomputable def volterraLinearMap : C(unitInterval, E) →ₗ[ℝ] C(unitInterval, E) where
  toFun u :=
    ⟨fun r ↦ ∫ s in 0..(r : ℝ), IccExtend zero_le_one u s, by
      have hu : Continuous (IccExtend zero_le_one u) := u.continuous.Icc_extend'
      exact (intervalIntegral.differentiable_integral_of_continuous
        (a := 0) hu).continuous.comp continuous_subtypeVal⟩
  map_add' u v := by
    ext r
    change (∫ s in 0..(r : ℝ), IccExtend zero_le_one u s + IccExtend zero_le_one v s) = _
    exact intervalIntegral.integral_add
      (u.continuous.Icc_extend'.intervalIntegrable _ _)
      (v.continuous.Icc_extend'.intervalIntegrable _ _)
  map_smul' c u := by
    ext r
    change (∫ s in 0..(r : ℝ), c • IccExtend zero_le_one u s) = _
    exact intervalIntegral.integral_smul c _

private theorem norm_volterraLinearMap_le (u : C(unitInterval, E)) :
    ‖volterraLinearMap u‖ ≤ 1 * ‖u‖ := by
  rw [one_mul]
  refine (ContinuousMap.norm_le _ (norm_nonneg u)).2 fun r ↦ ?_
  change ‖∫ s in 0..(r : ℝ), IccExtend zero_le_one u s‖ ≤ ‖u‖
  calc
    _ ≤ ‖u‖ * |(r : ℝ) - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦
        u.norm_coe_le_norm (projIcc 0 1 zero_le_one s)
    _ ≤ ‖u‖ := by
      rw [sub_zero, abs_of_nonneg r.property.1]
      exact mul_le_of_le_one_right (norm_nonneg u) r.property.2

/-- The Volterra integral operator on continuous paths on `[0,1]`. -/
noncomputable def volterraIntegral : C(unitInterval, E) →L[ℝ] C(unitInterval, E) :=
  volterraLinearMap.mkContinuous 1 norm_volterraLinearMap_le

/-- At `r` the Volterra operator integrates the path from `0` to `r`.
The extension used in the interval integral agrees with the path on `[0,1]`. -/
theorem volterraIntegral_apply (u : C(unitInterval, E)) (r : unitInterval) :
    volterraIntegral u r = ∫ s in 0..(r : ℝ), IccExtend zero_le_one u s := by
  unfold volterraIntegral volterraLinearMap
  rfl

/-- Volterra integration has operator norm at most one for the supremum norm on paths. -/
theorem norm_volterraIntegral_le : ‖(volterraIntegral : C(unitInterval, E) →L[ℝ]
    C(unitInterval, E))‖ ≤ 1 := by
  unfold volterraIntegral
  exact (volterraLinearMap (E := E)).mkContinuous_norm_le zero_le_one norm_volterraLinearMap_le

end Banach

/-- Restrict a continuous trajectory to the unit interval after scaling its time by `t`. -/
def reparametrizedPath {F : Type*} [TopologicalSpace F] (f : C(ℝ, F)) (t : ℝ) : C(unitInterval, F) :=
  ⟨fun r ↦ f (t * (r : ℝ)), f.continuous.comp (continuous_subtypeVal.const_mul t)⟩

/-- Evaluate a time-scaled trajectory at a point of the unit interval. -/
@[simp] theorem reparametrizedPath_apply {F : Type*} [TopologicalSpace F]
    (f : C(ℝ, F)) (t : ℝ) (r : unitInterval) :
    reparametrizedPath f t r = f (t * (r : ℝ)) := by
  unfold reparametrizedPath
  rfl

/-- An autonomous trajectory satisfies the Volterra equation after time rescaling.
The time scale can be any real number. -/
theorem reparametrizedPath_eq_const_add_smul_volterraIntegral
    [CompleteSpace E] {Z : E → E} (hZ : Continuous Z) (f : C(ℝ, E)) {x : E} (h₀ : f 0 = x)
    (hf : ∀ s, HasDerivAt f (Z (f s)) s) (t : ℝ) :
    reparametrizedPath f t = ContinuousMap.const unitInterval x +
      t • volterraIntegral ((⟨Z, hZ⟩ : C(E, E)).comp (reparametrizedPath f t)) := by
  ext r
  simp only [add_apply, ContinuousMap.const_apply, smul_apply,
    reparametrizedPath_apply, volterraIntegral_apply]
  have hderiv (s : ℝ) :
      HasDerivAt (fun q ↦ f (t * q)) (t • Z (f (t * s))) s :=
    (hf (t * s)).scomp s (hasDerivAt_const_mul t)
  have hcont : Continuous (fun s : ℝ ↦ Z (f (t * s))) :=
    hZ.comp (f.continuous.comp (continuous_id.const_mul t))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hderiv s) ((hcont.const_smul t).intervalIntegrable 0 (r : ℝ))
  rw [intervalIntegral.integral_smul, mul_zero, h₀] at hFTC
  have heq :
      (∫ s in 0..(r : ℝ),
        IccExtend zero_le_one ((⟨Z, hZ⟩ : C(E, E)).comp (reparametrizedPath f t)) s) =
      ∫ s in 0..(r : ℝ), Z (f (t * s)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le r.property.1]
    intro s hs
    rw [IccExtend_of_mem zero_le_one _ (Icc_subset_Icc le_rfl r.property.2 hs)]
    simp only [ContinuousMap.comp_apply, reparametrizedPath_apply, ContinuousMap.coe_mk]
  rw [heq, hFTC, add_sub_cancel]

/-- The complete flow through `x`, sampled at times `t * r` for `r ∈ [0,1]`. -/
noncomputable def completeFlowPath [FiniteDimensional ℝ E] {Z : E → E}
    (hZ : ContDiff ℝ 1 Z) (hcompact : HasCompactSupport Z) (t : ℝ) (x : E) :
    C(unitInterval, E) :=
  reparametrizedPath
    ⟨fun s ↦ completeFlow hZ hcompact s x,
      continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_completeFlow hZ hcompact s x).continuousAt⟩ t

/-- Evaluate the rescaled complete flow at a point of the unit interval. -/
@[simp] theorem completeFlowPath_apply [FiniteDimensional ℝ E] {Z : E → E}
    (hZ : ContDiff ℝ 1 Z) (hcompact : HasCompactSupport Z) (t : ℝ) (x : E)
    (r : unitInterval) :
    completeFlowPath hZ hcompact t x r = completeFlow hZ hcompact (t * (r : ℝ)) x := by
  unfold completeFlowPath
  rw [reparametrizedPath_apply]
  rfl

/-- The rescaled complete flow is a fixed point of the autonomous Volterra map. -/
theorem completeFlowPath_eq_const_add_smul_volterraIntegral
    [FiniteDimensional ℝ E] {Z : E → E} (hZ : ContDiff ℝ 1 Z)
    (hcompact : HasCompactSupport Z) (t : ℝ) (x : E) :
    completeFlowPath hZ hcompact t x = ContinuousMap.const unitInterval x +
      t • volterraIntegral ((⟨Z, hZ.continuous⟩ : C(E, E)).comp
        (completeFlowPath hZ hcompact t x)) :=
  reparametrizedPath_eq_const_add_smul_volterraIntegral hZ.continuous _
    (completeFlow_zero hZ hcompact x) (fun s ↦ hasDerivAt_completeFlow hZ hcompact s x) t

end NLW
