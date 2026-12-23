module

public import NLW.Scalar.FlowAction
public import NLW.Scalar.PathChoice
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # Path selection for a smooth stationary flow

The weak stationary equation determines the weighted time marginals. A measurable
cutoff with a small initial average deficit then gives one starting point with both
the signed-integer action bounds and the bounded-window penalty estimate.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : ℝ → E → E} {Z : E → E} {q : E → ℝ}

/-- The state and its integrated rate solve the coupled trajectory equation. -/
theorem hasDerivAt_flow_with_action
    (hX : Continuous (Function.uncurry X)) (hq : Continuous q)
    (hX_add : ∀ t s x, X (t + s) x = X t (X s x))
    (hZ : ∀ x, HasDerivAt (fun s ↦ X s x) (Z x) 0) (t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ (X s x, flowAction X q s x)) (Z (X t x), q (X t x)) t := by
  have hshift : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id t).sub_const t
  have hstate : HasDerivAt (fun s ↦ X (s - t) (X t x)) (Z (X t x)) t := by
    simpa only [Function.comp_def, one_smul] using
      (hZ (X t x)).scomp_of_eq t hshift (sub_self t).symm
  have hstate' : HasDerivAt (fun s ↦ X s x) (Z (X t x)) t :=
    hstate.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      change X s x = X (s - t) (X t x)
      rw [← hX_add, sub_add_cancel])
  exact hstate'.prodMk (hasDerivAt_flowAction hX hq t x)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} {K : Set E}

/-- Compact concentration makes the exponential action weight integrable at each signed time. -/
theorem integrable_exp_flowAction [IsFiniteMeasure μ]
    (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    (hX : ContDiff ℝ ∞ (Function.uncurry X)) (hq : ContDiff ℝ ∞ q) (t : ℝ) :
    Integrable (fun x ↦ Real.exp (flowAction X q t x)) μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem hμ]
  exact ((contDiff_flowAction hX hq).continuous.comp
    (continuous_const.prodMk continuous_id)).rexp.continuousOn.integrableOn_compact hK

/-- A bounded measurable spatial test is integrable after transport and exponential weighting. -/
theorem integrable_weighted_flowAction_of_bounded [IsFiniteMeasure μ]
    (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    (hX : ContDiff ℝ ∞ (Function.uncurry X)) (hq : ContDiff ℝ ∞ q)
    {f : E → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (t : ℝ) :
    Integrable (fun x ↦ Real.exp (flowAction X q t x) * f (X t x)) μ := by
  have hXt : Measurable (X t) :=
    (hX.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have hw := integrable_exp_flowAction hK hμ hX hq t
  refine (hw.const_mul C).mono' (hw.aestronglyMeasurable.mul
    (hf.comp hXt).aestronglyMeasurable) (ae_of_all μ fun x ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC (X t x)) (Real.exp_nonneg _)

/-- A smooth flow satisfying the weak stationary equation transports the law weighted
by its exponential action to the initial law at every signed time. -/
theorem measurePreserving_weighted_flowAction [IsFiniteMeasure μ]
    (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    (hX : ContDiff ℝ ∞ (Function.uncurry X)) (hq : ContDiff ℝ ∞ q)
    (hX_zero : ∀ x, X 0 x = x) (hX_add : ∀ t s x, X (t + s) x = X t (X s x))
    (hZ : ∀ x, HasDerivAt (fun s ↦ X s x) (Z x) 0)
    (hstationary : ∀ g : E → ℝ, ContDiff ℝ ∞ g →
      (∫ x, fderiv ℝ g x (Z x) + q x * g x ∂μ) = 0) (t : ℝ) :
    MeasurePreserving (X t)
      (μ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (flowAction X q t x)))) μ := by
  let w : E → ℝ := fun x ↦ Real.exp (flowAction X q t x)
  have hw : Continuous w := ((contDiff_flowAction hX hq).continuous.comp
    (continuous_const.prodMk continuous_id)).rexp
  have hXt : Measurable (X t) :=
    (hX.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  let ν := μ.withDensity (fun x ↦ ENNReal.ofReal (w x))
  have : IsFiniteMeasure ν :=
    isFiniteMeasure_withDensity_ofReal (integrable_exp_flowAction hK hμ hX hq t).2
  refine ⟨hXt, ?_⟩
  change Measure.map (X t) ν = μ
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hXt.aemeasurable f.continuous.aestronglyMeasurable]
  change (∫ x, f (X t x) ∂μ.withDensity (fun y ↦ ENNReal.ofReal (w y))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, w]
  exact integral_weighted_flowAction_eq hK hμ hX hq hX_zero hX_add hZ hstationary f.continuous t

/-- For a compactly concentrated stationary probability law, a measurable cutoff in
`[0,1]` with the initial deficit budget selects a starting point in any prescribed
full-measure set. The corresponding complete flow path has the signed-integer action
envelope and the deficit bound on `[-T,T]`. Its cutoff deficit is integrable on
every bounded time interval. -/
theorem exists_sample_action_defect_le_of_stationary_flow [IsProbabilityMeasure μ]
    (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    (hX : ContDiff ℝ ∞ (Function.uncurry X)) (hq : ContDiff ℝ ∞ q)
    (hX_zero : ∀ x, X 0 x = x) (hX_add : ∀ t s x, X (t + s) x = X t (X s x))
    (hZ : ∀ x, HasDerivAt (fun s ↦ X s x) (Z x) 0)
    (hstationary : ∀ g : E → ℝ, ContDiff ℝ ∞ g →
      (∫ x, fderiv ℝ g x (Z x) + q x * g x ∂μ) = 0)
    {Q T : ℝ} (hT : 0 ≤ T) (hQ : 0 ≤ Q) (hq_bound : ∀ x, |q x| ≤ Q)
    {s : Set E} (hs : ∀ᵐ x ∂μ, x ∈ s)
    {θ : E → ℝ} (hθ_meas : Measurable θ) (hθ : ∀ x, θ x ∈ Icc (0 : ℝ) 1)
    (hbudget : (∫⁻ x, ENNReal.ofReal (1 - θ x) ∂μ) ≤
      ENNReal.ofReal (pathPenaltyBudget Q T)) :
    ∃ x ∈ K ∩ s,
      (∀ n : ℤ, flowAction X q n x ≤ Real.log (16 * (1 + (n.natAbs : ℝ)) ^ 2)) ∧
      (∀ a b, IntervalIntegrable (fun t ↦ 1 - θ (X t x)) volume a b) ∧
      (∫ t in Icc (-T) T, (1 - θ (X t x))) ≤ 1 / (T + 1) := by
  have hXmeas : Measurable (fun z : E × ℝ ↦ X z.2 z.1) :=
    (hX.continuous.comp continuous_swap).measurable
  have hImeas (t : ℝ) : Measurable (flowAction X q t) :=
    ((contDiff_flowAction hX hq).continuous.comp
      (continuous_const.prodMk continuous_id)).measurable
  have hp : Measurable (fun y ↦ 1 - θ y) := measurable_const.sub hθ_meas
  have hp_nonneg (y : E) : 0 ≤ 1 - θ y := sub_nonneg.mpr (hθ y).2
  obtain ⟨x, hx, haction, _, hpenalty⟩ :=
    exists_sample_action_defect_le_of_measurePreserving (s := K ∩ s) hT hQ (hμ.and hs)
      hXmeas hp hp_nonneg hImeas (abs_flowAction_le hq_bound)
      (measurePreserving_weighted_flowAction hK hμ hX hq hX_zero hX_add hZ hstationary)
      hbudget
  refine ⟨x, hx, haction, fun a b ↦ ?_, hpenalty⟩
  have hmeas := (hp.comp hXmeas).comp (measurable_prodMk_left (x := x))
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hmeas.aestronglyMeasurable ?_
  refine ae_of_all _ fun t ↦ ?_
  change ‖1 - θ (X t x)‖ ≤ ‖(1 : ℝ)‖
  rw [Real.norm_eq_abs, abs_of_nonneg (hp_nonneg _), norm_one]
  exact sub_le_self _ (hθ _).1

end NLW
