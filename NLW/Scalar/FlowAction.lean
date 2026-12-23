module

public import NLW.Scalar.SmoothStationary
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The action of a flow

Integrating a scalar rate along a flow gives a jointly smooth additive action.
The action supplies the weight in the stationary transport identity.
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace NLW

variable {E : Type*}

/-- The oriented integral of the rate along the trajectory from time zero to time `t`. -/
@[expose] noncomputable def flowAction (X : ℝ → E → E) (q : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  ∫ s in 0..t, q (X s x)

/-- The action vanishes at the initial time. -/
@[simp] theorem flowAction_zero (X : ℝ → E → E) (q : E → ℝ) (x : E) :
    flowAction X q 0 x = 0 := by
  simp only [flowAction, intervalIntegral.integral_same]

/-- The action inherits joint regularity by rescaling its integral to the fixed interval `(0, 1]`. -/
theorem contDiff_flowAction [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞} {X : ℝ → E → E} {q : E → ℝ}
    (hX : ContDiff ℝ n (Function.uncurry X)) (hq : ContDiff ℝ n q) :
    ContDiff ℝ n (Function.uncurry (flowAction X q)) := by
  have hintegrand : ContDiff ℝ n
      (Function.uncurry (fun (p : ℝ × E) (s : ℝ) ↦ q (X (p.1 * s) p.2))) :=
    (hq.comp hX).comp
      (((contDiff_fst.comp contDiff_fst).mul contDiff_snd).prodMk
        (contDiff_snd.comp contDiff_fst))
  have hintegral : ContDiff ℝ n (fun p : ℝ × E ↦ ∫ s in Ioc (0 : ℝ) 1, q (X (p.1 * s) p.2)) :=
    hintegrand.parametric_integral isCompact_Icc Ioc_subset_Icc_self
      (measure_Ioc_lt_top (μ := volume)).ne
  have hrescale (p : ℝ × E) : flowAction X q p.1 p.2 =
      p.1 * ∫ s in Ioc (0 : ℝ) 1, q (X (p.1 * s) p.2) := by
    rw [← intervalIntegral.integral_of_le zero_le_one, ← smul_eq_mul]
    simpa only [flowAction, mul_zero, mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left (fun s ↦ q (X s p.2))
        (a := 0) (b := 1) p.1).symm
  change ContDiff ℝ n (fun p : ℝ × E ↦ flowAction X q p.1 p.2)
  simpa only [← hrescale] using contDiff_fst.mul hintegral

/-- The derivative in the time variable equals the rate at the endpoint of the trajectory. -/
theorem hasDerivAt_flowAction [TopologicalSpace E] {X : ℝ → E → E} {q : E → ℝ}
    (hX : Continuous (Function.uncurry X)) (hq : Continuous q) (t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ flowAction X q s x) (q (X t x)) t := by
  have h : Continuous (fun s ↦ q (X s x)) :=
    (hq.comp hX).comp (continuous_id.prodMk continuous_const)
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

/-- The flow law splits the action into consecutive trajectory segments for all signed times. -/
theorem flowAction_add [TopologicalSpace E] {X : ℝ → E → E} {q : E → ℝ}
    (hX : Continuous (Function.uncurry X)) (hq : Continuous q)
    (hX_add : ∀ t s x, X (t + s) x = X t (X s x)) (t s : ℝ) (x : E) :
    flowAction X q (t + s) x = flowAction X q s x + flowAction X q t (X s x) := by
  have h : Continuous (fun u ↦ q (X u x)) :=
    (hq.comp hX).comp (continuous_id.prodMk continuous_const)
  calc
    flowAction X q (t + s) x = flowAction X q s x + ∫ u in s..(t + s), q (X u x) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (h.intervalIntegrable 0 s) (h.intervalIntegrable s (t + s))).symm
    _ = flowAction X q s x + flowAction X q t (X s x) := by
      congr 1
      simpa only [flowAction, zero_add, hX_add] using
        (intervalIntegral.integral_comp_add_right (fun u ↦ q (X u x))
          (a := 0) (b := t) s).symm

/-- A uniform bound on the rate gives a linear bound on the action in either time direction. -/
theorem abs_flowAction_le {X : ℝ → E → E} {q : E → ℝ} {Q : ℝ}
    (hq : ∀ x, |q x| ≤ Q) (t : ℝ) (x : E) : |flowAction X q t x| ≤ Q * |t| := by
  simpa only [flowAction, Real.norm_eq_abs, sub_zero] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := t) (f := fun s ↦ q (X s x)) (C := Q)
      (fun s _ ↦ by simpa only [Real.norm_eq_abs] using hq (X s x)))

/-- The zero-time generator of a jointly smooth flow is continuous in the spatial variable. -/
theorem continuous_flow_generator [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : ℝ → E → E} {Z : E → E}
    (hX : ContDiff ℝ ∞ (Function.uncurry X))
    (hZ : ∀ x, HasDerivAt (fun s ↦ X s x) (Z x) 0) : Continuous Z := by
  have hswap : ContDiff ℝ ∞ (Function.uncurry (fun (x : E) (s : ℝ) ↦ X s x)) :=
    hX.comp (contDiff_snd.prodMk contDiff_fst)
  have hpartial : ContDiff ℝ 0 (fun x ↦ fderiv ℝ (fun s ↦ X s x) 0) :=
    hswap.fderiv contDiff_const (by simp)
  have hderiv : (fun x ↦ fderiv ℝ (fun s ↦ X s x) 0 1) = Z :=
    funext fun x ↦ (fderiv_apply_one_eq_deriv).trans (hZ x).deriv
  rw [← hderiv]
  exact hpartial.continuous.clm_apply continuous_const

/-- Weak stationarity preserves every continuous test under the flow weighted by its
integrated rate. -/
theorem integral_weighted_flowAction_eq
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {K : Set E}
    (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    {X : ℝ → E → E} {Z : E → E} {q : E → ℝ}
    (hX : ContDiff ℝ ∞ (Function.uncurry X)) (hq : ContDiff ℝ ∞ q)
    (hX_zero : ∀ x, X 0 x = x) (hX_add : ∀ t s x, X (t + s) x = X t (X s x))
    (hZ : ∀ x, HasDerivAt (fun s ↦ X s x) (Z x) 0)
    (hstationary : ∀ g : E → ℝ, ContDiff ℝ ∞ g →
      (∫ x, fderiv ℝ g x (Z x) + q x * g x ∂μ) = 0)
    {f : E → ℝ} (hf : Continuous f) (t : ℝ) :
    (∫ x, Real.exp (flowAction X q t x) * f (X t x) ∂μ) = ∫ x, f x ∂μ :=
  integral_weighted_flow_eq hK hμ (continuous_flow_generator hX hZ) hq.continuous
    hX (contDiff_flowAction hX hq) hX_zero (flowAction_zero X q) hX_add
    (flowAction_add hX.continuous hq.continuous hX_add)
    hZ (fun x ↦ by
      simpa only [hX_zero] using hasDerivAt_flowAction hX.continuous hq.continuous 0 x)
    hstationary hf t

end NLW
