module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Reciprocal weighting of the measure-ray transport identity

For class (i), division of the test by the ray magnitude replaces the
reaction coefficient by `(2 * c - δ) * v` and weights the measure by `1 / k`.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

variable {E : Type*}

section Derivative

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The directional derivative of a quotient in terms of the logarithmic derivative
of its denominator. -/
theorem fderiv_ray_test_div {f k : E → ℝ} {x : E} (z : E)
    (hf : DifferentiableAt ℝ f x) (hk : DifferentiableAt ℝ k x) (hkx : k x ≠ 0) :
    fderiv ℝ (fun y ↦ f y / k y) x z =
      (fderiv ℝ f x z - f x * fderiv ℝ (fun y ↦ Real.log (k y)) x z) / k x := by
  have hinv := ((hasDerivAt_inv hkx).hasFDerivAt.comp x hk.hasFDerivAt)
  rw [show (fun y ↦ f y / k y) = f * (Inv.inv ∘ k) from funext
    (fun y ↦ div_eq_mul_inv (f y) (k y)), (hf.hasFDerivAt.mul hinv).fderiv,
    fderiv.log hk hkx]
  simp only [Function.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  field_simp
  ring

end Derivative

section Measure

variable [MeasurableSpace E] {μ : Measure E} {k : E → ℝ}

/-- The lower bound on the magnitude makes the reciprocal-weighted measure dominated by
the original measure. -/
theorem ray_withDensity_inv_le (hk : ∀ᵐ x ∂μ, 1 ≤ k x) :
    μ.withDensity (fun x ↦ ENNReal.ofReal ((k x)⁻¹)) ≤ μ := by
  conv_rhs => rw [← withDensity_one (μ := μ)]
  apply withDensity_mono
  filter_upwards [hk] with x hx
  change ENNReal.ofReal ((k x)⁻¹) ≤ 1
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((inv_le_one₀ (zero_lt_one.trans_le hx)).mpr hx)

/-- The reciprocal weighting preserves finiteness for magnitudes at least one almost everywhere. -/
theorem isFiniteMeasure_ray_withDensity_inv [IsFiniteMeasure μ] (hk : ∀ᵐ x ∂μ, 1 ≤ k x) :
    IsFiniteMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal ((k x)⁻¹))) :=
  isFiniteMeasure_of_le μ (ray_withDensity_inv_le hk)

/-- An upper magnitude bound gives the reverse comparison for the reciprocal-weighted measure. -/
theorem le_smul_ray_withDensity_inv {C : ℝ} (hk : ∀ᵐ x ∂μ, 1 ≤ k x ∧ k x ≤ C) :
    μ ≤ ENNReal.ofReal C • μ.withDensity (fun x ↦ ENNReal.ofReal ((k x)⁻¹)) := by
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  calc
    μ = μ.withDensity 1 := withDensity_one.symm
    _ ≤ _ := by
      apply withDensity_mono
      filter_upwards [hk] with x hx
      change 1 ≤ ENNReal.ofReal C * ENNReal.ofReal ((k x)⁻¹)
      have hkpos : 0 < k x := zero_lt_one.trans_le hx.1
      rw [← ENNReal.ofReal_mul' (inv_nonneg.mpr hkpos.le), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by
        rw [← div_eq_mul_inv, le_div_iff₀ hkpos, one_mul]
        exact hx.2)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E]

/-- Test the original transport identity with the quotient `f / k`. The open set `U`
has full measure and both the magnitude and the tests are of class `C^n` there, with
`n ≠ 0`. Positivity of the magnitude on `U` keeps the quotient in the same test class.
The identity for the reciprocal-weighted measure includes integrability of the new
transport integrand. -/
theorem ray_transport_withDensity_inv {U : Set E} {n : ℕ∞ω} {Z : E → E}
    {v e : E → ℝ} {c δ : ℝ} (hn : n ≠ 0) (hU : IsOpen U) (hμU : ∀ᵐ x ∂μ, x ∈ U)
    (hk : ContDiffOn ℝ n k U) (hkpos : ∀ x ∈ U, 0 < k x)
    (hlog : ∀ᵐ x ∂μ, fderiv ℝ (fun y ↦ Real.log (k y)) x (Z x) = (δ + e x) * v x)
    (htransport : ∀ f : E → ℝ, ContDiffOn ℝ n f U →
      Integrable (fun x ↦ fderiv ℝ f x (Z x) + ((2 * c + e x) * v x) * f x) μ ∧
      (∫ x, (fderiv ℝ f x (Z x) + ((2 * c + e x) * v x) * f x) ∂μ) = 0)
    {f : E → ℝ} (hf : ContDiffOn ℝ n f U) :
    Integrable (fun x ↦ fderiv ℝ f x (Z x) + ((2 * c - δ) * v x) * f x)
      (μ.withDensity (fun x ↦ ENNReal.ofReal ((k x)⁻¹))) ∧
    (∫ x, (fderiv ℝ f x (Z x) + ((2 * c - δ) * v x) * f x)
      ∂(μ.withDensity (fun x ↦ ENNReal.ofReal ((k x)⁻¹)))) = 0 := by
  classical
  have hkmeas : AEMeasurable k μ := by
    refine ⟨U.piecewise k (fun _ ↦ 0),
      hk.continuousOn.measurable_piecewise continuousOn_const hU.measurableSet, ?_⟩
    filter_upwards [hμU] with x hx
    exact (piecewise_eq_of_mem U k (fun _ ↦ 0) hx).symm
  have hdensity : AEMeasurable (fun x ↦ ENNReal.ofReal ((k x)⁻¹)) μ :=
    hkmeas.inv.ennreal_ofReal
  have hdensity_lt_top : ∀ᵐ x ∂μ, ENNReal.ofReal ((k x)⁻¹) < ⊤ :=
    Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)
  obtain ⟨hint, hzero⟩ := htransport (fun x ↦ f x / k x)
    (hf.div hk (fun x hx ↦ (hkpos x hx).ne'))
  have heq :
      (fun x ↦ (ENNReal.ofReal ((k x)⁻¹)).toReal •
        (fderiv ℝ f x (Z x) + ((2 * c - δ) * v x) * f x)) =ᵐ[μ]
      (fun x ↦ fderiv ℝ (fun y ↦ f y / k y) x (Z x) +
        ((2 * c + e x) * v x) * (f x / k x)) := by
    filter_upwards [hμU, hlog] with x hx hlogx
    have hfx := (hf.differentiableOn hn).differentiableAt (hU.mem_nhds hx)
    have hkx := (hk.differentiableOn hn).differentiableAt (hU.mem_nhds hx)
    rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (hkpos x hx).le), smul_eq_mul,
      fderiv_ray_test_div (Z x) hfx hkx (hkpos x hx).ne', hlogx]
    field_simp [(hkpos x hx).ne']
    ring
  constructor
  · exact (integrable_withDensity_iff_integrable_smul₀' hdensity hdensity_lt_top).2
      ((integrable_congr heq).2 hint)
  · rw [integral_withDensity_eq_integral_toReal_smul₀ hdensity hdensity_lt_top,
      integral_congr_ae heq]
    exact hzero

end Measure

end NLW
