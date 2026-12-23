module

public import NLW.Angular.CapArea
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exact mass and integral bounds for the angular kernel majorant -/

public section

open MeasureTheory Set

namespace NLW

/-- The rational zonal majorant at scale `L` and center `y`. -/
@[expose] noncomputable def kernelMajorant (L : ℝ) (y w : UnitSphere) : ℝ :=
  L ^ 2 / (1 + L ^ 2 * (1 - inner ℝ (y : Space) (w : Space))) ^ 2

private theorem one_add_sq_mul_one_sub_pos (L : ℝ) {x : ℝ} (hx : x ≤ 1) :
    0 < 1 + L ^ 2 * (1 - x) :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hx))

/-- The angular majorant is continuous in the integration variable. -/
theorem continuous_kernelMajorant (L : ℝ) (y : UnitSphere) :
    Continuous (kernelMajorant L y) := by
  have hπ : Continuous (fun w : UnitSphere => inner ℝ (y : Space) (w : Space)) :=
    (innerSL ℝ (y : Space)).continuous.comp continuous_subtypeVal
  unfold kernelMajorant
  apply continuous_const.div
    ((continuous_const.add (continuous_const.mul (continuous_const.sub hπ))).pow 2)
  intro w
  have hw := unitSphere_dist_sq_eq_two_sub_two_inner y w
  have hle : inner ℝ (y : Space) (w : Space) ≤ 1 := by
    linarith only [hw, sq_nonneg (dist w y)]
  exact pow_ne_zero _ (one_add_sq_mul_one_sub_pos L hle).ne'

/-- The angular majorant is integrable for normalized sphere measure. -/
theorem integrable_kernelMajorant (L : ℝ) (y : UnitSphere) :
    Integrable (kernelMajorant L y) sphereProb := by
  let _ : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  exact (continuous_kernelMajorant L y).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem intervalIntegral_kernelMajorant (L : ℝ) :
    (∫ t in (-1 : ℝ)..1, L ^ 2 / (1 + L ^ 2 * (1 - t)) ^ 2) =
      2 * (L ^ 2 / (1 + 2 * L ^ 2)) := by
  let d := fun t : ℝ => 1 + L ^ 2 * (1 - t)
  have hend : (-1 : ℝ) ≤ 1 := by norm_num
  have hd : Continuous d :=
    continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id))
  have hne (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : d t ≠ 0 :=
    (one_add_sq_mul_one_sub_pos L ht.2).ne'
  have hcont : ContinuousOn (fun t => L ^ 2 / d t ^ 2) (Icc (-1 : ℝ) 1) :=
    continuousOn_const.div (hd.continuousOn.pow 2) (fun t ht => pow_ne_zero _ (hne t ht))
  have hderiv (t : ℝ) (ht : t ∈ uIcc (-1 : ℝ) 1) :
      HasDerivAt (fun x => (d x)⁻¹) (L ^ 2 / d t ^ 2) t := by
    rw [uIcc_of_le hend] at ht
    have hd' : HasDerivAt d (-(L ^ 2)) t := by
      simpa only [d, mul_one, mul_neg] using
        (((hasDerivAt_id' (x := t)).const_sub 1).const_mul (L ^ 2)).const_add 1
    simpa only [neg_neg] using hd'.fun_inv (hne t ht)
  change (∫ t in (-1 : ℝ)..1, L ^ 2 / d t ^ 2) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable_of_Icc hend)]
  dsimp only [d]
  norm_num
  have hden : 1 + 2 * L ^ 2 ≠ 0 := by
    linarith only [sq_nonneg L]
  field_simp [hden]
  ring

/-- Integrating the rational zonal majorant against sphere probability gives its exact mass. -/
theorem integral_kernelMajorant (L : ℝ) (y : UnitSphere) :
    (∫ w, kernelMajorant L y w ∂sphereProb) = L ^ 2 / (1 + 2 * L ^ 2) := by
  have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hπ : Continuous (fun w : UnitSphere => inner ℝ (y : Space) (w : Space)) :=
    (innerSL ℝ (y : Space)).continuous.comp continuous_subtypeVal
  let g := fun t : ℝ => L ^ 2 / (1 + L ^ 2 * (1 - t)) ^ 2
  have hg : Measurable g := by
    dsimp only [g]
    exact measurable_const.div
      ((measurable_const.add (measurable_const.mul (measurable_const.sub measurable_id))).pow_const 2)
  change (∫ w : UnitSphere, g (inner ℝ (y : Space) (w : Space)) ∂sphereProb) = _
  rw [← integral_map hπ.measurable.aemeasurable hg.aestronglyMeasurable,
    map_inner_sphereProb_eq_uniform (y : Space) hy, integral_smul_measure,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  change (1 / 2 : ℝ) * (∫ t in (-1 : ℝ)..1, L ^ 2 / (1 + L ^ 2 * (1 - t)) ^ 2) = _
  rw [intervalIntegral_kernelMajorant]
  ring

private theorem kernelMajorant_mass_le_half (L : ℝ) :
    L ^ 2 / (1 + 2 * L ^ 2) ≤ 1 / 2 := by
  have hden : 0 < 1 + 2 * L ^ 2 := by linarith only [sq_nonneg L]
  apply (div_le_iff₀ hden).mpr
  linarith only

/-- The integral of the absolute kernel is bounded by the exact mass of its majorant times `C`. -/
theorem integral_abs_le_of_kernelMajorant {K : UnitSphere → ℝ} (hK : Continuous K)
    {L C : ℝ} {y : UnitSphere} (hbound : ∀ w, |K w| ≤ C * kernelMajorant L y w) :
    (∫ w, |K w| ∂sphereProb) ≤ C * (L ^ 2 / (1 + 2 * L ^ 2)) := by
  let _ : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  have hKi : Integrable (fun w => |K w|) sphereProb :=
    hK.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_kernelMajorant L y, ← integral_const_mul]
  exact integral_mono hKi ((integrable_kernelMajorant L y).const_mul C) hbound

/-- The majorant gives a scale-independent `L¹` bound of `C / 2`. -/
theorem integral_abs_le_half_of_kernelMajorant {K : UnitSphere → ℝ} (hK : Continuous K)
    {L C : ℝ} {y : UnitSphere} (hC : 0 ≤ C)
    (hbound : ∀ w, |K w| ≤ C * kernelMajorant L y w) :
    (∫ w, |K w| ∂sphereProb) ≤ C / 2 := by
  calc
    _ ≤ C * (L ^ 2 / (1 + 2 * L ^ 2)) := integral_abs_le_of_kernelMajorant hK hbound
    _ ≤ C * (1 / 2) := mul_le_mul_of_nonneg_left (kernelMajorant_mass_le_half L) hC
    _ = C / 2 := by ring

/-- Integrating a majorized kernel against a bounded measurable test function costs at most
`C * M / 2`. The kernel times the test function is integrable. -/
theorem abs_integral_mul_le_of_kernelMajorant {K f : UnitSphere → ℝ} (hK : Continuous K)
    (hf : AEStronglyMeasurable f sphereProb) {L C M : ℝ} {y : UnitSphere} (hC : 0 ≤ C)
    (hbound : ∀ w, |K w| ≤ C * kernelMajorant L y w) (hM : ∀ w, |f w| ≤ M) :
    |∫ w, K w * f w ∂sphereProb| ≤ C * M / 2 := by
  let _ : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  have hKi : Integrable (fun w => |K w|) sphereProb :=
    hK.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdom (w : UnitSphere) : ‖K w * f w‖ ≤ |K w| * M := by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM w) (abs_nonneg _)
  have hi : Integrable (fun w => K w * f w) sphereProb :=
    (hKi.mul_const M).mono' (hK.aestronglyMeasurable.mul hf) (ae_of_all _ hdom)
  calc
    |∫ w, K w * f w ∂sphereProb| ≤ ∫ w, ‖K w * f w‖ ∂sphereProb := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
    _ ≤ ∫ w, |K w| * M ∂sphereProb := integral_mono hi.norm (hKi.mul_const M) hdom
    _ = (∫ w, |K w| ∂sphereProb) * M := integral_mul_const _ _
    _ ≤ (C / 2) * M := mul_le_mul_of_nonneg_right
      (integral_abs_le_half_of_kernelMajorant hK hC hbound) ((abs_nonneg _).trans (hM y))
    _ = C * M / 2 := by ring

end NLW
