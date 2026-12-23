module

public import NLW.Radial.Average
public import NLW.Radial.Sinhc
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Tactic.Ring
import NLW.Cauchy.CompactFamily

/-! # The regular radial residual on the unit interval -/

public section

open scoped ContDiff

namespace NLW

local notation "Density" => C(unitInterval, ℝ)

private def unitCoordinate : Density :=
  ⟨Subtype.val, continuous_subtypeVal⟩

private noncomputable def radialCothFamily (x : ℝ) : Density :=
  ⟨fun t => radialCoth (x * (t : ℝ)),
    contDiff_radialCoth.continuous.comp (continuous_const.mul continuous_subtypeVal)⟩

private theorem contDiff_radialCothFamily : ContDiff ℝ ∞ radialCothFamily := by
  have h := contDiff_compactFamily_affine
    (A := fun t : unitInterval => (t : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    (B := fun _ => (0 : ℝ)) contDiff_radialCoth
    (continuous_subtypeVal.smul continuous_const) continuous_const
  convert h using 1
  funext x
  ext t
  simp only [radialCothFamily, ContinuousMap.coe_mk, zero_add, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, mul_comm]

/-- The regular radial equation as a residual in the supremum norm on the unit
interval. Its arguments are the dilated radius and the unknown radial density. -/
noncomputable def radialResidual (α : ℝ) : ℝ × Density → Density := fun q =>
  let V := radialAverage q.2
  let v := (q.1 • unitCoordinate) * V
  (1 - ContinuousMap.const unitInterval (1 + 2 * α) * v ^ 2) * (q.2 - (2 : ℝ) • V) -
    ((2 : ℝ) • (ContinuousMap.const unitInterval (1 - α) - radialCothFamily q.1 * V)) *
      (1 - v ^ 2)

/-- Evaluation of the regular radial residual in terms of the radial average. -/
@[simp] theorem radialResidual_apply (α x : ℝ) (y : Density) (t : unitInterval) :
    radialResidual α (x, y) t =
      (1 - (1 + 2 * α) * (x * (t : ℝ) * radialAverage y t) ^ 2) *
        (y t - 2 * radialAverage y t) -
      2 * ((1 - α) - radialCoth (x * (t : ℝ)) * radialAverage y t) *
        (1 - (x * (t : ℝ) * radialAverage y t) ^ 2) := by
  simp only [radialResidual, sub_apply, mul_apply, one_apply, pow_apply, smul_apply,
    ContinuousMap.const_apply, unitCoordinate, radialCothFamily, ContinuousMap.coe_mk, smul_eq_mul]

/-- The radial residual is jointly smooth in radius and density. -/
theorem contDiff_radialResidual (α : ℝ) : ContDiff ℝ ∞ (radialResidual α) := by
  have hV : ContDiff ℝ ∞ (fun q : ℝ × Density => radialAverage q.2) :=
    radialAverage.contDiff.comp contDiff_snd
  have hv : ContDiff ℝ ∞ (fun q : ℝ × Density => (q.1 • unitCoordinate) * radialAverage q.2) :=
    (contDiff_fst.smul contDiff_const).mul hV
  have hC : ContDiff ℝ ∞ (fun q : ℝ × Density => radialCothFamily q.1) :=
    contDiff_radialCothFamily.comp contDiff_fst
  exact ((contDiff_const.sub (contDiff_const.mul (hv.pow 2))).mul
    (contDiff_snd.sub (hV.const_smul (2 : ℝ)))).sub
    (((contDiff_const.sub (hC.mul hV)).const_smul (2 : ℝ)).mul
      (contDiff_const.sub (hv.pow 2)))

/-- At zero radius the radial residual is the density minus a constant. -/
@[simp] theorem radialResidual_zero (α : ℝ) (y : Density) :
    radialResidual α (0, y) = y - ContinuousMap.const unitInterval (2 * (1 - α)) := by
  ext t
  simp only [radialResidual_apply, zero_mul, zero_pow two_ne_zero, mul_zero, sub_zero, one_mul,
    radialCoth_zero, sub_apply, ContinuousMap.const_apply]
  ring

/-- The radial residual is even in its radius parameter. -/
theorem radialResidual_neg (α x : ℝ) (y : Density) :
    radialResidual α (-x, y) = radialResidual α (x, y) := by
  ext t
  simp only [radialResidual_apply, neg_mul, neg_sq, radialCoth_even (x * (t : ℝ))]

/-- A change in radial scale commutes with the residual equation. -/
theorem radialResidual_dilate (α x : ℝ) (s : unitInterval) (y : Density) :
    radialResidual α (x * (s : ℝ), radialDilate s y) =
      radialDilate s (radialResidual α (x, y)) := by
  ext t
  have hcoe : ((s * t : unitInterval) : ℝ) = (s : ℝ) * (t : ℝ) := rfl
  simp only [radialResidual_apply, radialDilate_apply, radialAverage_dilate_apply, hcoe, mul_assoc]

end NLW
