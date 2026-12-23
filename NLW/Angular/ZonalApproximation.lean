module

public import NLW.Angular.ZonalOperator
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lipschitz approximation by finite zonal kernels -/

public section

open MeasureTheory Set
open scoped BigOperators ContDiff NNReal

namespace NLW

private theorem intervalIntegral_sqrt_majorant (L : ℝ) :
    (∫ t in (-1 : ℝ)..1,
      L ^ 2 / ((1 + L ^ 2 * (1 - t)) * Real.sqrt (1 + L ^ 2 * (1 - t)))) =
      2 * (1 - (Real.sqrt (1 + 2 * L ^ 2))⁻¹) := by
  let d (t : ℝ) := 1 + L ^ 2 * (1 - t)
  have hend : (-1 : ℝ) ≤ 1 := by norm_num
  have hd (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : 0 < d t :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg L) (sub_nonneg.mpr ht.2))
  have hdcont : Continuous d :=
    continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id))
  have hcont : ContinuousOn (fun t => L ^ 2 / (d t * Real.sqrt (d t))) (Icc (-1 : ℝ) 1) := by
    apply continuousOn_const.div
      (hdcont.continuousOn.mul (Real.continuous_sqrt.comp hdcont).continuousOn)
    intro t ht
    exact mul_ne_zero (hd t ht).ne' (Real.sqrt_pos.2 (hd t ht)).ne'
  have hderiv (t : ℝ) (ht : t ∈ uIcc (-1 : ℝ) 1) :
      HasDerivAt (fun s => 2 * (Real.sqrt (d s))⁻¹) (L ^ 2 / (d t * Real.sqrt (d t))) t := by
    rw [uIcc_of_le hend] at ht
    have hd' : HasDerivAt d (-(L ^ 2)) t := by
      simpa only [d, mul_one, mul_neg] using
        (((hasDerivAt_id' (x := t)).const_sub 1).const_mul (L ^ 2)).const_add 1
    have hroot : 0 < Real.sqrt (d t) := Real.sqrt_pos.2 (hd t ht)
    refine (((hd'.sqrt (hd t ht).ne').fun_inv hroot.ne').const_mul 2).congr_deriv ?_
    rw [Real.sq_sqrt (hd t ht).le]
    field_simp [(hd t ht).ne', hroot.ne']
  change (∫ t in (-1 : ℝ)..1, L ^ 2 / (d t * Real.sqrt (d t))) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable_of_Icc hend)]
  have hleft : d (-1) = 1 + 2 * L ^ 2 := by dsimp only [d]; ring
  have hright : d 1 = 1 := by simp [d]
  rw [hleft, hright, Real.sqrt_one, inv_one]
  ring

private theorem integrable_dist_mul_kernelMajorant (L : ℝ) (y : UnitSphere) :
    Integrable (fun z : UnitSphere => dist z y * kernelMajorant L y z) sphereProb := by
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  exact ((continuous_id.dist continuous_const).mul (continuous_kernelMajorant L y))
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The first chordal moment of the rational kernel majorant is at most `2 / L`. -/
theorem integral_dist_mul_kernelMajorant_le {L : ℝ} (hL : 0 < L) (y : UnitSphere) :
    (∫ z : UnitSphere, dist z y * kernelMajorant L y z ∂sphereProb) ≤ 2 / L := by
  let π := fun z : UnitSphere => inner ℝ (y : Space) (z : Space)
  let d := fun t : ℝ => 1 + L ^ 2 * (1 - t)
  let g := fun t : ℝ => L ^ 2 / (d t * Real.sqrt (d t))
  have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hπ : Continuous π := (innerSL ℝ (y : Space)).continuous.comp continuous_subtypeVal
  have hd (z : UnitSphere) : 0 < d (π z) := by
    have hz : π z ≤ 1 := by
      have h := unitSphere_dist_sq_eq_two_sub_two_inner y z
      change dist z y ^ 2 = 2 - 2 * π z at h
      linarith only [h, sq_nonneg (dist z y)]
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hz))
  have hg : Measurable g := by
    have hcont : Continuous d :=
      continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id))
    exact measurable_const.div ((hcont.mul (Real.continuous_sqrt.comp hcont)).measurable)
  have hG : Continuous (fun z : UnitSphere => g (π z)) := by
    have hcont : Continuous (fun z : UnitSphere => d (π z)) :=
      continuous_const.add (continuous_const.mul (continuous_const.sub hπ))
    exact continuous_const.div (hcont.mul (Real.continuous_sqrt.comp hcont))
      (fun z => mul_ne_zero (hd z).ne' (Real.sqrt_pos.2 (hd z)).ne')
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  have hGi := hG.integrable_of_hasCompactSupport (μ := sphereProb) (HasCompactSupport.of_compactSpace _)
  have hmass : (∫ z, g (π z) ∂sphereProb) ≤ 1 := by
    rw [← integral_map hπ.measurable.aemeasurable hg.aestronglyMeasurable]
    change (∫ t, g t ∂Measure.map (fun z : UnitSphere => inner ℝ (y : Space) (z : Space)) sphereProb) ≤ 1
    rw [map_inner_sphereProb_eq_uniform (y : Space) hy, integral_smul_measure,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    change (1 / 2 : ℝ) * (∫ t in (-1 : ℝ)..1, L ^ 2 / (d t * Real.sqrt (d t))) ≤ 1
    rw [intervalIntegral_sqrt_majorant]
    have h := inv_nonneg.mpr (Real.sqrt_nonneg (1 + 2 * L ^ 2))
    linarith only [h]
  have hpoint (z : UnitSphere) : dist z y * kernelMajorant L y z ≤ (2 / L) * g (π z) := by
    let v := d (π z)
    let s := Real.sqrt v
    have hv : 0 < v := hd z
    have hs : 0 < s := Real.sqrt_pos.2 hv
    have hsq : s ^ 2 = v := Real.sq_sqrt hv.le
    have hdist : dist z y ≤ (2 / L) * s := by
      apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
      rw [mul_pow, hsq, div_pow, mul_comm, ← mul_div_assoc]
      apply (le_div_iff₀ (pow_pos hL 2)).mpr
      have hw := unitSphere_dist_sq_eq_two_sub_two_inner y z
      change dist z y ^ 2 = 2 - 2 * π z at hw
      have heq : L ^ 2 * dist z y ^ 2 = 2 * (v - 1) := by
        rw [hw]
        dsimp only [v, d]
        ring
      rw [mul_comm, heq]
      nlinarith only [hv]
    calc
      _ ≤ ((2 / L) * s) * kernelMajorant L y z := by
        apply mul_le_mul_of_nonneg_right hdist
        unfold kernelMajorant
        positivity
      _ = _ := by
        change (2 / L) * s * (L ^ 2 / v ^ 2) = (2 / L) * (L ^ 2 / (v * s))
        rw [← hsq]
        field_simp [hL.ne', hs.ne']
  calc
    _ ≤ ∫ z, (2 / L) * g (π z) ∂sphereProb :=
      integral_mono (integrable_dist_mul_kernelMajorant L y) (hGi.const_mul _) hpoint
    _ = (2 / L) * ∫ z, g (π z) ∂sphereProb := integral_const_mul _ _
    _ ≤ (2 / L) * 1 := mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := mul_one _

/-- Unit-mass finite zonal kernels approximate Lipschitz functions at rate `1 / L`
under the uniform coefficient and second-difference bounds. -/
theorem abs_zonalApply_sub_le_of_lipschitz {L : ℕ} {a : ℕ → ℝ} {A : ℝ}
    (hL : 1 ≤ L) (ha₀ : a 0 = 1) (ha : ∀ j, |a j| ≤ A)
    (hsupport : ∀ j ≥ L, a j = 0) (hDiff : ∀ j, |(zonalDifference^[2]) a j| ≤ A / (L : ℝ) ^ 4)
    {f : UnitSphere → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (y : UnitSphere) :
    |zonalApply L a f y - f y| ≤ 504 * A * (K : ℝ) / (L : ℝ) := by
  let k := fun z : UnitSphere => zonalSum L a (inner ℝ (y : Space) (z : Space))
  have hA : 0 ≤ A := (abs_nonneg _).trans (ha 0)
  have hK : 0 ≤ (K : ℝ) := K.val_nonneg
  have hLpos : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  have hsmooth : ContDiff ℝ ∞ (zonalSum L a) :=
    ContDiff.sum fun j _ => contDiff_const.mul (contDiff_legendre j)
  have hk : Continuous k :=
    hsmooth.continuous.comp ((innerSL ℝ (y : Space)).continuous.comp continuous_subtypeVal)
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  have hfint : Integrable (fun z => k z * f z) sphereProb :=
    (hk.mul hf.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcint : Integrable (fun z => k z * f y) sphereProb :=
    (hk.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmass : (∫ z, k z * f y ∂sphereProb) = f y := by
    change zonalApply L a (fun _ => f y) y = _
    rw [zonalApply_const hL, ha₀, one_mul]
  have herror : zonalApply L a f y - f y =  ∫ z, k z * (f z - f y) ∂sphereProb := by
    simp only [mul_sub]
    rw [integral_sub hfint hcint, hmass]
    rfl
  have hi := integrable_dist_mul_kernelMajorant (L : ℝ) y
  have hpoint (z : UnitSphere) :
      ‖k z * (f z - f y)‖ ≤ (252 * A * (K : ℝ)) * (dist z y * kernelMajorant L y z) := by
    rw [Real.norm_eq_abs, abs_mul]
    have hdist : |f z - f y| ≤ (K : ℝ) * dist z y := by
      simpa only [Real.dist_eq] using hf.dist_le_mul z y
    calc
      _ ≤ (252 * A * kernelMajorant L y z) * ((K : ℝ) * dist z y) :=
        mul_le_mul (abs_zonalSum_inner_le_kernelMajorant hL ha hsupport hDiff y z) hdist
          (abs_nonneg _) (by unfold kernelMajorant; positivity)
      _ = _ := by ring
  rw [herror, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ z, ‖k z * (f z - f y)‖ ∂sphereProb := norm_integral_le_integral_norm _
    _ ≤ ∫ z, (252 * A * (K : ℝ)) * (dist z y * kernelMajorant L y z) ∂sphereProb := by
      apply integral_mono _ (hi.const_mul _) hpoint
      simpa only [mul_sub, Pi.sub_apply] using (hfint.sub hcint).norm
    _ = (252 * A * (K : ℝ)) * ∫ z, dist z y * kernelMajorant L y z ∂sphereProb :=
      integral_const_mul _ _
    _ ≤ (252 * A * (K : ℝ)) * (2 / (L : ℝ)) :=
      mul_le_mul_of_nonneg_left (integral_dist_mul_kernelMajorant_le hLpos y) (by positivity)
    _ = _ := by ring

end NLW
