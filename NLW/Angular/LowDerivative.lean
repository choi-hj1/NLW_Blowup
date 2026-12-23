module

public import NLW.Angular.CompactKernel
public import NLW.Angular.KernelMass
public import NLW.Angular.ZonalLaplace

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tangential derivative bounds for the low zonal modes -/

public section

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace NLW

/-- A unit tangential direction pairs with a point on the unit sphere by at
most the norm of its projection onto the tangent plane. -/
theorem abs_inner_tangent_unitSphere_le {u z : UnitSphere} {v : Space}
    (horth : inner ℝ (u : Space) v = 0) (hv : ‖v‖ ≤ 1) :
    |inner ℝ v (z : Space)| ≤ Real.sqrt (1 - inner ℝ (u : Space) (z : Space) ^ 2) := by
  let x := inner ℝ (u : Space) (z : Space)
  let w := (z : Space) - x • (u : Space)
  have hu : ‖(u : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have hz : ‖(z : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
  have hx : |x| ≤ 1 := by
    simpa only [x, hu, hz, one_mul] using abs_real_inner_le_norm (u : Space) (z : Space)
  have hrad : 0 ≤ 1 - x ^ 2 := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr hx)
  have hn : ‖w‖ = Real.sqrt (1 - x ^ 2) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hrad]
    dsimp only [w]
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_comm (u : Space) (z : Space), hu, hz]
    dsimp only [x]
    ring
  have heq : inner ℝ v w = inner ℝ v (z : Space) := by
    dsimp only [w]
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm (u : Space) v, horth, mul_zero, sub_zero]
  calc
    _ = |inner ℝ v w| := by rw [heq]
    _ ≤ ‖v‖ * ‖w‖ := abs_real_inner_le_norm v w
    _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg _)
    _ = _ := by rw [one_mul, hn]

/-- A zonal kernel with two small coefficient differences has a tangential
derivative of order `L` after integration against bounded data. -/
theorem abs_fderiv_zonalIntegral_tangent_le {L : ℕ} {a : ℕ → ℝ} {A M : ℝ}
    (hL : 1 ≤ L) (ha : ∀ j, |a j| ≤ A) (hsupport : ∀ j ≥ L, a j = 0)
    (hDiff : ∀ j, |(zonalDifference^[2]) a j| ≤ A / (L : ℝ) ^ 4)
    {f : Space → ℝ} (hf : Continuous f) (hM : ∀ w : UnitSphere, |f (w : Space)| ≤ M)
    (u : UnitSphere) {v : Space} (horth : inner ℝ (u : Space) v = 0) (hv : ‖v‖ ≤ 1) :
    |fderiv ℝ (zonalIntegral (zonalSum L a) f) (u : Space) v| ≤ 126 * A * M * (L : ℝ) := by
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  let k := zonalSum L a
  let π := fun w : UnitSphere => inner ℝ (u : Space) (w : Space)
  let g := fun w : UnitSphere => deriv k (π w) * inner ℝ (w : Space) v * f (w : Space)
  let C := 252 * A * M * (L : ℝ)
  have hA : 0 ≤ A := (abs_nonneg _).trans (ha 0)
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM u)
  have hC : 0 ≤ C :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA) hM₀) (Nat.cast_nonneg _)
  have hk : ContDiff ℝ ∞ k := ContDiff.sum fun j _ => contDiff_const.mul (contDiff_legendre j)
  have hπ : Continuous π := (innerSL ℝ (u : Space)).continuous.comp continuous_subtypeVal
  have hg : Continuous g :=
    (((hk.continuous_deriv (by simp)).comp hπ).mul
      (continuous_subtypeVal.inner continuous_const (𝕜 := ℝ))).mul (hf.comp continuous_subtypeVal)
  have hbound (w : UnitSphere) : |g w| ≤ C * kernelMajorant (L : ℝ) u w := by
    have hu : ‖(u : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
    have hw : ‖(w : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
    have hπw : |π w| ≤ 1 := by
      simpa only [π, hu, hw, one_mul] using abs_real_inner_le_norm (u : Space) (w : Space)
    have htan : |inner ℝ (w : Space) v| ≤ Real.sqrt (1 - π w ^ 2) := by
      rw [real_inner_comm v (w : Space)]
      exact abs_inner_tangent_unitSphere_le horth hv
    have hderiv := (compact_zonal_kernel_bounds hL ha hsupport hDiff hπw).2
    let d := (1 + (L : ℝ) ^ 2 * (1 - π w)) ^ 2
    dsimp only [g]
    rw [abs_mul, abs_mul]
    calc
      _ ≤ (|deriv k (π w)| * Real.sqrt (1 - π w ^ 2)) * |f (w : Space)| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htan (abs_nonneg _)) (abs_nonneg _)
      _ ≤ (252 * (L : ℝ) ^ 3 * A / d) * M :=
        mul_le_mul (by rw [mul_comm]; exact hderiv) (hM w) (abs_nonneg _)
          (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _)) hA)
            (sq_nonneg _))
      _ = C * kernelMajorant (L : ℝ) u w := by
        change (252 * (L : ℝ) ^ 3 * A / d) * M = C * ((L : ℝ) ^ 2 / d)
        dsimp only [C]
        ring
  rw [fderiv_zonalIntegral_apply hk hf]
  change |∫ w, g w ∂sphereProb| ≤ _
  calc
    _ ≤ ∫ w, |g w| ∂sphereProb := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm g
    _ ≤ C / 2 := integral_abs_le_half_of_kernelMajorant hg hC hbound
    _ = _ := by dsimp only [C]; ring

/-- With the physical direction scaled by the inverse sphere radius,
the low-mode cutoff gives an inverse `D₁` derivative bound. -/
theorem abs_fderiv_zonalIntegral_tangent_physical_le {L : ℕ} {a : ℕ → ℝ} {A M D₁ J : ℝ}
    (hL : 1 ≤ L) (ha : ∀ j, |a j| ≤ A) (hsupport : ∀ j ≥ L, a j = 0)
    (hDiff : ∀ j, |(zonalDifference^[2]) a j| ≤ A / (L : ℝ) ^ 4)
    {f : Space → ℝ} (hf : Continuous f) (hM : ∀ w : UnitSphere, |f (w : Space)| ≤ M)
    (hD₁ : 0 < D₁) (hJ : 0 < J) (hscale : (L : ℝ) * (D₁ / (2 * J)) ≤ 3)
    (u : UnitSphere) {v : Space} (horth : inner ℝ (u : Space) v = 0) (hv : ‖v‖ ≤ 1) :
    |fderiv ℝ (zonalIntegral (zonalSum L a) f) (u : Space) (J⁻¹ • v)| ≤
      756 * A * M / D₁ := by
  have hAJ : 0 ≤ 126 * A * M :=
    mul_nonneg (mul_nonneg (by norm_num) ((abs_nonneg _).trans (ha 0)))
      ((abs_nonneg _).trans (hM u))
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hJ.le)]
  have hscaled : (L : ℝ) / J ≤ 6 / D₁ := by
    apply (le_div_iff₀ hD₁).mpr
    calc
      _ = 2 * ((L : ℝ) * (D₁ / (2 * J))) := by field_simp [hJ.ne']
      _ ≤ 2 * 3 := mul_le_mul_of_nonneg_left hscale zero_le_two
      _ = _ := by norm_num
  calc
    _ ≤ J⁻¹ * (126 * A * M * (L : ℝ)) := mul_le_mul_of_nonneg_left
      (abs_fderiv_zonalIntegral_tangent_le hL ha hsupport hDiff hf hM u horth hv)
      (inv_nonneg.mpr hJ.le)
    _ = (126 * A * M) * ((L : ℝ) / J) := by rw [div_eq_mul_inv]; ring
    _ ≤ (126 * A * M) * (6 / D₁) := mul_le_mul_of_nonneg_left hscaled hAJ
    _ = _ := by ring

end NLW
