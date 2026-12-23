module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import NLW.Scalar.CorePrimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The scalar core ray primitive

Integrating the cutoff radial slope from a matching point gives the primitive
used in the signed-time argument. The overlap estimate follows from the
quadratic slope defect. The radial ray equation gives the pointwise time rate.
-/

public section

open Set
open scoped ContDiff Topology

namespace NLW

/-- The slope in the original radial coordinate, with a smooth transition
between zero at speed `c₄ / 2` and the full slope at speed `c₄`. -/
@[expose] noncomputable def rayPrimitiveSlope (c₄ u : ℝ) : ℝ :=
  Real.smoothTransition ((u - c₄ / 2) / (c₄ / 2)) * ((1 - u ^ 2) / u)

/-- The slope vanishes below the cutoff, including at zero radial speed. -/
theorem rayPrimitiveSlope_eq_zero {c₄ u : ℝ} (hc₄ : 0 < c₄) (hu : u ≤ c₄ / 2) :
    rayPrimitiveSlope c₄ u = 0 := by
  unfold rayPrimitiveSlope
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (by linarith)), zero_mul]

/-- Above the transition the slope is the radial factor divided by radial speed. -/
theorem rayPrimitiveSlope_eq_div {c₄ u : ℝ} (hc₄ : 0 < c₄) (hu : c₄ ≤ u) :
    rayPrimitiveSlope c₄ u = (1 - u ^ 2) / u := by
  unfold rayPrimitiveSlope
  rw [Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ (show 0 < c₄ / 2 by linarith)).2 (by linarith)), one_mul]

/-- The positive cutoff makes the slope smooth even at zero speed. -/
theorem contDiff_rayPrimitiveSlope {c₄ : ℝ} (hc₄ : 0 < c₄) :
    ContDiff ℝ ∞ (rayPrimitiveSlope c₄) := by
  apply contDiff_iff_contDiffAt.mpr
  intro u
  by_cases hu : u = 0
  · subst u
    apply (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds (show (0 : ℝ) < c₄ / 2 by linarith)] with y hy
    exact rayPrimitiveSlope_eq_zero hc₄ (le_of_lt hy)
  · have hcut : ContDiff ℝ ∞ (fun y : ℝ =>
        Real.smoothTransition ((y - c₄ / 2) / (c₄ / 2))) :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
    exact hcut.contDiffAt.mul
      ((contDiff_const.sub (contDiff_id.pow 2)).contDiffAt.div contDiffAt_id hu)

/-- The core primitive obtained by integrating the cutoff slope and matching
the radial graph coordinate at `x₀`. -/
@[expose] noncomputable def rayPrimitive (c₄ : ℝ) (vb gb : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  2 * (x₀ - gb x₀) + ∫ y in x₀..x, rayPrimitiveSlope c₄ (vb y)

/-- The primitive agrees with the radial graph coordinate at the matching point. -/
@[simp] theorem rayPrimitive_match (c₄ : ℝ) (vb gb : ℝ → ℝ) (x₀ : ℝ) :
    rayPrimitive c₄ vb gb x₀ x₀ = 2 * (x₀ - gb x₀) := by
  simp only [rayPrimitive, intervalIntegral.integral_same, add_zero]

/-- The fundamental theorem of calculus gives the prescribed cutoff slope. -/
theorem hasDerivAt_rayPrimitive {c₄ : ℝ} {vb : ℝ → ℝ} (hc₄ : 0 < c₄)
    (hvb : Continuous vb) (gb : ℝ → ℝ) (x₀ x : ℝ) :
    HasDerivAt (rayPrimitive c₄ vb gb x₀) (rayPrimitiveSlope c₄ (vb x)) x := by
  have hs : Continuous (fun y => rayPrimitiveSlope c₄ (vb y)) :=
    (contDiff_rayPrimitiveSlope hc₄).continuous.comp hvb
  exact ((hs.integral_hasStrictDerivAt x₀ x).hasDerivAt).const_add _

/-- A smooth radial speed gives a smooth primitive on the whole real line. -/
theorem contDiff_rayPrimitive {c₄ : ℝ} {vb : ℝ → ℝ} (hc₄ : 0 < c₄)
    (hvb : ContDiff ℝ ∞ vb) (gb : ℝ → ℝ) (x₀ : ℝ) :
    ContDiff ℝ ∞ (rayPrimitive c₄ vb gb x₀) := by
  refine contDiff_infty_iff_deriv.2
    ⟨fun x => (hasDerivAt_rayPrimitive hc₄ hvb.continuous gb x₀ x).differentiableAt, ?_⟩
  rw [show deriv (rayPrimitive c₄ vb gb x₀) = (fun x => rayPrimitiveSlope c₄ (vb x)) from
    funext (fun x => (hasDerivAt_rayPrimitive hc₄ hvb.continuous gb x₀ x).deriv)]
  exact (contDiff_rayPrimitiveSlope hc₄).comp hvb

/-- The primitive is bounded in absolute value on each compact radial interval. -/
theorem exists_abs_rayPrimitive_le {c₄ : ℝ} {vb : ℝ → ℝ} (hc₄ : 0 < c₄)
    (hvb : Continuous vb) (gb : ℝ → ℝ) (x₀ a b : ℝ) :
    ∃ M : ℝ, ∀ x ∈ Icc a b, |rayPrimitive c₄ vb gb x₀ x| ≤ M := by
  have hF : Continuous (rayPrimitive c₄ vb gb x₀) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hasDerivAt_rayPrimitive hc₄ hvb gb x₀ x).continuousAt
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hF.abs.continuousOn
  exact ⟨M, fun x hx => hM (mem_image_of_mem _ hx)⟩

/-- On an overlap interval where the cutoff is fully on and the radial speed
is within `C * α` of one, integrating the derivative defect from the matching
point gives a uniform quadratic bound. -/
theorem abs_rayPrimitive_sub_radial_le {c₄ a b x₀ C α : ℝ} {vb gb : ℝ → ℝ}
    (hc₄ : 0 < c₄) (hvb : Continuous vb) (hx₀ : x₀ ∈ Icc a b)
    (hgb : ∀ x ∈ Icc a b, HasDerivAt gb (vb x) x)
    (hcut : ∀ x ∈ Icc a b, c₄ ≤ vb x) (hhalf : ∀ x ∈ Icc a b, 1 / 2 ≤ vb x)
    (hclose : ∀ x ∈ Icc a b, |1 - vb x| ≤ C * α) :
    ∀ x ∈ Icc a b, |rayPrimitive c₄ vb gb x₀ x - 2 * (x - gb x)| ≤
      (2 * C ^ 2 * α ^ 2) * (b - a) := by
  intro x hx
  have hseg := uIcc_subset_Icc hx₀ hx
  have hcont : Continuous (fun y => rayPrimitiveSlope c₄ (vb y) - 2 * (1 - vb y)) :=
    ((contDiff_rayPrimitiveSlope hc₄).continuous.comp hvb).sub
      (continuous_const.mul (continuous_const.sub hvb))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y => rayPrimitive c₄ vb gb x₀ y - 2 * (y - gb y))
    (a := x₀) (b := x)
    (fun y hy => (hasDerivAt_rayPrimitive hc₄ hvb gb x₀ y).sub
      (((hasDerivAt_id' y).sub (hgb y (hseg hy))).const_mul 2))
    (hcont.intervalIntegrable x₀ x)
  rw [rayPrimitive_match, sub_self, sub_zero] at hFTC
  rw [← hFTC, ← Real.norm_eq_abs]
  have hdist : |x - x₀| ≤ b - a := abs_le.2
    ⟨by linarith only [hx.1, hx₀.2], by linarith only [hx.2, hx₀.1]⟩
  calc
    _ ≤ (2 * C ^ 2 * α ^ 2) * |x - x₀| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro y hy
      have hy' := hseg (uIoc_subset_uIcc hy)
      rw [Real.norm_eq_abs, rayPrimitiveSlope_eq_div hc₄ (hcut y hy')]
      exact abs_core_primitive_defect_le (hhalf y hy') (hclose y hy')
    _ ≤ _ := mul_le_mul_of_nonneg_left hdist (by positivity)

/-- At low radial speeds the perturbed radial rate is at least `n₀ / 2`,
using the bound on the control and the small choice of cutoff speed. -/
theorem ray_core_radial_rate_ge_of_le_cutoff {n₀ n v C₀ vb c₄ e : ℝ}
    (hn : n₀ ≤ n) (hv : |v| ≤ C₀) (hvb : 0 ≤ vb) (hcut : vb ≤ c₄)
    (hsmall : C₀ * c₄ ≤ n₀ / 8) (he : |e| ≤ n₀ / 4) :
    n₀ / 2 ≤ n - v * vb + e := by
  have hprod : v * vb ≤ n₀ / 8 :=
    (mul_le_mul ((le_abs_self v).trans hv) hcut hvb
      ((abs_nonneg v).trans hv)).trans hsmall
  have hnonneg := (abs_nonneg e).trans he
  linarith only [hn, hprod, (abs_le.mp he).1, hnonneg]

/-- In the full-slope region, the chain rule and the perturbed radial
equation give the exact corrected time derivative. -/
theorem hasDerivAt_rayPrimitive_along_ray {c₄ : ℝ} {vb ξ : ℝ → ℝ}
    {s dξ n v e : ℝ} (hc₄ : 0 < c₄) (hvb : Continuous vb)
    (gb : ℝ → ℝ) (x₀ : ℝ) (hξ : HasDerivAt ξ dξ s)
    (hcut : c₄ ≤ vb (ξ s))
    (hrate : (1 - vb (ξ s) ^ 2) * dξ = n - v * vb (ξ s) + e) :
    HasDerivAt (fun t => rayPrimitive c₄ vb gb x₀ (ξ t))
      ((n + e) / vb (ξ s) - v) s := by
  have h := (hasDerivAt_rayPrimitive hc₄ hvb gb x₀ (ξ s)).comp s hξ
  rw [rayPrimitiveSlope_eq_div hc₄ hcut, div_mul_eq_mul_div, hrate] at h
  have hderiv : (n - v * vb (ξ s) + e) / vb (ξ s) = (n + e) / vb (ξ s) - v := by
    field_simp [(hc₄.trans_le hcut).ne']
    ring
  simpa only [Function.comp_def, hderiv] using h

/-- On the positively oriented nonescape core, the corrected time derivative
is at least `n₀ / 2` when the radial rate error is at most `n₀ / 2`. -/
theorem rayPrimitive_signed_rate_ge {c₄ : ℝ} {vb ξ : ℝ → ℝ}
    {s dξ n n₀ v e : ℝ} (hc₄ : 0 < c₄) (hvb : Continuous vb)
    (gb : ℝ → ℝ) (x₀ : ℝ) (hξ : HasDerivAt ξ dξ s)
    (hcut : c₄ ≤ vb (ξ s)) (hunit : vb (ξ s) ≤ 1)
    (hrate : (1 - vb (ξ s) ^ 2) * dξ = n - v * vb (ξ s) + e)
    (hn : n₀ ≤ n) (he : |e| ≤ n₀ / 2) :
    n₀ / 2 ≤ deriv (fun t => rayPrimitive c₄ vb gb x₀ (ξ t)) s + v := by
  rw [(hasDerivAt_rayPrimitive_along_ray hc₄ hvb gb x₀ hξ hcut hrate).deriv,
    sub_add_cancel]
  apply (le_div_iff₀ (hc₄.trans_le hcut)).2
  have hprod : n₀ / 2 * vb (ξ s) ≤ n₀ / 2 :=
    mul_le_of_le_one_right ((abs_nonneg e).trans he) hunit
  linarith only [hn, (abs_le.mp he).1, hprod]

end NLW
