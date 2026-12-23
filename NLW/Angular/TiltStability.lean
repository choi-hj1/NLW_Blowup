module

public import NLW.Angular.Mean

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Stability of the averaged tilt in Section 3.3 -/

public section

open MeasureTheory Set
open scoped Interval

namespace NLW

private theorem angular_period_nonneg : 0 ≤ 2 * Real.pi :=
  mul_nonneg zero_le_two Real.pi_pos.le

private theorem continuous_angular_slice_integral {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun x => ∫ t in (0 : ℝ)..(2 * Real.pi), f (x, t)) := by
  simpa only [intervalIntegral.integral_of_le angular_period_nonneg,
    integral_Icc_eq_integral_Ioc] using
    continuous_parametric_integral_of_continuous (μ := volume) (f := fun x t => f (x, t))
      hf (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))

/-- The angular mean preserves pointwise order between continuous functions. -/
theorem angularMean_mono {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ θ, f θ ≤ g θ) : angularMean f ≤ angularMean g := by
  unfold angularMean
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  refine intervalIntegral.integral_mono angular_period_nonneg
    ((continuous_angular_slice_integral hf).intervalIntegrable _ _)
    ((continuous_angular_slice_integral hg).intervalIntegrable _ _) (fun x => ?_)
  exact intervalIntegral.integral_mono angular_period_nonneg
    ((hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    ((hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    (fun t => hfg (x, t))

/-- The absolute value of the angular mean is bounded by the mean absolute value. -/
theorem abs_angularMean_le {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    |angularMean f| ≤ angularMean (fun θ => |f θ|) := by
  have hneg : angularMean (fun θ => -f θ) ≤ angularMean (fun θ => |f θ|) :=
    angularMean_mono hf.neg hf.abs (fun θ => neg_le_abs (f θ))
  have hmean_neg : angularMean (fun θ => -f θ) = -angularMean f := by
    simpa only [neg_one_mul] using angularMean_const_mul (-1) f
  rw [hmean_neg] at hneg
  exact abs_le.mpr ⟨neg_le.mp hneg, angularMean_mono hf hf.abs (fun θ => le_abs_self (f θ))⟩

/-- Replacing the tilt by a constant within `δ` changes the averaged product by at most
`δ` times the bound `M` for the mean absolute value of `U1`. -/
theorem abs_angularMean_mul_sub_const_mul_le
    {E U1 : ℝ × ℝ → ℝ} {c δ M : ℝ} (hE : Continuous E) (hU1 : Continuous U1)
    (hE_close : ∀ θ, |E θ - c| ≤ δ) (hU1_bound : angularMean (fun θ => |U1 θ|) ≤ M) :
    |angularMean (fun θ => E θ * U1 θ) - c * angularMean U1| ≤ δ * M := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hE_close (0, 0))
  have hdiff : Continuous (fun θ => (E θ - c) * U1 θ) :=
    (hE.sub continuous_const).mul hU1
  have hmean_diff : angularMean (fun θ => (E θ - c) * U1 θ) =
      angularMean (fun θ => E θ * U1 θ) - c * angularMean U1 := by
    simp only [sub_mul]
    rw [angularMean_sub (f := fun θ => E θ * U1 θ) (g := fun θ => c * U1 θ)
      (hE.mul hU1) (continuous_const.mul hU1), angularMean_const_mul]
  rw [← hmean_diff]
  calc
    _ ≤ angularMean (fun θ => |(E θ - c) * U1 θ|) := abs_angularMean_le hdiff
    _ ≤ angularMean (fun θ => δ * |U1 θ|) := by
      apply angularMean_mono hdiff.abs (continuous_const.mul hU1.abs)
      intro θ
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hE_close θ) (abs_nonneg (U1 θ))
    _ = δ * angularMean (fun θ => |U1 θ|) := angularMean_const_mul _ _
    _ ≤ δ * M := mul_le_mul_of_nonneg_left hU1_bound hδ

/-- If the mean of `U1` lies within `1/2` of `-1`, an averaged residual bound
controls the distance from the constant tilt `c` to the target value `y`. -/
theorem abs_sub_le_of_angularMean_tilt_residual
    {E U1 : ℝ × ℝ → ℝ} {c δ M y η : ℝ} (hE : Continuous E) (hU1 : Continuous U1)
    (hE_close : ∀ θ, |E θ - c| ≤ δ) (hU1_bound : angularMean (fun θ => |U1 θ|) ≤ M)
    (hmean : |angularMean U1 + 1| ≤ 1 / 2)
    (hres : |angularMean (fun θ => E θ * U1 θ) + y| ≤ η) :
    |c - y| ≤ 2 * (η + δ * M + |y| * |angularMean U1 + 1|) := by
  have hreplace := abs_angularMean_mul_sub_const_mul_le hE hU1 hE_close hU1_bound
  let m := angularMean U1
  let p := angularMean (fun θ => E θ * U1 θ)
  change |m + 1| ≤ 1 / 2 at hmean
  change |p + y| ≤ η at hres
  change |p - c * m| ≤ δ * M at hreplace
  have hm : 1 / 2 ≤ |m| := by
    linarith only [(abs_le.mp hmean).2, neg_le_abs m]
  have hweighted : |c - y| * |m| ≤ η + δ * M + |y| * |m + 1| := by
    calc
      |c - y| * |m| = |(c - y) * m| := (abs_mul _ _).symm
      _ = |(p + y) - (p - c * m) - y * (m + 1)| := by congr 1; ring
      _ ≤ |(p + y) - (p - c * m)| + |y * (m + 1)| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le ((p + y) - (p - c * m)) (-(y * (m + 1)))
      _ ≤ η + δ * M + |y| * |m + 1| := by
        rw [abs_mul]
        have htriangle : |(p + y) - (p - c * m)| ≤ |p + y| + |p - c * m| := by
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (p + y) (-(p - c * m))
        exact add_le_add (htriangle.trans (add_le_add hres hreplace)) le_rfl
  have hhalf := (mul_le_mul_of_nonneg_left hm (abs_nonneg (c - y))).trans hweighted
  change |c - y| ≤ 2 * (η + δ * M + |y| * |m + 1|)
  linarith only [hhalf]

end NLW
