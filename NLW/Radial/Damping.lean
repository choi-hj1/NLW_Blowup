module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Damping with a variable time

An exponential integrating factor gives endpoint bounds for a scalar
differential inequality with damping coefficient `deriv r`.
-/

public section

open Set

namespace NLW

/-- A one-sided differential inequality gives exponential comparison with the
constant level `M`. The integrating factor is normalized to equal one at `b`. -/
theorem sub_le_mul_exp_of_damping {a b D M : ℝ} {r y : ℝ → ℝ}
    (hab : a < b) (hD : 0 < D)
    (hr : ContinuousOn r (Icc a b)) (hy : ContinuousOn y (Icc a b))
    (hrd : DifferentiableOn ℝ r (Ioo a b)) (hyd : DifferentiableOn ℝ y (Ioo a b))
    (h : ∀ t ∈ Ioo a b, D * deriv y t + deriv r t * y t ≤ deriv r t * M) :
    y b - M ≤ (y a - M) * Real.exp ((r a - r b) / D) := by
  let weight (t : ℝ) := Real.exp ((r t - r b) / D)
  let weighted (t : ℝ) := (y t - M) * weight t
  let slope (t : ℝ) :=
    ((D * deriv y t + deriv r t * y t - deriv r t * M) / D) * weight t
  have hweight : ContinuousOn weight (Icc a b) :=
    Real.continuous_exp.comp_continuousOn ((hr.sub continuousOn_const).div_const D)
  have hweighted : ContinuousOn weighted (Icc a b) :=
    (hy.sub continuousOn_const).mul hweight
  have hderiv (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt weighted (slope t) t := by
    have hnhds := isOpen_Ioo.mem_nhds ht
    have dr := (hrd.differentiableAt hnhds).hasDerivAt
    have dy := (hyd.differentiableAt hnhds).hasDerivAt
    have dw := ((dr.sub_const (r b)).div_const D).exp
    convert (dy.sub_const M).mul dw using 1
    dsimp [slope, weight]
    field_simp [hD.ne']
    ring
  have hanti : AntitoneOn weighted (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := slope)
      (convex_Icc a b) hweighted ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t ht).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h t ht)) hD.le)
        (Real.exp_pos _).le
  simpa only [weighted, weight, sub_self, zero_div, Real.exp_zero, mul_one] using
    hanti ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le

/-- If the absolute forcing is at most `deriv r t * M`, the endpoint amplitude
is bounded by the exponentially weighted initial amplitude plus `M`.
The one-sided comparison applies to both `y` and `-y`. -/
theorem abs_le_mul_exp_add_of_damping {a b D M : ℝ} {r y : ℝ → ℝ}
    (hab : a < b) (hD : 0 < D) (hM : 0 ≤ M)
    (hr : ContinuousOn r (Icc a b)) (hy : ContinuousOn y (Icc a b))
    (hrd : DifferentiableOn ℝ r (Ioo a b)) (hyd : DifferentiableOn ℝ y (Ioo a b))
    (h : ∀ t ∈ Ioo a b, |D * deriv y t + deriv r t * y t| ≤ deriv r t * M) :
    |y b| ≤ |y a| * Real.exp ((r a - r b) / D) + M := by
  have hupper := sub_le_mul_exp_of_damping hab hD hr hy hrd hyd
    (fun t ht => (le_abs_self _).trans (h t ht))
  have hlower := sub_le_mul_exp_of_damping hab hD hr hy.neg hrd hyd.neg (y := -y)
    (by
      intro t ht
      rw [deriv.neg, Pi.neg_apply, mul_neg, mul_neg, ← neg_add]
      exact (neg_le_abs _).trans (h t ht))
  rw [Pi.neg_apply, Pi.neg_apply] at hlower
  have hcompare : |y b| - M ≤ (|y a| - M) * Real.exp ((r a - r b) / D) := by
    rcases le_total 0 (y b) with hb | hb
    · rw [abs_of_nonneg hb]
      exact hupper.trans (mul_le_mul_of_nonneg_right
        (sub_le_sub_right (le_abs_self _) _) (Real.exp_pos _).le)
    · rw [abs_of_nonpos hb]
      exact hlower.trans (mul_le_mul_of_nonneg_right
        (sub_le_sub_right (neg_le_abs _) _) (Real.exp_pos _).le)
  have hrelax := mul_le_mul_of_nonneg_right (sub_le_self |y a| hM)
    (Real.exp_pos ((r a - r b) / D)).le
  exact sub_le_iff_le_add.mp (hcompare.trans hrelax)

end NLW
