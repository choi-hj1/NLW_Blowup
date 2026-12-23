module

public import NLW.Statement
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Integral

/-! A compactly supported radial window and its normalization for Lebesgue volume. -/

@[expose] public section

namespace NLW

open MeasureTheory

/-- The radial tent with height one and radius one. -/
noncomputable def windowTent (x : Space) : ℝ :=
  max (1 - ‖x‖) 0

/-- The radial tent is 1-Lipschitz. -/
theorem windowTent_lipschitz : LipschitzWith 1 windowTent := by
  have h : LipschitzWith 1 (fun x : Space => 1 - ‖x‖) := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
    have hdist : (1 - ‖x‖) - (1 - ‖y‖) = ‖y‖ - ‖x‖ := by abel
    rw [Real.dist_eq, hdist, NNReal.coe_one, one_mul, dist_eq_norm]
    exact (abs_sub_comm ‖y‖ ‖x‖).le.trans (abs_norm_sub_norm_le x y)
  exact h.max_const 0

/-- The tent vanishes at and beyond radius one. -/
theorem windowTent_eq_zero_of_one_le_norm {x : Space} (hx : 1 ≤ ‖x‖) :
    windowTent x = 0 :=
  max_eq_right (sub_nonpos.mpr hx)

private theorem tsupport_subset_unitClosedBall {f : Space → ℝ}
    (h : ∀ x, 1 ≤ ‖x‖ → f x = 0) :
    tsupport f ⊆ Metric.closedBall (0 : Space) 1 := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (lt_of_not_ge (fun hnorm => hx (h x hnorm))).le

private theorem hasCompactSupport_of_tsupport_subset_unitClosedBall {f : Space → ℝ}
    (h : tsupport f ⊆ Metric.closedBall (0 : Space) 1) : HasCompactSupport f :=
  (isCompact_closedBall (0 : Space) 1).of_isClosed_subset isClosed_closure h

/-- The square of the tent is integrable for Lebesgue volume. -/
theorem windowTent_sq_integrable : Integrable (fun x => windowTent x ^ 2) := by
  refine (windowTent_lipschitz.continuous.pow 2).integrable_of_hasCompactSupport ?_
  apply hasCompactSupport_of_tsupport_subset_unitClosedBall
  exact tsupport_subset_unitClosedBall fun x hx => by
    change windowTent x ^ 2 = 0
    rw [windowTent_eq_zero_of_one_le_norm hx, zero_pow (by decide : 2 ≠ 0)]

/-- The integral of the squared tent is positive, since the tent is continuous and
takes value one at the origin. -/
theorem windowTent_sq_integral_pos : 0 < ∫ x, windowTent x ^ 2 := by
  refine integral_pos_of_integrable_nonneg_ne_zero (x := (0 : Space))
    (windowTent_lipschitz.continuous.pow 2) windowTent_sq_integrable (fun x => sq_nonneg _) ?_
  simp [windowTent]

/-- The Lebesgue `L²` norm of the radial tent, computed by integrating its square. -/
noncomputable def windowTentL2Norm : ℝ :=
  Real.sqrt (∫ x, windowTent x ^ 2)

/-- The radial tent has strictly positive `L²` norm. -/
theorem windowTentL2Norm_pos : 0 < windowTentL2Norm :=
  Real.sqrt_pos.2 windowTent_sq_integral_pos

/-- The concrete window obtained by dividing the radial tent by its `L²` norm. -/
noncomputable def windowChoice (x : Space) : ℝ :=
  windowTent x / windowTentL2Norm

/-- The normalized window is even. -/
theorem windowChoice_even : Function.Even windowChoice := by
  intro x
  simp only [windowChoice, windowTent, norm_neg]

/-- The normalized window is nonnegative. -/
theorem windowChoice_nonneg (x : Space) : 0 ≤ windowChoice x :=
  div_nonneg (le_max_right _ _) windowTentL2Norm_pos.le

/-- The reciprocal of the tent norm is a global Lipschitz bound for the window. -/
theorem windowChoice_lipschitz :
    LipschitzWith ‖windowTentL2Norm⁻¹‖₊ windowChoice := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
  calc
    dist (windowChoice x) (windowChoice y) =
        dist (windowTent x) (windowTent y) * |windowTentL2Norm⁻¹| := by
      simp only [Real.dist_eq, windowChoice, div_eq_mul_inv, ← sub_mul, abs_mul]
    _ ≤ dist x y * |windowTentL2Norm⁻¹| :=
      mul_le_mul_of_nonneg_right (by simpa only [NNReal.coe_one, one_mul] using
        windowTent_lipschitz.dist_le_mul x y) (abs_nonneg _)
    _ = (‖windowTentL2Norm⁻¹‖₊ : ℝ) * dist x y := by
      rw [coe_nnNorm, Real.norm_eq_abs, mul_comm]

/-- The normalized window vanishes at and beyond radius one. -/
theorem windowChoice_eq_zero_of_one_le_norm {x : Space} (hx : 1 ≤ ‖x‖) :
    windowChoice x = 0 := by
  rw [windowChoice, windowTent_eq_zero_of_one_le_norm hx, zero_div]

/-- The topological support of the window is contained in the closed unit ball. -/
theorem windowChoice_tsupport_subset_closedBall :
    tsupport windowChoice ⊆ Metric.closedBall (0 : Space) 1 :=
  tsupport_subset_unitClosedBall fun _ hx => windowChoice_eq_zero_of_one_le_norm hx

/-- The normalized window has compact support. -/
theorem windowChoice_hasCompactSupport : HasCompactSupport windowChoice :=
  hasCompactSupport_of_tsupport_subset_unitClosedBall windowChoice_tsupport_subset_closedBall

/-- The normalized window has integrable square. -/
theorem windowChoice_sq_integrable : Integrable (fun x => windowChoice x ^ 2) := by
  refine (windowChoice_lipschitz.continuous.pow 2).integrable_of_hasCompactSupport ?_
  simpa only [pow_two, Pi.mul_apply] using
    (windowChoice_hasCompactSupport.mul_right : HasCompactSupport (windowChoice * windowChoice))

/-- The squared window has total integral one for Lebesgue volume. -/
theorem windowChoice_sq_integral : (∫ x, windowChoice x ^ 2) = 1 := by
  simp_rw [windowChoice, div_pow]
  rw [integral_div, windowTentL2Norm, Real.sq_sqrt windowTent_sq_integral_pos.le,
    div_self windowTent_sq_integral_pos.ne']

/-- Every spatial translate of the window has squared integral one. -/
theorem windowChoice_translate_sq_integral (a : Space) :
    (∫ x, windowChoice (x - a) ^ 2) = 1 :=
  (integral_sub_right_eq_self (fun x => windowChoice x ^ 2) a).trans windowChoice_sq_integral

end NLW

end
