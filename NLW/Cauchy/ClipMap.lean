module

public import NLW.Cauchy.Clip
public import NLW.Statement
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Clipped powers and exponential weights on bounded continuous spacetime fields -/

public section

open scoped BoundedContinuousFunction

namespace NLW

/-- Apply the clipped natural power pointwise to a bounded continuous spacetime field. -/
noncomputable def clipPowerMap (p : ℕ) (R : ℝ) (hR : 0 ≤ R)
    (f : (ℝ × Space) →ᵇ ℝ) : (ℝ × Space) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => clipPower p R (f z))
    ((continuous_clipPower p R).comp f.continuous) (R ^ p) fun z => by
      simpa only [Real.norm_eq_abs] using abs_clipPower_le p hR (f z)

/-- Evaluation of the pointwise clipped power. -/
@[simp] theorem clipPowerMap_apply (p : ℕ) (R : ℝ) (hR : 0 ≤ R)
    (f : (ℝ × Space) →ᵇ ℝ) (z : ℝ × Space) :
    clipPowerMap p R hR f z = clipPower p R (f z) := by
  simp only [clipPowerMap, BoundedContinuousFunction.coe_ofNormedAddCommGroup]

/-- The clipped power field has supremum norm at most `R ^ p`. -/
theorem norm_clipPowerMap_le (p : ℕ) (R : ℝ) (hR : 0 ≤ R) (f : (ℝ × Space) →ᵇ ℝ) :
    ‖clipPowerMap p R hR f‖ ≤ R ^ p := by
  refine (BoundedContinuousFunction.norm_le (pow_nonneg hR p)).2 fun z => ?_
  simpa only [clipPowerMap_apply, Real.norm_eq_abs] using abs_clipPower_le p hR (f z)

/-- The exponential time multiplier with time clamped by `max 0 (min b t)`. -/
noncomputable def expClamp (b c : ℝ) : (ℝ × Space) →ᵇ ℝ := by
  refine BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => Real.exp (c * max 0 (min b z.1)))
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.max (continuous_const.min continuous_fst))))
    (Real.exp (|c| * max 0 b)) fun z => ?_
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr <|
    mul_le_mul (le_abs_self c) (max_le_max le_rfl (min_le_left b z.1))
      (le_max_left _ _) (abs_nonneg c)

/-- Evaluation of the exponential multiplier at any spacetime point. -/
@[simp] theorem expClamp_apply (b c : ℝ) (z : ℝ × Space) :
    expClamp b c z = Real.exp (c * max 0 (min b z.1)) := by
  simp only [expClamp, BoundedContinuousFunction.coe_ofNormedAddCommGroup]

/-- On the closed time interval `[0, b]`, the multiplier is the ordinary exponential weight. -/
@[simp high] theorem expClamp_apply_of_mem_Icc {b : ℝ} (c : ℝ) {z : ℝ × Space}
    (ht : z.1 ∈ Set.Icc 0 b) : expClamp b c z = Real.exp (c * z.1) := by
  rw [expClamp_apply, min_eq_right ht.2, max_eq_right ht.1]

/-- Exponential time multipliers at opposite rates multiply to one. -/
@[simp] theorem expClamp_mul_neg (b c : ℝ) : expClamp b c * expClamp b (-c) = 1 := by
  apply BoundedContinuousFunction.ext
  intro z
  simp only [mul_apply, one_apply, expClamp_apply, ← Real.exp_add,
    neg_mul, add_neg_cancel, Real.exp_zero]

/-- Multiplying by the negative rate and then the positive rate recovers the field. -/
@[simp] theorem expClamp_mul_expClamp_neg_mul (b c : ℝ) (f : (ℝ × Space) →ᵇ ℝ) :
    expClamp b c * (expClamp b (-c) * f) = f := by
  rw [← mul_assoc, expClamp_mul_neg, one_mul]

/-- Multiplying by the positive rate and then the negative rate recovers the field. -/
@[simp] theorem expClamp_neg_mul_expClamp_mul (b c : ℝ) (f : (ℝ × Space) →ᵇ ℝ) :
    expClamp b (-c) * (expClamp b c * f) = f := by
  rw [← mul_assoc, mul_comm (expClamp b (-c)), expClamp_mul_neg, one_mul]

end NLW
