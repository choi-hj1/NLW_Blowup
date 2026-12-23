module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The displacement primitive for the incoming Burgers characteristics -/

public section

open scoped ContDiff

namespace NLW

/-- The closed form of the scaled displacement primitive, normalized at `κ = 1`. -/
@[expose] noncomputable def burgIntegral (b κ : ℝ) : ℝ :=
  b + 2 + 2 / b - (b * κ ^ 2 + 2 * κ + 2 / b) * Real.exp (-b * (κ - 1))

/-- The displacement primitive vanishes at the normalization point. -/
@[simp] theorem burgIntegral_one (b : ℝ) : burgIntegral b 1 = 0 := by
  simp only [burgIntegral, one_pow, mul_one, sub_self, mul_zero, Real.exp_zero]

/-- For positive damping, the derivative is the scaled Burgers displacement integrand. -/
theorem hasDerivAt_burgIntegral {b : ℝ} (hb : 0 < b) (κ : ℝ) :
    HasDerivAt (burgIntegral b) (b ^ 2 * κ ^ 2 * Real.exp (-b * (κ - 1))) κ := by
  have hid := hasDerivAt_id' κ
  have hpoly := (((hid.fun_pow 2).const_mul b).fun_add (hid.const_mul 2)).add_const (2 / b)
  have hexp := ((hid.sub_const 1).const_mul (-b)).exp
  refine ((hpoly.fun_mul hexp).const_sub (b + 2 + 2 / b)).congr_deriv ?_
  field_simp [hb.ne']
  ring

/-- For every fixed damping parameter, the primitive is smooth on the whole real line. -/
theorem contDiff_burgIntegral (b : ℝ) : ContDiff ℝ ∞ (burgIntegral b) := by
  have hpoly : ContDiff ℝ ∞ (fun κ : ℝ => b * κ ^ 2 + 2 * κ + 2 / b) :=
    ((contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul contDiff_id)).add
      contDiff_const
  have hexp : ContDiff ℝ ∞ (fun κ : ℝ => Real.exp (-b * (κ - 1))) :=
    (contDiff_const.mul (contDiff_id.sub contDiff_const)).exp
  exact contDiff_const.sub (hpoly.mul hexp)

/-- The primitive is continuous at every value of the characteristic coordinate. -/
theorem continuous_burgIntegral (b : ℝ) : Continuous (burgIntegral b) :=
  (contDiff_burgIntegral b).continuous

/-- For positive damping, the primitive is monotone on the whole real line. -/
theorem monotone_burgIntegral {b : ℝ} (hb : 0 < b) : Monotone (burgIntegral b) :=
  monotone_of_hasDerivAt_nonneg (hasDerivAt_burgIntegral hb) fun κ =>
    mul_nonneg (mul_nonneg (sq_nonneg b) (sq_nonneg κ)) (Real.exp_pos _).le

/-- For positive damping, the primitive is monotone on the half-line starting at one. -/
theorem monotoneOn_burgIntegral {b : ℝ} (hb : 0 < b) :
    MonotoneOn (burgIntegral b) (Set.Ici 1) :=
  (monotone_burgIntegral hb).monotoneOn _

/-- The primitive is nonnegative at and beyond its normalization point. -/
theorem burgIntegral_nonneg {b κ : ℝ} (hb : 0 < b) (hκ : 1 ≤ κ) : 0 ≤ burgIntegral b κ := by
  rw [← burgIntegral_one b]
  exact monotone_burgIntegral hb hκ

/-- On the half-line the primitive is bounded above by the total displacement factor. -/
theorem burgIntegral_le {b κ : ℝ} (hb : 0 < b) (hκ : 1 ≤ κ) :
    burgIntegral b κ ≤ b + 2 + 2 / b := by
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ
  unfold burgIntegral
  apply sub_le_self
  positivity

end NLW
