module

public import NLW.Radial.JoinedLinearDefsAverage
public import NLW.Radial.HyperbolicBallCover
public import NLW.Radial.BallEllipticFrameField
public import NLW.Radial.BallEllipticMeasure

import all NLW.Radial.HyperbolicBallCover
import all NLW.Radial.JoinedLinearDefsKernel
import NLW.Radial.HyperbolicWeightedRegularization
import NLW.Scalar.SmoothRamp
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The kernel of the average over small hyperbolic balls

Lemma B.1(iv) (the averages on the ball). For `τ ≠ 0` the average over the hyperbolic ball of radius
`arsinh |τ|` has a kernel with respect to the hyperbolic volume which is a function of the
hyperbolic cosine of the distance. The kernel is symmetric and vanishes for `sinh d ≥ |τ|`. -/

public section

open MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace

namespace NLW

/-- The hyperbolic cosine of the distance of two points of the hyperboloid chart. -/
@[expose] noncomputable def smallCosh (x y : Space) : ℝ :=
  joinedHyperboloidTime x * joinedHyperboloidTime y - ⟪x, y⟫_ℝ

theorem time_boost_eq_smallCosh (x y : Space) :
    joinedHyperboloidTime (joinedHyperboloidBoost x y) = smallCosh x y := boost_time x y

theorem smallCosh_comm (x y : Space) : smallCosh x y = smallCosh y x := by
  rw [smallCosh, smallCosh, mul_comm, real_inner_comm]

theorem smallCosh_sq (x y : Space) : smallCosh x y ^ 2 = 1 + ‖joinedHyperboloidBoost x y‖ ^ 2 := by
  rw [← time_boost_eq_smallCosh, coverTime_sq]

theorem one_le_smallCosh (x y : Space) : 1 ≤ smallCosh x y := by
  rw [← time_boost_eq_smallCosh]
  exact Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))

/-- The normalization of the radial density. -/
noncomputable def smallBoostMass : ℝ := ∫ w : Space, Real.smoothTransition (2 * (1 - ‖w‖ ^ 2))

theorem smallBoostMass_pos : 0 < smallBoostMass := integral_bump_pos

/-- The profile of the kernel of the average of width `τ`, as a function of `cosh d`. -/
@[expose] noncomputable def smallBoostProfile (τ c : ℝ) : ℝ :=
  |(τ ^ 3)⁻¹| * smallBoostMass⁻¹ * (Real.smoothTransition (2 * (1 - (c ^ 2 - 1) / τ ^ 2)) * c)

/-- The kernel of the average over hyperbolic balls, relative to the hyperbolic volume. -/
@[expose] noncomputable def smallBoostKernel (τ : ℝ) (x y : Space) : ℝ :=
  smallBoostProfile τ (smallCosh x y)

theorem smallBoostKernel_comm (τ : ℝ) (x y : Space) :
    smallBoostKernel τ x y = smallBoostKernel τ y x := by
  rw [smallBoostKernel, smallCosh_comm, smallBoostKernel]

theorem smallBoostKernel_nonneg (τ : ℝ) (x y : Space) : 0 ≤ smallBoostKernel τ x y :=
  mul_nonneg (mul_nonneg (abs_nonneg _) (inv_pos.2 smallBoostMass_pos).le)
    (mul_nonneg (Real.smoothTransition.nonneg _) (zero_le_one.trans (one_le_smallCosh x y)))

/-- For `τ ≠ 0` the kernel vanishes for `sinh d ≥ |τ|`. -/
theorem smallBoostKernel_eq_zero {τ : ℝ} (hτ : τ ≠ 0) {x y : Space}
    (h : |τ| ≤ ‖joinedHyperboloidBoost x y‖) : smallBoostKernel τ x y = 0 := by
  have h₁ : τ ^ 2 ≤ smallCosh x y ^ 2 - 1 := by
    rw [smallCosh_sq, add_sub_cancel_left, ← sq_abs τ]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have h₂ : 1 ≤ (smallCosh x y ^ 2 - 1) / τ ^ 2 := (one_le_div (by positivity)).2 h₁
  rw [smallBoostKernel, smallBoostProfile, Real.smoothTransition.zero_of_nonpos (by linarith),
    zero_mul, mul_zero]

theorem contDiff_smallTime : ContDiff ℝ ∞ joinedHyperboloidTime := by
  have h : ContDiff ℝ ∞ fun x : Space => 1 + ‖x‖ ^ 2 := contDiff_const.add (contDiff_norm_sq ℝ)
  exact h.sqrt fun x => by positivity

theorem contDiff_smallCosh : ContDiff ℝ ∞ fun p : Space × Space => smallCosh p.1 p.2 :=
  ((contDiff_smallTime.comp contDiff_fst).mul (contDiff_smallTime.comp contDiff_snd)).sub
    (contDiff_fst.inner ℝ contDiff_snd)

theorem contDiff_smallBoostProfile (τ : ℝ) : ContDiff ℝ ∞ (smallBoostProfile τ) :=
  contDiff_const.mul ((Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub
    (((contDiff_id.pow 2).sub contDiff_const).div_const _)))).mul contDiff_id)

theorem contDiff_smallBoostKernel (τ : ℝ) :
    ContDiff ℝ ∞ fun p : Space × Space => smallBoostKernel τ p.1 p.2 :=
  (contDiff_smallBoostProfile τ).comp contDiff_smallCosh

/-- Lemma B.1(iv): for `τ ≠ 0` the average over small hyperbolic balls is the integral operator with
the kernel `smallBoostKernel`. -/
theorem integral_smallBoost {τ : ℝ} (hτ : τ ≠ 0) (ψ : Space → ℝ) (x : Space) :
    ∫ w : closedBall (0 : Space) 1, ψ (joinedHyperboloidBoost (τ • (w : Space)) (-x))
        ∂joinedLinearKernel =
      ∫ y, smallBoostKernel τ x y * ψ y ∂hyperbolicChartVolume := by
  let G : Space → ℝ := fun y => smallBoostProfile τ (joinedHyperboloidTime y) *
    ψ (joinedHyperboloidBoost y (-x))
  have hT : Measurable fun y => ENNReal.ofReal (joinedHyperboloidTime y)⁻¹ :=
    contDiff_smallTime.continuous.measurable.inv.ennreal_ofReal
  have h₁ : ∫ y, G y ∂hyperbolicChartVolume = ∫ y, smallBoostKernel τ x y * ψ y
      ∂hyperbolicChartVolume := by
    rw [← integral_hyperbolicChartBoost x G]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    change smallBoostProfile τ (joinedHyperboloidTime (joinedHyperboloidBoost y x)) *
      ψ (joinedHyperboloidBoost (joinedHyperboloidBoost y x) (-x)) = _
    rw [joinedHyperboloidBoost_neg_inverse, time_boost_eq_smallCosh, smallCosh_comm]
    rfl
  rw [← h₁, integral_joinedLinearKernel fun w => ψ (joinedHyperboloidBoost (τ • w) (-x)),
    hyperbolicChartVolume, integral_withDensity_eq_integral_toReal_smul hT
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  let F : Space → ℝ := fun y => joinedLinearDensity (τ⁻¹ • y) * ψ (joinedHyperboloidBoost y (-x))
  have h₂ := Measure.integral_comp_smul (volume : Measure Space) F τ
  rw [finrank_euclideanSpace_fin, smul_eq_mul, ← integral_const_mul] at h₂
  refine Eq.trans ?_ (h₂.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)))
  · refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [F, inv_smul_smul₀ hτ]
  · have hy := coverTime_pos y
    have h₃ : joinedLinearDensity (τ⁻¹ • y) = smallBoostMass⁻¹ *
        Real.smoothTransition (2 * (1 - (joinedHyperboloidTime y ^ 2 - 1) / τ ^ 2)) := by
      rw [coverTime_sq, add_sub_cancel_left, joinedLinearDensity, norm_smul, mul_pow, norm_inv,
        Real.norm_eq_abs, inv_pow, sq_abs, div_eq_inv_mul, div_eq_inv_mul (‖y‖ ^ 2)]
      rfl
    dsimp only [F, G]
    rw [ENNReal.toReal_ofReal (inv_pos.2 hy).le, smul_eq_mul, smallBoostProfile, h₃]
    field_simp

/-- The hyperbolic volume of a compact set is finite. -/
instance PrincipalSmallBallKernel.isFiniteMeasureOnCompacts :
    IsFiniteMeasureOnCompacts hyperbolicChartVolume :=
  ⟨fun s hs => (hyperbolicChartVolume_le_volume s).trans_lt hs.measure_lt_top⟩

/-- For `τ ≠ 0` the kernel has integral one. -/
theorem integral_smallBoostKernel {τ : ℝ} (hτ : τ ≠ 0) (x : Space) :
    ∫ y, smallBoostKernel τ x y ∂hyperbolicChartVolume = 1 := by
  have h := integral_smallBoost hτ (fun _ => 1) x
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h
  exact h.symm

end NLW
