module

public import NLW.Radial.PrincipalSmallBallKernel

import all NLW.Radial.HyperbolicBallCover
import NLW.Scalar.SmoothRamp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The gradient of the kernel of the average over small hyperbolic balls

Lemma B.1(iv). The derivative of `cosh d(x, y)` in `x` along the orthonormal frame is a component of
the boosted point, so it is at most `sinh d`. Hence `|∇_k K_τ(x, y)| ≤ C |τ|⁻¹ K_2τ(x, y)` for `0 <
|τ| ≤ 1`, where `∇_k` is the frame derivative in `x`, `K_τ` is the kernel of width `τ`, and the
constant `C` is numerical. -/

public section

open MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace

namespace NLW

private theorem time_ne (x : Space) : 1 + joinedHyperboloidTime x ≠ 0 := by
  have := coverTime_pos x
  positivity

private theorem hasFDerivAt_time (x : Space) :
    HasFDerivAt joinedHyperboloidTime ((joinedHyperboloidTime x)⁻¹ • innerSL ℝ x) x := by
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1).sqrt
    (by positivity : 1 + ‖x‖ ^ 2 ≠ 0)
  change HasFDerivAt joinedHyperboloidTime _ x at h
  refine h.congr_fderiv ?_
  change (1 / (2 * joinedHyperboloidTime x)) • ((2 : ℕ) • innerSL ℝ x) =
    (joinedHyperboloidTime x)⁻¹ • innerSL ℝ x
  rw [two_nsmul, ← two_smul ℝ, smul_smul]
  congr 1
  field_simp [(coverTime_pos x).ne']

private theorem inner_ballFrame (i : Fin 3) (x : Space) : ⟪x, ballFrame i⟫_ℝ = x i := by
  rw [real_inner_comm]
  exact (EuclideanSpace.basisFun (Fin 3) ℝ).repr_apply_apply x i |>.symm.trans
    (EuclideanSpace.basisFun_repr (Fin 3) ℝ x i)

/-- The derivative of the hyperbolic cosine of the distance along the frame. -/
theorem ballFrameDerivative_smallCosh (k : Fin 3) (x y : Space) :
    ballFrameDerivative k (fun z => smallCosh z y) x = -joinedHyperboloidBoost y x k := by
  have h : HasFDerivAt (fun z => smallCosh z y) (joinedHyperboloidTime y •
      ((joinedHyperboloidTime x)⁻¹ • innerSL ℝ x) - innerSL ℝ y) x := by
    refine (((hasFDerivAt_time x).mul_const (joinedHyperboloidTime y)).sub
      (innerSL ℝ y).hasFDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    change joinedHyperboloidTime z * joinedHyperboloidTime y - ⟪z, y⟫_ℝ =
      joinedHyperboloidTime z * joinedHyperboloidTime y - ⟪y, z⟫_ℝ
    rw [real_inner_comm]
  have hv (v : Space) : fderiv ℝ (fun z => smallCosh z y) x v =
      joinedHyperboloidTime y * ((joinedHyperboloidTime x)⁻¹ * ⟪x, v⟫_ℝ) - ⟪y, v⟫_ℝ := by
    rw [h.fderiv]
    rfl
  have hT := coverTime_pos x
  have hsq := coverTime_sq x
  have h₁ := time_ne x
  rw [ballFrameDerivative, hv, hv, inner_ballFrame, inner_ballFrame, real_inner_self_eq_norm_sq,
    joinedHyperboloidBoost, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h₂ : ‖x‖ ^ 2 = joinedHyperboloidTime x ^ 2 - 1 := by linarith
  rw [h₂]
  field_simp
  ring

private theorem smoothTransition_deriv_zero {t : ℝ} (ht : t ≤ 0) :
    deriv Real.smoothTransition t = 0 := by
  refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.smoothTransition.zero_of_nonpos ht]
  exact Real.smoothTransition.nonneg s

private theorem hasDerivAt_profile (τ c : ℝ) : HasDerivAt (smallBoostProfile τ)
    (|(τ ^ 3)⁻¹| * smallBoostMass⁻¹ * (deriv Real.smoothTransition
      (2 * (1 - (c ^ 2 - 1) / τ ^ 2)) * (2 * -(2 * c / τ ^ 2)) * c +
        Real.smoothTransition (2 * (1 - (c ^ 2 - 1) / τ ^ 2)))) c := by
  have h₁ : HasDerivAt (fun c : ℝ => 2 * (1 - (c ^ 2 - 1) / τ ^ 2)) (2 * -(2 * c / τ ^ 2)) c := by
    have h := ((((hasDerivAt_pow 2 c).sub_const 1).div_const (τ ^ 2)).const_sub 1).const_mul 2
    simpa using h
  have h₂ := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
    (2 * (1 - (c ^ 2 - 1) / τ ^ 2))).hasDerivAt.comp c h₁
  have h₃ := (h₂.mul (hasDerivAt_id c)).const_mul (|(τ ^ 3)⁻¹| * smallBoostMass⁻¹)
  refine h₃.congr_deriv ?_
  simp only [Function.comp_apply, id_eq, mul_one]

/-- The derivative of the kernel in the first variable along the frame. -/
@[expose] noncomputable def smallBoostGradient (τ : ℝ) (k : Fin 3) (x y : Space) : ℝ :=
  ballFrameDerivative k (fun z => smallBoostKernel τ z y) x

private theorem gradient_eq (τ : ℝ) (k : Fin 3) (x y : Space) : smallBoostGradient τ k x y =
    deriv (smallBoostProfile τ) (smallCosh x y) * -joinedHyperboloidBoost y x k := by
  have h₁ : DifferentiableAt ℝ (fun z => smallCosh z y) x :=
    ((contDiff_smallCosh.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) x
  have h₂ := (hasDerivAt_profile τ (smallCosh x y)).comp_hasFDerivAt x h₁.hasFDerivAt
  have h₃ : fderiv ℝ (fun z => smallBoostKernel τ z y) x = deriv (smallBoostProfile τ)
      (smallCosh x y) • fderiv ℝ (fun z => smallCosh z y) x := by
    rw [(hasDerivAt_profile τ (smallCosh x y)).deriv]
    exact h₂.fderiv
  have h₄ (a : ℝ) (L : Space →L[ℝ] ℝ) (v : Space) : (a • L) v = a * L v := rfl
  rw [← ballFrameDerivative_smallCosh, smallBoostGradient, ballFrameDerivative, ballFrameDerivative,
    h₃, h₄, h₄]
  ring

private theorem norm_boost_comm (x y : Space) :
    ‖joinedHyperboloidBoost y x‖ = ‖joinedHyperboloidBoost x y‖ :=
  Real.arsinh_injective (hyperbolicChartDist_comm y x)

/-- For `τ ≠ 0`, the kernel of twice the width at the points of distance at most `arsinh |τ|`. -/
theorem smallBoostKernel_two_mul {τ : ℝ} (hτ : τ ≠ 0) {x y : Space}
    (h : ‖joinedHyperboloidBoost x y‖ ≤ |τ|) : smallBoostKernel (2 * τ) x y =
      |(τ ^ 3)⁻¹| * smallBoostMass⁻¹ * (smallCosh x y / 8) := by
  have hr₂ : ‖joinedHyperboloidBoost x y‖ ^ 2 ≤ τ ^ 2 := by
    rw [← sq_abs τ]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hτ₂ : 0 < τ ^ 2 := by positivity
  have h₁ : 1 ≤ 2 * (1 - (smallCosh x y ^ 2 - 1) / (2 * τ) ^ 2) := by
    have h₂ : (smallCosh x y ^ 2 - 1) / (2 * τ) ^ 2 ≤ 1 / 4 := by
      rw [smallCosh_sq, add_sub_cancel_left, mul_pow, div_le_iff₀ (by positivity)]
      linarith
    linarith
  have h₃ : |((2 * τ) ^ 3)⁻¹| = |(τ ^ 3)⁻¹| / 8 := by
    rw [mul_pow, mul_inv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (2 ^ 3)⁻¹)]
    ring
  rw [smallBoostKernel, smallBoostProfile, Real.smoothTransition.one_of_one_le h₁, h₃]
  ring

/-- For `τ ≠ 0` the kernel is at most eight times the kernel of twice the width. -/
theorem smallBoostKernel_le_two_mul {τ : ℝ} (hτ : τ ≠ 0) (x y : Space) :
    smallBoostKernel τ x y ≤ 8 * smallBoostKernel (2 * τ) x y := by
  rcases le_total |τ| ‖joinedHyperboloidBoost x y‖ with h | h
  · rw [smallBoostKernel_eq_zero hτ h]
    exact mul_nonneg (by norm_num) (smallBoostKernel_nonneg _ x y)
  · have hc : 0 ≤ smallCosh x y := zero_le_one.trans (one_le_smallCosh x y)
    have hm := inv_pos.2 smallBoostMass_pos
    rw [smallBoostKernel_two_mul hτ h, smallBoostKernel, smallBoostProfile]
    calc
      _ ≤ |(τ ^ 3)⁻¹| * smallBoostMass⁻¹ * (1 * smallCosh x y) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) hc)
          (by positivity)
      _ = _ := by ring

/-- Lemma B.1(iv): the frame derivatives of the kernel of the average over hyperbolic balls are at
most a numerical multiple of `|τ|⁻¹` times the kernel of twice the width, for `0 < |τ| ≤ 1`.
-/
theorem exists_abs_smallBoostGradient_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {τ : ℝ}, τ ≠ 0 → |τ| ≤ 1 →
    ∀ (k : Fin 3) (x y : Space),
      |smallBoostGradient τ k x y| ≤ C * |τ|⁻¹ * smallBoostKernel (2 * τ) x y := by
  obtain ⟨M, hM₀, hM⟩ := exists_abs_deriv_smoothTransition_le
  refine ⟨8 * (8 * M + 1), by positivity, fun {τ} hτ hτ₁ k x y => ?_⟩
  have hK := smallBoostKernel_nonneg (2 * τ) x y
  have ha : 0 < |τ| := abs_pos.2 hτ
  set c := smallCosh x y with hc
  set r := ‖joinedHyperboloidBoost x y‖ with hr
  have hr₀ : 0 ≤ r := norm_nonneg _
  have hcr : c ^ 2 = 1 + r ^ 2 := smallCosh_sq x y
  have hc₁ : 1 ≤ c := one_le_smallCosh x y
  rw [gradient_eq, (hasDerivAt_profile τ c).deriv]
  rcases le_or_gt |τ| r with h | h
  · have h₁ : 2 * (1 - (c ^ 2 - 1) / τ ^ 2) ≤ 0 := by
      have h₂ : τ ^ 2 ≤ c ^ 2 - 1 := by
        rw [hcr, add_sub_cancel_left, ← sq_abs τ]
        exact pow_le_pow_left₀ ha.le h 2
      have h₃ : 1 ≤ (c ^ 2 - 1) / τ ^ 2 := (one_le_div (by positivity)).2 h₂
      linarith
    rw [smoothTransition_deriv_zero h₁, Real.smoothTransition.zero_of_nonpos h₁]
    simp only [zero_mul, add_zero, mul_zero, abs_zero]
    positivity
  · have hr₂ : r ^ 2 ≤ τ ^ 2 := by
      rw [← sq_abs τ]
      exact pow_le_pow_left₀ hr₀ h.le 2
    have hτ₂ : 0 < τ ^ 2 := by positivity
    have hm := inv_pos.2 smallBoostMass_pos
    have hkernel := smallBoostKernel_two_mul hτ (x := x) (y := y) h.le
    rw [← hc] at hkernel
    have hb : |-joinedHyperboloidBoost y x k| ≤ |τ| := by
      rw [abs_neg]
      refine (PiLp.norm_apply_le (joinedHyperboloidBoost y x) k).trans ?_
      rw [norm_boost_comm]
      exact h.le
    have hc₂ : c ^ 2 ≤ 2 := by
      have := pow_le_one₀ (n := 2) (abs_nonneg _) hτ₁
      rw [sq_abs] at this
      linarith
    set t := 2 * (1 - (c ^ 2 - 1) / τ ^ 2)
    have hd : |deriv Real.smoothTransition t * (2 * -(2 * c / τ ^ 2)) * c +
        Real.smoothTransition t| ≤ (8 * M + 1) / τ ^ 2 := by
      have h₁ : |deriv Real.smoothTransition t * (2 * -(2 * c / τ ^ 2)) * c| ≤ 8 * M / τ ^ 2 := by
        have h₂ : deriv Real.smoothTransition t * (2 * -(2 * c / τ ^ 2)) * c =
            -(deriv Real.smoothTransition t * (4 * c ^ 2 / τ ^ 2)) := by ring
        rw [h₂, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * c ^ 2 / τ ^ 2)]
        calc
          _ ≤ M * (4 * 2 / τ ^ 2) := by
            refine mul_le_mul (hM t) ?_ (by positivity) hM₀
            gcongr
          _ = _ := by ring
      have h₂ : |Real.smoothTransition t| ≤ 1 / τ ^ 2 := by
        rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
        refine (Real.smoothTransition.le_one t).trans ((one_le_div hτ₂).2 ?_)
        have := pow_le_one₀ (n := 2) (abs_nonneg _) hτ₁
        rwa [sq_abs] at this
      refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
      ring
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ |(τ ^ 3)⁻¹| * smallBoostMass⁻¹), hkernel]
    calc
      _ ≤ |(τ ^ 3)⁻¹| * smallBoostMass⁻¹ * ((8 * M + 1) / τ ^ 2) * |τ| := by gcongr
      _ = |(τ ^ 3)⁻¹| * smallBoostMass⁻¹ * ((8 * M + 1) * |τ|⁻¹) := by
        rw [← sq_abs τ]
        field_simp
      _ ≤ |(τ ^ 3)⁻¹| * smallBoostMass⁻¹ * ((8 * M + 1) * |τ|⁻¹ * c) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hc₁) (by positivity)
      _ = _ := by ring

theorem continuous_smallBoostGradient (τ : ℝ) (k : Fin 3) :
    Continuous fun p : Space × Space => smallBoostGradient τ k p.1 p.2 := by
  have h : (fun p : Space × Space => smallBoostGradient τ k p.1 p.2) = fun p =>
      deriv (smallBoostProfile τ) (smallCosh p.1 p.2) * -joinedHyperboloidBoost p.2 p.1 k :=
    funext fun p => gradient_eq τ k p.1 p.2
  have h₁ : Continuous (deriv (smallBoostProfile τ)) :=
    (contDiff_smallBoostProfile τ).continuous_deriv (by simp)
  have h₂ : Continuous fun p : Space × Space => joinedHyperboloidBoost p.2 p.1 := by
    unfold joinedHyperboloidBoost
    have hT := contDiff_smallTime.continuous
    exact continuous_snd.add ((((continuous_snd.inner continuous_fst).div
      (continuous_const.add (hT.comp continuous_fst)) fun p => time_ne p.1).sub
        (hT.comp continuous_snd)).smul continuous_fst)
  rw [h]
  exact (h₁.comp contDiff_smallCosh.continuous).mul
    ((EuclideanSpace.proj k : Space →L[ℝ] ℝ).continuous.comp h₂).neg

end NLW
