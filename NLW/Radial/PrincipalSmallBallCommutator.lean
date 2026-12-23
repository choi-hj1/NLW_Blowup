module

public import NLW.Radial.PrincipalSmallBallCommute

import all NLW.Radial.HyperbolicBallCover
import all NLW.Radial.PrincipalSmallBallGradient
import NLW.Cauchy.CompactIntegral
import NLW.Radial.SmallProductBallPull
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The commutator of the average over hyperbolic balls and a Lipschitz multiplier

Lemma B.1(iv) (the averages on the ball). Let `W` be a multiplier which is bounded and Lipschitz
relative to a continuous weight `ρ ≥ 0`. A frame derivative in the average of a smooth function of
compact support is moved to the other factor. The commutator with `W` has no loss of a derivative:
it is bounded by the average of twice the width, uniformly for `0 < |τ| ≤ 1 / 2`. -/

public section

open MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace

namespace NLW

/-- A continuous multiplier `W` which is bounded by `M ρ` and has the Lipschitz constant `M ρ(x)` at
the points `y` with `sinh d(x, y) ≤ 1`. -/
structure SmallBallTest (ρ W : Space → ℝ) (M : ℝ) : Prop where
  continuous : Continuous W
  bound : ∀ x, |W x| ≤ M * ρ x
  lipschitz : ∀ x y, ‖joinedHyperboloidBoost x y‖ ≤ 1 →
    |W y - W x| ≤ M * ‖joinedHyperboloidBoost x y‖ * ρ x

section Derivative

private noncomputable def kernelDerivative (τ : ℝ) (x y : Space) : Space →L[ℝ] ℝ :=
  (deriv (smallBoostProfile τ) (smallCosh x y)) •
    (joinedHyperboloidTime y • ((joinedHyperboloidTime x)⁻¹ • innerSL ℝ x) - innerSL ℝ y)

private theorem hasFDerivAt_kernel (τ : ℝ) (x y : Space) :
    HasFDerivAt (fun z => smallBoostKernel τ z y) (kernelDerivative τ x y) x := by
  have h : HasFDerivAt (fun z => smallCosh z y) (joinedHyperboloidTime y •
      ((joinedHyperboloidTime x)⁻¹ • innerSL ℝ x) - innerSL ℝ y) x := by
    refine (((hasFDerivAt_time x).mul_const (joinedHyperboloidTime y)).sub
      (innerSL ℝ y).hasFDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    change joinedHyperboloidTime z * joinedHyperboloidTime y - ⟪z, y⟫_ℝ =
      joinedHyperboloidTime z * joinedHyperboloidTime y - ⟪y, z⟫_ℝ
    rw [real_inner_comm]
  exact (((contDiff_smallBoostProfile τ).differentiable (by simp)
    (smallCosh x y)).hasDerivAt).comp_hasFDerivAt x h

private theorem continuous_kernelDerivative (τ : ℝ) :
    Continuous fun p : Space × Space => kernelDerivative τ p.1 p.2 := by
  have hT := contDiff_smallTime.continuous
  have h₁ : Continuous (deriv (smallBoostProfile τ)) :=
    (contDiff_smallBoostProfile τ).continuous_deriv (by simp)
  have h₂ : Continuous fun p : Space × Space => (joinedHyperboloidTime p.1)⁻¹ :=
    (hT.comp continuous_fst).inv₀ fun p => (coverTime_pos p.1).ne'
  exact (h₁.comp contDiff_smallCosh.continuous).smul (((hT.comp continuous_snd).smul
    (h₂.smul ((innerSL ℝ).continuous.comp continuous_fst))).sub
      ((innerSL ℝ).continuous.comp continuous_snd))

private theorem norm_le_of_dist {x y : Space} {r b : ℝ} (h : hyperbolicChartDist x y ≤ r)
    (hx : ‖x‖ ≤ b) : ‖y‖ ≤ Real.sinh (Real.arsinh b + r) := by
  have h₃ := hyperbolicChartDist_triangle y x 0
  rw [hyperbolicChartDist_comm y x] at h₃
  have h' (z : Space) : hyperbolicChartDist z 0 = Real.arsinh ‖z‖ := by
    rw [hyperbolicChartDist, joinedHyperboloidBoost_zero]
  rw [h', h'] at h₃
  rw [← Real.sinh_arsinh ‖y‖, Real.sinh_le_sinh]
  linarith [Real.arsinh_le_arsinh.2 hx]

private theorem kernel_eq_zero {τ : ℝ} (hτ : τ ≠ 0) {b : ℝ} {z y : Space} (hz : ‖z‖ ≤ b)
    (hy : y ∉ closedBall (0 : Space) (Real.sinh (Real.arsinh b + |τ|))) :
    smallBoostKernel τ z y = 0 := by
  by_contra h
  exact hy (mem_closedBall_zero_iff.2 (norm_le_of_dist (dist_le_of_smallBoostKernel_ne_zero hτ h) hz))

private theorem norm_le_add_one {x z : Space} (hz : z ∈ ball x 1) : ‖z‖ ≤ ‖x‖ + 1 := by
  have h₁ := norm_le_norm_add_norm_sub' z x
  rw [← dist_eq_norm] at h₁
  linarith [mem_ball.1 hz]

private theorem kernelDerivative_eq_zero {τ : ℝ} (hτ : τ ≠ 0) {x y : Space}
    (hy : y ∉ closedBall (0 : Space) (Real.sinh (Real.arsinh (‖x‖ + 1) + |τ|))) :
    kernelDerivative τ x y = 0 := by
  have h₁ : (fun z => smallBoostKernel τ z y) =ᶠ[nhds x] fun _ => 0 := by
    filter_upwards [ball_mem_nhds x one_pos] with z hz
    exact kernel_eq_zero hτ (norm_le_add_one hz) hy
  rw [← (hasFDerivAt_kernel τ x y).fderiv, h₁.fderiv_eq]
  exact fderiv_const_apply 0

private theorem continuous_integrand (τ : ℝ) {P : Space → ℝ} (hP : Continuous P) :
    Continuous fun p : Space × Space => P p.2 • kernelDerivative τ p.1 p.2 :=
  (hP.comp continuous_snd).smul (continuous_kernelDerivative τ)

/-- The average of a continuous function is differentiable for `τ ≠ 0`. -/
private theorem hasFDerivAt_mean {τ : ℝ} (hτ : τ ≠ 0) {P : Space → ℝ} (hP : Continuous P) (x : Space) :
    HasFDerivAt (smallBoostMean τ P)
      (∫ y in closedBall (0 : Space) (Real.sinh (Real.arsinh (‖x‖ + 1) + |τ|)),
        P y • kernelDerivative τ x y ∂hyperbolicChartVolume) x := by
  set Q : Set Space := closedBall 0 (Real.sinh (Real.arsinh (‖x‖ + 1) + |τ|))
  have hd (z y : Space) : HasFDerivAt (fun z => smallBoostKernel τ z y * P y)
      (P y • kernelDerivative τ z y) z := (hasFDerivAt_kernel τ z y).mul_const (P y)
  have hF : Continuous (Function.uncurry fun z y => smallBoostKernel τ z y * P y) :=
    (contDiff_smallBoostKernel τ).continuous.mul (hP.comp continuous_snd)
  have he : (fun p : Space × Space => fderiv ℝ (fun z => smallBoostKernel τ z p.2 * P p.2) p.1) =
      fun p => P p.2 • kernelDerivative τ p.1 p.2 := funext fun p => (hd p.1 p.2).fderiv
  have h := hasFDerivAt_integral_of_continuousOn_fderiv (μ := hyperbolicChartVolume)
    (F := fun z y => smallBoostKernel τ z y * P y) (x₀ := x) (u := univ) (k := Q) (s := Q)
    Filter.univ_mem (isCompact_closedBall _ _) isClosed_closedBall.measurableSet
    (isCompact_closedBall _ _).measure_lt_top.ne Subset.rfl hF.continuousOn
    (fun y _ z _ => (hd z y).differentiableAt.differentiableWithinAt)
    (by rw [he]; exact (continuous_integrand τ hP).continuousOn)
  have h₁ : (fun y => fderiv ℝ (fun z => smallBoostKernel τ z y * P y) x) =
      fun y => P y • kernelDerivative τ x y := funext fun y => (hd x y).fderiv
  rw [h₁] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds x one_pos] with z hz
  rw [smallBoostMean_eq hτ]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
    rw [kernel_eq_zero hτ (norm_le_add_one hz) hy, zero_mul]).symm

private theorem gradient_eq_derivative (τ : ℝ) (k : Fin 3) (x y : Space) :
    smallBoostGradient τ k x y = kernelDerivative τ x y (ballFrame k) +
      x k / (1 + joinedHyperboloidTime x) * kernelDerivative τ x y x := by
  rw [smallBoostGradient, ballFrameDerivative, (hasFDerivAt_kernel τ x y).fderiv]

/-- For `τ ≠ 0` the frame derivatives of the average of a continuous function are the integrals
against the gradient of the kernel. -/
theorem ballFrameDerivative_smallBoostMean {τ : ℝ} (hτ : τ ≠ 0) (k : Fin 3) {P : Space → ℝ}
    (hP : Continuous P) (x : Space) : ballFrameDerivative k (smallBoostMean τ P) x =
      ∫ y, smallBoostGradient τ k x y * P y ∂hyperbolicChartVolume := by
  set Q : Set Space := closedBall 0 (Real.sinh (Real.arsinh (‖x‖ + 1) + |τ|)) with hQ
  have hi : IntegrableOn (fun y => P y • kernelDerivative τ x y) Q hyperbolicChartVolume :=
    (Continuous.comp (g := fun p : Space × Space => P p.2 • kernelDerivative τ p.1 p.2)
      (f := fun y => (x, y)) (continuous_integrand τ hP)
        (by fun_prop)).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hv (v : Space) : fderiv ℝ (smallBoostMean τ P) x v =
      ∫ y in Q, P y * kernelDerivative τ x y v ∂hyperbolicChartVolume := by
    rw [(hasFDerivAt_mean hτ hP x).fderiv, ContinuousLinearMap.integral_apply hi]
    rfl
  have hiv (v : Space) : IntegrableOn (fun y => P y * kernelDerivative τ x y v) Q
      hyperbolicChartVolume := hi.apply_continuousLinearMap v
  rw [ballFrameDerivative, hv, hv, ← integral_const_mul,
    ← integral_add (hiv _) ((hiv x).const_mul _)]
  have h₁ : ∀ y ∉ Q, smallBoostGradient τ k x y * P y = 0 := fun y hy => by
    rw [gradient_eq_derivative, kernelDerivative_eq_zero hτ hy]
    change ((0 : ℝ) + _ * (0 : ℝ)) * P y = 0
    ring
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h₁]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [gradient_eq_derivative]
  ring

end Derivative

section Commutator

variable {ρ W : Space → ℝ} {M : ℝ}

theorem contDiff_smallBoostMean (τ : ℝ) {P : Space → ℝ} (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (smallBoostMean τ P) := by
  have hF : ContDiff ℝ ∞ (Function.uncurry fun (y : Space) (w : Space) =>
      P (joinedHyperboloidBoost (τ • w) (-y))) :=
    hP.comp (contDiff_joinedHyperboloidBoost_pair.comp ((contDiff_snd.const_smul τ).prodMk
      contDiff_fst.neg))
  exact contDiff_compact_integral_image continuous_subtypeVal hF

theorem continuous_smallBoostMean (τ : ℝ) {P : Space → ℝ} (hP : Continuous P) :
    Continuous (smallBoostMean τ P) := by
  refine continuous_compact_integral (F := fun (y : Space) (w : closedBall (0 : Space) 1) =>
    P (joinedHyperboloidBoost (τ • (w : Space)) (-y))) ?_
  exact hP.comp (contDiff_joinedHyperboloidBoost_pair.continuous.comp
    (((continuous_subtypeVal.comp continuous_snd).const_smul τ).prodMk continuous_fst.neg))

private theorem integrable_kernel {τ : ℝ} (hτ : τ ≠ 0) (x : Space) {F P : Space → ℝ} (hF : Continuous F)
    (hP : Continuous P) (h : ∀ y, smallBoostKernel τ x y = 0 → F y = 0) :
    Integrable (fun y => F y * P y) hyperbolicChartVolume := by
  refine (hF.mul hP).integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Space) (Real.sinh (Real.arsinh ‖x‖ + |τ|))) fun y hy => ?_)
  refine mem_closedBall_zero_iff.2 (norm_le_of_dist (dist_le_of_smallBoostKernel_ne_zero hτ
    (x := x) fun h₁ => hy ?_) le_rfl)
  change F y * P y = 0
  rw [h y h₁, zero_mul]

/-- The kernel of the commutator with `W` is bounded by the kernel of twice the width. -/
private theorem commutator_kernel_le (hW : SmallBallTest ρ W M) (hM : 0 ≤ M) (hρ : ∀ x, 0 ≤ ρ x)
    {C : ℝ} (hC : 0 ≤ C) {τ : ℝ} (hτ : τ ≠ 0) (hτ₁ : |τ| ≤ 1 / 2) {k : Fin 3} {x y : Space}
    (hG : |smallBoostGradient τ k x y| ≤ C * |τ|⁻¹ * smallBoostKernel (2 * τ) x y) :
    |smallBoostGradient τ k x y * (W y - W x) +
        smallFrameDivergence k x * smallBoostKernel τ x y * W y| ≤
      (2 * C + 32) * M * ρ x * smallBoostKernel (2 * τ) x y := by
  have hK := smallBoostKernel_nonneg (2 * τ) x y
  have ha : 0 < |τ| := abs_pos.2 hτ
  have h2 : |2 * τ| = 2 * |τ| := by rw [abs_mul, abs_two]
  have hMρ := mul_nonneg hM (hρ x)
  by_cases h : |2 * τ| ≤ ‖joinedHyperboloidBoost x y‖
  · have h₀ := smallBoostKernel_eq_zero (mul_ne_zero two_ne_zero hτ) h
    have h₁ : smallBoostGradient τ k x y = 0 := by
      rw [h₀, mul_zero] at hG
      exact abs_eq_zero.1 (le_antisymm hG (abs_nonneg _))
    rw [h₁, smallBoostKernel_eq_zero hτ (by linarith), h₀]
    simp
  · have hd : ‖joinedHyperboloidBoost x y‖ ≤ 2 * |τ| := by linarith [not_le.1 h]
    have hd₁ : ‖joinedHyperboloidBoost x y‖ ≤ 1 := by linarith
    have hl : |W y - W x| ≤ M * ρ x * (2 * |τ|) :=
      (hW.lipschitz x y hd₁).trans ((mul_right_comm _ _ _).trans_le
        (mul_le_mul_of_nonneg_left hd hMρ))
    have hl₁ : |W y| ≤ 2 * (M * ρ x) := by
      have h₁ := abs_add_le (W y - W x) (W x)
      rw [sub_add_cancel] at h₁
      have h₂ := mul_le_mul_of_nonneg_left (show 2 * |τ| ≤ 1 by linarith) hMρ
      linarith [hW.bound x]
    have h₁ : |smallBoostGradient τ k x y * (W y - W x)| ≤
        2 * C * (M * ρ x) * smallBoostKernel (2 * τ) x y := by
      rw [abs_mul]
      refine (mul_le_mul hG hl (abs_nonneg _) (by positivity)).trans_eq ?_
      field_simp
    have h₂ : |smallFrameDivergence k x * smallBoostKernel τ x y * W y| ≤
        32 * (M * ρ x) * smallBoostKernel (2 * τ) x y := by
      rw [abs_mul, abs_mul, abs_of_nonneg (smallBoostKernel_nonneg τ x y)]
      calc
        _ ≤ 2 * (8 * smallBoostKernel (2 * τ) x y) * (2 * (M * ρ x)) :=
          mul_le_mul (mul_le_mul (abs_smallFrameDivergence_le k x) (smallBoostKernel_le_two_mul hτ x y)
            (smallBoostKernel_nonneg τ x y) zero_le_two) hl₁ (abs_nonneg _) (by positivity)
        _ = _ := by ring
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
    ring

/-- Lemma B.1(iv): a frame derivative in the average of a smooth function `φ` of compact support,
paired with `W P`, is moved to `P`. Here `W` is bounded and Lipschitz relative to the continuous
weight `ρ ≥ 0`, and `P` is smooth. The error contains no derivative of `P` or `φ`, and the constant
is numerical. The width satisfies `0 < |τ| ≤ 1 / 2`. -/
theorem exists_abs_frame_commutator_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ρ W : Space → ℝ} {M : ℝ},
    SmallBallTest ρ W M → 0 ≤ M → Continuous ρ → (∀ x, 0 ≤ ρ x) → ∀ {τ : ℝ}, τ ≠ 0 → |τ| ≤ 1 / 2 →
    ∀ (k : Fin 3) {P φ : Space → ℝ}, ContDiff ℝ ∞ P → ContDiff ℝ ∞ φ → HasCompactSupport φ →
      |(∫ x, W x * P x * smallBoostMean τ (ballFrameDerivative k φ) x ∂hyperbolicChartVolume) +
          ∫ x, φ x * (W x * ballFrameDerivative k (smallBoostMean τ P) x) ∂hyperbolicChartVolume| ≤
        C * M * ∫ x, |φ x| * (ρ x * smallBoostMean (2 * τ) (fun y => |P y|) x)
          ∂hyperbolicChartVolume := by
  obtain ⟨C, hC, hG⟩ := exists_abs_smallBoostGradient_le
  refine ⟨2 * C + 32, by positivity, fun {ρ W M} hW hM hρc hρ {τ} hτ hτ₁ k {P φ} hP hφ hc => ?_⟩
  have hτ₂ : |τ| ≤ 1 := by linarith
  have hu : Continuous fun x => W x * P x := hW.continuous.mul hP.continuous
  let J : Space → ℝ := fun y => ∫ x, smallBoostAdjoint τ k y x * (W x * P x) ∂hyperbolicChartVolume
  let D : Space → ℝ := ballFrameDerivative k (smallBoostMean τ P)
  have hJ : Integrable (fun y => φ y * J y) hyperbolicChartVolume := by
    refine (integrable_smallBoostAdjoint hτ hτ₂ k hu hφ.continuous hc).integral_prod_left.congr
      (Filter.Eventually.of_forall fun y => ?_)
    exact integral_const_mul (φ y) fun x => smallBoostAdjoint τ k y x * (W x * P x)
  have hD : Integrable (fun y => φ y * (W y * D y)) hyperbolicChartVolume :=
    (hφ.continuous.mul (hW.continuous.mul (contDiff_ballFrameDerivative k
      (contDiff_smallBoostMean τ hP)).continuous)).integrable_of_hasCompactSupport hc.mul_right
  have hint : Continuous fun x => |φ x| * (ρ x * smallBoostMean (2 * τ) (fun y => |P y|) x) :=
    hφ.continuous.abs.mul (hρc.mul (continuous_smallBoostMean _ hP.continuous.abs))
  have hcabs : HasCompactSupport fun x => |φ x| := hc.comp_left abs_zero
  have hint' : Integrable (fun x => |φ x| * (ρ x * smallBoostMean (2 * τ) (fun y => |P y|) x))
      hyperbolicChartVolume := hint.integrable_of_hasCompactSupport hcabs.mul_right
  rw [integral_mul_smallBoostMean_frame hτ hτ₂ k hu hφ hc, neg_add_eq_sub, ← integral_sub hD hJ,
    ← integral_const_mul]
  change ‖(∫ _, _ ∂hyperbolicChartVolume : ℝ)‖ ≤ _
  refine norm_integral_le_of_norm_le (hint'.const_mul _) (Filter.Eventually.of_forall fun y => ?_)
  have hG₁ : Continuous fun x => smallBoostGradient τ k y x :=
    Continuous.comp (g := fun p : Space × Space => smallBoostGradient τ k p.1 p.2)
      (f := fun x => (y, x)) (continuous_smallBoostGradient τ k) (by fun_prop)
  have hK₁ (t : ℝ) : Continuous fun x => smallBoostKernel t y x :=
    Continuous.comp (g := fun p : Space × Space => smallBoostKernel t p.1 p.2)
      (f := fun x => (y, x)) (contDiff_smallBoostKernel t).continuous (by fun_prop)
  have hG₀ (x : Space) (h : smallBoostKernel (2 * τ) y x = 0) : smallBoostGradient τ k y x = 0 := by
    have h₁ := hG hτ hτ₂ k y x
    rw [h, mul_zero] at h₁
    exact abs_eq_zero.1 (le_antisymm h₁ (abs_nonneg _))
  have hK₀ (x : Space) (h : smallBoostKernel (2 * τ) y x = 0) : smallBoostKernel τ y x = 0 := by
    have h₁ := smallBoostKernel_le_two_mul hτ y x
    rw [h, mul_zero] at h₁
    exact le_antisymm h₁ (smallBoostKernel_nonneg τ y x)
  have h2τ : 2 * τ ≠ 0 := mul_ne_zero two_ne_zero hτ
  have hi₁ := integrable_kernel h2τ y hG₁ hP.continuous hG₀
  have hi₂ := integrable_kernel h2τ y (F := fun x => smallBoostAdjoint τ k y x * W x)
    ((hG₁.add (continuous_const.mul (hK₁ τ))).mul hW.continuous) hP.continuous fun x h => by
      rw [smallBoostAdjoint, hG₀ x h, hK₀ x h]
      ring
  have hi₃ := integrable_kernel h2τ y (hK₁ (2 * τ)) hP.continuous.abs fun x h => h
  have hdiff : W y * D y - J y = -∫ x, (smallBoostGradient τ k y x * (W x - W y) +
      smallFrameDivergence k y * smallBoostKernel τ y x * W x) * P x ∂hyperbolicChartVolume := by
    have h₁ : D y = ∫ x, smallBoostGradient τ k y x * P x ∂hyperbolicChartVolume :=
      ballFrameDerivative_smallBoostMean hτ k hP.continuous y
    have h₂ : J y = ∫ x, smallBoostAdjoint τ k y x * W x * P x ∂hyperbolicChartVolume :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => (mul_assoc _ _ _).symm)
    rw [h₁, h₂, ← integral_const_mul, ← integral_sub (hi₁.const_mul _) hi₂, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [smallBoostAdjoint]
    ring
  have hle : |W y * D y - J y| ≤ (2 * C + 32) * M *
      (ρ y * smallBoostMean (2 * τ) (fun y => |P y|) y) := by
    rw [hdiff, abs_neg, smallBoostMean_eq h2τ, ← mul_assoc, ← integral_const_mul]
    change ‖(∫ _, _ ∂hyperbolicChartVolume : ℝ)‖ ≤ _
    refine norm_integral_le_of_norm_le (hi₃.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (commutator_kernel_le hW hM hρ hC hτ hτ₁ (hG hτ hτ₂ k y x))
      (abs_nonneg _)
  rw [← mul_sub, Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans_eq (by ring)

end Commutator

end NLW
