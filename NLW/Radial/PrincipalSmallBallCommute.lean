module

public import NLW.Radial.PrincipalSmallBallGradient
public import NLW.Radial.PrincipalSmallBallParts

import all NLW.Radial.HyperbolicBallCover
import NLW.Cauchy.CompactIntegral
import NLW.Radial.SmallProductBallPull
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The weak derivative of the average over small hyperbolic balls

Lemma B.1(iv) (the averages on the ball). For `τ ≠ 0`, a continuous function `u` and a smooth
function `φ` of compact support, a frame derivative in the average of `φ` is moved to the kernel. No
derivative of `u` is used. -/

public section

open MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace

namespace NLW

/-- The mean of a function on the hyperboloid over the hyperbolic ball of radius `arsinh |τ|`. -/
@[expose] noncomputable def smallBoostMean (τ : ℝ) (g : Space → ℝ) (x : Space) : ℝ :=
  ∫ w : closedBall (0 : Space) 1, g (joinedHyperboloidBoost (τ • (w : Space)) (-x)) ∂joinedLinearKernel

theorem smallBoostMean_eq {τ : ℝ} (hτ : τ ≠ 0) (g : Space → ℝ) (x : Space) :
    smallBoostMean τ g x = ∫ y, smallBoostKernel τ x y * g y ∂hyperbolicChartVolume :=
  integral_smallBoost hτ g x

section Support

private theorem arsinh_le_self {t : ℝ} (ht : 0 ≤ t) : Real.arsinh t ≤ t := by
  rw [← Real.sinh_le_sinh, Real.sinh_arsinh]
  exact Real.self_le_sinh_iff.2 ht

theorem dist_le_of_smallBoostKernel_ne_zero {τ : ℝ} (hτ : τ ≠ 0) {x y : Space}
    (h : smallBoostKernel τ x y ≠ 0) : hyperbolicChartDist x y ≤ |τ| := by
  have h₁ : ‖joinedHyperboloidBoost x y‖ < |τ| :=
    not_le.1 fun h₂ => h (smallBoostKernel_eq_zero hτ h₂)
  exact (arsinh_le_self (norm_nonneg _)).trans h₁.le

theorem dist_le_of_smallBoostGradient_ne_zero {τ : ℝ} (hτ : τ ≠ 0) (hτ₁ : |τ| ≤ 1) {k : Fin 3}
    {x y : Space} (h : smallBoostGradient τ k x y ≠ 0) : hyperbolicChartDist x y ≤ |2 * τ| := by
  refine dist_le_of_smallBoostKernel_ne_zero (mul_ne_zero two_ne_zero hτ) fun h₁ => h ?_
  obtain ⟨C, -, hC⟩ := exists_abs_smallBoostGradient_le
  have h₂ := hC hτ hτ₁ k x y
  rw [h₁, mul_zero] at h₂
  exact abs_eq_zero.1 (le_antisymm h₂ (abs_nonneg _))

/-- The sum of the gradient of the kernel and of the divergence of the frame field. -/
@[expose] noncomputable def smallBoostAdjoint (τ : ℝ) (k : Fin 3) (y x : Space) : ℝ :=
  smallBoostGradient τ k y x + smallFrameDivergence k y * smallBoostKernel τ y x

theorem continuous_smallBoostAdjoint (τ : ℝ) (k : Fin 3) :
    Continuous fun p : Space × Space => smallBoostAdjoint τ k p.1 p.2 :=
  (continuous_smallBoostGradient τ k).add (((continuous_smallFrameDivergence k).comp
    continuous_fst).mul (contDiff_smallBoostKernel τ).continuous)

theorem dist_le_of_smallBoostAdjoint_ne_zero {τ : ℝ} (hτ : τ ≠ 0) (hτ₁ : |τ| ≤ 1) {k : Fin 3}
    {x y : Space} (h : smallBoostAdjoint τ k x y ≠ 0) : hyperbolicChartDist x y ≤ |2 * τ| := by
  by_cases h₁ : smallBoostGradient τ k x y = 0
  · have h₂ : smallBoostKernel τ x y ≠ 0 := fun h₂ => h (by rw [smallBoostAdjoint, h₁, h₂]; ring)
    refine (dist_le_of_smallBoostKernel_ne_zero hτ h₂).trans ?_
    rw [abs_mul, abs_two]
    linarith [abs_nonneg τ]
  · exact dist_le_of_smallBoostGradient_ne_zero hτ hτ₁ h₁

/-- A function on pairs which vanishes at distance larger than `r` and outside a compact
set of the first variable has compact support. -/
theorem hasCompactSupport_of_dist {F : Space × Space → ℝ} {Q : Set Space} (hQ : IsCompact Q) {r : ℝ}
    (h₁ : ∀ p, p.1 ∉ Q → F p = 0) (h₂ : ∀ p, F p ≠ 0 → hyperbolicChartDist p.1 p.2 ≤ r) :
    HasCompactSupport F := by
  obtain ⟨b, hb⟩ := hQ.isBounded.exists_norm_le
  refine HasCompactSupport.of_support_subset_isCompact
    (hQ.prod (isCompact_closedBall (0 : Space) (Real.sinh (Real.arsinh b + r)))) fun p hp => ?_
  have hp₁ : p.1 ∈ Q := by
    by_contra h
    exact hp (h₁ p h)
  refine ⟨hp₁, mem_closedBall_zero_iff.2 ?_⟩
  have h₃ := hyperbolicChartDist_triangle p.2 p.1 0
  rw [hyperbolicChartDist_comm p.2 p.1] at h₃
  have h (z : Space) : hyperbolicChartDist z 0 = Real.arsinh ‖z‖ := by
    rw [hyperbolicChartDist, joinedHyperboloidBoost_zero]
  rw [h, h] at h₃
  rw [← Real.sinh_arsinh ‖p.2‖, Real.sinh_le_sinh]
  linarith [h₂ p hp, Real.arsinh_le_arsinh.2 (hb p.1 hp₁)]

end Support

section Weak

theorem ballFrameDerivative_mul (k : Fin 3) {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (x : Space) : ballFrameDerivative k (fun y => f y * g y) x =
      ballFrameDerivative k f x * g x + f x * ballFrameDerivative k g x := by
  have h : fderiv ℝ (fun y => f y * g y) x = f x • fderiv ℝ g x + g x • fderiv ℝ f x :=
    fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)
  have hv (v : Space) : fderiv ℝ (fun y => f y * g y) x v =
      f x * fderiv ℝ g x v + g x * fderiv ℝ f x v := by
    rw [h]
    rfl
  rw [ballFrameDerivative, ballFrameDerivative, ballFrameDerivative, hv, hv]
  ring

/-- For `τ ≠ 0` a frame derivative in the average of a smooth function `φ` of compact support is
moved to the kernel. -/
theorem smallBoostMean_frame {τ : ℝ} (hτ : τ ≠ 0) (k : Fin 3) {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (x : Space) : smallBoostMean τ (ballFrameDerivative k φ) x =
      -∫ y, φ y * smallBoostAdjoint τ k y x ∂hyperbolicChartVolume := by
  have hK : ContDiff ℝ ∞ fun y => smallBoostKernel τ y x :=
    ContDiff.comp (g := fun p : Space × Space => smallBoostKernel τ p.1 p.2) (f := fun y => (y, x))
      (contDiff_smallBoostKernel τ) (contDiff_id.prodMk contDiff_const)
  have hKφ : HasCompactSupport fun y => smallBoostKernel τ y x * φ y := hc.mul_left
  have h₁ := integral_ballFrameDerivative k (hK.mul hφ) hKφ
  have hG : Continuous fun y => smallBoostGradient τ k y x :=
    Continuous.comp (g := fun p : Space × Space => smallBoostGradient τ k p.1 p.2)
      (f := fun y => (y, x)) (continuous_smallBoostGradient τ k) (by fun_prop)
  have hi₁ : Integrable (fun y => smallBoostGradient τ k y x * φ y) hyperbolicChartVolume :=
    (hG.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hd : HasCompactSupport (ballFrameDerivative k φ) :=
    (hc.fderiv ℝ).mono fun y hy h => hy (by
      rw [ballFrameDerivative, h]
      change (0 : ℝ) + _ * (0 : ℝ) = 0
      ring)
  have hi₂ : Integrable (fun y => smallBoostKernel τ y x * ballFrameDerivative k φ y)
      hyperbolicChartVolume :=
    (hK.continuous.mul (contDiff_ballFrameDerivative k hφ).continuous).integrable_of_hasCompactSupport
      hd.mul_left
  have hi₃ : Integrable (fun y => smallFrameDivergence k y * (smallBoostKernel τ y x * φ y))
      hyperbolicChartVolume :=
    ((continuous_smallFrameDivergence k).mul (hK.continuous.mul
      hφ.continuous)).integrable_of_hasCompactSupport hc.mul_left.mul_left
  have h₂ : (∫ y, ballFrameDerivative k (fun y => smallBoostKernel τ y x * φ y) y
      ∂hyperbolicChartVolume) = (∫ y, smallBoostGradient τ k y x * φ y ∂hyperbolicChartVolume) +
        ∫ y, smallBoostKernel τ y x * ballFrameDerivative k φ y ∂hyperbolicChartVolume := by
    rw [← integral_add hi₁ hi₂]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => ballFrameDerivative_mul k hK hφ y)
  have h₃ : (∫ y, φ y * smallBoostAdjoint τ k y x ∂hyperbolicChartVolume) =
      (∫ y, smallBoostGradient τ k y x * φ y ∂hyperbolicChartVolume) +
        ∫ y, smallFrameDivergence k y * (smallBoostKernel τ y x * φ y) ∂hyperbolicChartVolume := by
    rw [← integral_add hi₁ hi₃]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [smallBoostAdjoint]
    ring
  have h₄ : smallBoostMean τ (ballFrameDerivative k φ) x =
      ∫ y, smallBoostKernel τ y x * ballFrameDerivative k φ y ∂hyperbolicChartVolume := by
    rw [smallBoostMean_eq hτ]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
      dsimp only
      rw [smallBoostKernel_comm])
  rw [h₄, h₃]
  linarith

/-- The kernel of the pairing with the average of a frame derivative is integrable, for
`0 < |τ| ≤ 1`, a continuous `u` and a continuous `φ` of compact support. -/
theorem integrable_smallBoostAdjoint {τ : ℝ} (hτ : τ ≠ 0) (hτ₁ : |τ| ≤ 1) (k : Fin 3)
    {u φ : Space → ℝ} (hu : Continuous u) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun p : Space × Space => φ p.1 * (smallBoostAdjoint τ k p.1 p.2 * u p.2))
      (hyperbolicChartVolume.prod hyperbolicChartVolume) := by
  have hF : Continuous fun p : Space × Space => φ p.1 * (smallBoostAdjoint τ k p.1 p.2 * u p.2) :=
    (hφ.comp continuous_fst).mul ((continuous_smallBoostAdjoint τ k).mul (hu.comp continuous_snd))
  refine hF.integrable_of_hasCompactSupport (hasCompactSupport_of_dist hc (r := |2 * τ|)
    (fun p hp => ?_) fun p hp => ?_)
  · rw [image_eq_zero_of_notMem_tsupport hp, zero_mul]
  · refine dist_le_of_smallBoostAdjoint_ne_zero hτ hτ₁ (k := k) fun h => hp ?_
    rw [h, zero_mul, mul_zero]

/-- The pairing with the average of a frame derivative, for `0 < |τ| ≤ 1`, a continuous `u` and a
smooth `φ` of compact support. -/
theorem integral_mul_smallBoostMean_frame {τ : ℝ} (hτ : τ ≠ 0) (hτ₁ : |τ| ≤ 1) (k : Fin 3)
    {u φ : Space → ℝ} (hu : Continuous u) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ x, u x * smallBoostMean τ (ballFrameDerivative k φ) x ∂hyperbolicChartVolume =
      -∫ y, φ y * ∫ x, smallBoostAdjoint τ k y x * u x ∂hyperbolicChartVolume
        ∂hyperbolicChartVolume := by
  have hs := integral_integral_swap
    (f := fun y x => φ y * (smallBoostAdjoint τ k y x * u x))
      (integrable_smallBoostAdjoint hτ hτ₁ k hu hφ.continuous hc)
  simp only [smallBoostMean_frame hτ k hφ hc, mul_neg, integral_neg]
  rw [neg_inj]
  refine Eq.trans ?_ (hs.symm.trans ?_)
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
  · refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    exact integral_const_mul (φ y) fun x => smallBoostAdjoint τ k y x * u x

end Weak

end NLW
