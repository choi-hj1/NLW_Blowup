module

public import NLW.Radial.DirectionalBasicAngle

import NLW.Cauchy.CompactIntegral
import NLW.Radial.SmallProductBallBoost
import NLW.Radial.SmallProductBallWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted square integrals of the averages along a direction of the torus

Section 5.4, in the ball. The average along a fixed direction `e` of the torus preserves the support
in a hyperbolic ball and is symmetric in the integral over a period cell and the hyperbolic space.
For a weight which changes by at most a factor `V` over hyperbolic distance one it is bounded in the
weighted square integrals over a hyperbolic ball, and the average of width `τ ≠ 0` of the derivative
along `e` is bounded with the loss `|τ|⁻¹`.
-/

public section

open MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The average along `e` of a function on the ball. -/
@[expose] noncomputable def directionalCellAngle (e : ℝ × ℝ) (σ : ℝ) (G : Cell → ℝ) (z : Cell) : ℝ
    :=
  directionalAngleMean e σ (fun θ => G (θ, z.2)) z.1

namespace SmallMajorant

variable {G : Cell → ℝ} (hG : SmallMajorant G)

include hG

theorem directionalBasic_angle (e : ℝ × ℝ) (σ : ℝ) : SmallMajorant (directionalCellAngle e σ G)
    where
  continuous := by
    refine continuous_compact_integral (F := fun (z : Cell) (k : Icc (-1 : ℝ) 1) =>
      G (z.1 + (σ * (k : ℝ)) • e, z.2)) (hG.continuous.comp ?_)
    exact (continuous_fst.fst.add ((continuous_const.mul (continuous_subtypeVal.comp
      continuous_snd)).smul continuous_const)).prodMk continuous_fst.snd
  nonneg z := integral_nonneg fun _ => hG.nonneg _
  periodic j z := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    have h := hG.periodic j (z.1 + (σ * (k : ℝ)) • e, z.2)
    have h₁ : ((z + (smallCoordinates j, 0)).1 + (σ * (k : ℝ)) • e,
        (z + (smallCoordinates j, 0)).2) = (z.1 + (σ * (k : ℝ)) • e, z.2) +
          (smallCoordinates j, (0 : Space)) := Prod.ext (add_right_comm _ _ _) rfl
    exact (congrArg G h₁).trans h

variable {w : Space → ℝ} (hw : Continuous w) (hw₀ : ∀ x, 0 ≤ w x) {W : ℝ} (hW₀ : 0 ≤ W)
  (hW : ∀ x x', hyperbolicChartDist x x' ≤ 1 → w x ≤ W * w x')

include hw hw₀ hW₀ hW

theorem directionalBasic_angle_sq_le (e : ℝ × ℝ) (σ R : ℝ) :
    smallBallSq w R (fun θ x => ENNReal.ofReal (directionalCellAngle e σ G (θ, x) ^ 2)) ≤
      ENNReal.ofReal W * smallBallSq w R (fun θ x => ENNReal.ofReal (G (θ, x) ^ 2)) := by
  have h := smallBallSq_average_le (smallBallKernel_torus e σ) zero_le_one hw hW
    le_rfl hW₀ (C := 1) (hG.directionalBasic_angle e σ).nonneg hG.continuous hw₀ hG.periodic (fun z
        => by
      rw [one_mul]
      refine le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun k => ?_))
      dsimp only
      rw [seedLocal_boost_pole]) R
  rwa [one_pow, one_mul, add_zero] at h

end SmallMajorant

section Move

variable {R : ℝ}

theorem SmallBallSupport.directionalBasic_angle (e : ℝ × ℝ) (τ : ℝ) {g : Ball}
    (h : SmallBallSupport R (g : Cell → ℝ)) :
    SmallBallSupport R (directionalBasicAngle e τ g : Cell → ℝ) := fun z hz =>
  kernelAverage_eq_zero (smallBallKernel_torus e τ) (smallKernelAverage_torus e τ) h z
    (by rwa [add_zero])

theorem smallTorusField_directionalBallAverage (t e : ℝ × ℝ) (τ : ℝ) (g : Ball) :
    smallTorusField t (directionalBallAverage e τ g) =
      directionalBallAverage e τ (smallTorusField t g) :=
  (kernelAverage_torus (smallBallKernel_torus e τ) (smallKernelAverage_torus e τ) t _).trans
    (congrArg _ (kernelAverage_torus (smallBallKernel_boost τ) (smallKernelAverage_boost τ) t g))

variable {W : Space → ℝ} (hW : Continuous W)

include hW

/-- The average along `e` is symmetric in the weighted integral over the ball, for periodic
functions, one of them supported in a ball. The weight is continuous and does not depend on the
angles. -/
theorem integral_smallBall_directionalAngle (e : ℝ × ℝ) (τ : ℝ) {g h : Ball} (hg : g ∈
    smallBallPeriodic)
    (hh : h ∈ smallBallPeriodic) (hs : SmallBallSupport R (h : Cell → ℝ)) :
    ∫ z, W z.2 * (g : Cell → ℝ) z * (directionalBasicAngle e τ h : Cell → ℝ) z ∂smallBallCell =
      ∫ z, W z.2 * (directionalBasicAngle e τ g : Cell → ℝ) z * (h : Cell → ℝ) z ∂smallBallCell :=
          by
  rw [integral_smallBall_angles hW g (hs.directionalBasic_angle e τ), integral_smallBall_angles hW
      _ hs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => congrArg (W x * ·) ?_)
  exact integral_directionalBasicAngle_mul e τ hg hh x

end Move

section Square

variable {w : Space → ℝ} {V R : ℝ}

private theorem abs_directional_le (e : ℝ × ℝ) (τ : ℝ) (g : Ball) (z : Cell) :
    |(directionalBasicAngle e τ g : Cell → ℝ) z| ≤
      directionalCellAngle e τ (fun z => |(g : Cell → ℝ) z|) z := by
  have h := congrFun (ballAngles_directionalBasicAngle e τ g z.2) z.1
  change |ballAngles (directionalBasicAngle e τ g) z.2 z.1| ≤ _
  rw [h]
  exact abs_directionalAngleMean_le z.1

private theorem smallCellSq_directional_le (hw : SmallBallWeight w V) {G : Cell → ℝ}
    (hG : SmallMajorant G) (e : ℝ × ℝ) (σ : ℝ) :
    smallCellSq w R (directionalCellAngle e σ G) ≤ ENNReal.ofReal V * smallCellSq w R G :=
  hG.directionalBasic_angle_sq_le hw.continuous hw.nonneg (zero_le_one.trans hw.one_le) hw.compare
      e σ R

/-- The average along `e` of a periodic function is bounded in the weighted square integrals over a
ball, for every width. -/
theorem smallCellSq_directionalBasicAngle_le (hw : SmallBallWeight w V) (e : ℝ × ℝ) (τ : ℝ) {g :
    Ball}
    (hg : g ∈ smallBallPeriodic) : smallCellSq w R (directionalBasicAngle e τ g : Cell → ℝ) ≤
      ENNReal.ofReal (V ^ 2) * smallCellSq w R (g : Cell → ℝ) := by
  have hm := smallMajorant_abs hg
  have h : smallCellSq w R (directionalBasicAngle e τ g : Cell → ℝ) ≤
      ENNReal.ofReal V * smallCellSq w R (g : Cell → ℝ) := by
    refine (smallCellSq_mono le_rfl fun z => ?_).trans ((smallCellSq_directional_le hw hm e τ).trans
      (mul_le_mul_right (smallCellSq_mono le_rfl fun z => (abs_abs _).le) _))
    rw [abs_of_nonneg ((hm.directionalBasic_angle e τ).nonneg z)]
    exact abs_directional_le e τ g z
  exact h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_self_pow₀ hw.one_le two_ne_zero)) _)

/-- The average along `e` of the derivative along `e` of a periodic function is bounded in the
weighted square integrals over a ball with the loss `|τ|⁻¹`, for every `τ ≠ 0`. The constant is
numerical and does not depend on `e`. -/
theorem exists_smallCellSq_directionalBasicAngle_deriv_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : Space → ℝ} {V :
    ℝ},
    SmallBallWeight w V → ∀ {τ : ℝ}, τ ≠ 0 → ∀ (e : ℝ × ℝ) (R : ℝ) {g : Ball},
      g ∈ smallBallPeriodic →
      smallCellSq w R (directionalBasicAngle e τ (smallTorusField e g) : Cell → ℝ) ≤
        ENNReal.ofReal ((C * |τ|⁻¹ * V) ^ 2) * smallCellSq w R (g : Cell → ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_abs_directionalAngleMean_deriv_le
  refine ⟨C, hC, fun {w V} hw {τ} hτ e R {g} hg => ?_⟩
  have hV := zero_le_one.trans hw.one_le
  have hm := smallMajorant_abs hg
  refine (smallCellSq_mono (G := fun z => C * |τ|⁻¹ * directionalCellAngle e (2 * τ)
    (fun z => |(g : Cell → ℝ) z|) z) le_rfl fun z => ?_).trans ?_
  · have h₂ := congrFun (ballAngles_directionalBasicAngle e τ (smallTorusField e g) z.2) z.1
    have h₃ : ballAngles (smallTorusField e g) z.2 =
        fun θ => fderiv ℝ (ballAngles g z.2) θ e := funext (ballAngles_torusField _ g z.2)
    rw [h₃] at h₂
    have h₄ := h hτ e (contDiff_ballAngles g z.2) z.1
    rw [← h₂] at h₄
    exact h₄.trans (le_abs_self _)
  · rw [smallCellSq_const_mul]
    refine (mul_le_mul_right ((smallCellSq_directional_le hw hm e _).trans
      (mul_le_mul_right (smallCellSq_mono le_rfl fun z => (abs_abs _).le) _)) _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), mul_pow _ V]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hw.one_le two_ne_zero) (sq_nonneg _)

end Square

end NLW
