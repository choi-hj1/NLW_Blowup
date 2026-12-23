module

public import NLW.Oscillator.RectanglePaths
public import NLW.Oscillator.VerticalBound

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! # Relative mismatch across a complex oscillator rectangle

Matching potentials let the side difference evolve by the same vertical oscillator.
Forward transport controls the difference, and backward transport controls its normalization.
-/

public section

open Set

namespace NLW

/-- Multiplying the complex generator by the tangent of the upward path gives
the vertical oscillator vector field. -/
theorem I_smul_rectangleGenerator_apply (u : ℝ) (v : ℂ) (w : ℂ × ℂ) :
    Complex.I • rectangleGenerator u v w = verticalOscillatorRhs u v w := by
  simp only [rectangleGenerator_apply, verticalOscillatorRhs, Prod.smul_mk, smul_eq_mul,
    mul_neg, neg_mul, mul_assoc]

/-- Matching side potentials propagate a bottom relative mismatch with loss at most
`exp (2 * u * h + 4 * C)` at the top. -/
theorem rectangle_side_mismatch_le {u T h C D : ℝ} {τ : ℂ} {V : ℂ → ℂ}
    {Y : ℂ → ℂ × ℂ} (hu : 1 ≤ u) (hh : 0 ≤ h) (hh₂ : h ≤ 2)
    (hmatch : ∀ y ∈ Icc 0 h,
      V ((T : ℂ) + (y : ℂ) * Complex.I) = V (((-T : ℝ) : ℂ) + (y : ℂ) * Complex.I))
    (hV : ∀ y ∈ Icc 0 h, ‖V (((-T : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C)
    (hleft : ∀ y ∈ Icc 0 h, HasDerivAt Y
      (rectangleGenerator u (V (((-T : ℝ) : ℂ) + (y : ℂ) * Complex.I))
        (Y (((-T : ℝ) : ℂ) + (y : ℂ) * Complex.I))) (((-T : ℝ) : ℂ) + (y : ℂ) * Complex.I))
    (hright : ∀ y ∈ Icc 0 h, HasDerivAt Y
      (rectangleGenerator u (V ((T : ℂ) + (y : ℂ) * Complex.I))
        (Y ((T : ℂ) + (y : ℂ) * Complex.I))) ((T : ℂ) + (y : ℂ) * Complex.I))
    (hinit : ‖Y (T : ℂ) - τ • Y ((-T : ℝ) : ℂ)‖ ≤ D * ‖Y ((-T : ℝ) : ℂ)‖) :
    ‖Y ((T : ℂ) + (h : ℂ) * Complex.I) - τ • Y (((-T : ℝ) : ℂ) + (h : ℂ) * Complex.I)‖ ≤
      Real.exp (2 * u * h + 4 * C) * D * ‖Y (((-T : ℝ) : ℂ) + (h : ℂ) * Complex.I)‖ := by
  let left (y : ℝ) := Y (((-T : ℝ) : ℂ) + (y : ℂ) * Complex.I)
  let right (y : ℝ) := Y ((T : ℂ) + (y : ℂ) * Complex.I)
  let v (y : ℝ) := V (((-T : ℝ) : ℂ) + (y : ℂ) * Complex.I)
  have hleft' (y : ℝ) (hy : y ∈ Icc 0 h) :
      HasDerivWithinAt left (verticalOscillatorRhs u (v y) (left y)) (Icc 0 h) y := by
    simpa only [left, v, I_smul_rectangleGenerator_apply] using
      (hasDerivAt_rectangle_vertical (hleft y hy)).hasDerivWithinAt (s := Icc 0 h)
  have hscaled (y : ℝ) (hy : y ∈ Icc 0 h) :
      HasDerivWithinAt (fun t => τ • left t)
        (verticalOscillatorRhs u (v y) (τ • left y)) (Icc 0 h) y := by
    rw [← I_smul_rectangleGenerator_apply, ContinuousLinearMap.map_smul, smul_comm Complex.I τ,
      I_smul_rectangleGenerator_apply]
    exact (hleft' y hy).fun_const_smul τ
  have hright' (y : ℝ) (hy : y ∈ Icc 0 h) :
      HasDerivWithinAt right (verticalOscillatorRhs u (v y) (right y)) (Icc 0 h) y := by
    simpa only [right, v, I_smul_rectangleGenerator_apply, hmatch y hy] using
      (hasDerivAt_rectangle_vertical (hright y hy)).hasDerivWithinAt (s := Icc 0 h)
  have hdiff := (vertical_oscillator_difference_endpoint_bounds hu hh hh₂ hV hright' hscaled).1
  obtain ⟨hforward, hbackward⟩ := vertical_oscillator_endpoint_bounds hu hh hh₂ hV hleft'
  have hbottom : ‖right 0 - τ • left 0‖ ≤ D * ‖left 0‖ := by
    simpa only [right, left, Complex.ofReal_zero, zero_mul, add_zero] using hinit
  change ‖right h - τ • left h‖ ≤ Real.exp (2 * u * h + 4 * C) * D * ‖left h‖
  let E := Real.exp (u * h + 2 * C)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have htop : ‖right h - τ • left h‖ ≤ E * (D * ‖left 0‖) :=
    hdiff.trans (mul_le_mul_of_nonneg_left hbottom hE)
  by_cases hzero : ‖left 0‖ = 0
  · have htop_left : ‖left h‖ = 0 := by
      apply le_antisymm _ (norm_nonneg _)
      simpa only [hzero, mul_zero] using hforward
    simpa only [hzero, htop_left, mul_zero] using htop
  · have hD : 0 ≤ D :=
      nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hbottom)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero))
    calc
      _ ≤ E * (D * (E * ‖left h‖)) :=
        htop.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbackward hD) hE)
      _ = Real.exp (2 * u * h + 4 * C) * D * ‖left h‖ := by
        rw [show 2 * u * h + 4 * C = (u * h + 2 * C) + (u * h + 2 * C) by ring,
          Real.exp_add]
        dsimp only [E]
        ring

end NLW
