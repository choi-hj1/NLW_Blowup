module

public import NLW.Acoustic.SeedLinearizedOuterOperator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The conjugated linearization at the radial background: algebra

Section 5.2, (5.14) and (5.3). At the radial background the linearized scaled equation has the
coefficients `2 κ A_b`, `2 (1 + 2 α) v` (for the mixed derivative in `κ` and in the slow time), `-(1
+ 2 α)(1 - v²) / (2 κ)` and `b / 2` on the second derivatives. After the change of the phase and of
the amplitude it is the operator `L_x`. This file contains the identities between real numbers. They
use the radial equation for the slope `v`.
-/

public section

open Finset
open scoped BigOperators

namespace NLW

open ScaledAcousticJet

local notation "Frame" => Option (Option (Fin 3))

section Values

variable {α L κ R R' v w c : ℝ} {u : Frame → ℝ} {H : Frame → Frame → ℝ}

/-- The numerator at the radial background. -/
private theorem numerator_radial (hu : u none = 1 / 2 * R) (hu' : ∀ n, u (some n) = 0) :
    (seedTrialOpInvOf u H).numerator α L κ = R * (2 - α * κ * R) := by
  simp only [SeedTrialOpInv.numerator, seedTrialOpInvOf, hu, hu', mul_zero, sum_const_zero]
  ring

/-- The principal part at the radial background, with the slope `v = 1 - α κ R`. -/
theorem seedLinearized_principal_radial (hα : α ≠ 0) (hκ : κ ≠ 0) (hv : α * (κ * R) = 1 - v)
    (hv₁ : 1 - v ^ 2 ≠ 0) (hu : u none = 1 / 2 * R) (hu' : ∀ n, u (some n) = 0)
    (K : Frame → Frame → ℝ) :
    seedTrialOpPrincipal α L κ (seedTrialOpInvOf u 0) (seedTrialOpArgOf u 0 0 K) =
      2 * κ * (1 - 2 * α * v ^ 2 / (1 - v ^ 2)) * K none none +
        2 * (1 + 2 * α) * v * K (some none) none -
          (1 + 2 * α) * (1 - v ^ 2) / (2 * κ) * K (some none) (some none) +
            1 / 2 * angularCoeff α L κ * ∑ i, K (some (some i)) (some (some i)) := by
  have hR : R = (1 - v) / (α * κ) := by
    rw [eq_div_iff (mul_ne_zero hα hκ)]
    linear_combination hv
  have hN : R * (2 - α * κ * R) = (1 - v ^ 2) / (α * κ) := by
    rw [hR]
    field_simp
    ring
  have hw : (seedTrialOpInvOf u 0).slope α = 1 := by
    simp only [SeedTrialOpInv.slope, seedTrialOpInvOf, hu', mul_zero, add_zero]
  have hb : (seedTrialOpInvOf u 0).R = (1 - v) / (α * κ) := by
    rw [← hR]
    simp only [seedTrialOpInvOf, hu]
    ring
  rw [seedTrialOpPrincipal, numerator_radial hu hu', hN, hw, hb]
  simp only [seedTrialOpArgOf, hu', zero_mul, mul_zero, sum_const_zero]
  field_simp
  ring

/-- The first variation at the radial background. The number `w` is the derivative of the slope in the
hyperbolic radius, and `c` is the hyperbolic cotangent. -/
theorem seedLinearized_variation_radial (hα : α ≠ 0) (hκ : κ ≠ 0) (hv : α * (κ * R) = 1 - v)
    (hv₁ : 1 - v ^ 2 ≠ 0) (hR' : α * (κ * (κ * R')) = 1 / 2 * w - (1 - v))
    (hc : c = (1 + α * L * κ) / (1 - α * L * κ)) (hL : 1 - α * L * κ ≠ 0)
    (hu : u none = 1 / 2 * R) (hu' : ∀ n, u (some n) = 0) (hH : H none none = 1 / 2 * R')
    (hH' : ∀ k n, H (some k) n = 0) (hH₁ : ∀ n, H none (some n) = 0) (s : Frame → ℝ) :
    seedTrialOpVariation α L κ (seedTrialOpInvOf u H) (seedTrialOpArgOf u H s 0) =
      2 * (1 - 2 * α * v ^ 2 / (1 - v ^ 2) + 2 * α * v * w / (1 - v ^ 2) ^ 2 - c) * s none := by
  have hR : R = (1 - v) / (α * κ) := by
    rw [eq_div_iff (mul_ne_zero hα hκ)]
    linear_combination hv
  have hR₁ : R' = (1 / 2 * w - (1 - v)) / (α * κ ^ 2) := by
    rw [eq_div_iff (mul_ne_zero hα (pow_ne_zero 2 hκ))]
    linear_combination hR'
  have hN : R * (2 - α * κ * R) = (1 - v ^ 2) / (α * κ) := by
    rw [hR]
    field_simp
    ring
  have hw : (seedTrialOpInvOf u H).slope α = 1 := by
    simp only [SeedTrialOpInv.slope, seedTrialOpInvOf, hu', mul_zero, add_zero]
  have hb : (seedTrialOpInvOf u H).R = (1 - v) / (α * κ) := by
    rw [← hR]
    simp only [seedTrialOpInvOf, hu]
    ring
  have hb' : (seedTrialOpInvOf u H).H₀ = (1 / 2 * w - (1 - v)) / (α * κ ^ 2) := by
    rw [← hR₁]
    simp only [seedTrialOpInvOf, hH]
    ring
  have hrad : (seedTrialOpInvOf u H).radial α L κ = (v * w - (1 - v ^ 2)) / (α * κ ^ 2) := by
    rw [SeedTrialOpInv.radial, hb, hb']
    simp only [seedTrialOpInvOf, hu', zero_mul, mul_zero, sum_const_zero]
    field_simp
    ring
  have hVN : seedTrialOpVarN α L κ (seedTrialOpInvOf u H) (seedTrialOpArgOf u H s 0) =
      4 * v * s none := by
    rw [seedTrialOpVarN, hb]
    simp only [seedTrialOpArgOf, hu', zero_mul, mul_zero, sum_const_zero]
    field_simp
    ring
  have hVK : seedTrialOpVarK α L κ (seedTrialOpInvOf u H) (seedTrialOpArgOf u H s 0) =
      -(2 * w / κ) * s none := by
    rw [seedTrialOpVarK, hb, hb']
    simp only [seedTrialOpArgOf, hu', hH₁, zero_mul, mul_zero, sum_const_zero]
    field_simp
    ring
  have hVG : seedTrialOpVarG α L κ (seedTrialOpInvOf u H) (seedTrialOpArgOf u H s 0) = 0 := by
    rw [seedTrialOpVarG]
    simp only [seedTrialOpArgOf, seedTrialOpInvOf, hu', hH₁, hH', zero_mul, mul_zero, add_zero,
      sum_const_zero, sub_zero]
  have hgr : (seedTrialOpInvOf u H).grad α L κ = 0 := by
    rw [SeedTrialOpInv.grad]
    simp only [seedTrialOpInvOf, hu', zero_mul, mul_zero, add_zero, sum_const_zero, sub_zero]
  have hVA : seedTrialOpVarA α L κ (seedTrialOpInvOf u H) (seedTrialOpArgOf u H s 0) = 0 := by
    rw [seedTrialOpVarA]
    simp only [seedTrialOpArgOf, seedTrialOpInvOf, hH', mul_zero, add_zero, sum_const_zero, neg_zero]
  have hti : (seedTrialOpInvOf u H).time α L κ = 0 := by
    rw [SeedTrialOpInv.time]
    simp only [seedTrialOpInvOf, hu', hH', zero_mul, mul_zero, add_zero, sum_const_zero, sub_zero]
  have hH₂ : (seedTrialOpInvOf u H).H₂ = 0 := hH' _ _
  rw [seedTrialOpVariation, numerator_radial hu hu', hN, hw, hb, hrad, hVN, hVK, hVG, hgr, hVA, hti,
    hH₂, hc]
  simp only [seedTrialOpArgOf, chartDenom]
  field_simp
  ring

end Values

/-- Section 5.2, (5.14) and (5.3): the change of phase and amplitude in the linearization at the
radial background. The numbers `t, r` are the derivatives of the phase and of the logarithm of the
reciprocal amplitude, `t', r'` their derivatives, `P'` the derivative of `P = κ A`. The assumption
`hode` is the radial equation, and `s` is the square root of `1 + 2 α`. -/
theorem seedLinearized_conjugation_algebra
    {κ A v w c σ s α ε P P' t r t' r' b lap f fx f0 fxx fx0 f00 : ℝ} (hκ : κ ≠ 0) (hA : A ≠ 0)
    (hP : P = κ * A) (hAv : A * (1 - v ^ 2) = 1 - (1 + 2 * α) * v ^ 2) (hs : s ^ 2 = 1 + 2 * α)
    (hode : A * w = 2 * (1 - α) - 2 * v * c) (hc : c ^ 2 = 1 + σ)
    (ht : 2 * P * t = (1 + 2 * α) * v - s) (hr : 2 * P * r = ε * (c - s * (1 - α)))
    (ht' : 2 * (P' * t + P * t') = (1 + 2 * α) * (-(ε / (2 * κ)) * w))
    (hr' : 2 * (P' * r + P * r') = ε * (ε * σ / (2 * κ))) :
    P * ((fxx - t' * f0 - 2 * t * fx0 + r' * f + 2 * r * fx + t ^ 2 * f00 - 2 * t * r * f0 +
          r ^ 2 * f)) + (1 + 2 * α) * v * (fx0 - t * f00 + r * f0) -
        (1 + 2 * α) * (1 - v ^ 2) / (4 * κ) * f00 + 1 / 4 * b * lap +
          (P' - ε * c) * (fx - t * f0 + r * f) =
      P' * fx + P * fxx + s * fx0 - ε * (s * (1 - α)) * fx + 1 / 4 * (b * lap) -
        ε ^ 2 * ((1 - A) * σ + α ^ 2 * (3 - 2 * α)) / (4 * P) * f := by
  have hP₀ : P ≠ 0 := hP ▸ mul_ne_zero hκ hA
  have e₁ : P * t ^ 2 - (1 + 2 * α) * v * t - (1 + 2 * α) * (1 - v ^ 2) / (4 * κ) = 0 := by
    have h₁ : t = ((1 + 2 * α) * v - s) / (2 * P) := by
      rw [eq_div_iff (mul_ne_zero two_ne_zero hP₀)]
      linear_combination ht
    rw [h₁, hP]
    field_simp
    linear_combination 4 * hs - 4 * (1 + 2 * α) * hAv
  have e₂ : -(P * t') - 2 * P * t * r + (1 + 2 * α) * v * r - (P' - ε * c) * t = 0 := by
    have h₁ : t = ((1 + 2 * α) * v - s) / (2 * P) := by
      rw [eq_div_iff (mul_ne_zero two_ne_zero hP₀)]
      linear_combination ht
    have h₂ : r = ε * (c - s * (1 - α)) / (2 * P) := by
      rw [eq_div_iff (mul_ne_zero two_ne_zero hP₀)]
      linear_combination hr
    have h₃ : -(P * t') - P' * t = (1 + 2 * α) * (ε / (4 * κ)) * w := by
      linear_combination -(1 / 2) * ht'
    have h₄ : -(P * t') - 2 * P * t * r + (1 + 2 * α) * v * r - (P' - ε * c) * t =
        (1 + 2 * α) * (ε / (4 * κ)) * w + s * r + ε * c * t := by
      linear_combination h₃ - r * ht
    rw [h₄, h₁, h₂, hP]
    field_simp
    linear_combination 2 * ε * (1 + 2 * α) * hode - 4 * ε * (1 - α) * hs
  have e₃ : P * r' + P * r ^ 2 + (P' - ε * c) * r +
      ε ^ 2 * ((1 - A) * σ + α ^ 2 * (3 - 2 * α)) / (4 * P) = 0 := by
    have h₂ : r = ε * (c - s * (1 - α)) / (2 * P) := by
      rw [eq_div_iff (mul_ne_zero two_ne_zero hP₀)]
      linear_combination hr
    have h₃ : P * r' + P * r ^ 2 + (P' - ε * c) * r =
        ε * (ε * σ / (4 * κ)) + P * r ^ 2 - ε * c * r := by
      linear_combination 1 / 2 * hr'
    rw [h₃, h₂, hP]
    field_simp
    linear_combination -(4 * ε ^ 2) * hc + 4 * ε ^ 2 * (1 - α) ^ 2 * hs
  linear_combination f00 * e₁ + f0 * e₂ + f * e₃ - fx0 * ht + fx * hr

end NLW
