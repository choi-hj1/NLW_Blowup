module

public import NLW.Oscillator.RationalMode
public import NLW.Oscillator.ReflectionComparison

import NLW.Oscillator.ReflectionIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Wronskian comparison with the rational potential and mode -/

public section

open MeasureTheory

namespace NLW

/-- The rational reflection integral includes the negative factor from the potential. -/
theorem integral_rationalPotential_mul_rationalMode_sq :
    (∫ x : ℝ, rationalPotential x * rationalMode x ^ 2) =
      -(8 * (Real.pi : ℂ) / (3 * Complex.exp 2)) := by
  calc
    _ = ∫ x : ℝ, (-2 : ℂ) * (Complex.exp (2 * (x : ℂ) * Complex.I) *
        ((x : ℂ) ^ 2 / ((x : ℂ) - Complex.I) ^ 4)) := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      dsimp only
      rw [rationalPotential_mul_rationalMode_sq,
        show (2 : ℂ) * (Complex.I * (x : ℂ)) = 2 * (x : ℂ) * Complex.I by ring]
      ring
    _ = _ := by rw [integral_const_mul, reflection_integral]; ring

/-- The exact modulus of the rational reflection integral. -/
theorem norm_integral_rationalPotential_mul_rationalMode_sq :
    ‖∫ x : ℝ, rationalPotential x * rationalMode x ^ 2‖ =
      8 * Real.pi / (3 * Real.exp 2) := by
  rw [integral_rationalPotential_mul_rationalMode_sq, norm_neg, norm_div, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le]
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_exp_ofReal]

/-- The rational reflection integral is nonzero. -/
theorem integral_rationalPotential_mul_rationalMode_sq_ne_zero :
    (∫ x : ℝ, rationalPotential x * rationalMode x ^ 2) ≠ 0 := by
  apply norm_pos_iff.mp
  rw [norm_integral_rationalPotential_mul_rationalMode_sq]
  exact div_pos (mul_pos (by norm_num) Real.pi_pos) (mul_pos (by norm_num) (Real.exp_pos 2))

/-- The total integral of the norm of the rational potential is twice pi. -/
theorem integral_norm_rationalPotential :
    (∫ x : ℝ, ‖rationalPotential x‖) = 2 * Real.pi := by
  simp_rw [norm_rationalPotential]
  rw [integral_const_mul, integral_univ_inv_one_add_sq]

/-- For the left-normalized Wronskian identity at frequency one, the stated integral
error budget gives the positive lower bound `(π / exp 2) * s` for the reflection modulus. -/
theorem norm_reflection_ge_of_rational_comparison
    {V W f g : ℝ → ℂ} {s M δ : ℝ} {τ B : ℂ}
    (hs : 0 < s) (hV : Integrable V) (hW : Integrable W)
    (hf : Continuous f) (hg : Continuous g) (hM : 1 ≤ M)
    (hfM : ∀ x, ‖f x‖ ≤ M) (hgM : ∀ x, ‖g x‖ ≤ M)
    (hfδ : ∀ x, ‖f x - rationalMode x‖ ≤ δ)
    (hgδ : ∀ x, ‖g x - rationalMode x‖ ≤ δ)
    (hτ : ‖τ‖ ≤ 2)
    (hB : 2 * Complex.I * τ * B = ∫ x : ℝ, (V x - W x) * g x * f x)
    (hsmall : M ^ 2 * (∫ x : ℝ, ‖(V x - W x) / (s : ℂ) - 3 * rationalPotential x‖) +
      12 * Real.pi * M * δ ≤ 4 * Real.pi / Real.exp 2) :
    0 < (Real.pi / Real.exp 2) * s ∧ (Real.pi / Real.exp 2) * s ≤ ‖B‖ := by
  have hF : Continuous rationalMode :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_rationalMode x).continuousAt
  have hFM (x : ℝ) : ‖rationalMode x‖ ≤ M := (norm_rationalMode_le_one x).trans hM
  have herror :
      M ^ 2 * (∫ x : ℝ, ‖(V x - W x) / (s : ℂ) - 3 * rationalPotential x‖) +
        6 * M * δ * (∫ x : ℝ, ‖rationalPotential x‖) ≤
          3 * ‖∫ x : ℝ, rationalPotential x * rationalMode x ^ 2‖ / 2 := by
    rw [integral_norm_rationalPotential, norm_integral_rationalPotential_mul_rationalMode_sq,
      show 6 * M * δ * (2 * Real.pi) = 12 * Real.pi * M * δ by ring,
      show 3 * (8 * Real.pi / (3 * Real.exp 2)) / 2 = 4 * Real.pi / Real.exp 2 by ring]
    exact hsmall
  have hbound := norm_reflection_ge_of_wronskian_integral hs hV hW integrable_rationalPotential
    hf hg hF hfM hgM hFM hfδ hgδ hτ hB integral_rationalPotential_mul_rationalMode_sq_ne_zero
    herror
  rw [norm_integral_rationalPotential_mul_rationalMode_sq,
    show 3 * s * (8 * Real.pi / (3 * Real.exp 2)) / 8 = (Real.pi / Real.exp 2) * s by ring] at hbound
  exact hbound

end NLW
