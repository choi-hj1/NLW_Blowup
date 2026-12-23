module

public import NLW.Radial.WaveActualCoefficientGlobal

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The large coefficient in terms of the approximation under the seed

Lemma 6.2. The velocity `R^app` in the large coefficient is `2 ∂_κ G^app`, where `G^app` is the
approximation `seedShellBase` used for the seed: the radial potential `G_b` plus the correction
tapered to zero between `κ = K/4` and `κ = K/2`. -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space

private theorem one_sub_smoothTransition (x : ℝ) :
    1 - Real.smoothTransition x = Real.smoothTransition (1 - x) := by
  have h := (Real.smoothTransition.pos_denom x).ne'
  rw [Real.smoothTransition, Real.smoothTransition, sub_sub_cancel,
    add_comm (expNegInvGlue (1 - x)), eq_div_iff h, sub_mul, div_mul_cancel₀ _ h]
  ring

/-- The two forms of the right radial taper. -/
theorem waveActual_one_sub_acousticRamp {K : ℝ} (hK : 0 < K) (κ : ℝ) :
    1 - acousticRamp (K / 4) (K / 2) κ = inwardRadialCutoff (κ / K) := by
  rw [acousticRamp, one_sub_smoothTransition, inwardRadialCutoff]
  congr 1
  field_simp
  ring

/-- Twice the derivative in `κ` of the approximation `G_b + χ_K U`. -/
theorem waveActual_two_mul_fderiv_seedShellBase {K ε Rb κ : ℝ} {Ω : Angles}
    {Gb : ℝ → ℝ} {U : Cover → ℝ} {θ : Angles} {y : Space} (hK : 0 < K) (hG : HasDerivAt Gb (Rb / 2) κ)
    (hU : DifferentiableAt ℝ U (θ, κ, y)) :
    2 * fderiv ℝ (seedShellBase K ε Ω Gb U θ) (0, κ, y) (0, 1, 0) =
      Rb + 2 * deriv (fun κ => inwardRadialCutoff (κ / K) * U (θ, κ, y)) κ := by
  have hline : HasDerivAt (fun κ : ℝ => ((θ, κ, y) : Cover)) (0, 1, 0) κ :=
    (hasDerivAt_const κ θ).prodMk ((hasDerivAt_id' κ).prodMk (hasDerivAt_const κ y))
  have h₁ : HasDerivAt (fun κ => U (θ, κ, y)) (fderiv ℝ U (θ, κ, y) (0, 1, 0)) κ :=
    hU.hasFDerivAt.comp_hasDerivAt κ hline
  have h₂ : HasDerivAt (fun κ => inwardRadialCutoff (κ / K))
      (-deriv (acousticRamp (K / 4) (K / 2)) κ) κ := by
    have h₃ := (((contDiff_acousticRamp (K / 4) (K / 2)).differentiable (by simp) κ).hasDerivAt
      ).const_sub 1
    exact h₃.congr_of_eventuallyEq (Eventually.of_forall fun κ =>
      (waveActual_one_sub_acousticRamp hK κ).symm)
  have h₃ : deriv (fun κ => inwardRadialCutoff (κ / K) * U (θ, κ, y)) κ = _ := (h₂.mul h₁).deriv
  rw [fderiv_seedShellBase_apply hG hU, h₃, waveActual_one_sub_acousticRamp hK]
  simp only [zero_smul, mul_one]
  ring

/-- Lemma 6.2: the large coefficient is `χ (1/R_b - 1/R^app)` with `R_b = 2 G_b'` and `R^app = 2 ∂_κ
G^app`, where `G^app` is the approximation `seedShellBase` with the correction `U`, on the orbit of
the clock through `2 π Θ`. Here `G_b' = R_b / 2` and the differentiability of `U` at the point are
hypotheses. -/
theorem waveActualOuter_eq_seedShellBase {ε α L K : ℝ} {v : ℝ → ℝ} {U : Cover → ℝ} {Gb : ℝ → ℝ}
    (Ω : Angles) (hK : 0 < K) {x : ℝ} {Θ : Angles} {y : Space}
    (hG : HasDerivAt Gb (radialRatio α L v (radialXi α L (1 + ε * x)) / 2) (1 + ε * x))
    (hU : DifferentiableAt ℝ U ((2 * Real.pi) • Θ, 1 + ε * x, y)) :
    waveActualOuter ε α L v K U (x, Θ, y) = waveActualLeft ε (1 + ε * x) *
      (1 / (2 * deriv Gb (1 + ε * x)) - 1 / (2 * fderiv ℝ (seedShellBase K ε Ω Gb U
        ((2 * Real.pi) • Θ)) (0, 1 + ε * x, y) (0, 1, 0))) := by
  rw [waveActual_two_mul_fderiv_seedShellBase hK hG hU, hG.deriv, mul_div_cancel₀ _ two_ne_zero]
  rfl

end NLW
