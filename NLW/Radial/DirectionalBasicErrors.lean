module

public import NLW.Radial.DirectionalBasicRadial
public import NLW.Radial.DirectionalBasicRest
public import NLW.Radial.JoinedLinearBasicErrors

import all NLW.Radial.JoinedLinearBasicErrors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The errors on the outer interval with the directional averages

Section 5.4, with the directional averages. For a field which vanishes at `x_-` the pairing of the
averaged large term with the outer multiplier, plus `ε` times the pairing of the unperturbed
operator and of the large term with the additional test, is at most `ε β` times the outer energy,
with the number `β` of `JoinedLinearBasicErrors`, under the hypotheses on the coefficient, the test
and the weight stated in the theorem.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

namespace JoinedParams

variable {q : JoinedParams} {s τ : ℝ} {i : Option UnitSphere}
  {S₀ : Lp ℝ 2 (smallLineMeasure q.S) →L[ℝ] Lp ℝ 2 (smallLineMeasure q.S)}

/-- Section 5.4: the sum of the errors on the outer interval, for the large term and the additional
test with the directional averages. -/
theorem directionalBasic_abs_outer_errors_le (hq : JoinedLinearOrderRange q) (hε : q.ε ≤ 1 / 16)
    (hτ : |τ| ≤ 1)
    {D : ℝ} (hD : BasicCutBounds D) {P₁ : Smooth} {C₁ : ℝ} (hP : q.BasicTame P₁ (C₁ * q.ε))
    (hs : JoinedRadialSupport q.largeSupport P₁) (hS : q.BasicWaveOperator s S₀) {θ : ℝ} (hθ : 0 ≤
        θ)
    (j : ℕ) (hform : ∀ {p : ℝ} (hb : SmallBounded (smallLineFun (joinedSmoothRadial P₁)) p),
      q.BasicWaveForm hb ((j : ℝ) + 1 / 2) θ S₀) {b κ : ℝ} (hc : q.BasicRadialBounds b κ) {Λ δ r :
          ℝ}
    (hΛ₀ : 0 ≤ Λ) (hΛ₁ : 3 * Λ ≤ 1)
    (hΛ : ∀ y : UnitSphere, ‖outerLogWeightGradient q.S (q.basicRho i) y‖ ≤ Λ)
    (hδ : 6 * Λ * (1 + smallShellProfile.radialDerivativeMass) ≤ δ) (hδ₁ : δ ≤ 1)
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hrl : r ^ 2 = q.lam * q.K) (hel : q.ε ≤ q.lam) {F : Smooth}
    (hF : F ∈ smallPeriodic) (h₀ : ∀ y : (ℝ × ℝ) × Space, (F : Outer → ℝ) (q.left, y) = 0)
    (hL : SmallInside (q.cut * (q.calculus P₁ τ).L F)) (hT : SmallInside ((q.directionalCalculus P₁
        τ).T j F)) :
    |(∫ w, (q.outerMultiplier F : Outer → ℝ) w * ((q.directionalCalculus P₁ τ).T j F : Outer → ℝ) w
        ∂q.outerMeasure i) + q.ε * ⟪q.lineVec i hL, q.directionalBasicTest τ S₀ (q.cutRadial i
            hF)⟫_ℝ +
          q.ε * ⟪q.lineVec i hT, q.directionalBasicTest τ S₀ (q.cutRadial i hF)⟫_ℝ| ≤
      q.ε * (q.outerBudget D s θ Λ δ r C₁ b κ j *
        ∫ w, (q.outerDensity F : Outer → ℝ) w ∂q.outerMeasure i) := by
  have := (smallRotationLaw_cayley q.S_pos τ).mass
  have hlarge := hP.basicLarge hs
  have hD₁ := hD.one_le
  have hD₀ : 0 ≤ D := zero_le_one.trans hD₁
  have hM : 1 ≤ q.averageConstant := one_le_smallUnitConstant _ _
  have hM₀ : 0 ≤ q.averageConstant := zero_le_one.trans hM
  have hf₀ : 0 ≤ q.basicFlowSize := zero_le_one.trans one_le_basicFlowSize
  have hδ₀ : 0 ≤ δ := le_trans (by
    have := smallShellProfile.radialDerivativeMass_nonneg
    positivity) hδ
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  obtain ⟨hUX, hΦ, hUN, hGN⟩ := outer_norm_bounds (i := i) hD₁ hel h₀
  have hU : 0 ≤ joinedWeightedSeminorm (q.outerMeasure_memLp i) (joinedSmoothRadial F) :=
    apply_nonneg _ _
  have hΦ₀ : 0 ≤ joinedWeightedSeminorm (q.outerMeasure_memLp i) F := apply_nonneg _ _
  have hX := q.integral_outerDensity_nonneg i F
  have hV : 0 ≤ q.lam / q.K / 5 *
      joinedWeightedSeminorm (q.outerMeasure_memLp i) (q.outerField (some none) F) ^ 2 := by
    have := q.lam_pos
    have := q.K_pos
    positivity
  have hU₂ : joinedWeightedSeminorm (q.outerMeasure_memLp i) (joinedSmoothRadial F) ^ 2 ≤
      5 * ∫ w, (q.outerDensity F : Outer → ℝ) w ∂q.outerMeasure i := by
    linarith [sq_nonneg (joinedWeightedSeminorm (q.outerMeasure_memLp i) (joinedSmoothRadial F))]
  have hDΦ := mul_nonneg hD₀ hΦ₀
  have e₁ := (directionalBasic_abs_largePairing_sub_le (i := i) hq hτ hlarge hD₁ hD.eta
      hD.eta_deriv hΛ₀ hΛ₁ hΛ hδ hδ₁ j
    hF).trans (basicRadialError_le q hD₁ hM₀ hδ₀ hlarge.nonneg hj hr hr₁ hrl hU hUX hΦ)
  have e₂ := directionalBasic_abs_leadPairing_le (i := i) hq hε hτ hP.1 hs
      hlarge.smallBounded_radial hS
    (hform hlarge.smallBounded_radial) hθ hD₁ hD.cut_deriv hΛ hΛ₀ (by linarith) hF le_rfl le_rfl
        hUN hGN
  have e₃ := directionalBasic_abs_operator_test_le (i := i) hτ hc hS hD₁ hD.cut_deriv hΛ hΛ₀ (by
      linarith) hF
    le_rfl (le_trans (le_add_of_nonneg_right hDΦ) hUN) (le_trans ((le_mul_of_one_le_left hΦ₀
        hD₁).trans
      (le_add_of_nonneg_left hU)) hUN) hGN hL
  have e₄ := directionalBasic_abs_large_test_le (i := i) hq hτ hP hs hS hΛ₀ hΛ₁ hΛ hδ hδ₁ j hF hT
  exact errors_scalar q.eps_pos hS.nonneg hθ hM₀ hf₀ hD₀ hc.principal.nonneg hP.nonneg hj hU₂
    (radial_plus_le q.eps_pos q.K_pos hD₀ hU hΦ₀ hU₂ hΦ) (by
      rw [firstOrderNorm, mul_pow, Real.sq_sqrt hX]
      ring) e₁ e₂ e₃ e₄

end JoinedParams

end NLW
