module

public import NLW.Radial.DirectionalBasicErrors
public import NLW.Radial.DirectionalBasicSplit
public import NLW.Radial.JoinedLinearBasicFixed

import all NLW.Radial.JoinedLinearBasicFixed
import NLW.Radial.DirectionalLinearProblem
import NLW.Radial.JoinedLinearDefsPeriodic
import NLW.Radial.PrincipalSmallActual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The basic estimate with the directional averages at fixed parameters

Section 5.4, (5.40) with the directional averages. The inequality of Proposition 5.4 for the
unperturbed operator, the errors on the outer interval and the errors of the small operator give the
basic estimate for the operator with the directional averages, if the errors are at most half of the
interior forms.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

variable {q : JoinedParams} {s τ : ℝ} {i : Option UnitSphere}
  {S₀ : Lp ℝ 2 (smallLineMeasure q.S) →L[ℝ] Lp ℝ 2 (smallLineMeasure q.S)}
  {a₀ Cρ rc : ℝ} {ξ ϱ : ℝ → ℝ} (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)

/-- Section 5.4, (5.40) at fixed parameters, for the operator with the directional averages. The
hypotheses are the inequality `hgreen` of Proposition 5.4 without perturbation, the bound `hload` of
the ball multiplier, the bounds of the coefficients and of the operator `S₀`, the three bounds `h₁,
h₂, h₃` of the pairings of the small operator, and the smallness of the coefficient `outerBudget` of
the errors. -/
theorem directionalBasic_estimate_of_errors (ha₀ : 0 < a₀) (hq : JoinedLinearOrderRange q) (hε :
    q.ε ≤ 1 / 16)
    (hτ : |τ| ≤ 1 / 100) (hlK : q.lam * q.K ≤ 1 / 250) {D : ℝ} (hD : BasicCutBounds D) {P₁ : Smooth}
    {C₁ : ℝ} (hP : q.BasicTame P₁ (C₁ * q.ε)) (hs : JoinedRadialSupport q.largeSupport P₁)
    (hS : q.BasicWaveOperator s S₀) {θ : ℝ} (hθ : 0 ≤ θ) (j : ℕ)
    (hform : ∀ {p : ℝ} (hb : SmallBounded (smallLineFun (joinedSmoothRadial P₁)) p),
      q.BasicWaveForm hb ((j : ℝ) + 1 / 2) θ S₀) {b κ : ℝ} (hc : q.BasicRadialBounds b κ) {Λ δ r :
          ℝ}
    (hΛ₀ : 0 ≤ Λ) (hΛ₁ : 3 * Λ ≤ 1)
    (hΛ : ∀ y : UnitSphere, ‖outerLogWeightGradient q.S (q.basicRho i) y‖ ≤ Λ)
    (hδ : 6 * Λ * (1 + smallShellProfile.radialDerivativeMass) ≤ δ) (hδ₁ : δ ≤ 1)
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hrl : r ^ 2 = q.lam * q.K) (hel : q.ε ≤ q.lam)
    (hβ : q.outerBudget D s θ Λ δ r C₁ b κ j ≤ 1 / 4) {E : JoinedSmallOperator}
    (hE : E.OuterForall (· ∈ smallPeriodic)) (hE' : E.BallForall (· ∈ joinedLinearBallPeriodic))
    {z : Ball × Smooth} (hz : z ∈ q.fieldSpace) (hI : 0 ≤ ballBulk H i z.1)
    (hgreen : (∫ w, (q.outerMultiplier z.2 : Outer → ℝ) w * ((q.calculus P₁ τ).L z.2 : Outer → ℝ) w
        ∂q.outerMeasure i) - ballPairing H i z.1 ≤
          -ballBulk H i z.1 - q.ε * ∫ w, (q.outerDensity z.2 : Outer → ℝ) w ∂q.outerMeasure i)
    {L : ℝ} (hL : 0 ≤ L) (hload : ∀ h ∈ joinedLinearBallPeriodic,
      Integrable (ballLoadDensity H i z.1 (h : Cell → ℝ)) (q.ballClockMeasure rc) ∧
        |ballLoad H i z.1 (h : Cell → ℝ)| ≤ L * √(∫ y, (h : Cell → ℝ) y ^ 2 ∂q.ballMeasure i) *
          √(q.ε⁻¹ * ballBulk H i z.1)) {μ : ℝ} (hμ : μ ≤ 1 / 16)
    (h₁ : |(∫ w, (q.outerMultiplier z.2 : Outer → ℝ) w * (q.directionalOuterPart E τ z.2 : Outer →
        ℝ) w
        ∂q.outerMeasure i) - ballLoad H i z.1 (q.sourceToBall (q.directionalOuterPart E τ z.2) :
            Cell → ℝ)| ≤
          μ * q.ε * basicEnergy H i z ^ 2)
    (h₂ : |ballLoad H i z.1 (q.directionalBallPart E τ z.1 : Cell → ℝ)| ≤ μ * q.ε * basicEnergy H i
        z ^ 2)
    (h₃ : ∀ hH : SmallInside (q.cut * q.directionalOuterPart E τ z.2),
      |⟪q.lineVec i hH, q.directionalBasicTest τ S₀ (q.cutRadial i hz.2.1)⟫_ℝ| ≤ μ * basicEnergy H
          i z ^ 2) :
    q.ε * basicEnergy H i z ≤
      (8 + 6 * s) * joinedWeightedSeminorm (q.outerMeasure_memLp i) (q.directionalOperator P₁ E τ j
          z).2 +
        2 * L * joinedWeightedSeminorm (q.ballMeasure_memLp i) (q.directionalOperator P₁ E τ j z).1
            := by
  have hF := hz.2.1
  have hτ₁ : |τ| ≤ 1 := hτ.trans (by norm_num)
  have hε₀ := q.eps_pos
  have hs₀ := hS.nonneg
  have hX := q.integral_outerDensity_nonneg i z.2
  have hIε : 0 ≤ q.ε⁻¹ * ballBulk H i z.1 := mul_nonneg (inv_nonneg.2 hε₀.le) hI
  have hT₂ : basicEnergy H i z ^ 2 = (∫ w, (q.outerDensity z.2 : Outer → ℝ) w ∂q.outerMeasure i) +
      q.ε⁻¹ * ballBulk H i z.1 := Real.sq_sqrt (add_nonneg hX hIε)
  have hT₀ : 0 ≤ basicEnergy H i z := Real.sqrt_nonneg _
  -- the elements of the extended interval
  have hLin := (basicCut_mul_outerInside q (q.outerOperator_periodic P₁ τ hF)).small
  have hHin := (basicCut_mul_outerInside q (q.directionalOuterPart_periodic hE τ hF)).small
  have hTin : SmallInside ((q.directionalCalculus P₁ τ).T j z.2) := by
    rw [directionalBasic_T_eq, directionalBasicLargeTerm_cut hq hτ₁ hs]
    exact (directionalBasicLargeTerm_outerInside hq hτ₁ hs hP.1 j
      (basicCut_mul_outerInside q (radial_mem_smallPeriodic hF)).small).small
  let Z := q.directionalBasicTest τ S₀ (q.cutRadial i hF)
  have hZ : ‖Z‖ ≤ s * (3 * basicEnergy H i z) := by
    have hU : joinedWeightedSeminorm (q.outerMeasure_memLp i) (joinedSmoothRadial z.2) ≤
        3 * basicEnergy H i z := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      have e := q.integral_outerDensity i z.2
      have hl := q.lam_pos
      have hK := q.K_pos
      have a₁ : 0 ≤ q.lam / q.K / 5 * joinedWeightedSeminorm (q.outerMeasure_memLp i)
          (q.outerField (some none) z.2) ^ 2 := by positivity
      have a₂ : 0 ≤ q.lam / 8 * ∑ k : Fin 3, joinedWeightedSeminorm (q.outerMeasure_memLp i)
          (q.outerField (some (some k)) z.2) ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [mul_pow, hT₂]
      linarith [sq_nonneg (joinedWeightedSeminorm (q.outerMeasure_memLp i) (joinedSmoothRadial
          z.2))]
    refine (ContinuousLinearMap.le_of_opNorm_le _ (hS.directionalBasicTest hτ₁).norm_le _).trans
      (mul_le_mul_of_nonneg_left ?_ hs₀)
    exact (norm_lineVec_cut_le (radial_mem_smallPeriodic hF)).trans hU
  -- the pairings
  have hsplit := directionalBasic_integral_multiplier_source (q := q) (E := E) (i := i) hτ P₁ j z
  have hinner := directionalBasic_inner_outerPart (i := i) hq hτ₁ hP.1 hs hE j hF hLin hTin hHin Z
  have hball := directionalBasic_ballLoad_source (τ := τ) H ha₀ hz hE hE' (fun h hh => (hload h
      hh).1) P₁ j
  have herr := directionalBasic_abs_outer_errors_le (i := i) hq hε hτ₁ hD hP hs hS hθ j hform hc
      hΛ₀ hΛ₁ hΛ hδ hδ₁ hr
    hr₁ hrl hel hF hz.2.2.1 hLin hTin
  -- the bounds of the source
  have ha : |∫ w, (q.outerMultiplier z.2 : Outer → ℝ) w *
      ((q.directionalOperator P₁ E τ j z).2 : Outer → ℝ) w ∂q.outerMeasure i| ≤
        4 * basicEnergy H i z * joinedWeightedSeminorm (q.outerMeasure_memLp i)
          (q.directionalOperator P₁ E τ j z).2 := by
    refine (abs_integral_mul_le_joinedWeightedSeminorm (q.outerMeasure_memLp i) _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (apply_nonneg _ _))
    refine abs_le_of_sq_le_sq' ((seminorm_outerMultiplier_sq_le hlK hz.2.2.1).trans ?_)
      (by positivity) |>.2
    rw [mul_pow, hT₂]
    linarith
  have hy := directionalBasic_abs_inner_outerPart_le (i := i) (τ := τ) hP.1 hE j hF hZ
  rw [directionalBasic_seminorm_outerPart hτ] at hy
  have hper : (q.directionalOperator P₁ E τ j z).1 ∈ joinedLinearBallPeriodic := by
    rw [directionalOperator_fst]
    exact add_mem (add_mem (q.ballOperator_mem_periodic hz.1) (q.directionalBallPart_periodic hE' τ
        hz.1))
      (q.sourceToBall_periodic (q.directionalOuterPart_periodic hE τ hF))
  have hb : |ballLoad H i z.1 ((q.directionalOperator P₁ E τ j z).1 : Cell → ℝ)| ≤
      L * joinedWeightedSeminorm (q.ballMeasure_memLp i) (q.directionalOperator P₁ E τ j z).1 *
        basicEnergy H i z := by
    refine (hload _ hper).2.trans ?_
    rw [← joinedWeightedSeminorm_sq (q.ballMeasure_memLp i), Real.sqrt_sq (apply_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_left hX))
      (mul_nonneg hL (apply_nonneg _ _))
  refine estimate_scalar hε₀ q.eps_lt_one.le hX hI hs₀ (apply_nonneg _ _) (apply_nonneg _ _) hL hT₀
      hT₂
    hgreen herr hβ hμ h₁ h₂ (h₃ hHin) ?_ ha hb hy
  rw [hsplit, hball, hinner]
  ring

end JoinedParams

end NLW
