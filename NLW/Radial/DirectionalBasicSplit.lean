module

public import NLW.Radial.DirectionalBasicTerm
public import NLW.Radial.JoinedLinearBasicSplit

import NLW.Radial.JoinedLinearDefsPeriodic
import NLW.Radial.DirectionalBasicBall
import NLW.Radial.DirectionalLinearProblem
import NLW.Radial.HyperbolicBallCover
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The sources of the operator with the directional averages

Section 5.4, (5.37) with the directional averages. On the outer interval the source of the
regularized operator does not contain the part of the small operator averaged on the ball. Its
pairings with the multipliers of Proposition 5.4 and with the additional test are sums of the
pairings of the unperturbed operator, of the large term and of the small operator. The statements on
the outer source need `|τ| ≤ 1/100`, and the pairings need the further hypotheses stated with them.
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

variable {q : JoinedParams} {E : JoinedSmallOperator} {τ : ℝ} {i : Option UnitSphere}

/-- For `|τ| ≤ 1/100` the representation on the outer interval of the part averaged on the ball
vanishes up to the interface, on the unit sphere. -/
theorem directionalBasic_sourceTransition_eq_zero (hτ : |τ| ≤ 1 / 100) (g : Ball) {z : Outer}
    (hz : z.1 ≤ q.right) (hy : ‖z.2.2‖ = 1) :
    (q.sourceTransition (q.directionalBallPart E τ g) : Outer → ℝ) z = 0 := by
  have h₁ : q.xiCut ≤ q.xi z.1 :=
    JoinedLinearOrderRange.radialXi_le (q.kappa_pos _) (q.kappa_le_K hz)
  have h₂ : hyperbolicChartDist (q.radius z.1 • z.2.2) 0 = q.xi z.1 := by
    rw [hyperbolicChartDist_zero, norm_smul, hy, mul_one, Real.norm_of_nonneg (q.radius_pos z.1).le,
      JoinedParams.radius, Real.arsinh_sinh]
  rw [q.sourceTransition_apply, q.directionalBasic_ballPart_eq_zero E hτ g _ (by
    change _ ≤ hyperbolicChartDist (q.radius z.1 • z.2.2) 0
    rw [h₂]
    linarith), mul_zero]

/-- The outer source of the regularized operator, without the part averaged on the ball. -/
@[expose] noncomputable def directionalBasicOuterPart (q : JoinedParams) (P₁ : Smooth) (E :
    JoinedSmallOperator) (τ : ℝ)
    (j : ℕ) (F : Smooth) : Smooth :=
  (q.calculus P₁ τ).L F + (q.directionalCalculus P₁ τ).T j F + q.directionalOuterPart E τ F

/-- For `|τ| ≤ 1/100`, on the outer interval the source is the part without the average on the
ball. -/
theorem directionalBasic_outer_source_ae (hτ : |τ| ≤ 1 / 100) (P₁ : Smooth) (j : ℕ) (z : Ball ×
    Smooth) :
    ((q.directionalOperator P₁ E τ j z).2 : Outer → ℝ) =ᵐ[q.outerMeasure i]
      (q.directionalBasicOuterPart P₁ E τ j z.2 : Outer → ℝ) := by
  filter_upwards [q.ae_outerMeasure i] with w hw
  have h := directionalBasic_sourceTransition_eq_zero (E := E) hτ z.1 hw.1.2
    (mem_sphere_zero_iff_norm.1 hw.2.2)
  rw [directionalOperator_snd, q.directionalCalculus_L P₁ τ P₁ τ]
  change (q.directionalBasicOuterPart P₁ E τ j z.2 : Outer → ℝ) w + _ = _
  rw [h, add_zero]

/-- The norm of the outer source. -/
theorem directionalBasic_seminorm_outerPart (hτ : |τ| ≤ 1 / 100) (P₁ : Smooth) (j : ℕ) (z : Ball ×
    Smooth) :
    joinedWeightedSeminorm (q.outerMeasure_memLp i) (q.directionalBasicOuterPart P₁ E τ j z.2) =
      joinedWeightedSeminorm (q.outerMeasure_memLp i) (q.directionalOperator P₁ E τ j z).2 := by
  refine (pow_left_inj₀ (apply_nonneg _ _) (apply_nonneg _ _) two_ne_zero).1 ?_
  rw [joinedWeightedSeminorm_sq, joinedWeightedSeminorm_sq]
  exact integral_congr_ae ((directionalBasic_outer_source_ae hτ P₁ j z).mono fun w hw => by
    change _ ^ 2 = _ ^ 2
    rw [hw])

/-- The pairing of the outer source with the outer multiplier. -/
theorem directionalBasic_integral_multiplier_source (hτ : |τ| ≤ 1 / 100) (P₁ : Smooth) (j : ℕ) (z :
    Ball × Smooth) :
    ∫ w, (q.outerMultiplier z.2 : Outer → ℝ) w * ((q.directionalOperator P₁ E τ j z).2 : Outer → ℝ)
        w
        ∂q.outerMeasure i =
      (∫ w, (q.outerMultiplier z.2 : Outer → ℝ) w * ((q.calculus P₁ τ).L z.2 : Outer → ℝ) w
          ∂q.outerMeasure i) +
        (∫ w, (q.outerMultiplier z.2 : Outer → ℝ) w * ((q.directionalCalculus P₁ τ).T j z.2 : Outer
            → ℝ) w
          ∂q.outerMeasure i) +
        ∫ w, (q.outerMultiplier z.2 : Outer → ℝ) w * (q.directionalOuterPart E τ z.2 : Outer → ℝ) w
          ∂q.outerMeasure i := by
  have hi (g : Smooth) : Integrable (fun w => (q.outerMultiplier z.2 : Outer → ℝ) w *
      (g : Outer → ℝ) w) (q.outerMeasure i) :=
    (q.outerMeasure_memLp i (q.outerMultiplier z.2)).integrable_mul (q.outerMeasure_memLp i g)
  have h₁ := integral_add (hi ((q.calculus P₁ τ).L z.2)) (hi ((q.directionalCalculus P₁ τ).T j z.2))
  have h₂ := integral_add ((hi ((q.calculus P₁ τ).L z.2)).add (hi ((q.directionalCalculus P₁ τ).T j
      z.2)))
    (hi (q.directionalOuterPart E τ z.2))
  refine Eq.trans ?_ (h₂.trans (congrArg (· + _) h₁))
  refine integral_congr_ae ?_
  filter_upwards [directionalBasic_outer_source_ae (E := E) (i := i) hτ P₁ j z] with w hw
  have h₃ (a b c d : ℝ) : a * (b + c + d) = a * b + a * c + a * d := by ring
  exact (congrArg ((q.outerMultiplier z.2 : Outer → ℝ) w * ·) hw).trans (h₃ _ _ _ _)

section Test

variable {F : Smooth} {P₁ : Smooth}

theorem directionalBasic_large_periodic (hP : P₁ ∈ smallPeriodic) (τ : ℝ) (j : ℕ)
    (hF : F ∈ smallPeriodic) : (q.directionalCalculus P₁ τ).T j F ∈ smallPeriodic := by
  have hav {u : Smooth} (hu : u ∈ smallPeriodic) :
      directionalOuterAverage q.S q.Ω τ u ∈ smallPeriodic := directionalOuterAverage_periodic _ _ _
          hu
  have hd := hav (radial_mem_smallPeriodic hF)
  exact add_mem (radial_mem_smallPeriodic (hav (mul_mem hP hd)))
    (nsmul_mem (hav (mul_mem (radial_mem_smallPeriodic hP) hd)) j)

theorem directionalBasicOuterPart_periodic (hP : P₁ ∈ smallPeriodic) (hE : E.OuterForall (· ∈
    smallPeriodic)) (j : ℕ)
    (hF : F ∈ smallPeriodic) : q.directionalBasicOuterPart P₁ E τ j F ∈ smallPeriodic :=
  add_mem (add_mem (q.outerOperator_periodic P₁ τ hF) (directionalBasic_large_periodic hP τ j hF))
    (q.directionalOuterPart_periodic hE τ hF)

/-- The pairing of the outer source with an element of the extended interval. -/
theorem directionalBasic_inner_outerPart (hq : JoinedLinearOrderRange q) (hτ : |τ| ≤ 1) (hP : P₁ ∈
    smallPeriodic)
    (hs : JoinedRadialSupport q.largeSupport P₁) (hE : E.OuterForall (· ∈ smallPeriodic)) (j : ℕ)
    (hF : F ∈ smallPeriodic) (hL : SmallInside (q.cut * (q.calculus P₁ τ).L F))
    (hT : SmallInside ((q.directionalCalculus P₁ τ).T j F)) (hH : SmallInside (q.cut *
        q.directionalOuterPart E τ F))
    (y : Lp ℝ 2 (smallLineMeasure q.S)) :
    ⟪q.lineVec i (basicCut_mul_outerInside q (directionalBasicOuterPart_periodic (q := q) (τ := τ)
        hP hE j hF)).small, y⟫_ℝ =
      ⟪q.lineVec i hL, y⟫_ℝ + ⟪q.lineVec i hT, y⟫_ℝ + ⟪q.lineVec i hH, y⟫_ℝ := by
  have e : q.cut * q.directionalBasicOuterPart P₁ E τ j F =
      q.cut * (q.calculus P₁ τ).L F + (q.directionalCalculus P₁ τ).T j F + q.cut *
          q.directionalOuterPart E τ F := by
    rw [directionalBasicOuterPart, mul_add, mul_add, directionalBasic_T_eq,
        cut_mul_directionalBasicLargeTerm hq hτ hs]
  rw [lineVec_congr _ ((hL.add hT).add hH) e, lineVec_add (hL.add hT) hH, lineVec_add hL hT,
    inner_add_left, inner_add_left]

/-- The outer source against an element of the extended interval. -/
theorem directionalBasic_abs_inner_outerPart_le (hP : P₁ ∈ smallPeriodic) (hE : E.OuterForall (· ∈
    smallPeriodic))
    (j : ℕ) (hF : F ∈ smallPeriodic) {y : Lp ℝ 2 (smallLineMeasure q.S)} {Y : ℝ} (hy : ‖y‖ ≤ Y) :
    |⟪q.lineVec i (basicCut_mul_outerInside q (directionalBasicOuterPart_periodic (q := q) (τ := τ)
        hP hE j hF)).small, y⟫_ℝ| ≤
      joinedWeightedSeminorm (q.outerMeasure_memLp i) (q.directionalBasicOuterPart P₁ E τ j F) * Y
          :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_lineVec_cut_le
      (directionalBasicOuterPart_periodic (q := q) (τ := τ) hP hE j hF))
    hy (norm_nonneg _) (apply_nonneg _ _))

end Test

section BallSide

variable {a₀ Cρ rc : ℝ} {ξ ϱ : ℝ → ℝ} (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)

/-- The pairing of the source on the ball with the ball multiplier. The integrability of the pairing
with every smooth periodic source is a hypothesis. -/
theorem directionalBasic_ballLoad_source (ha₀ : 0 < a₀) {z : Ball × Smooth} (hz : z ∈ q.fieldSpace)
    (hE : E.OuterForall (· ∈ smallPeriodic)) (hE' : E.BallForall (· ∈ joinedLinearBallPeriodic))
    (hint : ∀ h ∈ joinedLinearBallPeriodic,
      Integrable (ballLoadDensity H i z.1 (h : Cell → ℝ)) (q.ballClockMeasure rc)) (P₁ : Smooth) (j
          : ℕ) :
    ballLoad H i z.1 ((q.directionalOperator P₁ E τ j z).1 : Cell → ℝ) =
      ballPairing H i z.1 + ballLoad H i z.1 (q.directionalBallPart E τ z.1 : Cell → ℝ) +
        ballLoad H i z.1 (q.sourceToBall (q.directionalOuterPart E τ z.2) : Cell → ℝ) := by
  have h₁ := hint _ (q.ballOperator_mem_periodic hz.1)
  have h₂ := hint _ (q.directionalBallPart_periodic hE' τ hz.1)
  have h₃ := hint _ (q.sourceToBall_periodic (q.directionalOuterPart_periodic hE τ hz.2.1))
  have h₁₂ := hint _ (add_mem (q.ballOperator_mem_periodic hz.1) (q.directionalBallPart_periodic
      hE' τ hz.1))
  rw [ballPairing_eq_ballLoad H ha₀ i hz.1, ← ballLoad_add H i z.1 h₁ h₂]
  exact ballLoad_add H i z.1 h₁₂ h₃

end BallSide

end JoinedParams

end NLW
