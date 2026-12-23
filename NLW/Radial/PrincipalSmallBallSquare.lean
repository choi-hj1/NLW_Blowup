module

public import NLW.Radial.PrincipalSmallBallMove

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted square integrals of torus averages on the ball

Lemma B.1(iv) (the averages on the ball). For a weight which changes by at most a factor `V` over
hyperbolic distance one, the averages of periodic functions are bounded in the weighted square
integrals over a hyperbolic ball. The average of width `τ ≠ 0` in both angles of a derivative along
a coordinate of the torus is bounded with the loss `|τ|⁻¹`. -/

public section

open MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

/-- A continuous nonnegative weight which changes at most by the factor `V` over hyperbolic distance
one. -/
structure SmallBallWeight (w : Space → ℝ) (V : ℝ) : Prop where
  continuous : Continuous w
  nonneg : ∀ x, 0 ≤ w x
  one_le : 1 ≤ V
  compare : ∀ x x', hyperbolicChartDist x x' ≤ 1 → w x ≤ V * w x'

/-- The weighted square integral of a function over a period cell and a hyperbolic ball. -/
@[expose] noncomputable def smallCellSq (w : Space → ℝ) (R : ℝ) (G : Cell → ℝ) : ℝ≥0∞ :=
  smallBallSq w R fun θ x => ENNReal.ofReal (G (θ, x) ^ 2)

section Square

variable {w : Space → ℝ} {V R : ℝ}

theorem smallCellSq_mono {R' : ℝ} (hR : R ≤ R') {F G : Cell → ℝ} (h : ∀ z, |F z| ≤ |G z|) :
    smallCellSq w R F ≤ smallCellSq w R' G :=
  smallBallSq_le_of_le hR fun _ _ => ENNReal.ofReal_le_ofReal (sq_le_sq.2 (h _))

theorem smallCellSq_const_mul (c : ℝ) (G : Cell → ℝ) :
    smallCellSq w R (fun z => c * G z) = ENNReal.ofReal (c ^ 2) * smallCellSq w R G := by
  have h (x : Space) : ∫⁻ θ, ENNReal.ofReal ((c * G (θ, x)) ^ 2) ∂smallTorusMeasure =
      ENNReal.ofReal (c ^ 2) * ∫⁻ θ, ENNReal.ofReal (G (θ, x) ^ 2) ∂smallTorusMeasure := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun θ => ?_
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg c)]
  unfold smallCellSq smallBallSq
  simp only [h]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun x => mul_left_comm _ _ _

theorem smallCellSq_angle_le (hw : SmallBallWeight w V) {G : Cell → ℝ} (hG : SmallMajorant G)
    (i : Fin 2) (σ : ℝ) :
    smallCellSq w R (smallCellAngle i σ G) ≤ ENNReal.ofReal V * smallCellSq w R G :=
  hG.angle_sq_le hw.continuous hw.nonneg (zero_le_one.trans hw.one_le) hw.compare i σ R

theorem smallCellSq_boost_le (hw : SmallBallWeight w V) {G : Cell → ℝ} (hG : SmallMajorant G)
    {σ : ℝ} (hσ : |σ| ≤ 1) :
    smallCellSq w R (smallCellBoost σ G) ≤ ENNReal.ofReal V * smallCellSq w (R + |σ|) G :=
  hG.boost_sq_le hw.continuous hw.nonneg (zero_le_one.trans hw.one_le) hw.compare hσ R

theorem smallMajorant_abs {g : Ball} (hg : g ∈ smallBallPeriodic) :
    SmallMajorant fun z => |(g : Cell → ℝ) z| where
  continuous := (joinedSmoothAlgebra_contDiff g).continuous.abs
  nonneg _ := abs_nonneg _
  periodic i z := congrArg abs (hg i z)

private theorem abs_angle_le (i : Fin 2) (τ : ℝ) (g : Ball) (z : Cell) :
    |(smallAngleAverage i τ g : Cell → ℝ) z| ≤
      smallCellAngle i τ (fun z => |(g : Cell → ℝ) z|) z := by
  have h := congrFun (ballAngles_smallAngleAverage i τ g z.2) z.1
  change |ballAngles (smallAngleAverage i τ g) z.2 z.1| ≤ _
  rw [h]
  exact abs_smallAngleMean_le z.1

private theorem smallCellSq_angleAverage_le (hw : SmallBallWeight w V) (i : Fin 2) (τ : ℝ) {g : Ball}
    (hg : g ∈ smallBallPeriodic) : smallCellSq w R (smallAngleAverage i τ g : Cell → ℝ) ≤
      ENNReal.ofReal V * smallCellSq w R (g : Cell → ℝ) := by
  have hm := smallMajorant_abs hg
  refine (smallCellSq_mono le_rfl fun z => ?_).trans ((smallCellSq_angle_le hw hm i τ).trans
    (mul_le_mul_right (smallCellSq_mono le_rfl fun z => (abs_abs _).le) _))
  rw [abs_of_nonneg ((hm.angle i τ).nonneg z)]
  exact abs_angle_le i τ g z

/-- The average in both angles of a periodic function is bounded in the weighted square integrals
over a ball, for every width. -/
theorem smallCellSq_torusAverage_le (hw : SmallBallWeight w V) (τ : ℝ) {g : Ball}
    (hg : g ∈ smallBallPeriodic) : smallCellSq w R (smallTorusAverage τ g : Cell → ℝ) ≤
      ENNReal.ofReal (V ^ 2) * smallCellSq w R (g : Cell → ℝ) := by
  have hV := zero_le_one.trans hw.one_le
  refine (smallCellSq_angleAverage_le hw 0 τ (smallAngleAverage_periodic 1 τ hg)).trans ?_
  refine (mul_le_mul_right (smallCellSq_angleAverage_le hw 1 τ hg) _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hV, sq]

/-- The average in both angles of a derivative of a periodic function along a coordinate of the
torus is bounded in the weighted square integrals over a ball with the loss `|τ|⁻¹`, for every
`τ ≠ 0`. The constant is numerical. -/
theorem exists_smallCellSq_torusAverage_deriv_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : Space → ℝ} {V : ℝ},
    SmallBallWeight w V → ∀ {τ : ℝ}, τ ≠ 0 → ∀ (j : Fin 2) (R : ℝ) {g : Ball},
      g ∈ smallBallPeriodic →
      smallCellSq w R (smallTorusAverage τ (smallTorusField (smallCoordinates j) g) : Cell → ℝ) ≤
        ENNReal.ofReal ((C * |τ|⁻¹ * V) ^ 2) * smallCellSq w R (g : Cell → ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_abs_smallAngleMean_deriv_le
  refine ⟨C, hC, fun {w V} hw {τ} hτ j R {g} hg => ?_⟩
  have hV := zero_le_one.trans hw.one_le
  have hm := smallMajorant_abs hg
  -- the average in the same angle
  have h₁ : smallCellSq w R
      (smallAngleAverage j τ (smallTorusField (smallCoordinates j) g) : Cell → ℝ) ≤
        ENNReal.ofReal ((C * |τ|⁻¹) ^ 2 * V) * smallCellSq w R (g : Cell → ℝ) := by
    refine (smallCellSq_mono (G := fun z => C * |τ|⁻¹ * smallCellAngle j (2 * τ)
      (fun z => |(g : Cell → ℝ) z|) z) le_rfl fun z => ?_).trans ?_
    · have h₂ := congrFun (ballAngles_smallAngleAverage j τ
        (smallTorusField (smallCoordinates j) g) z.2) z.1
      have h₃ : ballAngles (smallTorusField (smallCoordinates j) g) z.2 =
          fun θ => fderiv ℝ (ballAngles g z.2) θ (smallCoordinates j) :=
        funext (ballAngles_torusField _ g z.2)
      rw [h₃] at h₂
      have h₄ := h hτ j (contDiff_ballAngles g z.2) z.1
      rw [← h₂] at h₄
      exact h₄.trans (le_abs_self _)
    · rw [smallCellSq_const_mul, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
      exact mul_le_mul_right ((smallCellSq_angle_le hw hm j _).trans
        (mul_le_mul_right (smallCellSq_mono le_rfl fun z => (abs_abs _).le) _)) _
  have hp := smallAngleAverage_periodic j τ (smallTorusField_mem_periodic (smallCoordinates j) hg)
  -- the average in the other angle
  have h₂ : ∃ i : Fin 2, smallTorusAverage τ (smallTorusField (smallCoordinates j) g) =
      smallAngleAverage i τ (smallAngleAverage j τ (smallTorusField (smallCoordinates j) g)) := by
    fin_cases j
    · exact ⟨1, smallTorusAverage_eq_swap τ _⟩
    · exact ⟨0, rfl⟩
  obtain ⟨i, hi⟩ := h₂
  rw [hi]
  refine (smallCellSq_angleAverage_le hw i τ hp).trans ((mul_le_mul_right h₁ _).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hV]
  congr 2
  ring

end Square

end NLW
