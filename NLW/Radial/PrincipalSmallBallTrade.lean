module

public import NLW.Radial.PrincipalSmallBallSquare

import NLW.Radial.SmallProductBallActual
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A derivative in the pairing with an averaged function on the ball

Proposition 5.7, step 4 of the proof, in the ball. A multiplier `W p`, with a Lipschitz weight `W`
which depends only on the point of the hyperbolic space, is paired with the average `Π_τ Y ψ` of a
derivative of a function `ψ` supported in a ball. Up to an error which contains no derivative of `ψ`
or `p`, the derivative is moved to the average of `p`. The derivative `Y` is a frame derivative or a
derivative along a coordinate of the torus. The error is bounded, uniformly in `0 < |τ| ≤ 1/100`, by
the weighted square integrals of `p` and of a function which dominates `ψ`. -/

public section

open MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

/-- Two functions `p` and `ψ` on the ball, periodic in both angles. The function `ψ` is supported in
the ball of radius `R` and is at most `β |G|`. The weighted square integrals of `G` over this ball
and of `p` over the ball of radius `R + 1/50` are at most `X`. -/
structure SmallBallTrade (ρ : Space → ℝ) (R β X : ℝ) (p ψ : Ball) (G : Cell → ℝ) : Prop where
  left_periodic : p ∈ smallBallPeriodic
  right_periodic : ψ ∈ smallBallPeriodic
  support : SmallBallSupport R (ψ : Cell → ℝ)
  continuous : Continuous G
  factor_nonneg : 0 ≤ β
  bound : ∀ z, |(ψ : Cell → ℝ) z| ≤ β * |G z|
  square_nonneg : 0 ≤ X
  square_le : smallCellSq ρ R G ≤ ENNReal.ofReal X
  left_square_le : smallCellSq ρ (R + 1 / 50) (p : Cell → ℝ) ≤ ENNReal.ofReal X

section Fiber

private theorem abs_integral_add_le {u₁ u₂ b : Cell → ℝ} (h₁ : Integrable u₁ smallBallCell)
    (h₂ : Integrable u₂ smallBallCell) (hb : Integrable b smallBallCell) {c : ℝ}
    (h : ∀ θ, |(∫ x, u₁ (θ, x) ∂hyperbolicChartVolume) + ∫ x, u₂ (θ, x) ∂hyperbolicChartVolume| ≤
      c * ∫ x, b (θ, x) ∂hyperbolicChartVolume) :
    |(∫ z, u₁ z ∂smallBallCell) + ∫ z, u₂ z ∂smallBallCell| ≤ c * ∫ z, b z ∂smallBallCell := by
  have e₁ : ∫ z, u₁ z ∂smallBallCell = ∫ θ, ∫ x, u₁ (θ, x) ∂hyperbolicChartVolume ∂smallTorusMeasure :=
    integral_prod _ h₁
  have e₂ : ∫ z, u₂ z ∂smallBallCell = ∫ θ, ∫ x, u₂ (θ, x) ∂hyperbolicChartVolume ∂smallTorusMeasure :=
    integral_prod _ h₂
  have e₃ : ∫ z, b z ∂smallBallCell = ∫ θ, ∫ x, b (θ, x) ∂hyperbolicChartVolume ∂smallTorusMeasure :=
    integral_prod _ hb
  have i₁ : Integrable (fun θ => ∫ x, u₁ (θ, x) ∂hyperbolicChartVolume) smallTorusMeasure :=
    h₁.integral_prod_left
  have i₂ : Integrable (fun θ => ∫ x, u₂ (θ, x) ∂hyperbolicChartVolume) smallTorusMeasure :=
    h₂.integral_prod_left
  have i₃ : Integrable (fun θ => ∫ x, b (θ, x) ∂hyperbolicChartVolume) smallTorusMeasure :=
    hb.integral_prod_left
  rw [e₁, e₂, e₃, ← integral_add i₁ i₂, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (i₃.const_mul c) (Filter.Eventually.of_forall fun θ =>
    (Real.norm_eq_abs _).le.trans (h θ))

end Fiber

variable {ρ W : Space → ℝ} {M V R β X : ℝ} {p ψ : Ball} {G : Cell → ℝ}

private theorem support_abs_mul {ψ F : Cell → ℝ} (h : SmallBallSupport R ψ) :
    SmallBallSupport R fun z => |ψ z| * F z := fun z hz => by
  dsimp only
  rw [h z hz, abs_zero, zero_mul]

/-- The integral of the error for the average over small hyperbolic balls. -/
private theorem majorant_le (hρ : SmallBallWeight ρ V) (h : SmallBallTrade ρ R β X p ψ G) {Q : Ball}
    (hQ : Q ∈ smallBallPeriodic) {σ c D : ℝ} (hσ : |σ| ≤ 1 / 50) (hc : 0 ≤ c) (hD : 1 ≤ D)
    (hs : ENNReal.ofReal (c ^ 2) * smallCellSq ρ (R + 1 / 50) (Q : Cell → ℝ) ≤
      ENNReal.ofReal (D * X)) :
    Integrable (fun z : Cell => |(ψ : Cell → ℝ) z| * (ρ z.2 *
        smallCellBoost σ (fun z => |(Q : Cell → ℝ) z|) z)) smallBallCell ∧
      c * ∫ z : Cell, |(ψ : Cell → ℝ) z| * (ρ z.2 *
        smallCellBoost σ (fun z => |(Q : Cell → ℝ) z|) z) ∂smallBallCell ≤ V * D * (β * X) := by
  have hV := zero_le_one.trans hρ.one_le
  have hX := h.square_nonneg
  have hm := (smallMajorant_abs hQ).boost σ
  have hψ : Continuous (ψ : Cell → ℝ) := (joinedSmoothAlgebra_contDiff ψ).continuous
  have hρc : Continuous fun z : Cell => ρ z.2 := hρ.continuous.comp continuous_snd
  refine ⟨integrable_smallBallCell (hψ.abs.mul (hρc.mul hm.continuous))
    (support_abs_mul h.support), ?_⟩
  have hY : 0 ≤ V * D * X := by positivity
  have hle : X ≤ V * D * X := le_mul_of_one_le_left hX (one_le_mul_of_one_le_of_one_le hρ.one_le hD)
  have h₁ : smallCellSq ρ R (fun z => c * smallCellBoost σ (fun z => |(Q : Cell → ℝ) z|) z) ≤
      ENNReal.ofReal (V * D * X) := by
    rw [smallCellSq_const_mul]
    refine (mul_le_mul_right (smallCellSq_boost_le hρ (smallMajorant_abs hQ)
      (hσ.trans (by norm_num))) _).trans ?_
    rw [mul_left_comm, mul_assoc V, ENNReal.ofReal_mul hV]
    refine mul_le_mul_right (le_trans (mul_le_mul_right ?_ _) hs) _
    exact smallCellSq_mono (by linarith) fun z => (abs_abs _).le
  have hcm : Continuous fun z => c * smallCellBoost σ (fun z => |(Q : Cell → ℝ) z|) z :=
    continuous_const.mul hm.continuous
  have h₂ := integral_abs_mul_le hρ.continuous hρ.nonneg hψ h.continuous hcm h.support h.factor_nonneg h.bound hY
    (h.square_le.trans (ENNReal.ofReal_le_ofReal hle)) h₁
  rw [← integral_const_mul]
  refine le_trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)))
    (h₂.trans_eq (by ring))
  dsimp only
  rw [abs_of_nonneg (mul_nonneg hc (hm.nonneg z))]
  ring

/-- Proposition 5.7, step 4 of the proof, in the ball: the pairing of `W p` with the average of `ψ`,
without a derivative, for `p` and `ψ` as in `SmallBallTrade` and `0 < |τ| ≤ 1/100`. The multiplier
`W` is bounded and Lipschitz relative to the weight `ρ`, which changes at most by the factor `V`. -/
theorem abs_integral_mul_ballAverage_le (hW : SmallBallTest ρ W M) (hM : 0 ≤ M)
    (hρ : SmallBallWeight ρ V) (h : SmallBallTrade ρ R β X p ψ G) {τ : ℝ} (hτ : τ ≠ 0)
    (hτ₁ : |τ| ≤ 1 / 100) :
    |∫ z, W z.2 * (p : Cell → ℝ) z * (joinedLinearBallAverage τ ψ : Cell → ℝ) z ∂smallBallCell| ≤
      2 * M * V ^ 3 * (β * X) := by
  have hψp := boostAverage_periodic τ h.right_periodic
  have hP := smallTorusAverage_periodic τ h.left_periodic
  obtain ⟨hi, hb⟩ := majorant_le hρ h hP (σ := τ) (c := 1) (D := V ^ 2) (by linarith) zero_le_one
    (one_le_pow₀ hρ.one_le) (by
      rw [one_pow, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_mul (sq_nonneg V)]
      exact (smallCellSq_torusAverage_le hρ τ h.left_periodic).trans
        (mul_le_mul_right h.left_square_le _))
  rw [ballAverage_eq, integral_smallBall_torusAverage hW.continuous τ h.left_periodic hψp
    (h.support.boost τ)]
  have h₀ : Integrable (fun _ : Cell => (0 : ℝ)) smallBallCell := integrable_zero _ _ _
  have h₁ := abs_integral_add_le (c := 2 * M)
    (integrable_smallBall_mul hW.continuous (smallTorusAverage τ p) (h.support.boost τ)) h₀ hi fun θ => by
      simp only [integral_zero, add_zero]
      exact abs_integral_mul_smallBoostMean_le hW hM hρ.continuous hρ.nonneg hτ
        (hτ₁.trans (by norm_num)) (contDiff_ballSlice (smallTorusAverage τ p) θ).continuous
          (contDiff_ballSlice ψ θ).continuous (hasCompactSupport_slice h.support θ)
  simp only [integral_zero, add_zero] at h₁
  refine h₁.trans ?_
  rw [one_mul] at hb
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)

/-- Proposition 5.7, step 4 of the proof, in the ball: for `p` and `ψ` as in `SmallBallTrade` and `0
< |τ| ≤ 1/100`, a frame derivative in the average of `ψ` is moved to the average of `p`. The
constant is numerical. -/
theorem exists_abs_frame_trade_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ρ W : Space → ℝ} {M V R β X : ℝ} {p ψ : Ball}
    {G : Cell → ℝ}, SmallBallTest ρ W M → 0 ≤ M → SmallBallWeight ρ V →
      SmallBallTrade ρ R β X p ψ G → ∀ {τ : ℝ}, τ ≠ 0 → |τ| ≤ 1 / 100 → ∀ i : Fin 3,
      |(∫ z, W z.2 * (p : Cell → ℝ) z *
            (joinedLinearBallAverage τ (joinedLinearFrame i ψ) : Cell → ℝ) z ∂smallBallCell) +
          ∫ z, W z.2 * (joinedLinearFrame i (joinedLinearBallAverage τ p) : Cell → ℝ) z *
            (ψ : Cell → ℝ) z ∂smallBallCell| ≤ C * M * V ^ 3 * (β * X) := by
  obtain ⟨C, hC, h₀⟩ := exists_abs_frame_commutator_le
  refine ⟨C, hC, fun {ρ W M V R β X p ψ G} hW hM hρ h {τ} hτ hτ₁ i => ?_⟩
  have hψp : joinedLinearFrame i ψ ∈ smallBallPeriodic :=
    smallFieldFrame_mem_smallBallPeriodic 1 0 (some (some i)) h.right_periodic
  have hP := smallTorusAverage_periodic τ h.left_periodic
  have hτ₂ : |2 * τ| ≤ 1 / 50 := by
    rw [abs_mul, abs_two]
    linarith
  obtain ⟨hi, hb⟩ := majorant_le hρ h hP (σ := 2 * τ) (c := 1) (D := V ^ 2) hτ₂ zero_le_one
    (one_le_pow₀ hρ.one_le) (by
      rw [one_pow, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_mul (sq_nonneg V)]
      exact (smallCellSq_torusAverage_le hρ τ h.left_periodic).trans
        (mul_le_mul_right h.left_square_le _))
  rw [ballAverage_eq, integral_smallBall_torusAverage hW.continuous τ h.left_periodic
    (boostAverage_periodic τ hψp) ((h.support.frame i).boost τ), ballAverage_eq_boost]
  have h₁ := abs_integral_add_le (c := C * M)
    (integrable_smallBall_mul hW.continuous (smallTorusAverage τ p) ((h.support.frame i).boost τ))
    (integrable_smallBall_mul hW.continuous
      (joinedLinearFrame i (joinedLinearBoostAverage τ (smallTorusAverage τ p))) h.support) hi
    fun θ => by
      have h₂ := h₀ hW hM hρ.continuous hρ.nonneg hτ (hτ₁.trans (by norm_num)) i
        (contDiff_ballSlice (smallTorusAverage τ p) θ) (contDiff_ballSlice ψ θ)
          (hasCompactSupport_slice h.support θ)
      refine le_trans (le_of_eq (congrArg abs (congrArg₂ (· + ·) ?_ ?_))) h₂
      · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        have h₃ := congrArg (fun g => smallBoostMean τ g x) (ballSlice_frame i ψ θ)
        exact congrArg (W x * ballSlice (smallTorusAverage τ p) θ x * ·) h₃
      · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        have h₃ := congrFun (ballSlice_frame i
          (joinedLinearBoostAverage τ (smallTorusAverage τ p)) θ) x
        exact (congrArg (W x * · * ballSlice ψ θ x) h₃).trans (mul_comm _ _)
  refine h₁.trans ?_
  rw [one_mul] at hb
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)

/-- Proposition 5.7, step 4 of the proof, in the ball: for `p` and `ψ` as in `SmallBallTrade` and `0
< |τ| ≤ 1/100`, a derivative along a coordinate of the torus in the average of `ψ` is moved to the
average of `p`. The constant is numerical. -/
theorem exists_abs_torus_trade_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ρ W : Space → ℝ} {M V R β X : ℝ} {p ψ : Ball}
    {G : Cell → ℝ}, SmallBallTest ρ W M → 0 ≤ M → SmallBallWeight ρ V →
      SmallBallTrade ρ R β X p ψ G → ∀ {τ : ℝ}, τ ≠ 0 → |τ| ≤ 1 / 100 → ∀ j : Fin 2,
      |(∫ z, W z.2 * (p : Cell → ℝ) z * (joinedLinearBallAverage τ
            (smallTorusField (smallCoordinates j) ψ) : Cell → ℝ) z ∂smallBallCell) +
          ∫ z, W z.2 * (smallTorusField (smallCoordinates j) (joinedLinearBallAverage τ p) :
            Cell → ℝ) z * (ψ : Cell → ℝ) z ∂smallBallCell| ≤ C * M * V ^ 3 * (β * X) := by
  obtain ⟨C, hC, h₀⟩ := exists_smallCellSq_torusAverage_deriv_le
  refine ⟨C ^ 2 + 1, by positivity, fun {ρ W M V R β X p ψ G} hW hM hρ h {τ} hτ hτ₁ j => ?_⟩
  set e := smallCoordinates j
  have hV := zero_le_one.trans hρ.one_le
  have hτ₀ : |τ| ≠ 0 := abs_ne_zero.2 hτ
  have hψp := boostAverage_periodic τ h.right_periodic
  have hpp := smallTorusField_mem_periodic e h.left_periodic
  have hP := smallTorusAverage_periodic τ hpp
  have hAs := (h.support.boost τ).torus τ
  obtain ⟨hi, hb⟩ := majorant_le hρ h hP (σ := τ) (c := |τ|) (D := (C ^ 2 + 1) * V ^ 2)
    (by linarith) (abs_nonneg τ) (one_le_mul_of_one_le_of_one_le (by nlinarith [sq_nonneg C])
      (one_le_pow₀ hρ.one_le)) (by
      refine (mul_le_mul_right ((h₀ hρ hτ j _ h.left_periodic).trans
        (mul_le_mul_right h.left_square_le _)) _).trans ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h₁ : |τ| ^ 2 * ((C * |τ|⁻¹ * V) ^ 2 * X) = C ^ 2 * V ^ 2 * X := by
        field_simp
      rw [h₁]
      refine mul_le_mul_of_nonneg_right ?_ h.square_nonneg
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg V))
  have e₁ : ∫ z, W z.2 * (p : Cell → ℝ) z * (joinedLinearBallAverage τ (smallTorusField e ψ) :
      Cell → ℝ) z ∂smallBallCell = -∫ z, W z.2 * (smallTorusAverage τ (smallTorusField e p) :
        Cell → ℝ) z * (joinedLinearBoostAverage τ ψ : Cell → ℝ) z ∂smallBallCell := by
    rw [← smallTorusField_ballAverage, ballAverage_eq, integral_smallBall_torusField hW.continuous e
      h.left_periodic (smallTorusAverage_periodic τ hψp) hAs (hAs.torusField e)]
    rw [integral_smallBall_torusAverage hW.continuous τ hpp hψp (h.support.boost τ)]
  have e₂ : smallTorusField e (joinedLinearBallAverage τ p) =
      joinedLinearBoostAverage τ (smallTorusAverage τ (smallTorusField e p)) := by
    rw [smallTorusField_ballAverage, ballAverage_eq_boost]
  rw [e₁, e₂, ← abs_neg, neg_add, neg_neg, ← integral_neg]
  have h₁ := abs_integral_add_le (c := M * |τ|)
    (integrable_smallBall_mul hW.continuous (smallTorusAverage τ (smallTorusField e p))
      (h.support.boost τ))
    (integrable_smallBall_mul hW.continuous
      (joinedLinearBoostAverage τ (smallTorusAverage τ (smallTorusField e p))) h.support).neg hi
    fun θ => by
      have h₂ := abs_zero_commutator_le hW hM hρ.continuous hρ.nonneg hτ (hτ₁.trans (by norm_num))
        (contDiff_ballSlice (smallTorusAverage τ (smallTorusField e p)) θ).continuous
          (contDiff_ballSlice ψ θ).continuous (hasCompactSupport_slice h.support θ)
      refine le_trans (le_of_eq (congrArg abs ?_)) h₂
      rw [sub_eq_add_neg]
      refine congrArg (_ + ·) ((integral_neg _).trans (congrArg Neg.neg ?_))
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
  refine h₁.trans ?_
  rw [mul_assoc M]
  exact (mul_le_mul_of_nonneg_left hb hM).trans_eq (by ring)

end NLW
