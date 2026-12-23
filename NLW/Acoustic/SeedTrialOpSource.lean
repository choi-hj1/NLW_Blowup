module

public import NLW.Acoustic.SeedTrialOpLocalPoint
public import NLW.Radial.SmallProductTransferJet
import NLW.Acoustic.SeedTrialOpLocalOuter
import NLW.Radial.JoinedLinearBaseShoot
import NLW.Radial.JoinedLinearBridgeEnergy
import NLW.Radial.JoinedLinearDefsBound
import NLW.Radial.JoinedLinearOrderNorm
import NLW.Radial.SmallProductBoundBall
import NLW.Radial.SmallProductBoundEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The norm of a source from pointwise bounds by the derivatives of a field

Sections 5.1 and 6.1. If the derivatives of order at most `k` of a smooth source are at every point
of the two regions at most `B` times the derivatives of order at most `n` of a smooth joined field,
then the norm `𝒴_k` of the source with the weight of any center is at most `C B` times the norm
`𝒳_n` of the field with the weight of the same center. The weights of different centers are not
compared.
-/

public section

open Finset MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

section Seminorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E}

/-- A bound of the integral of the square gives a bound of the weighted seminorm. -/
private theorem seminorm_le (hμ : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 μ)
    (f : joinedSmoothAlgebra E) {X : ℝ} (hX : 0 ≤ X)
    (h : ∫⁻ z, ENNReal.ofReal ((f : E → ℝ) z ^ 2) ∂μ ≤ ENNReal.ofReal (X ^ 2)) :
    joinedWeightedSeminorm hμ f ≤ X := by
  have h₁ := joinedWeightedSeminorm_sq hμ f
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun z => sq_nonneg _)
    ((joinedSmoothAlgebra_contDiff f).continuous.pow 2).aestronglyMeasurable] at h₁
  have h₂ := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (sq_nonneg X), ← h₁] at h₂
  exact le_of_sq_le_sq h₂ hX

end Seminorm

variable (q : JoinedParams) (i : Option UnitSphere)

/-- The outer seminorm. -/
private theorem orderOuter_le {n : ℕ} {i₁ : Option UnitSphere} (D : q.fieldSpace) (u : Smooth) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ w : Outer, q.left ≤ w.1 → w.1 ≤ q.right → ‖w.2.2‖ = 1 →
      |(u : Outer → ℝ) w| ≤ B * seedTrialOpFieldJet q n (D : Ball × Smooth).2 w) :
    q.orderOuter i u ≤ 3 * B * q.fieldNorm i (q.fieldJet n i₁ D) := by
  have hN : 0 ≤ q.fieldNorm i (q.fieldJet n i₁ D) := by
    rw [q.fieldNorm_eq]
    exact add_nonneg (sum_nonneg fun a _ => apply_nonneg _ _)
      (sum_nonneg fun a _ => smallJet_nonneg _ _ _ _)
  refine seminorm_le (q.outerMeasure_memLp i) u (by positivity) ?_
  have h₁ : ∫⁻ z, ENNReal.ofReal ((u : Outer → ℝ) z ^ 2) ∂q.outerMeasure i ≤
      ∫⁻ z, ENNReal.ofReal (B ^ 2) *
        ENNReal.ofReal (seedTrialOpFieldJet q n (D : Ball × Smooth).2 z ^ 2) ∂q.outerMeasure i := by
    refine lintegral_mono_ae ?_
    filter_upwards [q.ae_outerMeasure_mem i] with w hw
    rw [← ENNReal.ofReal_mul (sq_nonneg B), ← mul_pow, ← sq_abs]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (h w hw.1.1 hw.1.2 hw.2) 2)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h₁
  refine h₁.trans ((mul_le_mul_right (lintegral_seedTrialOpFieldJet_le q n i₁ i D) _).trans ?_)
  rw [← ENNReal.ofReal_mul (sq_nonneg B)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith only [mul_nonneg (sq_nonneg B) (sq_nonneg (q.fieldNorm i (q.fieldJet n i₁ D)))]

/-- The seminorm on the ball. -/
private theorem exists_orderBall_le (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : JoinedParams)
    (i i₁ : Option UnitSphere) (D : q.fieldSpace) (f : Ball) {B : ℝ}, 0 ≤ B →
      (∀ y : Cell, q.K ≤ q.ballKappa y.2 →
        |(f : Cell → ℝ) y| ≤ B * smallCenterFrameJet smallCoordinates q.Ω n (D : Ball × Smooth).1 y) →
        q.orderBall i f ≤ C * B * q.fieldNorm i (q.fieldJet n i₁ D) := by
  obtain ⟨C, hC, hen⟩ := exists_smallBallEnergy_le_fieldNorm n
  refine ⟨C, hC, fun q i i₁ D f B hB h => ?_⟩
  have hN : 0 ≤ q.fieldNorm i (q.fieldJet n i₁ D) := by
    rw [q.fieldNorm_eq]
    exact add_nonneg (sum_nonneg fun a _ => apply_nonneg _ _)
      (sum_nonneg fun a _ => smallJet_nonneg _ _ _ _)
  have h₁ : ENNReal.ofReal (q.orderBall i f ^ 2) ≤ ENNReal.ofReal (B ^ 2) *
      smallBallEnergy smallCoordinates q.Ω (q.ballWeight i) q.xiCut n (D : Ball × Smooth).1 := by
    rw [q.ofReal_orderBall_sq i, smallBallEnergy_eq]
    unfold smallBallSq
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (measurableSet_hyperbolicChartClosedBall _ _) fun x hx => ?_
    rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun θ => ?_
    dsimp only
    rw [← ENNReal.ofReal_mul (sq_nonneg B), ← mul_pow, ← sq_abs]
    exact ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (abs_nonneg _) (h (θ, x) (q.K_le_ballKappa hx)) 2)
  have h₂ := h₁.trans (mul_le_mul_right (hen q i₁ i D) _)
  rw [← ENNReal.ofReal_mul (sq_nonneg B), ← mul_pow, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at h₂
  refine (le_of_sq_le_sq h₂ (by positivity)).trans_eq ?_
  ring

/-- Section 5.1: the norm of a source from pointwise bounds of its derivatives by those of a joined
field. The constant depends only on the orders `k` and `n`. -/
theorem exists_sourceNorm_le_fieldNorm (k n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : JoinedParams)
    (i₀ i₁ i : Option UnitSphere) (h : Ball × Smooth) (D : q.fieldSpace) {B : ℝ}, 0 ≤ B →
      (∀ w : Outer, q.left ≤ w.1 → w.1 ≤ q.right → ‖w.2.2‖ = 1 →
        q.orderJet w k h.2 ≤ B * seedTrialOpFieldJet q n (D : Ball × Smooth).2 w) →
      (∀ y : Cell, q.K ≤ q.ballKappa y.2 → smallJet (joinedLinearPoint y) joinedLinearBallLetter k h.1 ≤
        B * smallCenterFrameJet smallCoordinates q.Ω n (D : Ball × Smooth).1 y) →
        q.sourceNorm i (q.sourceJet k i₀ h) ≤ C * B * q.fieldNorm i (q.fieldJet n i₁ D) := by
  obtain ⟨C, hC, hball⟩ := exists_orderBall_le n
  refine ⟨Fintype.card (JoinedLinearWord Letters k) * C +
    Fintype.card (JoinedLinearWord (Option Letters) k) * 3, by positivity,
    fun q i₀ i₁ i h D B hB hout hin => ?_⟩
  rw [q.sourceNorm_eq, smallJet_eq_sum_words]
  have hlen {I : Type} (w : JoinedLinearWord I k) : (List.ofFn w.2).length ≤ k := by
    rw [List.length_ofFn]
    exact Nat.lt_succ_iff.1 w.1.2
  have h₁ (w : JoinedLinearWord Letters k) : q.orderBall i (w.map joinedLinearBallLetter h.1) ≤
      C * B * q.fieldNorm i (q.fieldJet n i₁ D) :=
    hball q i i₁ D _ hB fun y hy =>
      (word_le_smallJet (joinedLinearPoint y) joinedLinearBallLetter (List.ofFn w.2) (hlen w) h.1).trans
        (hin y hy)
  have h₂ (w : JoinedLinearWord (Option Letters) k) :
      q.orderOuter i (w.map (joinedLinearOrderLetter q.S) h.2) ≤
        3 * B * q.fieldNorm i (q.fieldJet n i₁ D) :=
    orderOuter_le q i D _ hB fun v hv₀ hv₁ hv₂ =>
      (word_le_smallJet (joinedLinearPoint v) (joinedLinearOrderLetter q.S) (List.ofFn w.2) (hlen w)
        h.2).trans (hout v hv₀ hv₁ hv₂)
  refine (add_le_add (sum_le_sum fun w _ => h₁ w) (sum_le_sum fun w _ => h₂ w)).trans_eq ?_
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, Finset.card_univ, Finset.card_univ]
  ring

end NLW
