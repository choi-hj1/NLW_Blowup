module

public import NLW.Radial.PrincipalSmallBallPair
public import NLW.Radial.BallEllipticWeight
public import NLW.Radial.JoinedLinearBallActual

import NLW.Radial.JoinedLinearOrderCompare
import NLW.Radial.SmallProductBallBoost
import NLW.Radial.SmallProductBallWeight
import NLW.Radial.SmallProductBoundBall
import NLW.Radial.SmallProductBoundEnergy
import NLW.Radial.SmallProductTransferJet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first derivatives of the averaged field on the ball

Proposition 5.7, step 4 of the proof, in the ball. Let `f` be smooth and periodic and `R + 1/100 ≤
ξ(x_c)`. The weighted square integrals of the average `Π_τ f` and of its derivatives `D_a` (the
derivative in the slow time), `E_i` over the hyperbolic ball of radius `R` are at most `C ε⁻²` times
the weighted integral of `f² + (D_a f)² + Σ (E_i f)²` over the region `ξ ≤ ξ(x_c)`, uniformly for
`|τ| ≤ 1/100`, including `τ = 0`, with a numerical `C`. The weight is the weight `1` or `ρ` of the
joined norms. -/

public section

open Finset MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Frame" => Option (Option (Fin 3))

section Center

/-- The fields `Ω · ∂_Θ` and `E_i` at a point are the coordinate fields of the chart centered at the
point. -/
theorem abs_smallFieldFrame_center (Ω : ℝ × ℝ) (k : Frame) (g : Ball) (y : Cell) :
    |(smallFieldFrame 1 Ω k g : Cell → ℝ) y| =
      smallPoint (y.1, 0) (smallBallFrame Ω k (smallChart y.2 g)) := by
  have h₀ : joinedHyperboloidBoost (0 : Space) (-y.2) = y.2 := by
    simp [joinedHyperboloidBoost, joinedHyperboloidTime]
  have h₁ : (smallFieldFrame 1 Ω k g : Cell → ℝ) y =
      (smallChart y.2 (smallFieldFrame 1 Ω k g) : Cell → ℝ) (y.1, 0) := by
    change _ = (smallFieldFrame 1 Ω k g : Cell → ℝ) (y.1, joinedHyperboloidBoost 0 (-y.2))
    rw [h₀]
  have h₂ (j : Frame) : smallFrameEntry 1 y.2 k j 0 = if k = j then 1 else 0 := by
    rcases k with - | - | i <;> rcases j with - | - | l
    · rfl
    · rfl
    · rfl
    · rfl
    · simp [smallFrameEntry]
    · rfl
    · rfl
    · rfl
    · have h : ballFrameCoefficient i (ballFrameParameter y.2) 0 = smallAxis i :=
        ballFrameCoefficient_zero i _
      change ⟪smallAxis l, ballFrameCoefficient i (ballFrameParameter y.2) 0⟫_ℝ = _
      rw [h]
      refine (orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal l i).trans ?_
      simp only [Option.some.injEq, eq_comm]
  have hcoe : ∀ s : Finset Frame, ∀ h : Frame → Ball,
      ((∑ j ∈ s, h j : Ball) : Cell → ℝ) (y.1, 0) = ∑ j ∈ s, (h j : Cell → ℝ) (y.1, 0) := by
    intro s h
    induction s using Finset.induction_on with
    | empty => rw [sum_empty, sum_empty]; rfl
    | insert i s hi ih =>
      rw [sum_insert hi, sum_insert hi, ← ih]
      rfl
  rw [h₁, smallChart_fieldFrame, hcoe, smallPoint_apply]
  congr 1
  refine Eq.trans (sum_congr rfl fun j _ => ?_) (Fintype.sum_ite_eq k fun j =>
    (smallBallFrame Ω j (smallChart y.2 g) : Cell → ℝ) (y.1, 0))
  change smallFrameEntry 1 y.2 k j 0 * _ = _
  rw [h₂, ite_mul, one_mul, zero_mul]

/-- The first derivatives at the centers of the charts. -/
private theorem centerFrameJet_eq (t : Fin 0 → ℝ × ℝ) (Ω : ℝ × ℝ) (g : Ball) (y : Cell) :
    smallCenterFrameJet t Ω 0 g y = ∑ k, |(smallFieldFrame 1 Ω k g : Cell → ℝ) y| := by
  change ∑ k, smallPoint (y.1, 0) (smallBallFrame Ω k (smallChart y.2 g)) = _
  exact sum_congr rfl fun k _ => (abs_smallFieldFrame_center Ω k g y).symm

end Center

namespace JoinedParams

/-- The weight of the joined norms on the ball has a numerical comparison factor. -/
theorem smallBallWeight_ballWeight (q : JoinedParams) (i : Option UnitSphere) :
    SmallBallWeight (q.ballWeight i) ballWeightFactor :=
  ⟨q.continuous_ballWeight i, fun x => (q.ballWeight_pos i x).le, one_le_ballWeightFactor,
    q.ballWeight_le_mul i⟩

private theorem component_eq (q : JoinedParams) (k : Frame) (g : Ball) (y : Cell) :
    |(smallFieldFrame 1 q.Ω k g : Cell → ℝ) y| ≤ |(q.ballComponent k g : Cell → ℝ) y| ∧
      |(q.ballComponent k g : Cell → ℝ) y| ≤
        q.ε⁻¹ * |(smallFieldFrame 1 q.Ω k g : Cell → ℝ) y| := by
  have hε := q.eps_pos
  have hi : 1 ≤ q.ε⁻¹ := (one_le_inv₀ hε).2 q.eps_lt_one.le
  rcases k with - | - | i
  · exact ⟨le_rfl, le_mul_of_one_le_left (abs_nonneg _) hi⟩
  · have h : (q.ballComponent (some none) g : Cell → ℝ) y =
        q.ε⁻¹ * (smallFieldFrame 1 q.Ω (some none) g : Cell → ℝ) y := by
      change (smallTorusField (q.ε⁻¹ • q.Ω) g : Cell → ℝ) y =
        q.ε⁻¹ * (smallTorusField ((1 : ℝ)⁻¹ • q.Ω) g : Cell → ℝ) y
      rw [smallTorusField_apply, smallTorusField_apply, inv_one, one_smul,
        show ((q.ε⁻¹ • q.Ω, 0) : Cell) = q.ε⁻¹ • (q.Ω, 0) from
          Prod.ext rfl (smul_zero _).symm, map_smul, smul_eq_mul]
    rw [h, abs_mul, abs_of_pos (inv_pos.2 hε)]
    exact ⟨le_mul_of_one_le_left (abs_nonneg _) hi, le_rfl⟩
  · exact ⟨le_rfl, le_mul_of_one_le_left (abs_nonneg _) hi⟩

/-- The weighted square integral of `D_a f - f` over the ball of radius `R ≤ ξ(x_c)` is at most
twice the weighted integral of `f² + (D_a f)² + Σ (E_i f)²` over the region `ξ ≤ ξ(x_c)`. -/
theorem smallCellSq_multiplier_le (q : JoinedParams) (i : Option UnitSphere) (f : Ball) {R : ℝ}
    (hR : R ≤ q.xiCut) : smallCellSq (q.ballWeight i) R ((q.ballField none f - f : Ball) : Cell → ℝ) ≤
      ENNReal.ofReal (2 * ∫ y, q.ballEnergyDensity f y ∂q.ballMeasure i) := by
  have h₁ : smallCellSq (q.ballWeight i) q.xiCut ((q.ballField none f - f : Ball) : Cell → ℝ) =
      ENNReal.ofReal (q.orderBall i (q.ballField none f - f) ^ 2) := (q.ofReal_orderBall_sq i _).symm
  refine (smallCellSq_mono hR fun _ => le_rfl).trans (h₁.trans_le (ENNReal.ofReal_le_ofReal ?_))
  rw [integral_ballEnergyDensity_eq_orderBall]
  set u := q.orderBall i (q.ballField none f)
  set v := q.orderBall i f
  have h₂ : q.orderBall i (q.ballField none f - f) ≤ u + v := map_sub_le_add _ _ _
  have h₃ : u ^ 2 + v ^ 2 ≤ ∑ a, q.orderBall i (q.ballComponent a f) ^ 2 := by
    rw [Fintype.sum_option, Fintype.sum_option]
    have h₄ : 0 ≤ ∑ l : Fin 3, q.orderBall i (q.ballComponent (some (some l)) f) ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    change u ^ 2 + v ^ 2 ≤ v ^ 2 + (u ^ 2 + _)
    linarith
  have h₅ := pow_le_pow_left₀ (apply_nonneg (q.orderBall i) _) h₂ 2
  nlinarith [sq_nonneg (u - v)]

/-- Proposition 5.7, step 4 of the proof, in the ball: the weighted square integrals over the ball
of radius `R`, where `R + 1/100 ≤ ξ(x_c)`, of the average of width `|τ| ≤ 1/100` of a periodic
smooth field `f` and of its derivatives `D_a`, `E_i` are at most `C ε⁻²` times the weighted integral
of `f² + (D_a f)² + Σ (E_i f)²` over the region `ξ ≤ ξ(x_c)`. The constant is numerical. -/
theorem exists_smallCellSq_component_average_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : JoinedParams)
    (i : Option UnitSphere) {f : Ball}, f ∈ smallBallPeriodic → ∀ {τ : ℝ}, |τ| ≤ 1 / 100 →
      ∀ {R : ℝ}, R + 1 / 100 ≤ q.xiCut → ∀ a : Frame,
        smallCellSq (q.ballWeight i) R (q.ballComponent a (joinedLinearBallAverage τ f) : Cell → ℝ) ≤
          ENNReal.ofReal (C * q.ε⁻¹ ^ 2 * ∫ y, q.ballEnergyDensity f y ∂q.ballMeasure i) := by
  obtain ⟨C, hC, h⟩ := exists_smallBallAverage_ballAverage (Fin 0) 0
  set A := C * ballWeightFactor ^ 3 with hA
  refine ⟨A ^ 2 * 180, by positivity, fun q i {f} hf {τ} hτ {R} hR a => ?_⟩
  have hw := q.smallBallWeight_ballWeight i
  have hε := q.eps_pos
  let t : Fin 0 → ℝ × ℝ := fun _ => 0
  have h₁ := (h t q.Ω 1 hw.continuous hw.nonneg hw.one_le hw.compare
    (hτ.trans (by norm_num))).energy_le R f hf
  rw [smallBallEnergy_eq, smallBallEnergy_eq] at h₁
  set F : Ball := joinedLinearBallAverage τ f
  -- the component at a point
  have h₂ : smallCellSq (q.ballWeight i) R (q.ballComponent a F : Cell → ℝ) ≤
      ENNReal.ofReal (q.ε⁻¹ ^ 2) * smallBallSq (q.ballWeight i) R
        (fun θ x => ENNReal.ofReal (smallCenterFrameJet t q.Ω 0 F (θ, x) ^ 2)) := by
    refine (smallCellSq_mono (G := fun z => q.ε⁻¹ * smallCenterFrameJet t q.Ω 0 F z) le_rfl
      fun z => ?_).trans (smallCellSq_const_mul _ _).le
    refine le_trans ?_ (le_abs_self _)
    rw [centerFrameJet_eq]
    refine (q.component_eq a F z).2.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hε.le))
    exact single_le_sum (f := fun k => |(smallFieldFrame 1 q.Ω k F : Cell → ℝ) z|)
      (fun _ _ => abs_nonneg _) (mem_univ a)
  -- the field
  have h₃ : smallBallSq (q.ballWeight i) (R + |τ|)
      (fun θ x => ENNReal.ofReal (smallCenterFrameJet t q.Ω 0 f (θ, x) ^ 2)) ≤
        ENNReal.ofReal (180 * ∫ y, q.ballEnergyDensity f y ∂q.ballMeasure i) := by
    refine (smallBallSq_le_of_le (R' := q.xiCut) (by linarith) fun _ _ => le_rfl).trans ?_
    refine (q.smallBallSq_sum_le i (fun a => q.ballComponent a f) (C := 1)
      (F := fun θ x => smallCenterFrameJet t q.Ω 0 f (θ, x))
      (fun θ x => smallCenterFrameJet_nonneg _ _ _ _ _) fun θ x => ?_).trans ?_
    · rw [one_mul, centerFrameJet_eq]
      exact sum_le_sum fun k _ => (q.component_eq k f (θ, x)).1
    · refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_ballEnergyDensity_eq_orderBall]
      have h₄ := sum_mul_sq_le_sq_mul_sq (univ : Finset Frame) (fun _ => (1 : ℝ))
        fun a => q.orderBall i (q.ballComponent a f)
      simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_option, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at h₄
      push_cast at h₄
      simp only [Fintype.card_option, Fintype.card_fin]
      push_cast
      rw [mul_pow]
      linarith
  have hN : 0 ≤ ∫ y, q.ballEnergyDensity f y ∂q.ballMeasure i :=
    integral_nonneg fun y => sum_nonneg fun _ _ => sq_nonneg _
  refine h₂.trans ((mul_le_mul_right (h₁.trans (mul_le_mul_right h₃ _)) _).trans ?_)
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end JoinedParams

end NLW
