module

public import NLW.Radial.JoinedLinearOrderProblem

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The energy of order zero controls the components of a joined field

Proposition 5.8, (5.19) and (5.20). For smooth joined fields the energy `orderEnergy` bounds `F_x`,
the scaled rotations of `F` with the factor `λ ^ (-1/2)`, `D₀ F` (`D₀` is `∂_Ω` in the paper) and
`F` with polynomial factors, and the components `f, D_a f, E_i f` (`D_a` is the derivative in the
slow time) on the ball with the factor `ε ^ (-c₁)`. This holds under the conditions
`JoinedLinearOrderRange` and gives the condition `EnergyControl` of the estimate of order `m`. These
are properties of the definition and of the boundary condition at `x_-`; the basic estimate is not
used. -/

public section

open Finset MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

namespace JoinedParams

variable {q : JoinedParams} (hq : JoinedLinearOrderRange q) {P₁ : Smooth} (hP₁ : P₁ ∈ smallPeriodic)
  (τ : ℝ) {E : JoinedSmallOperator} (hE : E.OuterForall (· ∈ smallPeriodic))
  (hE' : E.BallForall (· ∈ joinedLinearBallPeriodic))

/-- The energy on the pairs of periodic functions. -/
@[expose] noncomputable def orderEnergyPair (q : JoinedParams) (c₁ : ℕ) (i : Option UnitSphere)
    (z : joinedLinearBallPeriodic × smallPeriodic) : ℝ :=
  q.orderEnergy c₁ i ((z.1 : Ball), (z.2 : Smooth))

private theorem ballSum_nonneg (q : JoinedParams) (c₁ : ℕ) (i : Option UnitSphere) (f : Ball) :
    0 ≤ q.ε ^ c₁ * ∑ a, q.orderBall i (q.ballComponent a f) ^ 2 :=
  mul_nonneg (pow_nonneg q.eps_pos.le _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- A smooth joined field is admissible for the smaller neighborhood `0.9 K < κ < 1.1 K`. -/
private theorem admissible_interface {z : Ball × Smooth} (hz : z ∈ q.fieldSpace) :
    z ∈ joinedAdmissible (-3 * radialCut q.ε / q.ε) (joinedInterfaceSet q.ε)
      (joinedTransition q.contDiff_amplitude q.contDiff_phase q.contDiff_radius q.Ω) := by
  have hK := q.K_pos
  have hsub : joinedInterfaceSet q.ε ⊆ q.overlap := fun x hx => by
    refine ⟨hx.1, hx.2.trans_le (div_le_div_of_nonneg_right ?_ q.eps_pos.le)⟩
    change 11 / 10 * q.K - 1 ≤ 3 / 2 * q.K - 1
    linarith only [hK]
  exact ⟨hz.2.2.1, fun y hy => hz.2.2.2 y fun h => hy fun h' => h (hsub h')⟩

include hq in
/-- The energy of a smooth joined field controls `F_x`, the scaled rotations of `F`, `F` and `D₀ F`
in the weighted norm of the outer interval. The value `F` is controlled through the boundary
condition at `x_-`. -/
theorem orderEnergy_outer (c₁ : ℕ) (i : Option UnitSphere) {a : ℕ} (ha : 3 ≤ a) {z : Ball × Smooth}
    (hz : z ∈ q.fieldSpace) : q.orderOuter i (joinedSmoothRadial z.2) ≤ q.orderEnergy c₁ i z ∧
      (∀ k, q.orderOuter i (joinedSmoothLetter q.S (Sum.inr k) z.2) ≤
        q.ε ^ (-(3 / 128) : ℝ) * q.orderEnergy c₁ i z) ∧
      q.orderOuter i z.2 ≤ q.ε⁻¹ ^ a * q.orderEnergy c₁ i z ∧
      q.orderOuter i ((q.calculus 0 0).D₀ z.2) ≤ q.ε⁻¹ ^ a * q.orderEnergy c₁ i z := by
  obtain ⟨hC, hD⟩ := joinedActualProblem_energyControl (ℓ := q.ℓ) (α := q.α) (v := q.v)
    (hP := q.contDiff_outerP) (hb := q.contDiff_outerB) (hq := q.contDiff_outerQ) (S := q.S)
    (Ω := q.Ω) (P₁ := 0) (τ := 0) (Lb := q.ballOperator)
    (hLb := joinedBallLetter_actualOperator q.isBallProfile q.α q.ε q.Ω q.S) (Ex := 0) (Eb := 0)
    (hd := q.contDiff_amplitude) (hs := q.contDiff_phase) (hr := q.contDiff_radius) q.eps_pos
    hq.eps_le ha isCompact_smallCellSet (ae_smallCellMeasure q.S) (q.continuous_outerWeight i)
    (ballSum_nonneg q c₁ i)
  have hadm := admissible_interface hz
  exact ⟨hC.radial z hadm, fun k => hC.angular z hadm (Sum.inr k) one_ne_zero, hC.value z hadm,
    hD z hadm⟩

/-- The condition `EnergyControl` of the estimate of order `m` for the energy `orderEnergy c₁` and
the smooth joined fields, with the factor `ε ^ (-3/128)` for the scaled rotations and `ε ^ (-a)`,
`a ≥ 3`, for the value on the outer interval. -/
theorem orderEnergy_control (c₁ : ℕ) (i : Option UnitSphere) {a : ℕ} (ha : 3 ≤ a) :
    (q.orderProblem hq hP₁ τ hE hE').EnergyControl (q.orderNormOuter i) (q.orderEnergyPair c₁ i)
      q.orderAdmissible (q.ε ^ (-(3 / 128) : ℝ)) (q.ε⁻¹ ^ a) where
  nonneg _ := q.orderEnergy_nonneg c₁ i _
  radial _ hz := (orderEnergy_outer hq c₁ i ha hz).1
  angular z hz j hj := by
    rcases j with k | k
    · exact absurd rfl hj
    · exact (orderEnergy_outer hq c₁ i ha hz).2.1 k
  value _ hz := (orderEnergy_outer hq c₁ i ha hz).2.2.1
  commuted _ hz l b := q.orderAdmissible_pair hq hP₁ τ hE hE' hz l b

/-- For a smooth joined field `(f, F)` the norm of `D₀ F` on the outer interval is at most
`ε ^ (-a)`, `a ≥ 3`, times the energy. -/
theorem orderEnergy_time (c₁ : ℕ) (i : Option UnitSphere) {a : ℕ} (ha : 3 ≤ a) :
    ∀ z ∈ q.orderAdmissible, q.orderNormOuter i ((q.orderCalculus hq hP₁ τ).D₀ z.2) ≤
      q.ε⁻¹ ^ a * q.orderEnergyPair c₁ i z := fun z hz => by
  have h₂ : (((q.orderCalculus hq hP₁ τ).D₀ z.2 : smallPeriodic) : Smooth) =
      (q.calculus P₁ τ).D₀ (z.2 : Smooth) :=
    (q.calculus P₁ τ).coe_restrict_D₀ (q.calculus_stable hq hP₁ τ) z.2
  change q.orderOuter i (((q.orderCalculus hq hP₁ τ).D₀ z.2 : smallPeriodic) : Smooth) ≤ _
  rw [h₂]
  exact (orderEnergy_outer hq c₁ i ha hz).2.2.2

/-- The components `f, D_a f, E_i f` of any pair on `{κ ≥ K}` are at most `ε ^ (-c₁)` times the
energy `orderEnergy c₁`. -/
theorem orderBall_component_le (q : JoinedParams) (c₁ : ℕ) (i : Option UnitSphere) (z : Ball × Smooth)
    (a : Option (Option (Fin 3))) :
    q.orderBall i (q.ballComponent a z.1) ≤ q.ε⁻¹ ^ c₁ * q.orderEnergy c₁ i z := by
  have hε := q.eps_pos
  have ht : 1 ≤ q.ε⁻¹ := (one_le_inv₀ hε).2 q.eps_lt_one.le
  have hK := q.K_pos
  have hl : 0 < q.ε ^ (3 / 64 : ℝ) := Real.rpow_pos_of_pos hε _
  set n := q.orderBall i (q.ballComponent a z.1) with hn
  have hn₀ : 0 ≤ n := apply_nonneg _ _
  set X := q.ε⁻¹ * (q.ε ^ c₁ * ∑ a, q.orderBall i (q.ballComponent a z.1) ^ 2) +
    (q.orderOuter i ((q.calculus 0 0).dx z.2) ^ 2 +
      q.ε ^ (3 / 64 : ℝ) / radialCut q.ε * q.orderOuter i ((q.calculus 0 0).D₀ z.2) ^ 2 +
        q.ε ^ (3 / 64 : ℝ) * ∑ k : Fin 3,
          q.orderOuter i ((q.calculus 0 0).Y (Sum.inr k) z.2) ^ 2) with hX
  have hX₁ : q.ε ^ c₁ * n ^ 2 ≤ X := by
    have h₁ : n ^ 2 ≤ ∑ a, q.orderBall i (q.ballComponent a z.1) ^ 2 :=
      Finset.single_le_sum (f := fun a => q.orderBall i (q.ballComponent a z.1) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    have h₂ := mul_le_mul_of_nonneg_left h₁ (pow_nonneg hε.le c₁)
    have h₃ : q.ε ^ c₁ * ∑ a, q.orderBall i (q.ballComponent a z.1) ^ 2 ≤
        q.ε⁻¹ * (q.ε ^ c₁ * ∑ a, q.orderBall i (q.ballComponent a z.1) ^ 2) :=
      le_mul_of_one_le_left (ballSum_nonneg q c₁ i z.1) ht
    have hK' : 0 < radialCut q.ε := hK
    have h₄ : 0 ≤ q.orderOuter i ((q.calculus 0 0).dx z.2) ^ 2 +
        q.ε ^ (3 / 64 : ℝ) / radialCut q.ε * q.orderOuter i ((q.calculus 0 0).D₀ z.2) ^ 2 +
          q.ε ^ (3 / 64 : ℝ) * ∑ k : Fin 3,
            q.orderOuter i ((q.calculus 0 0).Y (Sum.inr k) z.2) ^ 2 := by positivity
    linarith only [h₂, h₃, h₄, hX]
  have hX₀ : 0 ≤ X := (mul_nonneg (pow_nonneg hε.le _) (sq_nonneg _)).trans hX₁
  change n ≤ q.ε⁻¹ ^ c₁ * Real.sqrt X
  refine (sq_le_sq₀ hn₀ (mul_nonneg (pow_nonneg (inv_pos.2 hε).le _) (Real.sqrt_nonneg _))).1 ?_
  rw [mul_pow, Real.sq_sqrt hX₀]
  have h₅ : n ^ 2 = q.ε⁻¹ ^ c₁ * (q.ε ^ c₁ * n ^ 2) := by
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hε.ne', one_pow, one_mul]
  rw [h₅]
  refine mul_le_mul (le_self_pow₀ (one_le_pow₀ ht) two_ne_zero) hX₁
    (mul_nonneg (pow_nonneg hε.le _) (sq_nonneg _)) (sq_nonneg _)

end JoinedParams

end NLW
