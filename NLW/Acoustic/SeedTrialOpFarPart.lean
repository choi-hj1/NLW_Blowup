module

public import NLW.Acoustic.SeedTrialOpFarCut
public import NLW.Acoustic.SeedTrialOpTransferSmall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The small operator of a trial field on the outer interval

Proof of Lemma 6.2 on the outer interval. The normalized operator with the base `G^app` and the
trial field `V`, minus the operator with the radial base, is divided into its leading part, which is
`∂_x (P₁ ∂_x)` with `P₁ = χ (1 / R_b - 1 / R^app)`, and a small part. This module defines the small
part in the fields `∂_x`, `∂_Ω = Ω · ∂_Θ` and the scaled rotations. It is multiplied by the cutoff
and contains no derivative of the cutoff.
-/

public section

open Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Frame" => Option (Option (Fin 3))

section Coefficients

variable (q : JoinedParams)

/-- The coefficients of second order without the leading part and without the radial base. -/
@[expose] noncomputable def seedTrialOpFarD₂ (A V : Smooth) (k n : Frame) (z : Outer) : ℝ :=
  1 / 2 * ((seedTrialOpFarC₂ q q.α A V k n z - seedTrialOpFarC₂ q 0 A 0 k n z) -
    (seedTrialOpFarC₂ q q.α 0 0 k n z - seedTrialOpFarC₂ q 0 0 0 k n z))

/-- The coefficients of first order without the leading part and without the radial base. -/
@[expose] noncomputable def seedTrialOpFarD₁ (A V : Smooth) (k : Frame) (z : Outer) : ℝ :=
  q.ε / 2 * ((seedTrialOpFarC₁ q q.α A V k z - seedTrialOpFarC₁ q 0 A 0 k z) -
    (seedTrialOpFarC₁ q q.α 0 0 k z - seedTrialOpFarC₁ q 0 0 0 k z))

/-- The difference `1 / R_b - 1 / R^app`. -/
@[expose] noncomputable def seedTrialOpFarGap (A : Smooth) (z : Outer) : ℝ :=
  1 / 2 * (seedTrialOpFarC₂ q 0 A 0 none none z - seedTrialOpFarC₂ q 0 0 0 none none z)

/-- The derivative `ε ∂_κ` of `1 / R_b - 1 / R^app`. -/
@[expose] noncomputable def seedTrialOpFarGapRate (A : Smooth) (z : Outer) : ℝ :=
  q.ε / 2 * (seedTrialOpFarC₁ q 0 A 0 none z - seedTrialOpFarC₁ q 0 0 0 none z)

/-- (5.9) and Lemma 6.2: the large coefficient `P₁ = χ (1 / R_b - 1 / R^app)`. -/
@[expose] noncomputable def seedTrialOpWave (A : Smooth) : Smooth :=
  seedTrialOpSpread (seedTrialOpFarWeight q) (seedTrialOpFarGap q A)

/-- The cutoff times the derivative of `1 / R_b - 1 / R^app`. -/
@[expose] noncomputable def seedTrialOpWaveRate (A : Smooth) : Smooth :=
  seedTrialOpSpread (seedTrialOpFarWeight q) (seedTrialOpFarGapRate q A)

/-- The small coefficients of second order in the fields `ε ∂_κ, ε ∂_τ, ε J⁻¹ X_i`. -/
@[expose] noncomputable def seedTrialOpHat₂ (A V : Smooth) (k n : Frame) : Smooth :=
  seedTrialOpSpread (seedTrialOpFarWeight q) (seedTrialOpFarD₂ q A V k n)

/-- The small coefficients of first order in the fields `ε ∂_κ, ε ∂_τ, ε J⁻¹ X_i`. -/
@[expose] noncomputable def seedTrialOpHat₁ (A V : Smooth) (k : Frame) : Smooth :=
  seedTrialOpSpread (seedTrialOpFarWeight q) (seedTrialOpFarD₁ q A V k)

/-- The part `-φ' ∂_Ω` of the field `ε ∂_κ`. -/
@[expose] noncomputable def seedTrialOpTilt (n : Frame) : Smooth :=
  if n = some none then -seedTrialOpTurnField q else 0

/-- The fields `ε ∂_κ, ε ∂_τ, ε J⁻¹ X_i` in terms of `∂_x`, `∂_Ω` and the rotations. -/
@[expose] noncomputable def seedTrialOpHatFrame (k n : Frame) : Smooth :=
  (if k = n then 1 else 0) + if k = none then seedTrialOpTilt q n else 0

/-- The factor from the derivative of the amplitude. -/
@[expose] noncomputable def seedTrialOpHatRate (k : Frame) : Smooth :=
  if k = none then -seedTrialOpGrowthField q else 0

/-- The derivatives `ε ∂_κ, ε ∂_τ, ε J⁻¹ X_i` of `d_b⁻¹ F`, times `d_b`. -/
@[expose] noncomputable def seedTrialOpHatApply (k : Frame) (F : Smooth) : Smooth :=
  ∑ n, seedTrialOpHatFrame q k n * q.outerField n F + seedTrialOpHatRate q k * F

/-- The coefficients of first order of two such derivatives. -/
@[expose] noncomputable def seedTrialOpHat₂₁ (k l p : Frame) : Smooth :=
  ∑ n, seedTrialOpHatFrame q k n * q.outerField n (seedTrialOpHatFrame q l p) +
    seedTrialOpHatFrame q k p * seedTrialOpHatRate q l + seedTrialOpHatRate q k * seedTrialOpHatFrame q l p

/-- The coefficient of order zero of two such derivatives. -/
@[expose] noncomputable def seedTrialOpHat₂₀ (k l : Frame) : Smooth :=
  ∑ n, seedTrialOpHatFrame q k n * q.outerField n (seedTrialOpHatRate q l) +
    seedTrialOpHatRate q k * seedTrialOpHatRate q l

theorem seedTrialOpHatApply_comp (k l : Frame) (F : Smooth) :
    seedTrialOpHatApply q k (seedTrialOpHatApply q l F) = seedTrialOpApply q.outerField
      (fun n p => seedTrialOpHatFrame q k n * seedTrialOpHatFrame q l p) (seedTrialOpHat₂₁ q k l)
        (seedTrialOpHat₂₀ q k l) F :=
  seedTrialOp_compose q.outerField _ _ _ _ F

/-- The operator with the coefficients `a₂, a₁` in the fields `ε ∂_κ, ε ∂_τ, ε J⁻¹ X_i`:
coefficients of second order. -/
@[expose] noncomputable def seedTrialOpLift₂ (a₂ : Frame → Frame → Smooth) (n p : Frame) : Smooth :=
  ∑ k, ∑ l, a₂ k l * (seedTrialOpHatFrame q k n * seedTrialOpHatFrame q l p)

/-- The coefficients of first order. -/
@[expose] noncomputable def seedTrialOpLift₁ (a₂ : Frame → Frame → Smooth) (a₁ : Frame → Smooth)
    (p : Frame) : Smooth :=
  ∑ k, ∑ l, a₂ k l * seedTrialOpHat₂₁ q k l p + ∑ k, a₁ k * seedTrialOpHatFrame q k p

/-- The coefficient of order zero. -/
@[expose] noncomputable def seedTrialOpLift₀ (a₂ : Frame → Frame → Smooth) (a₁ : Frame → Smooth) :
    Smooth :=
  ∑ k, ∑ l, a₂ k l * seedTrialOpHat₂₀ q k l + ∑ k, a₁ k * seedTrialOpHatRate q k

theorem seedTrialOpLift_apply (a₂ : Frame → Frame → Smooth) (a₁ : Frame → Smooth) (F : Smooth) :
    seedTrialOpApply q.outerField (seedTrialOpLift₂ q a₂) (seedTrialOpLift₁ q a₂ a₁)
        (seedTrialOpLift₀ q a₂ a₁) F =
      ∑ k, ∑ l, a₂ k l * seedTrialOpHatApply q k (seedTrialOpHatApply q l F) +
        ∑ k, a₁ k * seedTrialOpHatApply q k F := by
  have h₁ : ∑ k, ∑ l, a₂ k l * seedTrialOpHatApply q k (seedTrialOpHatApply q l F) =
      seedTrialOpApply q.outerField (seedTrialOpLift₂ q a₂)
        (fun p => ∑ k, ∑ l, a₂ k l * seedTrialOpHat₂₁ q k l p)
          (∑ k, ∑ l, a₂ k l * seedTrialOpHat₂₀ q k l) F := by
    unfold seedTrialOpLift₂
    rw [seedTrialOpApply_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [seedTrialOpApply_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [seedTrialOpApply_mul, seedTrialOpHatApply_comp]
  have h₂ : ∑ k, a₁ k * seedTrialOpHatApply q k F =
      seedTrialOpApply q.outerField (fun _ _ => 0) (fun p => ∑ k, a₁ k * seedTrialOpHatFrame q k p)
        (∑ k, a₁ k * seedTrialOpHatRate q k) F := by
    have h := seedTrialOpApply_sum q.outerField univ (fun (_ : Frame) (_ _ : Frame) => (0 : Smooth))
      (fun k p => a₁ k * seedTrialOpHatFrame q k p) (fun k => a₁ k * seedTrialOpHatRate q k) F
    simp only [sum_const_zero] at h
    rw [h]
    refine sum_congr rfl fun k _ => ?_
    have h' := seedTrialOpApply_mul q.outerField (fun _ _ => 0) (seedTrialOpHatFrame q k)
      (seedTrialOpHatRate q k) F (a₁ k)
    simp only [mul_zero] at h'
    rw [h']
    exact congrArg _ (seedTrialOpApply_first q.outerField _ _ F).symm
  rw [h₁, h₂, ← seedTrialOpApply_add]
  simp only [add_zero]
  rfl

/-- The remainder of the leading part: coefficients of second order. -/
@[expose] noncomputable def seedTrialOpLead₂ (A : Smooth) (n p : Frame) : Smooth :=
  seedTrialOpWave q A * (seedTrialOpTilt q n * seedTrialOpHatFrame q none p +
    (if none = n then 1 else 0) * seedTrialOpTilt q p)

/-- The remainder of the leading part: coefficients of first order. -/
@[expose] noncomputable def seedTrialOpLead₁ (A : Smooth) (p : Frame) : Smooth :=
  seedTrialOpWave q A * seedTrialOpHat₂₁ q none none p +
    seedTrialOpWaveRate q A * seedTrialOpTilt q p -
      if none = p then seedTrialOpTurnField q * q.outerField (some none) (seedTrialOpWave q A) else 0

/-- The remainder of the leading part: coefficient of order zero. -/
@[expose] noncomputable def seedTrialOpLead₀ (A : Smooth) : Smooth :=
  seedTrialOpWave q A * seedTrialOpHat₂₀ q none none + seedTrialOpWaveRate q A * seedTrialOpHatRate q none

theorem seedTrialOpHatApply_none (F : Smooth) : seedTrialOpHatApply q none F =
    q.outerField none F + ∑ n, seedTrialOpTilt q n * q.outerField n F + seedTrialOpHatRate q none * F := by
  simp only [seedTrialOpHatApply, seedTrialOpHatFrame, ite_true, add_mul, sum_add_distrib, ite_mul,
    one_mul, zero_mul, sum_ite_eq, Finset.mem_univ]

/-- Proof of Lemma 6.2, the change of the unknown (5.2): the operator with the coefficients
`seedTrialOpLead₂`, `seedTrialOpLead₁`, `seedTrialOpLead₀` is the difference between the leading
part taken with `ε ∂_κ` and taken with `∂_x`, without the derivatives of the cutoff. These are the
terms from the translation and the amplitude. -/
theorem seedTrialOpLead_apply (A F : Smooth) :
    seedTrialOpApply q.outerField (seedTrialOpLead₂ q A) (seedTrialOpLead₁ q A)
        (seedTrialOpLead₀ q A) F =
      seedTrialOpWave q A * (seedTrialOpHatApply q none (seedTrialOpHatApply q none F) -
          q.outerField none (q.outerField none F)) +
        seedTrialOpWaveRate q A * (seedTrialOpHatApply q none F - q.outerField none F) -
          seedTrialOpTurnField q * q.outerField (some none) (seedTrialOpWave q A) *
            q.outerField none F := by
  rw [seedTrialOpHatApply_comp, seedTrialOpHatApply_none]
  have h₁ (n p : Frame) : seedTrialOpHatFrame q none n * seedTrialOpHatFrame q none p =
      (seedTrialOpTilt q n * seedTrialOpHatFrame q none p +
        (if none = n then 1 else 0) * seedTrialOpTilt q p) +
          (if none = n then 1 else 0) * if none = p then 1 else 0 := by
    simp only [seedTrialOpHatFrame, ite_true]
    ring
  simp only [seedTrialOpApply, seedTrialOpLead₂, seedTrialOpLead₁, seedTrialOpLead₀, h₁, add_mul,
    sub_mul, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum, ite_mul, one_mul, zero_mul,
    sum_ite_eq, sum_ite_irrel, sum_const_zero, Finset.mem_univ, ite_true]
  ring

/-- The small operator of a trial field on the outer interval. -/
@[expose] noncomputable def seedTrialOpFarE (A V : Smooth) : JoinedSmallOperator where
  outer₂ n p := seedTrialOpLift₂ q (seedTrialOpHat₂ q A V) n p + seedTrialOpLead₂ q A n p
  outer₁ p := seedTrialOpLift₁ q (seedTrialOpHat₂ q A V) (seedTrialOpHat₁ q A V) p +
    seedTrialOpLead₁ q A p
  outer₀ := seedTrialOpLift₀ q (seedTrialOpHat₂ q A V) (seedTrialOpHat₁ q A V) + seedTrialOpLead₀ q A
  ball₂ _ _ := 0
  ball₁ _ := 0
  ball₀ := 0

/-- The small operator applied to a function. -/
theorem smallOuter_seedTrialOpFarE (A V F : Smooth) : q.smallOuter (seedTrialOpFarE q A V) F =
    (∑ k, ∑ l, seedTrialOpHat₂ q A V k l * seedTrialOpHatApply q k (seedTrialOpHatApply q l F) +
      ∑ k, seedTrialOpHat₁ q A V k * seedTrialOpHatApply q k F) +
    (seedTrialOpWave q A * (seedTrialOpHatApply q none (seedTrialOpHatApply q none F) -
          q.outerField none (q.outerField none F)) +
        seedTrialOpWaveRate q A * (seedTrialOpHatApply q none F - q.outerField none F) -
          seedTrialOpTurnField q * q.outerField (some none) (seedTrialOpWave q A) *
            q.outerField none F) := by
  rw [smallOuter_eq_seedTrialOpApply, ← seedTrialOpLift_apply, ← seedTrialOpLead_apply,
    ← seedTrialOpApply_add]
  rfl

end Coefficients

end NLW
