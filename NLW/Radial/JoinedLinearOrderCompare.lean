module

public import NLW.Radial.JoinedLinearOrderCommuted
public import NLW.Radial.JoinedLinearBridgeZero

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two forms of the energy, and the estimate of order zero

Proposition 5.7, (5.40). The energy `orderEnergy 49`, in which the bulk of the ball is replaced by
`ε ^ 49` times the physical energy, is at most three times the energy `𝔅` of the basic estimate
whenever the bulk controls `ε ^ 49` times the physical energy. Hence the basic estimate for `𝔅`
gives the hypothesis `JoinedLinearOrderBasic` of the estimates of higher order. The basic estimate
with `j₀ = 0` also gives the bound of order zero of (5.12) on the smooth joined fields, under
`JoinedLinearOrderRange`, `ε⁻¹ ≥ 11` and `C₀ ≤ ε⁻¹`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

namespace JoinedParams

variable {q : JoinedParams}

theorem integral_ballEnergyDensity_eq_orderBall (q : JoinedParams) (i : Option UnitSphere) (f : Ball) :
    ∫ y, q.ballEnergyDensity f y ∂q.ballMeasure i = ∑ a, q.orderBall i (q.ballComponent a f) ^ 2 := by
  simp only [orderBall, joinedWeightedSeminorm_sq, ballEnergyDensity]
  exact integral_finsetSum _ fun a _ => integrable_joinedSmooth_sq (q.ballMeasure_memLp i) _

/-- The energy with the physical energy of the ball is at most three times the energy `𝔅` of the
basic estimate, if the bulk of the ball controls `ε ^ 49` times the physical energy. -/
theorem orderEnergy_le_basicEnergy {a₀ Cρ rc : ℝ} {ξ ϱ : ℝ → ℝ}
    (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc) (i : Option UnitSphere) (z : Ball × Smooth)
    (h : q.ε ^ 49 * (∫ y, q.ballEnergyDensity z.1 y ∂q.ballMeasure i) ≤ ballBulk H i z.1) :
    q.orderEnergy 49 i z ≤ 3 * basicEnergy H i z := by
  have hε := q.eps_pos
  have hl := q.lam_pos
  have hK := q.K_pos
  rw [q.integral_ballEnergyDensity_eq_orderBall] at h
  have hX := q.integral_outerDensity i z.2
  have hX₀ := q.integral_outerDensity_nonneg i z.2
  set I := q.ε ^ 49 * ∑ a, q.orderBall i (q.ballComponent a z.1) ^ 2 with hI
  have hI₀ : 0 ≤ I := mul_nonneg (pow_nonneg hε.le _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hD : q.orderOuter i ((q.calculus 0 0).D₀ z.2) = q.orderOuter i (q.outerField (some none) z.2) :=
    congrArg (fun T : Smooth →ₗ[ℝ] Smooth => q.orderOuter i (T z.2)) (q.calculus_frame 0 0 (some none))
  set u := q.orderOuter i (joinedSmoothRadial z.2)
  set v := q.orderOuter i (q.outerField (some none) z.2)
  set w := ∑ k : Fin 3, q.orderOuter i (q.outerField (some (some k)) z.2) ^ 2
  have hw : 0 ≤ w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change (∫ y, (q.outerDensity z.2 : Outer → ℝ) y ∂q.outerMeasure i) =
    7 / 30 * u ^ 2 + q.lam / q.K / 5 * v ^ 2 + q.lam / 8 * w at hX
  have hleft : q.orderEnergy 49 i z = √(q.ε⁻¹ * I + (u ^ 2 + q.lam / q.K * v ^ 2 + q.lam * w)) := by
    change √(q.ε⁻¹ * I + (u ^ 2 + q.lam / q.K * q.orderOuter i ((q.calculus 0 0).D₀ z.2) ^ 2 +
      q.lam * w)) = _
    rw [hD]
  have h₁ : q.ε⁻¹ * I ≤ q.ε⁻¹ * ballBulk H i z.1 :=
    mul_le_mul_of_nonneg_left h (inv_nonneg.2 hε.le)
  have h₂ : 0 ≤ q.ε⁻¹ * I := mul_nonneg (inv_nonneg.2 hε.le) hI₀
  have h₃ : 0 ≤ q.lam / q.K * v ^ 2 := by positivity
  have h₄ : 0 ≤ q.lam * w := mul_nonneg hl.le hw
  have h₅ := sq_nonneg u
  rw [hleft, basicEnergy, hX]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by linarith only [h₁, h₂, h₃, h₄, h₅, show q.lam / q.K / 5 * v ^ 2 =
    (q.lam / q.K * v ^ 2) / 5 by ring])]
  linarith only [h₁, h₂, h₃, h₄, h₅, show q.lam / q.K / 5 * v ^ 2 =
    (q.lam / q.K * v ^ 2) / 5 by ring]

end JoinedParams

/-- The basic estimate (5.40) for the energy `𝔅` of the basic estimate gives the estimate for
`orderEnergy 49` with three times the constants. The bulk of the ball is assumed to control `ε ^ 49`
times the physical energy of the ball on the smooth joined fields. -/
theorem JoinedLinearOrderBasic.of_basicEnergy {q : JoinedParams} {P₁ : Smooth} {E : JoinedSmallOperator}
    {τ : ℝ} {m : ℕ} {i : Option UnitSphere} {C₀ Cb a₀ Cρ rc : ℝ} {ξ ϱ : ℝ → ℝ}
    (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)
    (hbulk : ∀ z ∈ q.fieldSpace,
      q.ε ^ 49 * (∫ y, q.ballEnergyDensity z.1 y ∂q.ballMeasure i) ≤ JoinedParams.ballBulk H i z.1)
    (h : ∀ j₀ ≤ m, ∀ z ∈ q.fieldSpace, q.ε * JoinedParams.basicEnergy H i z ≤
      C₀ * q.orderOuter i (q.smoothOperator P₁ E τ j₀ z).2 +
        Cb * q.orderBall i (q.smoothOperator P₁ E τ j₀ z).1) :
    JoinedLinearOrderBasic q P₁ E τ m 49 i (3 * C₀) (3 * Cb) := fun j hj z hz => by
  have h₁ := mul_le_mul_of_nonneg_left (JoinedParams.orderEnergy_le_basicEnergy H i z (hbulk z hz))
    q.eps_pos.le
  linarith only [h₁, h j hj z hz]

/-- Proposition 5.3, (5.12) at order zero, on the smooth joined fields. Let the conditions
`JoinedLinearOrderRange` and `ε⁻¹ ≥ 11` hold. If the basic estimate `JoinedLinearOrderBasic` holds
for the energy `orderEnergy c₁` with the constants `C₀ ≤ ε⁻¹` and `ε ^ (-c₀)`, then `𝒳_0 ≤ ε ^ (-(c₀
+ c₁ + 6)) 𝒴_0` for every smooth joined field, where `𝒴_0` is the norm of the regularized operator
with `j₀ = 0`. -/
theorem joinedLinearOrder_zero {q : JoinedParams} (hq : JoinedLinearOrderRange q)
    (hε : 11 ≤ q.ε⁻¹) {P₁ : Smooth} {E : JoinedSmallOperator} {τ : ℝ} {m c₀ c₁ : ℕ}
    {i : Option UnitSphere} {C₀ : ℝ} (hC₀ : C₀ ≤ q.ε⁻¹)
    (h : JoinedLinearOrderBasic q P₁ E τ m c₁ i C₀ (q.ε⁻¹ ^ c₀)) (i₀ : Option UnitSphere)
    (z : q.fieldSpace) : q.fieldNorm i (q.fieldJet 0 i₀ z) ≤
      q.ε⁻¹ ^ (c₀ + c₁ + 6) * q.sourceNorm i (q.sourceJet 0 i₀ (q.smoothOperator P₁ E τ 0 z)) := by
  have hε₀ := q.eps_pos
  have ht : 1 ≤ q.ε⁻¹ := hq.one_le_inv
  have ht₀ : 0 ≤ q.ε⁻¹ := zero_le_one.trans ht
  rw [q.fieldNorm_fieldJet_zero, q.sourceNorm_sourceJet_zero]
  set T := q.orderEnergy c₁ i z with hT
  have hT₀ : 0 ≤ T := q.orderEnergy_nonneg c₁ i z
  set a := q.orderBall i (q.smoothOperator P₁ E τ 0 z).1 with ha
  set b := q.orderOuter i (q.smoothOperator P₁ E τ 0 z).2 with hb
  have ha₀ : 0 ≤ a := apply_nonneg _ _
  have hb₀ : 0 ≤ b := apply_nonneg _ _
  -- the energy from the source
  have henergy : T ≤ q.ε⁻¹ ^ (c₀ + 2) * (a + b) := by
    have h₁ := h 0 (Nat.zero_le m) z z.2
    have h₂ := mul_le_mul_of_nonneg_left h₁ ht₀
    rw [← mul_assoc, inv_mul_cancel₀ hε₀.ne', one_mul] at h₂
    have h₃ : C₀ * b ≤ q.ε⁻¹ ^ (c₀ + 1) * b :=
      mul_le_mul_of_nonneg_right (hC₀.trans (le_self_pow₀ ht (Nat.succ_ne_zero c₀))) hb₀
    have h₄ : q.ε⁻¹ ^ c₀ * a ≤ q.ε⁻¹ ^ (c₀ + 1) * a :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (Nat.le_succ c₀)) ha₀
    refine h₂.trans ((mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) ht₀).trans_eq ?_)
    ring
  -- the components of the field
  obtain ⟨h₁, h₂, h₃, h₄⟩ := JoinedParams.orderEnergy_outer hq c₁ i (a := 3) le_rfl z.2
  have hD : q.orderOuter i ((q.calculus 0 0).D₀ (z : Ball × Smooth).2) =
      q.orderOuter i (q.outerComponent (some (some none)) (z : Ball × Smooth).2) :=
    congrArg (fun T : Smooth →ₗ[ℝ] Smooth => q.orderOuter i (T (z : Ball × Smooth).2))
      (q.calculus_frame 0 0 (some none))
  rw [hD] at h₄
  set P := q.ε⁻¹ ^ (c₁ + 3) with hP
  have hpow {n : ℕ} (hn : n ≤ c₁ + 3) : q.ε⁻¹ ^ n * T ≤ P * T :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht hn) hT₀
  have hang : q.ε ^ (-(3 / 128) : ℝ) ≤ q.ε⁻¹ ^ 1 := by
    rw [pow_one, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hε₀ q.eps_lt_one.le (by norm_num)
  have houter (k : Option (Option (Option (Fin 3)))) :
      q.orderOuter i (q.outerComponent k (z : Ball × Smooth).2) ≤ P * T := by
    rcases k with _ | _ | _ | k
    · exact h₃.trans (hpow (by omega))
    · exact h₁.trans ((le_of_eq (by rw [pow_zero, one_mul])).trans (hpow (Nat.zero_le _)))
    · exact h₄.trans (hpow (by omega))
    · exact (h₂ k).trans ((mul_le_mul_of_nonneg_right hang hT₀).trans (hpow (by omega)))
  have hball (k : Option (Option (Fin 3))) :
      q.orderBall i (q.ballComponent k (z : Ball × Smooth).1) ≤ P * T :=
    (q.orderBall_component_le c₁ i z k).trans (hpow (by omega))
  have hsum : ∑ k, q.orderBall i (q.ballComponent k (z : Ball × Smooth).1) +
      ∑ k, q.orderOuter i (q.outerComponent k (z : Ball × Smooth).2) ≤ 11 * (P * T) := by
    refine (add_le_add (Finset.sum_le_card_nsmul _ _ _ fun k _ => hball k)
      (Finset.sum_le_card_nsmul _ _ _ fun k _ => houter k)).trans_eq ?_
    rw [← add_nsmul, nsmul_eq_mul]
    congr 1
  refine hsum.trans ?_
  have hP₀ : 0 ≤ P := pow_nonneg ht₀ _
  calc
    _ ≤ q.ε⁻¹ * (P * (q.ε⁻¹ ^ (c₀ + 2) * (a + b))) :=
      mul_le_mul hε (mul_le_mul_of_nonneg_left henergy hP₀) (mul_nonneg hP₀ hT₀) ht₀
    _ = q.ε⁻¹ ^ (c₀ + c₁ + 6) * (a + b) := by rw [hP]; ring

end NLW
