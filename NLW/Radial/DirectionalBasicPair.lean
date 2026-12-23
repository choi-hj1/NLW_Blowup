module

public import NLW.Radial.DirectionalBasicBall
public import NLW.Radial.DirectionalBasicTrade
public import NLW.Radial.PrincipalSmallBallNorm

import all NLW.Radial.PrincipalSmallBallNorm
import all NLW.Radial.PrincipalSmallBallPair
import NLW.Radial.BallEllipticWeight
import NLW.Radial.JoinedLinearBallActual
import NLW.Radial.JoinedLinearOrderCompare
import NLW.Radial.SmallProductBallWeight
import NLW.Radial.SmallProductBoundBall
import NLW.Radial.SmallProductBoundEnergy
import NLW.Radial.SmallProductTransferJet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The pairing of a second-order operator with directional averages on the ball

Section 5.4, (5.38), in the ball, for step 4 of the proof of Proposition 5.7. Let `E` be an operator
of second order in the fields `D_a = ε⁻¹ Ω · ∂_Θ` and `E_i` of the ball. For a Lipschitz weight `W`,
which depends only on the point of the hyperbolic space, the pairing of `W (D_a f - f)` with `Π_τ E
Π_τ f`, for the directional averages `Π_τ`, is bounded by `ε⁻¹` times the weighted square integrals
of `Π_τ f`, of its first derivatives and of `D_a f - f`, for `0 < |τ| ≤ 1/100`. In terms of `f`
there is a further factor `ε⁻²`. The coefficients and their first derivatives along `D_a` and `E_i`
are assumed bounded; no other torus derivative of a coefficient enters.
-/

public section

open Finset MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Frame" => Option (Option (Fin 3))
local notation "Fields" => Option (Fin 3)

namespace JoinedParams

theorem directionalBasic_time_average (q : JoinedParams) (τ : ℝ) (g : Ball) :
    q.ballField none (directionalBallAverage q.Ω τ g) =
      directionalBallAverage q.Ω τ (q.ballField none g) :=
  smallTorusField_directionalBallAverage (q.ε⁻¹ • q.Ω) q.Ω τ g

/-- Section 5.4, (5.38), in the ball: the pairing of the multiplier `W (D_a f - f)` with the
operator `Π_τ E Π_τ f` for the directional average `Π_τ`. The weight `W` is bounded by `M ρ` and
Lipschitz with the constant `M ρ` over hyperbolic distance at most one, the weight `ρ` changes at
most by the factor `V` over distance one, and the width satisfies `0 < |τ| ≤ 1/100`. The square
integrals with the weight `ρ` of `Π_τ f`, `D_a Π_τ f` and `E_i Π_τ f` over the ball of radius `R`
and of `D_a f - f` over the ball of radius `R + 1/50` are at most `X`. The bound is `C M V³ ε⁻¹ β
X`, where `C` is numerical and `β` is the size of the coefficients. -/
theorem exists_abs_directional_operator_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : JoinedParams)
    {ρ W : Space → ℝ} {M V R β X : ℝ} {c : Frame → Frame → Ball} {f : Ball},
    SmallBallTest ρ W M → 0 ≤ M → SmallBallWeight ρ V → q.SmallBallCoefficientBound R β c → 0 ≤ X →
      f ∈ smallBallPeriodic → ∀ {τ : ℝ}, τ ≠ 0 → |τ| ≤ 1 / 100 →
      (∀ a, smallCellSq ρ R (q.ballComponent a (directionalBallAverage q.Ω τ f) : Cell → ℝ) ≤
        ENNReal.ofReal X) →
      smallCellSq ρ (R + 1 / 50) ((q.ballField none f - f : Ball) : Cell → ℝ) ≤ ENNReal.ofReal X →
      |smallBallPair W (q.ballField none f - f) (directionalBallAverage q.Ω τ
          (q.smallBallOperator c (directionalBallAverage q.Ω τ f)))| ≤
        C * M * V ^ 3 * q.ε⁻¹ * (β * X) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_abs_directional_field_trade_le
  refine ⟨61 * (C₁ + 2), by positivity,
    fun q {ρ W M V R β X c f} hW hM hρ hc hX hf {τ} hτ hτ₁ hs hp => ?_⟩
  set p : Ball := q.ballField none f - f with hpdef
  set F : Ball := directionalBallAverage q.Ω τ f with hF
  let G (n : Frame) : Ball := q.ballComponent n F
  have hV := zero_le_one.trans hρ.one_le
  have hL := (one_le_inv₀ q.eps_pos).2 q.eps_lt_one.le
  have hV₃ : 1 ≤ V ^ 3 := one_le_pow₀ hρ.one_le
  have hβX : 0 ≤ β * X := mul_nonneg hc.nonneg hX
  set B := (C₁ + 2) * M * V ^ 3 * q.ε⁻¹ * (β * X) with hB
  have hMX : 0 ≤ M * (β * X) := mul_nonneg hM hβX
  have hVL : 1 ≤ V ^ 3 * q.ε⁻¹ := one_le_mul_of_one_le_of_one_le hV₃ hL
  have hB₁ : 2 * M * V ^ 3 * (β * X) ≤ B := by
    rw [hB]
    calc
      _ = 2 * 1 * (M * V ^ 3 * (β * X)) := by ring
      _ ≤ (C₁ + 2) * q.ε⁻¹ * (M * V ^ 3 * (β * X)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul (by linarith) hL zero_le_one (by positivity)
      _ = _ := by ring
  have hB₂ : C₁ * M * V ^ 3 * q.ε⁻¹ * (β * X) ≤ B := by
    rw [hB]
    gcongr
    linarith
  have hB₃ : M * (β * X) ≤ B := by
    rw [hB]
    calc
      _ = 1 * 1 * (M * (β * X)) := by ring
      _ ≤ (C₁ + 2) * (V ^ 3 * q.ε⁻¹) * (M * (β * X)) := by
        refine mul_le_mul_of_nonneg_right ?_ hMX
        exact mul_le_mul (by linarith) hVL zero_le_one (by positivity)
      _ = _ := by ring
  -- periodicity
  have hFp : F ∈ smallBallPeriodic := by
    rw [hF, directionalBallAverage_eq_angle]
    exact directionalBasicAngle_periodic q.Ω τ (boostAverage_periodic τ hf)
  have hGp (n : Frame) : G n ∈ smallBallPeriodic := by
    cases n with
    | none => exact hFp
    | some n => exact q.ballField_periodic n hFp
  have hpp : p ∈ smallBallPeriodic := smallBallPeriodic.sub_mem (q.ballField_periodic none hf) hf
  have htrade {a : Ball} (ha : a ∈ smallBallPeriodic) (has : SmallBallSupport R (a : Cell → ℝ))
      (hab : ∀ z, |(a : Cell → ℝ) z| ≤ β) (n : Frame) :
      SmallBallTrade ρ R β X p (a * G n) (G n : Cell → ℝ) :=
    ⟨hpp, smallBallPeriodic.mul_mem ha (hGp n), has.mul_right (G n),
      (joinedSmoothAlgebra_contDiff (G n)).continuous, hc.nonneg,
      fun z => (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hab z) (abs_nonneg _)), hX,
      hs n, hp⟩
  have hzero {a : Ball} (ha : a ∈ smallBallPeriodic) (has : SmallBallSupport R (a : Cell → ℝ))
      (hab : ∀ z, |(a : Cell → ℝ) z| ≤ β) (n : Frame) :
      |smallBallPair W p (directionalBallAverage q.Ω τ (a * G n))| ≤ B :=
    (abs_integral_mul_directionalBallAverage_le hW hM hρ (htrade ha has hab n) q.Ω hτ hτ₁).trans hB₁
  -- the average of the multiplier
  have hAp (k : Fields) : q.ballField k (directionalBallAverage q.Ω τ p) =
      q.ballField none (G (some k)) - G (some k) := by
    rw [hpdef, map_sub, ← q.directionalBasic_time_average, map_sub, q.ballField_time_comm]
    rfl
  let Q (k n : Fields) : ℝ :=
    smallBallPair W (q.ballField k (directionalBallAverage q.Ω τ p)) (c (some k) (some n) * G (some
        n))
  have hQ : |∑ k, ∑ n, Q k n| ≤ 24 * (M * (β * X)) := by
    have h₂ (k n : Fields) : Q k n = smallBallPair W (q.ballField none (G (some k)))
        (c (some k) (some n) * G (some n)) -
          smallBallPair W (G (some k)) (c (some k) (some n) * G (some n)) := by
      change smallBallPair W _ _ = _
      rw [hAp, smallBallPair_sub_left hW.continuous _ _ ((hc.support _ _).mul_right _)]
    simp only [h₂, sum_sub_distrib]
    refine (abs_sub _ _).trans ?_
    have h₃ := abs_leading_le hc hW hM hρ hX (G := fun k => G (some k)) (fun k => hGp _) fun k =>
        hs _
    have h₄ : |∑ k : Fields, ∑ n : Fields,
        smallBallPair W (G (some k)) (c (some k) (some n) * G (some n))| ≤ 16 * (M * (β * X)) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun n _ => abs_smallBallPair_mul_le hW hM hρ (hc.support _ _) hc.nonneg
          (hc.bound _ _) hX (hs _) (hs _))).trans_eq ?_)
      simp only [sum_const, card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    linarith
  -- the terms of the operator
  let T (k n : Frame) : ℝ :=
    smallBallPair W p (directionalBallAverage q.Ω τ (c k n * q.ballComponent k (G n)))
  have hT₀ (n : Frame) : |T none n| ≤ B := hzero (hc.periodic _ _) (hc.support _ _) (hc.bound _ _) n
  have hT₁ (k : Fields) : T (some k) none = 0 := by
    change smallBallPair W p (directionalBallAverage q.Ω τ (c (some k) none * _)) = 0
    rw [hc.zero k, zero_mul, map_zero]
    have h₂ := smallBallPair_smul_right (W := W) p 0 0
    rwa [zero_smul, zero_mul] at h₂
  have hT₂ (k n : Fields) : |T (some k) (some n) + Q k n| ≤ 2 * B := by
    have hcs := hc.support (some k) (some n)
    have hds := q.ballField_support k hcs
    have h₂ : c (some k) (some n) * q.ballComponent (some k) (G (some n)) =
        q.ballField k (c (some k) (some n) * G (some n)) +
          (-1 : ℝ) • (q.ballField k (c (some k) (some n)) * G (some n)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, neg_one_smul, mul_comm (G (some n)),
        add_neg_cancel_right]
      rfl
    have hs₁ : SmallBallSupport (R + |τ|) (directionalBallAverage q.Ω τ
        (q.ballField k (c (some k) (some n) * G (some n))) : Cell → ℝ) := fun z hz =>
      directionalBasic_ballAverage_eq_zero q.Ω τ (q.ballField_support k (hcs.mul_right _)) z hz
    have hs₂ : SmallBallSupport (R + |τ|) (((-1 : ℝ) • directionalBallAverage q.Ω τ
        (q.ballField k (c (some k) (some n)) * G (some n)) : Ball) : Cell → ℝ) := fun z hz => by
      change (-1 : ℝ) * _ = 0
      rw [directionalBasic_ballAverage_eq_zero q.Ω τ (hds.mul_right _) z hz, mul_zero]
    have h₃ : T (some k) (some n) = smallBallPair W p (directionalBallAverage q.Ω τ
        (q.ballField k (c (some k) (some n) * G (some n)))) - smallBallPair W p
          (directionalBallAverage q.Ω τ (q.ballField k (c (some k) (some n)) * G (some n))) := by
      change smallBallPair W p (directionalBallAverage q.Ω τ _) = _
      rw [h₂, map_add, map_smul, smallBallPair_add_right hW.continuous p hs₁ hs₂,
        smallBallPair_smul_right]
      ring
    have h₄ := (h₁ q hW hM hρ (htrade (hc.periodic _ _) hcs (hc.bound _ _) (some n)) hτ hτ₁
        k).trans hB₂
    have h₅ := hzero (q.ballField_periodic k (hc.periodic (some k) (some n))) hds (hc.deriv k _ _)
      (some n)
    rw [h₃]
    refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_sub _ _).trans (add_le_add h₄ h₅) |>.trans_eq
      (two_mul B).symm)
    change _ - _ + smallBallPair W _ _ = _
    ring
  -- the sum of the terms
  have hsum : smallBallPair W p (directionalBallAverage q.Ω τ (q.smallBallOperator c F)) =
      ∑ k, ∑ n, T k n := by
    have hsupp (k n : Frame) : SmallBallSupport (R + |τ|)
        (directionalBallAverage q.Ω τ (c k n * q.ballComponent k (G n)) : Cell → ℝ) := fun z hz =>
      directionalBasic_ballAverage_eq_zero q.Ω τ ((hc.support k n).mul_right _) z hz
    rw [smallBallOperator, map_sum, smallBallPair_sum_right hW.continuous (R := R + |τ|)]
    · refine sum_congr rfl fun k _ => ?_
      rw [map_sum, smallBallPair_sum_right hW.continuous _ _ (hsupp k)]
    · intro k
      rw [map_sum]
      exact SmallBallSupport.sum _ (hsupp k)
  have hsplit : ∑ k, ∑ n, T k n = ∑ n, T none n +
      (∑ k : Fields, ∑ n : Fields, (T (some k) (some n) + Q k n) - ∑ k, ∑ n, Q k n) := by
    rw [Fintype.sum_option]
    congr 1
    simp only [sum_add_distrib, add_sub_cancel_right]
    refine sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_option, hT₁, zero_add]
  have e₁ : |∑ n, T none n| ≤ 5 * B := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun n _ => hT₀ n).trans_eq ?_)
    simp only [sum_const, card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have e₂ : |∑ k : Fields, ∑ n : Fields, (T (some k) (some n) + Q k n)| ≤ 32 * B := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun n _ => hT₂ k n)).trans_eq ?_)
    simp only [sum_const, card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [hsum, hsplit]
  refine (abs_add_le _ _).trans ((add_le_add e₁ ((abs_sub _ _).trans (add_le_add e₂ hQ))).trans ?_)
  calc
    _ ≤ 5 * B + (32 * B + 24 * B) := by linarith
    _ = _ := by
      rw [hB]
      ring

/-- Section 5.4 (in the ball): the weighted square integrals over the ball of radius `R`, where `R +
1/100 ≤ ξ(x_c)`, of the directional average of width `|τ| ≤ 1/100` of a periodic smooth field `f`
and of its derivatives `D_a`, `E_i` are at most `C ε⁻²` times the weighted integral of `f² + (D_a
f)² + Σ (E_i f)²` over the region `ξ ≤ ξ(x_c)`. The constant is numerical. -/
theorem exists_smallCellSq_directional_component_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : JoinedParams)
    (i : Option UnitSphere) {f : Ball}, f ∈ smallBallPeriodic → ∀ {τ : ℝ}, |τ| ≤ 1 / 100 →
      ∀ {R : ℝ}, R + 1 / 100 ≤ q.xiCut → ∀ a : Frame,
        smallCellSq (q.ballWeight i) R (q.ballComponent a (directionalBallAverage q.Ω τ f) : Cell →
            ℝ) ≤
          ENNReal.ofReal (C * q.ε⁻¹ ^ 2 * ∫ y, q.ballEnergyDensity f y ∂q.ballMeasure i) := by
  obtain ⟨C, hC, h⟩ := exists_smallBallAverage_directional (Fin 0) 0
  set A := C * ballWeightFactor ^ 2 with hA
  refine ⟨A ^ 2 * 180, by positivity, fun q i {f} hf {τ} hτ {R} hR a => ?_⟩
  have hw := q.smallBallWeight_ballWeight i
  have hε := q.eps_pos
  let t : Fin 0 → ℝ × ℝ := fun _ => 0
  have h₁ := (h t q.Ω q.Ω 1 hw.continuous hw.nonneg hw.one_le hw.compare
    (hτ.trans (by norm_num))).energy_le R f hf
  rw [smallBallEnergy_eq, smallBallEnergy_eq] at h₁
  set F : Ball := directionalBallAverage q.Ω τ f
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
