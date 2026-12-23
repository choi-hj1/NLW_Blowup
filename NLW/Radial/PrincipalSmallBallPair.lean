module

public import NLW.Radial.PrincipalSmallBallForm

import NLW.Radial.SmallProductBallWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The pairing of a second-order operator with the multiplier on the ball

Proposition 5.7, step 4 of the proof, in the ball. Let `E` be an operator of second order in the
fields `D_a = ε⁻¹ Ω · ∂_Θ` and `E_i` of the ball, with smooth periodic coefficients, a symmetric
principal part and support in a hyperbolic ball. For a Lipschitz weight `W`, which depends only on
the point of the hyperbolic space, and `0 < |τ| ≤ 1/100`, the pairing of `W (D_a f - f)` with `Π_τ E
Π_τ f` is bounded in terms of `X`, where `X` is an assumed bound of the weighted square integrals of
`Π_τ f`, `D_a Π_τ f` and `E_i Π_τ f` over the ball of radius `R` and of `D_a f - f` over the ball of
radius `R + 1/50`. The two derivatives of `Π_τ f` are not put in the square integral of the source:
one of them is moved to the multiplier, and the symmetry of the principal part gives the identity `2
e^ij (Y_i F) (D_a Y_j F) = D_a (e^ij Y_i F Y_j F) - (D_a e^ij) Y_i F Y_j F`. The estimate is under
the hypotheses of `JoinedParams.exists_abs_smallBallPair_operator_le`; in particular `f` is periodic
and the reference weight of the integrals is comparable over distance one (`SmallBallWeight`). -/

public section

open Finset MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Frame" => Option (Option (Fin 3))
local notation "Fields" => Option (Fin 3)

namespace JoinedParams

variable (q : JoinedParams)

/-- The coefficients of an operator of second order in the fields of the ball: periodic, supported
in the ball of radius `R`, with a symmetric principal part and without terms `Y_k (e f)`. The
coefficients and their first derivatives along the fields are at most `β`. -/
structure SmallBallCoefficientBound (R β : ℝ) (c : Frame → Frame → Ball) : Prop where
  nonneg : 0 ≤ β
  periodic : ∀ k n, c k n ∈ smallBallPeriodic
  support : ∀ k n, SmallBallSupport R (c k n : Cell → ℝ)
  symm : ∀ k n : Fields, c (some k) (some n) = c (some n) (some k)
  zero : ∀ k : Fields, c (some k) none = 0
  bound : ∀ k n z, |(c k n : Cell → ℝ) z| ≤ β
  deriv : ∀ (j : Fields) k n z, |(q.ballField j (c k n) : Cell → ℝ) z| ≤ β

/-- The operator of second order with the coefficients `c`. -/
@[expose] noncomputable def smallBallOperator (c : Frame → Frame → Ball) (g : Ball) : Ball :=
  ∑ k, ∑ n, c k n * q.ballComponent k (q.ballComponent n g)

variable {q}

section Identity

variable {ρ W : Space → ℝ} {M V R β X : ℝ} {c : Frame → Frame → Ball}

/-- The leading term of the pairing, by the symmetry of the principal part. -/
private theorem abs_leading_le (hc : q.SmallBallCoefficientBound R β c) (hW : SmallBallTest ρ W M)
    (hM : 0 ≤ M) (hρ : SmallBallWeight ρ V) (hX : 0 ≤ X) {G : Fields → Ball}
    (hG : ∀ k, G k ∈ smallBallPeriodic)
    (hs : ∀ k, smallCellSq ρ R (G k : Cell → ℝ) ≤ ENNReal.ofReal X) :
    |∑ k, ∑ n, smallBallPair W (q.ballField none (G k)) (c (some k) (some n) * G n)| ≤
      8 * (M * (β * X)) := by
  set S := ∑ k, ∑ n, smallBallPair W (q.ballField none (G k)) (c (some k) (some n) * G n) with hS
  let r (k n : Fields) : ℝ :=
    smallBallPair W (G k) (q.ballField none (c (some k) (some n)) * G n)
  have hr (k n : Fields) : |r k n| ≤ M * (β * X) :=
    abs_smallBallPair_mul_le hW hM hρ (q.ballField_support none (hc.support _ _)) hc.nonneg
      (hc.deriv none _ _) hX (hs k) (hs n)
  have hstep (k n : Fields) : smallBallPair W (q.ballField none (G k)) (c (some k) (some n) * G n) =
      -(r k n + smallBallPair W (q.ballField none (G n)) (c (some n) (some k) * G k)) := by
    have hper : c (some k) (some n) * G n ∈ smallBallPeriodic :=
      smallBallPeriodic.mul_mem (hc.periodic _ _) (hG n)
    have h₁ : smallBallPair W (G k) (q.ballField none (c (some k) (some n) * G n)) =
        -smallBallPair W (q.ballField none (G k)) (c (some k) (some n) * G n) :=
      smallBallPair_torusField hW.continuous (q.ε⁻¹ • q.Ω) (hG k) hper
        ((hc.support _ _).mul_right (G n))
    have h₂ : q.ballField none (c (some k) (some n) * G n) =
        q.ballField none (c (some k) (some n)) * G n +
          c (some k) (some n) * q.ballField none (G n) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm (G n)]
    rw [h₂, smallBallPair_add_right hW.continuous (G k)
      ((q.ballField_support none (hc.support _ _)).mul_right (G n))
        ((hc.support _ _).mul_right _)] at h₁
    rw [hc.symm n k, smallBallPair_mul_comm (q.ballField none (G n)) (G k)]
    linarith
  have hsum : S = -(∑ k, ∑ n, r k n) - S := by
    have h₁ : S = ∑ k, ∑ n, -(r k n +
        smallBallPair W (q.ballField none (G n)) (c (some n) (some k) * G k)) :=
      sum_congr rfl fun k _ => sum_congr rfl fun n _ => hstep k n
    simp only [sum_neg_distrib, sum_add_distrib] at h₁
    rw [sum_comm (f := fun k n =>
      smallBallPair W (q.ballField none (G n)) (c (some n) (some k) * G k)), ← hS] at h₁
    linarith
  have hb : |∑ k, ∑ n, r k n| ≤ 16 * (M * (β * X)) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun n _ => hr k n)).trans_eq ?_)
    simp only [sum_const, card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h₂ := abs_le.1 hb
  rw [abs_le]
  constructor <;> linarith [h₂.1, h₂.2]

end Identity

/-- Proposition 5.7, step 4 of the proof, in the ball: the pairing of the multiplier `W (D_a f - f)`
with the averaged operator `Π_τ E Π_τ f`. The weight `W` is bounded by `M ρ` and Lipschitz with the
constant `M ρ` over hyperbolic distance at most one, the weight `ρ` changes at most by the factor
`V` over distance one, and the width satisfies `0 < |τ| ≤ 1/100`. The square integrals with the
weight `ρ` of `Π_τ f`, `D_a Π_τ f` and `E_i Π_τ f` over the ball of radius `R` and of `D_a f - f`
over the ball of radius `R + 1/50` are at most `X`. The constant is numerical and the bound is
linear in the size `β` of the coefficients. -/
theorem exists_abs_smallBallPair_operator_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : JoinedParams)
    {ρ W : Space → ℝ} {M V R β X : ℝ} {c : Frame → Frame → Ball} {f : Ball},
    SmallBallTest ρ W M → 0 ≤ M → SmallBallWeight ρ V → q.SmallBallCoefficientBound R β c → 0 ≤ X →
      f ∈ smallBallPeriodic → ∀ {τ : ℝ}, τ ≠ 0 → |τ| ≤ 1 / 100 →
      (∀ a, smallCellSq ρ R (q.ballComponent a (joinedLinearBallAverage τ f) : Cell → ℝ) ≤
        ENNReal.ofReal X) →
      smallCellSq ρ (R + 1 / 50) ((q.ballField none f - f : Ball) : Cell → ℝ) ≤ ENNReal.ofReal X →
      |smallBallPair W (q.ballField none f - f) (joinedLinearBallAverage τ
          (q.smallBallOperator c (joinedLinearBallAverage τ f)))| ≤
        C * M * V ^ 3 * q.smallTimeFactor * (β * X) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_abs_field_trade_le
  refine ⟨61 * (C₁ + 2), by positivity,
    fun q {ρ W M V R β X c f} hW hM hρ hc hX hf {τ} hτ hτ₁ hs hp => ?_⟩
  set p : Ball := q.ballField none f - f with hpdef
  set F : Ball := joinedLinearBallAverage τ f with hF
  let G (n : Frame) : Ball := q.ballComponent n F
  have hV := zero_le_one.trans hρ.one_le
  have hL := q.one_le_smallTimeFactor
  have hV₃ : 1 ≤ V ^ 3 := one_le_pow₀ hρ.one_le
  have hβX : 0 ≤ β * X := mul_nonneg hc.nonneg hX
  set B := (C₁ + 2) * M * V ^ 3 * q.smallTimeFactor * (β * X) with hB
  have hMX : 0 ≤ M * (β * X) := mul_nonneg hM hβX
  have hVL : 1 ≤ V ^ 3 * q.smallTimeFactor := one_le_mul_of_one_le_of_one_le hV₃ hL
  have hB₁ : 2 * M * V ^ 3 * (β * X) ≤ B := by
    rw [hB]
    calc
      _ = 2 * 1 * (M * V ^ 3 * (β * X)) := by ring
      _ ≤ (C₁ + 2) * q.smallTimeFactor * (M * V ^ 3 * (β * X)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul (by linarith) hL zero_le_one (by positivity)
      _ = _ := by ring
  have hB₂ : C₁ * M * V ^ 3 * q.smallTimeFactor * (β * X) ≤ B := by
    rw [hB]
    gcongr
    linarith
  have hB₃ : M * (β * X) ≤ B := by
    rw [hB]
    calc
      _ = 1 * 1 * (M * (β * X)) := by ring
      _ ≤ (C₁ + 2) * (V ^ 3 * q.smallTimeFactor) * (M * (β * X)) := by
        refine mul_le_mul_of_nonneg_right ?_ hMX
        exact mul_le_mul (by linarith) hVL zero_le_one (by positivity)
      _ = _ := by ring
  -- periodicity
  have hFp : F ∈ smallBallPeriodic := by
    rw [hF, ballAverage_eq]
    exact smallTorusAverage_periodic τ (boostAverage_periodic τ hf)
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
      |smallBallPair W p (joinedLinearBallAverage τ (a * G n))| ≤ B :=
    (abs_integral_mul_ballAverage_le hW hM hρ (htrade ha has hab n) hτ hτ₁).trans hB₁
  -- the average of the multiplier
  have hAp (k : Fields) : q.ballField k (joinedLinearBallAverage τ p) =
      q.ballField none (G (some k)) - G (some k) := by
    rw [hpdef, map_sub, ← q.ballField_time_average, map_sub, q.ballField_time_comm]
    rfl
  let Q (k n : Fields) : ℝ :=
    smallBallPair W (q.ballField k (joinedLinearBallAverage τ p)) (c (some k) (some n) * G (some n))
  have hQ : |∑ k, ∑ n, Q k n| ≤ 24 * (M * (β * X)) := by
    have h₂ (k n : Fields) : Q k n = smallBallPair W (q.ballField none (G (some k)))
        (c (some k) (some n) * G (some n)) -
          smallBallPair W (G (some k)) (c (some k) (some n) * G (some n)) := by
      change smallBallPair W _ _ = _
      rw [hAp, smallBallPair_sub_left hW.continuous _ _ ((hc.support _ _).mul_right _)]
    simp only [h₂, sum_sub_distrib]
    refine (abs_sub _ _).trans ?_
    have h₃ := abs_leading_le hc hW hM hρ hX (G := fun k => G (some k)) (fun k => hGp _) fun k => hs _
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
    smallBallPair W p (joinedLinearBallAverage τ (c k n * q.ballComponent k (G n)))
  have hT₀ (n : Frame) : |T none n| ≤ B := hzero (hc.periodic _ _) (hc.support _ _) (hc.bound _ _) n
  have hT₁ (k : Fields) : T (some k) none = 0 := by
    change smallBallPair W p (joinedLinearBallAverage τ (c (some k) none * _)) = 0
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
    have hs₁ : SmallBallSupport (R + |τ|) (joinedLinearBallAverage τ
        (q.ballField k (c (some k) (some n) * G (some n))) : Cell → ℝ) := fun z hz =>
      joinedLinearBallAverage_eq_zero τ (q.ballField_support k (hcs.mul_right _)) z hz
    have hs₂ : SmallBallSupport (R + |τ|) (((-1 : ℝ) • joinedLinearBallAverage τ
        (q.ballField k (c (some k) (some n)) * G (some n)) : Ball) : Cell → ℝ) := fun z hz => by
      change (-1 : ℝ) * _ = 0
      rw [joinedLinearBallAverage_eq_zero τ (hds.mul_right _) z hz, mul_zero]
    have h₃ : T (some k) (some n) = smallBallPair W p (joinedLinearBallAverage τ
        (q.ballField k (c (some k) (some n) * G (some n)))) - smallBallPair W p
          (joinedLinearBallAverage τ (q.ballField k (c (some k) (some n)) * G (some n))) := by
      change smallBallPair W p (joinedLinearBallAverage τ _) = _
      rw [h₂, map_add, map_smul, smallBallPair_add_right hW.continuous p hs₁ hs₂,
        smallBallPair_smul_right]
      ring
    have h₄ := (h₁ q hW hM hρ (htrade (hc.periodic _ _) hcs (hc.bound _ _) (some n)) hτ hτ₁ k).trans hB₂
    have h₅ := hzero (q.ballField_periodic k (hc.periodic (some k) (some n))) hds (hc.deriv k _ _)
      (some n)
    rw [h₃]
    refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_sub _ _).trans (add_le_add h₄ h₅) |>.trans_eq
      (two_mul B).symm)
    change _ - _ + smallBallPair W _ _ = _
    ring
  -- the sum of the terms
  have hsum : smallBallPair W p (joinedLinearBallAverage τ (q.smallBallOperator c F)) =
      ∑ k, ∑ n, T k n := by
    have hsupp (k n : Frame) : SmallBallSupport (R + |τ|)
        (joinedLinearBallAverage τ (c k n * q.ballComponent k (G n)) : Cell → ℝ) := fun z hz =>
      joinedLinearBallAverage_eq_zero τ ((hc.support k n).mul_right _) z hz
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

end JoinedParams

end NLW
