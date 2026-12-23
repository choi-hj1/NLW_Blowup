module

public import NLW.Radial.JoinedLinearOrderSource
public import NLW.Radial.JoinedLinearDefsLanding

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The recovery of all derivatives on the ball for a joined field

Proposition 5.8, (5.44), on the ball. For a smooth joined field `(f, F)` and the regularized joined
operator the elliptic estimate is applied to `f` with the source of the operator minus the small
perturbation. The ball part of the norm `𝒳_m` is bounded, with a polynomial loss, by the energies of
the tangential words, by the ordered outer norm, by the norm `𝒴_m` of the source and by the
derivatives of order at most `m - 1` of the small perturbation in the two representations. The
bounds of the perturbation are hypotheses. The structure `JoinedLinearOrderPerturbation`, defined
here, records the bounds used by the later estimates.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

namespace JoinedParams

variable (q : JoinedParams)

/-- The small perturbation of the outer equation: the averaged operator near and below the interface
and the outer representation of the averaged operator inside the ball. -/
@[expose] noncomputable def orderOuterPerturbation (E : JoinedSmallOperator) (τ : ℝ)
    (z : Ball × Smooth) : Smooth :=
  q.sourceTransition (q.averagedBall E τ z.1) + q.averagedOuter E τ z.2

/-- The small perturbation of the ball equation. -/
@[expose] noncomputable def orderBallPerturbation (E : JoinedSmallOperator) (τ : ℝ)
    (z : Ball × Smooth) : Ball :=
  q.averagedBall E τ z.1 + q.sourceToBall (q.averagedOuter E τ z.2)

/-- The cutoff `θ` of (5.42) as a function of the outer variables. -/
@[expose] noncomputable def orderTheta : Smooth :=
  joinedSmoothRadialFunction (joinedOuterTheta q.ε) (contDiff_joinedOuterTheta q.ε)

/-- The commuted pair of (5.42): `(Y^b f, Y^b F)` for `l = 0` and `(0, θ^l ∂_x^l Y^b F)` for `l >
0`. -/
@[expose] noncomputable def orderPair (z : Ball × Smooth) (l : ℕ) (b : List Letters) : Ball × Smooth :=
  (if l = 0 then ballFieldWord (joinedBallLetter q.S) b z.1 else 0,
    q.orderTheta ^ l * derivationPower joinedSmoothRadial l (derivationWord (joinedSmoothLetter q.S) b z.2))

theorem orderBallPerturbation_transition (E : JoinedSmallOperator) (τ : ℝ) (z : Ball × Smooth) :
    ∀ w ∈ joinedLinearOrderLocus q.overlap, (q.orderOuterPerturbation E τ z : Outer → ℝ) w =
      (q.sourceTransition (q.orderBallPerturbation E τ z) : Outer → ℝ) w := by
  intro w hw
  have h := q.sourceTransition_sourceToBall (q.averagedOuter E τ z.2) hw.1 hw.2
  rw [orderBallPerturbation, map_add]
  change _ + _ = _ + (q.sourceTransition (q.sourceToBall (q.averagedOuter E τ z.2)) : Outer → ℝ) w
  rw [h]

end JoinedParams

/-- The estimate (5.43) of the products: the small perturbation of a pair `z` at order `m`, in the
measure of the center `i`, is assumed to cost at most `R`. The fields are the ordered outer
derivatives and the frame words on the ball, both of order at most `m - 1`, of the perturbation, and
its commutators with the commuted fields of (5.42) of total order at most `m` on the outer interval
and on the ball. -/
structure JoinedLinearOrderPerturbation (q : JoinedParams) (E : JoinedSmallOperator) (τ : ℝ) (m : ℕ)
    (i : Option UnitSphere) (z : Ball × Smooth) (R : ℝ) : Prop where
  outer : ∀ (n : ℕ) (b : List Letters), n + b.length + 1 ≤ m →
    q.orderOuter i (derivationPower joinedSmoothRadial n (derivationWord (joinedSmoothLetter q.S) b
      (q.orderOuterPerturbation E τ z))) ≤ R
  outer_comm : ∀ (l : ℕ) (b : List Letters), l + b.length ≤ m →
    q.orderOuter i (q.orderTheta ^ l * derivationPower joinedSmoothRadial l
      (derivationWord (joinedSmoothLetter q.S) b (q.orderOuterPerturbation E τ z)) -
        q.orderOuterPerturbation E τ (q.orderPair z l b)) ≤ R
  ball : ballFrameIntegral ballTorusMeasure (q.ballWeight i) q.xiCut ballCoordinate (m - 1)
    (q.orderBallPerturbation E τ z) ≤ ENNReal.ofReal (R ^ 2)
  ball_comm : ∀ (l : ℕ) (b : List Letters), l + b.length ≤ m →
    q.orderBall i ((if l = 0 then ballFieldWord (joinedBallLetter q.S) b
      (q.orderBallPerturbation E τ z) else 0) -
        q.orderBallPerturbation E τ (q.orderPair z l b)) ≤ R

/-- The derivatives of order at most `n` in all the outer fields from the ordered ones. -/
theorem exists_orderJet_le_ordered (n : ℕ) : ∃ C ≥ (1 : ℝ), ∀ (S : ℝ) (N : Seminorm ℝ Smooth)
    (u : Smooth) {R : ℝ}, 0 ≤ R → (∀ (k : ℕ) (b : List Letters), k + b.length ≤ n →
      N (derivationPower joinedSmoothRadial k (derivationWord (joinedSmoothLetter S) b u)) ≤ R) →
      smallJet N (joinedLinearOrderLetter S) n u ≤ C * R := by
  refine ⟨1 + Fintype.card (JoinedLinearWord (Option Letters) n),
    le_add_of_nonneg_right (Nat.cast_nonneg _), fun S N u R hR h => ?_⟩
  rw [smallJet_eq_sum_words]
  refine (Finset.sum_le_card_nsmul _ _ R fun w _ => ?_).trans ?_
  · obtain ⟨k, b, hk, hw⟩ := joinedLinearOrder_word_eq (S := S) (List.ofFn w.2)
    rw [List.length_ofFn] at hk
    change N (derivationWord _ (List.ofFn w.2) u) ≤ R
    rw [hw]
    exact h k b (hk.trans_le (Nat.lt_succ_iff.1 w.1.2))
  · rw [Finset.card_univ, nsmul_eq_mul]
    linarith only [hR, show (1 + Fintype.card (JoinedLinearWord (Option Letters) n) : ℝ) * R =
      R + Fintype.card (JoinedLinearWord (Option Letters) n) * R by ring]

/-- Proposition 5.8, (5.44), on the ball. Let `1 ≤ m`. There is an exponent `c`, depending only on
`m`, such that for all small `ε`, every odd exponent rounding the exponent parameter, all parameters
with `|Ω₁| + |Ω₂| ≤ Ω₀`, every center `i`, every periodic large coefficient `P₁` which vanishes for
`κ > K / 2`, every periodic small operator `E`, every width `|τ| ≤ 1` and every smooth joined field
`z = (f, F)` the following holds. Let `𝓔 ≥ 0` bound the components `f, D_a f, E_i f` (`D_a` is the
derivative in the slow time) of the tangential words of length at most `m` on the ball, and let `R ≥
0` bound the ordered outer derivatives and the frame words on the ball, of order at most `m - 1`, of
the small perturbation. Then the ball part of `𝒳_m` is at most `ε ^ (-c)` times the sum of `𝓔`, of
the ordered outer norm of `F`, of the norm `𝒴_m` of the regularized operator applied to `z`, and of
`R`. -/
theorem exists_eventually_ball_directions {m : ℕ} (hm : 1 ≤ m) : ∃ c : ℕ, ∀ {ℓ : ℝ}, 0 < ℓ →
    ∀ Ω₀ : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ pexp : ℕ, Odd pexp →
      |(pexp : ℝ) - oddExponentParameter ℓ ε| ≤ 1 → ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ →
      q.α = 2 / ((pexp : ℝ) - 1) → |q.Ω.1| + |q.Ω.2| ≤ Ω₀ → ∀ (i₀ i : Option UnitSphere) {P₁ : Smooth},
      P₁ ∈ smallPeriodic → (∀ w : Outer, 1 / 2 * q.K < 1 + q.ε * w.1 → (P₁ : Outer → ℝ) w = 0) →
      ∀ {E : JoinedSmallOperator}, E.OuterForall (· ∈ smallPeriodic) →
        E.BallForall (· ∈ joinedLinearBallPeriodic) → ∀ {τ : ℝ}, |τ| ≤ 1 → ∀ z : q.fieldSpace,
        ∀ {𝓔 R : ℝ}, 0 ≤ 𝓔 → 0 ≤ R →
        (∀ b : List Letters, b.length ≤ m → ∀ a, q.orderBall i (q.ballComponent a
          (ballFieldWord (joinedBallLetter q.S) b (z : Ball × Smooth).1)) ≤ 𝓔) →
        (∀ (n : ℕ) (b : List Letters), n + b.length + 1 ≤ m →
          q.orderOuter i (derivationPower joinedSmoothRadial n (derivationWord (joinedSmoothLetter q.S) b
            (q.orderOuterPerturbation E τ z))) ≤ R) →
        ballFrameIntegral ballTorusMeasure (q.ballWeight i) q.xiCut ballCoordinate (m - 1)
          (q.orderBallPerturbation E τ z) ≤ ENNReal.ofReal (R ^ 2) →
        q.orderBallNorm i m (z : Ball × Smooth).1 ≤ q.ε⁻¹ ^ c *
          (𝓔 + (q.calculus 0 0).orderNorm (q.orderOuter i) m (z : Ball × Smooth).2 +
            q.sourceNorm i (q.sourceJet m i₀ (q.smoothOperator P₁ E τ 0 z)) + R) := by
  obtain ⟨c, hc⟩ := exists_eventually_order_elliptic m
  obtain ⟨C, hC, hw⟩ := exists_orderJet_le_ordered (m - 1)
  refine ⟨c + 1, fun {ℓ} hℓ Ω₀ => ?_⟩
  filter_upwards [hc hℓ Ω₀, eventually_joinedLinearOrderRange hℓ,
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually_ge_atTop C] with ε hε hrange hCε
  rintro pexp hodd hp q rfl hqℓ hα hΩ i₀ i P₁ hP₁ hP₁' E hE hE' τ hτ z 𝓔 R h𝓔 hR hball hout hfr
  have hq := hrange pexp hodd hp q rfl hqℓ hα
  have ht₁ := hq.one_le_inv
  have ht₀ : 0 ≤ q.ε⁻¹ := zero_le_one.trans ht₁
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  set h := q.smoothOperator P₁ E τ 0 z with hh
  have hτ' : q.ε * |τ| ≤ 2 / 5 * q.K := by
    have h₁ := mul_le_mul q.eps_lt_one.le hτ (abs_nonneg τ) zero_le_one
    have h₂ := hq.four_le_K
    linarith only [h₁, h₂]
  have hsrc := q.smoothOperator_mem_sourceSpace hP₁ hP₁' hE hE' hτ' 0 z
  set X := (q.calculus 0 0).orderNorm (q.orderOuter i) m (z : Ball × Smooth).2
  have hX : 0 ≤ X := JoinedOuterCalculus.orderNorm_nonneg _ _ _ _
  set H := q.sourceNorm i (q.sourceJet m i₀ h)
  have hH : 0 ≤ H := q.sourceNorm_nonneg m i₀ i h
  have hpert : q.orderBallPerturbation E τ z ∈ joinedLinearBallPeriodic :=
    add_mem (q.averagedBall_periodic hE' τ z.2.1)
      (q.sourceToBall_periodic (q.averagedOuter_periodic hE τ z.2.2.1))
  have heq : q.ballOperator (z : Ball × Smooth).1 = h.1 - q.orderBallPerturbation E τ z := by
    rw [hh, q.smoothOperator_fst, JoinedParams.orderBallPerturbation, add_assoc, add_sub_cancel_right]
  -- the components of the outer tangential words are terms of the ordered norm
  have houter (b : List Letters) (hb : b.length ≤ m) : ∑ k, q.orderOuter i (q.outerComponent k
      (derivationWord (joinedSmoothLetter q.S) b (z : Ball × Smooth).2)) ≤ X := by
    set d := q.calculus 0 0
    have hS : ∀ l k, 0 ≤ joinedWordSum (d.orderTerm (q.orderOuter i) (z : Ball × Smooth).2) l k :=
      joinedWordSum_nonneg (d.orderTerm_nonneg _ _)
    have h₁ : ∑ k, q.orderOuter i (q.outerComponent k
        (derivationWord (joinedSmoothLetter q.S) b (z : Ball × Smooth).2)) =
          d.orderTerm (q.orderOuter i) (z : Ball × Smooth).2 0 b := by
      have hD : q.outerComponent (some (some none)) (d.W b (z : Ball × Smooth).2) =
          d.D₀ (d.W b (z : Ball × Smooth).2) :=
        (congrArg (fun T : Smooth →ₗ[ℝ] Smooth => T (d.W b (z : Ball × Smooth).2))
          (q.calculus_frame 0 0 (some none))).symm
      have hrot : ∑ j, |d.rot j| * q.orderOuter i (d.D 0 (d.Y j (d.W b (z : Ball × Smooth).2))) =
          ∑ l : Fin 3, q.orderOuter i (joinedSmoothLetter q.S (Sum.inr l)
            (d.W b (z : Ball × Smooth).2)) := by
        rw [Fintype.sum_sum_type]
        have h₂ (k : Fin 2) : |d.rot (Sum.inl k)| = 0 := abs_zero
        have h₃ (k : Fin 3) : |d.rot (Sum.inr k)| = 1 := abs_one
        simp only [h₂, h₃, zero_mul, one_mul, Finset.sum_const_zero, zero_add]
        rfl
      unfold JoinedOuterCalculus.orderTerm
      rw [hrot, Fintype.sum_option, Fintype.sum_option, Fintype.sum_option]
      change _ + (_ + (q.orderOuter i (q.outerComponent (some (some none))
        (d.W b (z : Ball × Smooth).2)) + _)) = _
      rw [hD, ← add_assoc, ← add_assoc]
      rfl
    rw [h₁]
    have h₂ : d.orderTerm (q.orderOuter i) (z : Ball × Smooth).2 0 b ≤
        joinedWordSum (d.orderTerm (q.orderOuter i) (z : Ball × Smooth).2) 0 b.length := by
      have h₃ := Finset.single_le_sum (f := fun w : Fin b.length → Letters =>
        d.orderTerm (q.orderOuter i) (z : Ball × Smooth).2 0 (List.ofFn w))
          (fun _ _ => d.orderTerm_nonneg _ _ _ _) (Finset.mem_univ b.get)
      rwa [List.ofFn_get] at h₃
    refine h₂.trans ((le_joinedOrderSum hS 0 b.length).trans ?_)
    exact Finset.single_le_sum (f := fun k => joinedOrderSum (joinedWordSum
      (d.orderTerm (q.orderOuter i) (z : Ball × Smooth).2)) k)
        (fun _ _ => joinedOrderSum_nonneg hS _) (Finset.mem_range.2 (by omega))
  have hfF : ∀ w ∈ joinedLinearOrderLocus q.overlap, ((z : Ball × Smooth).2 : Outer → ℝ) w =
      (q.transition (z : Ball × Smooth).1 : Outer → ℝ) w := fun w hw =>
    sub_eq_zero.1 (z.2.2.2.2 w fun h => h hw.1)
  have hmain := hε pexp hodd hp q rfl hqℓ hα hΩ i (A := 𝓔 + X) (X := H) (Y := C * R) z.2.1 hsrc.1 hpert
    hfF (fun w hw => hsrc.2.2 w hw.1 hw.2) (q.orderBallPerturbation_transition E τ z) heq
    (add_nonneg h𝓔 hX) hH (mul_nonneg hC₀ hR)
    (fun b hb a => (hball b hb a).trans (le_add_of_nonneg_right hX))
    (fun b hb => (houter b hb).trans (le_add_of_nonneg_left h𝓔))
    (q.ballFrameIntegral_le_sourceNorm i (Nat.sub_le m 1) i₀ h)
    (q.smallJet_le_sourceNorm i (Nat.sub_le m 1) i₀ h)
    (hfr.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hR (le_mul_of_one_le_left hR hC) 2)))
    (hw q.S (q.orderOuter i) _ hR fun k b hk => hout k b (by omega))
  have hsum : 0 ≤ 𝓔 + X + H + C * R := by positivity
  refine (q.orderBallNorm_le i (mul_nonneg (pow_nonneg ht₀ c) hsum) hmain).trans ?_
  rw [pow_succ, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht₀ c)
  have h₁ : 𝓔 + X + H ≤ q.ε⁻¹ * (𝓔 + X + H) := le_mul_of_one_le_left (by positivity) ht₁
  have h₂ : C * R ≤ q.ε⁻¹ * R := mul_le_mul_of_nonneg_right hCε hR
  linarith only [h₁, h₂, show q.ε⁻¹ * (𝓔 + X + H + R) = q.ε⁻¹ * (𝓔 + X + H) + q.ε⁻¹ * R by ring]

end NLW
