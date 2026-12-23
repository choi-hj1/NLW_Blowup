module

public import NLW.Radial.JoinedLinearOrderCenter
public import NLW.Radial.JoinedLinearOrderSource
public import NLW.Radial.SmallProductBoundBall

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The energy in centered charts and the norm of a joined field

Section 5.1. The energy of order `m` of a field on the ball, computed in the charts centered at the
points of integration, is at most a constant times the square of the ball part of the norm `𝒳_m`.
The square integral of the frame words of order at most `n` of a function is at most a constant
times the square integral of its derivatives of order at most `n` in the centered charts. The
constants depend only on the orders.
-/

public section

open Finset MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- A square integral over the ball is monotone in the integrand. -/
private theorem smallBallSq_mono {w : Space → ℝ} {R : ℝ} {F G : (ℝ × ℝ) → Space → ℝ≥0∞}
    (h : ∀ Θ x, F Θ x ≤ G Θ x) : smallBallSq w R F ≤ smallBallSq w R G :=
  lintegral_mono fun x => mul_le_mul_right (lintegral_mono fun Θ => h Θ x) _

private theorem smallBallSq_const {w : Space → ℝ} {R C : ℝ} (F : (ℝ × ℝ) → Space → ℝ≥0∞) :
    smallBallSq w R (fun Θ x => ENNReal.ofReal C * F Θ x) = ENNReal.ofReal C * smallBallSq w R F := by
  unfold smallBallSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm]

variable (q : JoinedParams) (i : Option UnitSphere)

private theorem smallBallSq_sum {A : Type*} [Fintype A] (v : A → Ball) :
    smallBallSq (q.ballWeight i) q.xiCut
        (fun Θ x => ∑ a, ENNReal.ofReal ((v a : Cell → ℝ) (Θ, x) ^ 2)) =
      ENNReal.ofReal (∑ a, q.orderBall i (v a) ^ 2) := by
  have hm (a : A) : Measurable fun y : Cell => ENNReal.ofReal ((v a : Cell → ℝ) y ^ 2) :=
    ((joinedSmoothAlgebra_contDiff (v a)).continuous.pow 2).measurable.ennreal_ofReal
  have hw : Measurable fun x : Space => ENNReal.ofReal (q.ballWeight i x) :=
    (q.measurable_ballWeight i).ennreal_ofReal
  have hs (a : A) (x : Space) : Measurable fun Θ : ℝ × ℝ => ENNReal.ofReal ((v a : Cell → ℝ) (Θ, x) ^ 2) :=
    (hm a).comp measurable_prodMk_right
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  simp only [q.ofReal_orderBall_sq]
  unfold smallBallSq
  have hm' (a : A) : Measurable fun x : Space => ENNReal.ofReal (q.ballWeight i x) *
      ∫⁻ Θ, ENNReal.ofReal ((v a : Cell → ℝ) (Θ, x) ^ 2) ∂smallTorusMeasure :=
    hw.mul ((hm a).lintegral_prod_left')
  refine Eq.trans ?_ (lintegral_finsetSum _ fun a _ => hm' a)
  refine lintegral_congr fun x => ?_
  rw [lintegral_finsetSum _ fun a _ => hs a x, Finset.mul_sum]

/-- Section 5.1. The energy of order `m` of a field on `{κ ≥ K}`, in the charts centered at the
points of integration and with the two torus derivatives, is at most a constant, which depends only
on `m`, times the square of the ball part of the norm `𝒳_m`. -/
theorem exists_smallBallEnergy_le (m : ℕ) : ∃ C ≥ (1 : ℝ), ∀ (q : JoinedParams)
    (i : Option UnitSphere) (f : Ball), smallBallEnergy smallCoordinates q.Ω (q.ballWeight i) q.xiCut m f ≤
      ENNReal.ofReal ((C * q.orderBallNorm i m f) ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_centerFrameJet_le_words (Fin 2) m
  set N : ℝ := 1 + Fintype.card (JoinedLinearBallIndex m) with hN
  have hN₁ : 1 ≤ N := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  refine ⟨C * N, one_le_mul_of_one_le_of_one_le hC hN₁, fun q i f => ?_⟩
  let v (a : JoinedLinearBallIndex m) : Ball := a.1.map joinedLinearBallLetter (q.ballComponent a.2 f)
  -- the words at a point
  have hword (y : Cell) (k : Option (Option (Fin 3))) (b : List Letters) (hb : b.length ≤ m) :
      |(ballFieldWord (ballFrameLetter smallCoordinates) b (q.ballComponent k f) : Cell → ℝ) y| ≤
        ∑ a, |(v a : Cell → ℝ) y| := by
    have h₁ := Finset.single_le_sum (f := fun a => |(v a : Cell → ℝ) y|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ ((⟨⟨b.length, Nat.lt_succ_of_le hb⟩, b.get⟩, k) : JoinedLinearBallIndex m))
    change |(derivationWord joinedLinearBallLetter (List.ofFn b.get) (q.ballComponent k f) :
      Cell → ℝ) y| ≤ _ at h₁
    rw [List.ofFn_get] at h₁
    refine le_trans (le_of_eq ?_) h₁
    rw [ballFieldWord_eq_derivationWord, show ballFrameLetter smallCoordinates = joinedLinearBallLetter
      from ballFrameLetter_ballCoordinate]
  have hpoint (y : Cell) : smallCenterFrameJet smallCoordinates q.Ω m f y ≤ C * ∑ a, |(v a : Cell → ℝ) y| := by
    refine h smallCoordinates q.Ω f y (hword y none) (fun b hb => ?_) fun l => hword y (some (some l))
    have h₁ : smallTorusField q.Ω f = q.ε • ballTimeField q.ε q.Ω f := by
      have h₂ : ballTimeField q.ε q.Ω f = q.ε⁻¹ • smallTorusField q.Ω f := by
        refine Subtype.ext <| funext fun z => ?_
        change (ballTimeField q.ε q.Ω f : Cell → ℝ) z = q.ε⁻¹ * (smallTorusField q.Ω f : Cell → ℝ) z
        rw [smallTorusField_apply]
        change fderiv ℝ (f : Cell → ℝ) z ((q.ε⁻¹ • q.Ω, 0) + 0) = _
        rw [add_zero, show ((q.ε⁻¹ • q.Ω, 0) : Cell) = q.ε⁻¹ • (q.Ω, 0) from
          Prod.ext rfl (smul_zero _).symm, map_smul, smul_eq_mul]
      rw [h₂, smul_smul, mul_inv_cancel₀ q.eps_pos.ne', one_smul]
    rw [h₁, map_smul]
    change |q.ε * _| ≤ _
    rw [abs_mul, abs_of_pos q.eps_pos]
    exact (mul_le_of_le_one_left (abs_nonneg _) q.eps_lt_one.le).trans (hword y (some none) b hb)
  have hsq (y : Cell) : ENNReal.ofReal (smallCenterFrameJet smallCoordinates q.Ω m f y ^ 2) ≤
      ENNReal.ofReal (C ^ 2 * N) * ∑ a, ENNReal.ofReal ((v a : Cell → ℝ) y ^ 2) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ : (∑ a, |(v a : Cell → ℝ) y|) ^ 2 ≤ N * ∑ a, (v a : Cell → ℝ) y ^ 2 := by
      have h₂ := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (JoinedLinearBallIndex m))
        (fun _ => (1 : ℝ)) fun a => |(v a : Cell → ℝ) y|
      simp only [sq_abs, one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one] at h₂
      refine h₂.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      exact le_add_of_nonneg_left zero_le_one
    have h₃ := pow_le_pow_left₀ (smallCenterFrameJet_nonneg _ _ _ _ _) (hpoint y) 2
    rw [mul_pow] at h₃
    refine h₃.trans ((mul_le_mul_of_nonneg_left h₁ (sq_nonneg C)).trans_eq ?_)
    ring
  rw [smallBallEnergy_eq]
  refine (smallBallSq_mono fun Θ x => hsq (Θ, x)).trans ?_
  rw [smallBallSq_const, smallBallSq_sum q i v]
  -- the sum of the squares of the slots
  have hsum : ENNReal.ofReal (∑ a, q.orderBall i (v a) ^ 2) =
      ENNReal.ofReal (q.orderBallNorm i m f ^ 2) := by
    have h₁ := q.sum_fieldSlots_sq i m f
    have h₂ (u : Ball) : ‖joinedSmoothToLp (q.ballMeasure_memLp i) u‖ₑ ^ 2 =
        ENNReal.ofReal (q.orderBall i u ^ 2) := by
      rw [ENNReal.ofReal_pow (apply_nonneg _ _), ← ofReal_norm]
      rfl
    simp only [h₂] at h₁
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _] at h₁
    rw [JoinedParams.orderBallNorm, Real.sq_sqrt ENNReal.toReal_nonneg, ← h₁,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [hsum, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₁ : C ^ 2 * N ≤ (C * N) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hN₁ two_ne_zero) (sq_nonneg C)
  refine (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)).trans_eq ?_
  ring

/-- Section 5.1. The square integral on `{κ ≥ K}` of the words of length at most `n` in the torus
derivatives and the frame of a function is at most a constant, which depends only on `n`, times the
square integral of its derivatives of order at most `n` in the centered charts. -/
theorem exists_ballFrameIntegral_le_center (n : ℕ) : ∃ C ≥ (1 : ℝ), ∀ (q : JoinedParams)
    (i : Option UnitSphere) (u : Ball),
      ballFrameIntegral ballTorusMeasure (q.ballWeight i) q.xiCut ballCoordinate n u ≤
        ENNReal.ofReal C * smallBallSq (q.ballWeight i) q.xiCut
          fun Θ x => smallJetSq smallCoordinates n (smallChart x u) (Θ, 0) := by
  obtain ⟨C, hC, h⟩ := exists_word_le_centerJet (Fin 2) n
  set N : ℝ := 1 + Fintype.card (JoinedLinearWord Letters n) with hN
  have hN₁ : 1 ≤ N := le_add_of_nonneg_right (Nat.cast_nonneg _)
  refine ⟨N * C ^ 2, one_le_mul_of_one_le_of_one_le hN₁ (one_le_pow₀ hC), fun q i u => ?_⟩
  rw [← q.sum_sourceSlots_sq i n u]
  set X := smallBallSq (q.ballWeight i) q.xiCut
    fun Θ x => smallJetSq smallCoordinates n (smallChart x u) (Θ, 0)
  have hone (w : JoinedLinearWord Letters n) :
      ‖joinedSmoothToLp (q.ballMeasure_memLp i) (w.map joinedLinearBallLetter u)‖ₑ ^ 2 ≤
        ENNReal.ofReal (C ^ 2) * X := by
    have h₂ (u : Ball) : ‖joinedSmoothToLp (q.ballMeasure_memLp i) u‖ₑ ^ 2 =
        ENNReal.ofReal (q.orderBall i u ^ 2) := by
      rw [ENNReal.ofReal_pow (apply_nonneg _ _), ← ofReal_norm]
      rfl
    rw [h₂, q.ofReal_orderBall_sq, ← smallBallSq_const]
    refine smallBallSq_mono fun Θ x => ?_
    rw [smallJetSq, ← ENNReal.ofReal_mul (sq_nonneg C), ← mul_pow]
    refine ENNReal.ofReal_le_ofReal (sq_le_sq' ?_ ?_) <;>
    · have h₃ := h smallCoordinates u (Θ, x) (List.ofFn w.2)
        (by rw [List.length_ofFn]; exact Nat.lt_succ_iff.1 w.1.2)
      rw [ballFieldWord_eq_derivationWord, show ballFrameLetter smallCoordinates =
        joinedLinearBallLetter from ballFrameLetter_ballCoordinate] at h₃
      first
      | exact (abs_le.1 h₃).1
      | exact (abs_le.1 h₃).2
  refine (Finset.sum_le_card_nsmul _ _ _ fun w _ => hone w).trans ?_
  rw [Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (zero_le_one.trans hN₁), mul_assoc]
  refine mul_le_mul_left ?_ _
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)

end NLW
