module

public import NLW.Radial.JoinedLinearOrderRecover

import all NLW.Radial.BallEllipticJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The norms of fields and sources in the estimate of order `m`

Proposition 5.8, step 2 of the proof. The ball part of the norm `𝒳_m` is the square root of the
square integral of the frame words. For `J / ε ≥ 1` the norm `𝒳_m` is at most a constant times the
sum of the ordered outer norm and of this ball part. The norm `ℋ_m` (`𝒴_n` in the paper) bounds the
ordered outer derivatives of the source and its frame words on the ball of order at most `m`. Under
`JoinedLinearOrderRange` it also bounds, up to a constant, the tangential words on the ball. The
constants depend only on `m`. -/

public section

open Finset MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

namespace JoinedParams

variable (q : JoinedParams) (i : Option UnitSphere)

/-- The ball part of the norm `𝒳_m`: the square root of the sum of the squares of its slots. -/
@[expose] noncomputable def orderBallNorm (m : ℕ) (f : Ball) : ℝ :=
  √(ballFieldIntegral ballTorusMeasure (q.ballWeight i) q.xiCut ballCoordinate
    (ballTimeField q.ε q.Ω) m f).toReal

theorem orderBallNorm_nonneg (m : ℕ) (f : Ball) : 0 ≤ q.orderBallNorm i m f := Real.sqrt_nonneg _

theorem orderBallNorm_le {m : ℕ} {f : Ball} {X : ℝ} (hX : 0 ≤ X)
    (h : ballFieldIntegral ballTorusMeasure (q.ballWeight i) q.xiCut ballCoordinate
      (ballTimeField q.ε q.Ω) m f ≤ ENNReal.ofReal (X ^ 2)) : q.orderBallNorm i m f ≤ X :=
  Real.sqrt_le_iff.mpr ⟨hX, ENNReal.toReal_le_of_le_ofReal (sq_nonneg X) h⟩

private theorem enorm_slot (v : Ball) : ‖joinedSmoothToLp (q.ballMeasure_memLp i) v‖ₑ ^ 2 =
    ENNReal.ofReal (q.orderBall i v ^ 2) := by
  rw [ENNReal.ofReal_pow (apply_nonneg _ _), ← ofReal_norm]
  rfl

/-- One slot of a field on the ball is at most the ball part of the norm. -/
theorem slot_le_orderBallNorm (m : ℕ) (f : Ball) (a : JoinedLinearBallIndex m) :
    q.orderBall i (a.1.map joinedLinearBallLetter (q.ballComponent a.2 f)) ≤ q.orderBallNorm i m f := by
  have hsum := q.sum_fieldSlots_sq i m f
  simp only [q.enorm_slot i] at hsum
  have hfin : ballFieldIntegral ballTorusMeasure (q.ballWeight i) q.xiCut ballCoordinate
      (ballTimeField q.ε q.Ω) m f ≠ ⊤ := by
    rw [← hsum]
    exact ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top
  refine Real.le_sqrt_of_sq_le ((ENNReal.ofReal_le_iff_le_toReal hfin).1 ?_)
  rw [← hsum]
  exact Finset.single_le_sum (f := fun a : JoinedLinearBallIndex m => ENNReal.ofReal
    (q.orderBall i (a.1.map joinedLinearBallLetter (q.ballComponent a.2 f)) ^ 2))
      (fun _ _ => zero_le) (Finset.mem_univ a)

/-- The norm `𝒳_m` of a smooth joined field, for `J / ε ≥ 1`, is at most a constant depending only
on `m` times the sum of the ordered outer norm and of the ball part. -/
theorem _root_.NLW.exists_fieldNorm_le (m : ℕ) : ∃ C ≥ (1 : ℝ), ∀ (q : JoinedParams), 1 ≤ q.S →
    ∀ (i₀ i : Option UnitSphere) (z : q.fieldSpace), q.fieldNorm i (q.fieldJet m i₀ z) ≤
      C * ((q.calculus 0 0).orderNorm (q.orderOuter i) m (z : Ball × Smooth).2 +
        q.orderBallNorm i m (z : Ball × Smooth).1) := by
  obtain ⟨C, hC, h⟩ := exists_outer_norm_le m
  refine ⟨C + Fintype.card (JoinedLinearBallIndex m), hC.trans (le_add_of_nonneg_right (by positivity)),
    fun q hS i₀ i z => ?_⟩
  rw [q.fieldNorm_eq]
  set X := (q.calculus 0 0).orderNorm (q.orderOuter i) m (z : Ball × Smooth).2
  set Y := q.orderBallNorm i m (z : Ball × Smooth).1
  have hX : 0 ≤ X := JoinedOuterCalculus.orderNorm_nonneg _ _ _ _
  have hY : 0 ≤ Y := q.orderBallNorm_nonneg i m _
  have h₁ := h q hS (q.orderOuter i) (z : Ball × Smooth).2
  have h₂ : ∑ a : JoinedLinearBallIndex m, q.orderBall i (a.1.map joinedLinearBallLetter
      (q.ballComponent a.2 (z : Ball × Smooth).1)) ≤ Fintype.card (JoinedLinearBallIndex m) * Y := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun a _ => q.slot_le_orderBallNorm i m _ a).trans_eq ?_
    rw [Finset.card_univ, nsmul_eq_mul]
  have h₃ : 0 ≤ C * Y := mul_nonneg (zero_le_one.trans hC) hY
  have h₄ : 0 ≤ (Fintype.card (JoinedLinearBallIndex m) : ℝ) * X := by positivity
  linarith only [h₁, h₂, h₃, h₄, show (C + Fintype.card (JoinedLinearBallIndex m) : ℝ) * (X + Y) =
    C * X + C * Y + (Fintype.card (JoinedLinearBallIndex m) * X +
      Fintype.card (JoinedLinearBallIndex m) * Y) by ring]

/-- The frame words of a source on the ball, of order `n ≤ m`, are bounded by the norm `ℋ_m`. -/
theorem ballFrameIntegral_le_sourceNorm {n m : ℕ} (hn : n ≤ m) (i₀ : Option UnitSphere)
    (h : Ball × Smooth) : ballFrameIntegral ballTorusMeasure (q.ballWeight i) q.xiCut ballCoordinate
      n h.1 ≤ ENNReal.ofReal (q.sourceNorm i (q.sourceJet m i₀ h) ^ 2) := by
  have h₁ : ballFrameIntegral ballTorusMeasure (q.ballWeight i) q.xiCut ballCoordinate n h.1 ≤
      ballFrameIntegral ballTorusMeasure (q.ballWeight i) q.xiCut ballCoordinate m h.1 :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  refine h₁.trans ?_
  rw [← q.sum_sourceSlots_sq i m h.1]
  simp only [q.enorm_slot i]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₂ : ∑ w : JoinedLinearWord Letters m, q.orderBall i (w.map joinedLinearBallLetter h.1) ^ 2 ≤
      (∑ w : JoinedLinearWord Letters m, q.orderBall i (w.map joinedLinearBallLetter h.1)) ^ 2 := by
    rw [sq (∑ w : JoinedLinearWord Letters m, _), Finset.sum_mul]
    refine Finset.sum_le_sum fun w hw => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun w : JoinedLinearWord Letters m => q.orderBall i (w.map joinedLinearBallLetter h.1))
        (fun _ _ => apply_nonneg _ _) hw) (apply_nonneg _ _)
  refine h₂.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => apply_nonneg _ _) ?_ 2)
  rw [q.sourceNorm_eq]
  exact le_add_of_nonneg_right (smallJet_nonneg _ _ _ _)

/-- The derivatives of a source on the outer interval, of order `n ≤ m`, are bounded by `ℋ_m`. -/
theorem smallJet_le_sourceNorm {n m : ℕ} (hn : n ≤ m) (i₀ : Option UnitSphere) (h : Ball × Smooth) :
    smallJet (q.orderOuter i) (joinedLinearOrderLetter q.S) n h.2 ≤
      q.sourceNorm i (q.sourceJet m i₀ h) := by
  rw [q.sourceNorm_eq]
  exact (smallJet_mono _ _ hn _).trans
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => apply_nonneg _ _))

/-- The tangential words of a source on the ball are bounded by `ℋ_m`. -/
theorem _root_.NLW.exists_tangential_le_sourceNorm (m : ℕ) : ∃ C ≥ (1 : ℝ), ∀ (q : JoinedParams),
    JoinedLinearOrderRange q → ∀ (i₀ i : Option UnitSphere) (h : Ball × Smooth) (b : List Letters),
      b.length ≤ m → q.orderBall i (ballFieldWord (joinedBallLetter q.S) b h.1) ≤
        C * q.sourceNorm i (q.sourceJet m i₀ h) := by
  obtain ⟨C, hC, hs⟩ := exists_ballSourceIntegral_le (Fin 2) m
  refine ⟨C, hC, fun q hq i₀ i h b hb => ?_⟩
  have h₀ : 0 ≤ C := zero_le_one.trans hC
  have hN := q.sourceNorm_nonneg m i₀ i h
  have h₁ := hs (σ := ballTorusMeasure) (q.measurable_ballWeight i) hq.one_le_S
    (hq.sinh_radialXi_le q.one_le_K) ballCoordinate h.1
  rw [smallBallLetter_ballCoordinate] at h₁
  have h₂ : ballJetIntegral ballTorusMeasure (q.ballWeight i) q.xiCut 0
      (ballFieldWord (joinedBallLetter q.S) b h.1) ≤
        ballSourceIntegral ballTorusMeasure (q.ballWeight i) q.xiCut (joinedBallLetter q.S) (m + 1) h.1 := by
    have h₃ := Finset.single_le_sum (f := fun c : Fin b.length → Letters =>
      ballJetIntegral ballTorusMeasure (q.ballWeight i) q.xiCut (m + 1 - 1 - b.length)
        (ballFieldWord (joinedBallLetter q.S) (List.ofFn c) h.1)) (fun _ _ => zero_le)
          (Finset.mem_univ b.get)
    rw [List.ofFn_get] at h₃
    refine ((ballJetIntegral_mono (Nat.zero_le _) le_rfl _).trans h₃).trans ?_
    exact Finset.single_le_sum (f := fun k => ballWordSum (joinedBallLetter q.S)
      (ballJetIntegral ballTorusMeasure (q.ballWeight i) q.xiCut (m + 1 - 1 - k)) k h.1)
        (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hb))
  have h₄ := (h₂.trans h₁).trans (mul_le_mul_right (q.ballFrameIntegral_le_sourceNorm i le_rfl i₀ h) _)
  rw [q.ballJetIntegral_eq_orderBall, ← ENNReal.ofReal_mul h₀,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg h₀ (sq_nonneg _))] at h₄
  refine (sq_le_sq₀ (apply_nonneg _ _) (mul_nonneg h₀ hN)).1 (h₄.trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ hC two_ne_zero) (sq_nonneg _)

/-- An ordered derivative of a source on the outer interval is bounded by `ℋ_m`. -/
theorem ordered_le_sourceNorm {n m : ℕ} {b : List Letters} (hb : n + b.length ≤ m)
    (i₀ : Option UnitSphere) (h : Ball × Smooth) :
    q.orderOuter i (derivationPower joinedSmoothRadial n (derivationWord (joinedSmoothLetter q.S) b h.2)) ≤
      q.sourceNorm i (q.sourceJet m i₀ h) := by
  refine le_trans ?_ (q.smallJet_le_sourceNorm i le_rfl i₀ h)
  have h₁ (n : ℕ) : derivationWord (joinedLinearOrderLetter q.S)
      (List.replicate n none ++ b.map some) h.2 =
        derivationPower joinedSmoothRadial n (derivationWord (joinedSmoothLetter q.S) b h.2) := by
    induction n with
    | zero =>
      rw [List.replicate_zero, List.nil_append]
      induction b with
      | nil => rfl
      | cons j b ih => exact congrArg (joinedSmoothLetter q.S j) (ih (by
          rw [List.length_cons] at hb
          omega))
    | succ n ih => exact congrArg joinedSmoothRadial ih
  rw [← h₁ n]
  exact word_le_smallJet _ _ _ (by simpa using hb) _

end JoinedParams

end NLW
