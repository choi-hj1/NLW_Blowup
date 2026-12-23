module

public import NLW.Radial.JoinedLinearDefsOperator
public import NLW.Radial.JoinedLinearDefsTame
import all NLW.Radial.JoinedRegularizationCompact
import all NLW.Radial.JoinedHighOrderCloseModel
import all NLW.Radial.JoinedHighOrderActualFields
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The fields and the operators on the ball in the frame

Section 5.1. The constant fields, the field `Y · ∂_Y`, the rotations and the time derivative are
combinations of the frame `E_i` and of the torus derivatives with smooth coefficients. Hence on a
compact set the derivatives of order at most `k` of these fields applied to `f` are bounded by those
of `f, ∂_τ f, E_i f`. The operator `L_b` and the small operator `E` on the ball are bounded by the
derivatives of order at most `k + 1` of the same components.
-/

public section

open Filter Finset
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

section Identities

/-- A coordinate of the ball. -/
@[expose] noncomputable def joinedLinearCoordinate (i : Fin 3) : Ball :=
  ⟨fun y => y.2 i, mem_joinedSmoothAlgebra
    ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space →L[ℝ] ℝ).contDiff.comp contDiff_snd)⟩

theorem contDiff_joinedLinearEulerCoefficient (i : Fin 3) :
    ContDiff ℝ ∞ fun y : Cell => y.2 i / joinedHyperboloidTime y.2 :=
  ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space →L[ℝ] ℝ).contDiff.comp contDiff_snd).div
    (contDiff_joinedHyperboloidTime.comp contDiff_snd) fun y => (joinedHyperboloidTime_pos y.2).ne'

/-- The coefficient `Y_i / √(1 + |Y|²)`. -/
@[expose] noncomputable def joinedLinearEulerCoefficient (i : Fin 3) : Ball :=
  ⟨fun y => y.2 i / joinedHyperboloidTime y.2,
    mem_joinedSmoothAlgebra (contDiff_joinedLinearEulerCoefficient i)⟩

private theorem expand (L : Cell →L[ℝ] ℝ) (w : Space) :
    L (0, w) = ∑ i, w i * L (0, ballFrame i) := by
  have h : ((0, w) : Cell) = ∑ i, w i • ((0, ballFrame i) : Cell) := by
    have h₁ := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w
    change ∑ i, w i • ballFrame i = w at h₁
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      exact (Finset.sum_eq_zero fun i _ => smul_zero _).symm
    · rw [Prod.snd_sum]
      exact h₁.symm
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]

private theorem constant_apply (e : Space) (f : Ball) (y : Cell) :
    (ballConstantField e f : Cell → ℝ) y = fderiv ℝ (f : Cell → ℝ) y (0, e) := by
  change fderiv ℝ (f : Cell → ℝ) y ((0, e) + 0) = _
  rw [add_zero]

private theorem euler_apply (f : Ball) (y : Cell) : (ballEulerField f : Cell → ℝ) y =
    ∑ i, y.2 i * (ballConstantField (ballFrame i) f : Cell → ℝ) y := by
  simp only [constant_apply]
  rw [← expand]
  change fderiv ℝ (f : Cell → ℝ) y (0 + (0, y.2)) = _
  rw [zero_add]

private theorem frame_apply (i : Fin 3) (f : Ball) (y : Cell) :
    (joinedLinearFrame i f : Cell → ℝ) y = (ballConstantField (ballFrame i) f : Cell → ℝ) y +
      y.2 i / (1 + joinedHyperboloidTime y.2) * (ballEulerField f : Cell → ℝ) y := rfl

/-- The field `Y · ∂_Y` in the constant fields. -/
theorem ballEulerField_eq_constant (f : Ball) : ballEulerField f =
    ∑ i, joinedLinearCoordinate i * ballConstantField (ballFrame i) f :=
  Subtype.ext <| funext fun y => by
    rw [euler_apply]
    simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    rfl

/-- The field `Y · ∂_Y` in the frame. -/
theorem ballEulerField_eq_frame (f : Ball) :
    ballEulerField f = ∑ i, joinedLinearEulerCoefficient i * joinedLinearFrame i f :=
  Subtype.ext <| funext fun y => by
    have hT := joinedHyperboloidTime_pos y.2
    have hsq : joinedHyperboloidTime y.2 ^ 2 = 1 + (y.2 0 ^ 2 + y.2 1 ^ 2 + y.2 2 ^ 2) := by
      rw [joinedHyperboloidTime, Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_three]
    have h : (∑ i, joinedLinearEulerCoefficient i * joinedLinearFrame i f : Ball) = fun y : Cell =>
        ∑ i, y.2 i / joinedHyperboloidTime y.2 * (joinedLinearFrame i f : Cell → ℝ) y := by
      funext y
      simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      rfl
    rw [h]
    simp only [frame_apply, Fin.sum_univ_three]
    have he := euler_apply f y
    rw [Fin.sum_univ_three] at he
    have hT' : (1 + joinedHyperboloidTime y.2) ≠ 0 := by positivity
    field_simp
    linear_combination (1 + joinedHyperboloidTime y.2) * he +
      (ballEulerField f : Cell → ℝ) y * hsq

/-- A constant field in the frame. -/
theorem ballConstantField_eq_frame (i : Fin 3) (f : Ball) : ballConstantField (ballFrame i) f =
    joinedLinearFrame i f - joinedLinearFrameCoefficient i * ballEulerField f := by
  rw [eq_sub_iff_add_eq]
  rfl

/-- A rotation in the constant fields. -/
theorem joinedBallLetter_rotation_eq (S : ℝ) (i : Fin 3) (f : Ball) :
    joinedBallLetter S (Sum.inr i) f =
      S⁻¹ • (joinedLinearCoordinate i * ballConstantField (ballFrame (i + 1)) f -
        joinedLinearCoordinate (i + 1) * ballConstantField (ballFrame i) f) :=
  Subtype.ext <| funext fun y => by
    change fderiv ℝ (f : Cell → ℝ) y (0 + joinedBallRotation S i y) =
      S⁻¹ * (y.2 i * (ballConstantField (ballFrame (i + 1)) f : Cell → ℝ) y -
        y.2 (i + 1) * (ballConstantField (ballFrame i) f : Cell → ℝ) y)
    rw [zero_add, joinedBallRotation_apply, constant_apply, constant_apply]
    have h : ((0, S⁻¹ • joinedRotation i y.2) : Cell) =
        S⁻¹ • (y.2 i • ((0, ballFrame (i + 1)) : Cell) - y.2 (i + 1) • ((0, ballFrame i) : Cell)) := by
      refine Prod.ext ?_ rfl
      change (0 : ℝ × ℝ) = S⁻¹ • (y.2 i • (0 : ℝ × ℝ) - y.2 (i + 1) • (0 : ℝ × ℝ))
      rw [smul_zero, smul_zero, sub_zero, smul_zero]
    rw [h, map_smul, map_sub, map_smul, map_smul]
    rfl

/-- The time derivative in the torus derivatives. -/
theorem ballTimeField_eq_letters (ε : ℝ) (Ω : ℝ × ℝ) (f : Ball) : ballTimeField ε Ω f =
    (ε⁻¹ * Ω.1) • joinedLinearBallLetter (Sum.inl 0) f +
      (ε⁻¹ * Ω.2) • joinedLinearBallLetter (Sum.inl 1) f :=
  Subtype.ext <| funext fun y => by
    change fderiv ℝ (f : Cell → ℝ) y ((ε⁻¹ • Ω, 0) + 0) =
      (ε⁻¹ * Ω.1) * fderiv ℝ (f : Cell → ℝ) y (joinedLinearTorusUnit 0 + 0) +
        (ε⁻¹ * Ω.2) * fderiv ℝ (f : Cell → ℝ) y (joinedLinearTorusUnit 1 + 0)
    rw [← smul_eq_mul, ← smul_eq_mul (a := ε⁻¹ * Ω.2), ← map_smul, ← map_smul, ← map_add]
    refine congrArg _ (Prod.ext (Prod.ext ?_ ?_) ?_)
    · simp [joinedLinearTorusUnit]
    · simp [joinedLinearTorusUnit]
    · simp [joinedLinearTorusUnit]

end Identities

section Tame

variable {X : Type*} {Q : Set Cell} {N : ℕ → Cell → X → ℝ} {r : ℕ} {T : X → Ball}

theorem JoinedLinearTame.euler (hQ : IsCompact Q)
    (h : ∀ i, JoinedLinearTame Q joinedLinearBallLetter N r fun f => joinedLinearFrame i (T f)) :
    JoinedLinearTame Q joinedLinearBallLetter N r fun f => ballEulerField (T f) := by
  simp only [ballEulerField_eq_frame]
  exact .sum _ fun i _ => (h i).mul_left hQ _

theorem JoinedLinearTame.constant (hQ : IsCompact Q)
    (h : ∀ i, JoinedLinearTame Q joinedLinearBallLetter N r fun f => joinedLinearFrame i (T f))
    (i : Fin 3) : JoinedLinearTame Q joinedLinearBallLetter N r
      fun f => ballConstantField (ballFrame i) (T f) := by
  simp only [ballConstantField_eq_frame]
  exact (h i).sub ((JoinedLinearTame.euler hQ h).mul_left hQ _)

theorem JoinedLinearTame.rotation (hQ : IsCompact Q)
    (h : ∀ i, JoinedLinearTame Q joinedLinearBallLetter N r fun f => joinedLinearFrame i (T f))
    (S : ℝ) (i : Fin 3) : JoinedLinearTame Q joinedLinearBallLetter N r
      fun f => joinedBallLetter S (Sum.inr i) (T f) := by
  simp only [joinedBallLetter_rotation_eq]
  exact (((JoinedLinearTame.constant hQ h _).mul_left hQ _).sub
    ((JoinedLinearTame.constant hQ h _).mul_left hQ _)).const_smul _

theorem JoinedLinearTame.time (h : ∀ i : Fin 2, JoinedLinearTame Q joinedLinearBallLetter N r
      fun f => joinedLinearBallLetter (Sum.inl i) (T f)) (ε : ℝ) (Ω : ℝ × ℝ) :
    JoinedLinearTame Q joinedLinearBallLetter N r fun f => ballTimeField ε Ω (T f) := by
  simp only [ballTimeField_eq_letters]
  exact ((h 0).const_smul _).add ((h 1).const_smul _)

end Tame

namespace JoinedParams

variable (q : JoinedParams) {Q : Set Cell}

/-- The derivatives of order at most `k` at a point of the components `f, ∂_τ f, E_i f`. -/
@[expose] noncomputable def ballFieldJet (k : ℕ) (y : Cell) (f : Ball) : ℝ :=
  ∑ c, smallJet (joinedLinearPoint y) joinedLinearBallLetter k (q.ballComponent c f)

theorem ballFieldJet_nonneg (k : ℕ) (y : Cell) (f : Ball) : 0 ≤ q.ballFieldJet k y f :=
  sum_nonneg fun _ _ => smallJet_nonneg _ _ _ _

theorem ballFieldJet_le_succ (k : ℕ) (y : Cell) (f : Ball) :
    q.ballFieldJet k y f ≤ q.ballFieldJet (k + 1) y f :=
  sum_le_sum fun _ _ => smallJet_le_succ _ _ _ _

theorem tame_ballComponent (c : Option (Option (Fin 3))) :
    JoinedLinearTame Q joinedLinearBallLetter q.ballFieldJet 0 (q.ballComponent c) := fun k =>
  ⟨1, zero_le_one, fun y _ f => by
    rw [one_mul]
    exact single_le_sum (f := fun c => smallJet (joinedLinearPoint y) joinedLinearBallLetter k
      (q.ballComponent c f)) (fun _ _ => smallJet_nonneg _ _ _ _) (mem_univ c)⟩

theorem tame_ballField (b : Option (Fin 3)) :
    JoinedLinearTame Q joinedLinearBallLetter q.ballFieldJet 0 (q.ballField b) :=
  q.tame_ballComponent (some b)

theorem tame_ball_id : JoinedLinearTame Q joinedLinearBallLetter q.ballFieldJet 0 fun f => f :=
  q.tame_ballComponent none

/-- A field of the small operator on the ball raises the order by one. -/
theorem _root_.NLW.JoinedLinearTame.ballField {X : Type*} {N : ℕ → Cell → X → ℝ} {r : ℕ}
    {T : X → Ball} (h : JoinedLinearTame Q joinedLinearBallLetter N r T) (b : Option (Fin 3)) :
    JoinedLinearTame Q joinedLinearBallLetter N (r + 1) fun f => q.ballField b (T f) := by
  cases b with
  | none => exact JoinedLinearTame.time (fun i => h.field (Sum.inl i)) q.ε q.Ω
  | some i => exact h.field (Sum.inr i)

/-- Section 5.1: the small operator on the ball is bounded by one more derivative of the components.
-/
theorem tame_smallBall (hQ : IsCompact Q) (E : JoinedSmallOperator) :
    JoinedLinearTame Q joinedLinearBallLetter q.ballFieldJet 1 (q.smallBall E) := by
  have h (f : Ball) : q.smallBall E f =
      ∑ k, ∑ n, E.ball₂ k n * q.ballField k (q.ballField n f) + ∑ k, E.ball₁ k * q.ballField k f +
        E.ball₀ * f := by
    simp only [smallBall, LinearMap.add_apply, LinearMap.sum_apply]
    rfl
  simp only [funext h]
  refine JoinedLinearTame.add (JoinedLinearTame.add (.sum _ fun k _ => .sum _ fun n _ => ?_)
    (.sum _ fun k _ => ?_)) ?_
  · exact ((q.tame_ballField n).ballField q k).mul_left hQ _
  · exact ((q.tame_ballField k).mul_left hQ _).mono q.ballFieldJet_le_succ zero_le_one
  · exact (q.tame_ball_id.mul_left hQ _).mono q.ballFieldJet_le_succ zero_le_one

/-- Section 5.2: the operator `L_b` is bounded by one more derivative of the components. -/
theorem tame_ballOperator (hQ : IsCompact Q) :
    JoinedLinearTame Q joinedLinearBallLetter q.ballFieldJet 1 q.ballOperator := by
  have hv := q.isBallProfile
  have hE : JoinedLinearTame Q joinedLinearBallLetter q.ballFieldJet 0 ballEulerField :=
    .euler (T := fun f => f) hQ fun i => q.tame_ballField (some i)
  have hC (i : Fin 3) := JoinedLinearTame.constant (T := fun f => f) hQ
    (fun i => q.tame_ballField (some i)) i
  have hV : JoinedLinearTame Q joinedLinearBallLetter q.ballFieldJet 0 (ballVelocityMap hv) :=
    hE.mul_left hQ _
  have hD := q.tame_ballField (Q := Q) none
  have hE' {T : Ball → Ball} (h : JoinedLinearTame Q joinedLinearBallLetter q.ballFieldJet 0 T) :
      JoinedLinearTame Q joinedLinearBallLetter q.ballFieldJet 1 fun f => ballEulerField (T f) :=
    .euler hQ fun i => h.field (Sum.inr i)
  have hV' {T : Ball → Ball} (h : JoinedLinearTame Q joinedLinearBallLetter q.ballFieldJet 0 T) :
      JoinedLinearTame Q joinedLinearBallLetter q.ballFieldJet 1 fun f =>
        ballVelocityMap hv (T f) := (hE' h).mul_left hQ _
  have hm {T : Ball → Ball} (h : JoinedLinearTame Q joinedLinearBallLetter q.ballFieldJet 0 T) :
      JoinedLinearTame Q joinedLinearBallLetter q.ballFieldJet 1 T :=
    h.mono q.ballFieldJet_le_succ zero_le_one
  have h (f : Ball) := ballActualOperator_apply hv q.α q.ε q.Ω f
  simp only [ballFlatLaplacian_apply] at h
  refine JoinedLinearTame.congr (T := fun f => ballActualOperator hv q.α q.ε q.Ω f) ?_
    fun _ _ _ => .rfl
  simp only [h]
  refine .sub (.sub (.sub (.sub (.add (.add (.sum _ fun i _ => ?_) (hE' hE))
    ((hm hE).const_smul _)) ((hV' hV).mul_left hQ _)) ((hm hV).mul_left hQ _))
      ((hV' hD).const_smul _)) (((hD.ballField q none).mul_left hQ _).const_smul _)
  exact .constant hQ (fun k => (hC i).field (Sum.inr k)) i

end JoinedParams

end NLW
