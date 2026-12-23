module

public import NLW.Radial.DirectionalLinearNorm
public import NLW.Radial.DirectionalLinearProblem

import all NLW.Radial.JoinedLinearOrderRecover
import NLW.Radial.DirectionalLinearFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sources, perturbations and norms of the commuted problem in the direction of time

Proposition 5.3(ii). The words and commuted pairs of the commuted problem with the letters `D₀ = Ω ·
∂_Θ` and the scaled rotations are those of the definitions. The hypotheses `SourceBound` and
`SmallBound` of the estimate of order `m` follow from the directional norm of order `m` of the
source and from the bounds `DirectionalLinearPerturbation`. The directional norm of order `m + 1` of
a function on the outer interval is at most a constant, which depends only on `m`, times the ordered
norm of order `m`.
-/

public section

open Finset MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

variable (q : JoinedParams) (hq : JoinedLinearOrderRange q) {P₁ : Smooth} (hP₁ : P₁ ∈ smallPeriodic)
  (τ : ℝ) {E : JoinedSmallOperator} (hE : E.OuterForall (· ∈ smallPeriodic))
  (hE' : E.BallForall (· ∈ joinedLinearBallPeriodic))

section Coe

theorem coe_lineProblem_letter (j : Unit ⊕ Fin 3) (u : smallPeriodic) :
    (((q.lineProblem hq hP₁ τ hE hE').Y j u : smallPeriodic) : Smooth) = q.lineLetter j (u : Smooth) := by
  rcases j with x | r <;> rfl

theorem coe_lineProblem_word (b : List (Unit ⊕ Fin 3)) (u : smallPeriodic) :
    (((q.lineProblem hq hP₁ τ hE hE').W b u : smallPeriodic) : Smooth) =
      derivationWord q.lineLetter b (u : Smooth) := by
  induction b with
  | nil => rfl
  | cons j b ih =>
    refine (q.coe_lineProblem_letter hq hP₁ τ hE hE' j _).trans ?_
    rw [ih, derivationWord_cons]

theorem coe_lineProblem_ordered (n : ℕ) (b : List (Unit ⊕ Fin 3)) (u : smallPeriodic) :
    (((q.lineProblem hq hP₁ τ hE hE').D n ((q.lineProblem hq hP₁ τ hE hE').W b u) : smallPeriodic) :
      Smooth) = q.lineOrdered n b (u : Smooth) := by
  unfold lineOrdered
  induction n with
  | zero => exact q.coe_lineProblem_word hq hP₁ τ hE hE' b u
  | succ n ih => exact congrArg joinedSmoothRadial ih

theorem coe_lineProblem_cutoff (l n : ℕ) (b : List (Unit ⊕ Fin 3)) (u : smallPeriodic) :
    (((q.lineProblem hq hP₁ τ hE hE').θ ^ l * (q.lineProblem hq hP₁ τ hE hE').D n
      ((q.lineProblem hq hP₁ τ hE hE').W b u) : smallPeriodic) : Smooth) =
        joinedSmoothRadialFunction (joinedOuterTheta q.ε) (contDiff_joinedOuterTheta q.ε) ^ l *
          q.lineOrdered n b (u : Smooth) := by
  have h₁ : (((q.lineProblem hq hP₁ τ hE hE').θ ^ l : smallPeriodic) : Smooth) =
      joinedSmoothRadialFunction (joinedOuterTheta q.ε) (contDiff_joinedOuterTheta q.ε) ^ l :=
    SubmonoidClass.coe_pow _ _
  rw [MulMemClass.coe_mul, h₁, coe_lineProblem_ordered]

theorem coe_lineProblem_ballLetter (j : Unit ⊕ Fin 3) (g : joinedLinearBallPeriodic) :
    (((q.lineProblem hq hP₁ τ hE hE').Yb j g : joinedLinearBallPeriodic) : Ball) =
      q.lineBallLetter j (g : Ball) := by
  rcases j with x | r
  · refine Subtype.ext <| funext fun y => ?_
    change q.Ω.1 * (joinedBallLetter q.S (Sum.inl 0) (g : Ball) : Cell → ℝ) y +
      q.Ω.2 * (joinedBallLetter q.S (Sum.inl 1) (g : Ball) : Cell → ℝ) y =
        (smallTorusField q.Ω (g : Ball) : Cell → ℝ) y
    rw [smallTorusField_apply]
    change q.Ω.1 * fderiv ℝ ((g : Ball) : Cell → ℝ) y ((((1 : ℝ), (0 : ℝ)), 0) + 0) +
      q.Ω.2 * fderiv ℝ ((g : Ball) : Cell → ℝ) y ((((0 : ℝ), (1 : ℝ)), 0) + 0) = _
    rw [add_zero, add_zero, ← smul_eq_mul, ← smul_eq_mul (a := q.Ω.2), ← map_smul, ← map_smul,
      ← map_add]
    refine congrArg _ (Prod.ext (Prod.ext ?_ ?_) ?_)
    · change q.Ω.1 * 1 + q.Ω.2 * 0 = q.Ω.1
      ring
    · change q.Ω.1 * 0 + q.Ω.2 * 1 = q.Ω.2
      ring
    · change q.Ω.1 • (0 : Space) + q.Ω.2 • (0 : Space) = 0
      rw [smul_zero, smul_zero, add_zero]
  · rfl

theorem coe_lineProblem_ballWord (b : List (Unit ⊕ Fin 3)) (f : joinedLinearBallPeriodic) :
    (((q.lineProblem hq hP₁ τ hE hE').ballWord b f : joinedLinearBallPeriodic) : Ball) =
      derivationWord q.lineBallLetter b (f : Ball) := by
  induction b with
  | nil => rfl
  | cons j b ih =>
    refine (q.coe_lineProblem_ballLetter hq hP₁ τ hE hE' j _).trans ?_
    rw [ih, derivationWord_cons]

theorem coe_lineProblem_ballPart (l : ℕ) (b : List (Unit ⊕ Fin 3)) (f : joinedLinearBallPeriodic) :
    (((q.lineProblem hq hP₁ τ hE hE').ballPart l b f : joinedLinearBallPeriodic) : Ball) =
      if l = 0 then derivationWord q.lineBallLetter b (f : Ball) else 0 := by
  cases l with
  | zero => exact q.coe_lineProblem_ballWord hq hP₁ τ hE hE' b f
  | succ l => rfl

/-- The commuted pairs of the problem are the pairs `linePair`. -/
theorem coe_lineProblem_pair (z : joinedLinearBallPeriodic × smallPeriodic) (l : ℕ)
    (b : List (Unit ⊕ Fin 3)) : ((((q.lineProblem hq hP₁ τ hE hE').pair z l b).1 : Ball),
      (((q.lineProblem hq hP₁ τ hE hE').pair z l b).2 : Smooth)) =
        q.linePair ((z.1 : Ball), (z.2 : Smooth)) l b :=
  Prod.ext (q.coe_lineProblem_ballPart hq hP₁ τ hE hE' l b z.1)
    (q.coe_lineProblem_cutoff hq hP₁ τ hE hE' l l b z.2)

theorem coe_lineProblem_perturbation (z : joinedLinearBallPeriodic × smallPeriodic) :
    (((q.lineProblem hq hP₁ τ hE hE').Ex z : smallPeriodic) : Smooth) =
        q.lineOuterPerturbation E τ ((z.1 : Ball), (z.2 : Smooth)) ∧
      (((q.lineProblem hq hP₁ τ hE hE').Eb z : joinedLinearBallPeriodic) : Ball) =
        q.lineBallPerturbation E τ ((z.1 : Ball), (z.2 : Smooth)) := ⟨rfl, rfl⟩

end Coe

/-- The powers of the cutoff do not increase the outer norm. -/
theorem orderOuter_cutoff_pow_le (l : ℕ) (u : Smooth) : q.orderOuter none (joinedSmoothRadialFunction
    (joinedOuterTheta q.ε) (contDiff_joinedOuterTheta q.ε) ^ l * u) ≤ q.orderOuter none u :=
  q.orderOuter_theta_pow_le none l u

/-- The source of the commuted problem is bounded by its directional norms of order `m`, if the
words of length at most `m` in `Ω · ∂_Θ` and the rotations on the ball are bounded by `C ≥ 1` times
the sum over the words in `D_a` (the derivative in the slow time) and the frame. -/
theorem lineProblem_source {m : ℕ} {C : ℝ} (hC₁ : 1 ≤ C) (hC : ∀ (h : Ball)
    (b : List (Unit ⊕ Fin 3)), b.length ≤ m →
      q.orderBall none (derivationWord q.lineBallLetter b h) ≤ C * q.lineBallNorm m h)
    (h : joinedLinearBallPeriodic × smallPeriodic) :
    (q.lineProblem hq hP₁ τ hE hE').SourceBound (q.orderNormOuter none) (q.orderNormBall none) m h
      (C * (q.lineBallNorm m (h.1 : Ball) + q.lineOuterNorm m (h.2 : Smooth))) := by
  have hB := q.lineBallNorm_nonneg m (h.1 : Ball)
  have hO := q.lineOuterNorm_nonneg m (h.2 : Smooth)
  have hC₀ : 0 ≤ C := zero_le_one.trans hC₁
  refine ⟨fun n b hb => ?_, fun l b hb => ?_⟩
  · refine le_trans (le_of_eq (congrArg (q.orderOuter none)
      (q.coe_lineProblem_cutoff hq hP₁ τ hE hE' n n b h.2))) ?_
    refine ((q.orderOuter_cutoff_pow_le n _).trans (q.lineOrdered_le _ hb _)).trans ?_
    exact (le_add_of_nonneg_left hB).trans (le_mul_of_one_le_left (add_nonneg hB hO) hC₁)
  · refine le_trans (le_of_eq (congrArg (q.orderBall none)
      (q.coe_lineProblem_ballPart hq hP₁ τ hE hE' l b h.1))) ?_
    split_ifs with hl
    · exact (hC _ b (by omega)).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hO) hC₀)
    · rw [map_zero]
      exact mul_nonneg hC₀ (add_nonneg hB hO)

/-- The bounds of the small perturbation in the commuted problem. -/
theorem lineProblem_small {m : ℕ} {z : joinedLinearBallPeriodic × smallPeriodic} {R : ℝ}
    (h : DirectionalLinearPerturbation q E τ m ((z.1 : Ball), (z.2 : Smooth)) R) :
    (q.lineProblem hq hP₁ τ hE hE').SmallBound (q.orderNormOuter none) (q.orderNormBall none) m z R := by
  set p := q.lineProblem hq hP₁ τ hE hE'
  have hEx (w : joinedLinearBallPeriodic × smallPeriodic) :=
    q.coe_lineProblem_perturbation hq hP₁ τ hE hE' w
  refine ⟨fun n b hb => ?_, fun l b hb => ?_, fun l b hb => ?_⟩
  · refine le_trans (le_of_eq (congrArg (q.orderOuter none)
      (q.coe_lineProblem_cutoff hq hP₁ τ hE hE' n n b (p.Ex z)))) ?_
    rw [(hEx z).1]
    exact (q.orderOuter_cutoff_pow_le n _).trans (h.outer n b (by omega))
  · refine le_trans (le_of_eq (congrArg (q.orderOuter none) ?_)) (h.outer_comm l b hb)
    have h₁ := q.coe_lineProblem_cutoff hq hP₁ τ hE hE' l l b (p.Ex z)
    have h₂ := (hEx (p.pair z l b)).1
    rw [(hEx z).1] at h₁
    rw [q.coe_lineProblem_pair hq hP₁ τ hE hE'] at h₂
    exact congrArg₂ (· - ·) h₁ h₂
  · refine le_trans (le_of_eq (congrArg (q.orderBall none) ?_)) (h.ball_comm l b hb)
    have h₁ := q.coe_lineProblem_ballPart hq hP₁ τ hE hE' l b (p.Eb z)
    have h₂ := (hEx (p.pair z l b)).2
    rw [(hEx z).2] at h₁
    rw [q.coe_lineProblem_pair hq hP₁ τ hE hE'] at h₂
    exact congrArg₂ (· - ·) h₁ h₂

section Norm

variable {hq hP₁ τ hE hE'}

/-- The components of a tangential word are one term of the ordered norm. -/
theorem sum_component_lineWord_le {m : ℕ} (F : smallPeriodic) (b : List (Unit ⊕ Fin 3))
    (hb : b.length ≤ m) : ∑ k, q.orderOuter none (q.outerComponent k
      (derivationWord q.lineLetter b (F : Smooth))) ≤
        (q.lineProblem hq hP₁ τ hE hE').orderNorm (q.orderNormOuter none) m F := by
  set p := q.lineProblem hq hP₁ τ hE hE' with hp
  refine le_trans (le_of_eq ?_) (orderTerm_le p.toJoinedOuterCalculus (q.orderNormOuter none) F
    (n := 0) (b := b) (by omega))
  have hW := q.coe_lineProblem_word hq hP₁ τ hE hE' b F
  have hD : ((p.D₀ (p.W b F) : smallPeriodic) : Smooth) =
      q.outerField (some none) (derivationWord q.lineLetter b (F : Smooth)) := by
    have h := q.coe_lineProblem_word hq hP₁ τ hE hE' (Sum.inl () :: b) F
    rw [derivationWord_cons] at h
    refine Eq.trans (congrArg _ ?_) h
    have h₁ : p.D₀ (p.W b F) = (q.directionalProblem hq hP₁ τ hE hE').D₀ (p.W b F) :=
      JoinedOuterCalculus.directional_D₀ (q.isTorusTime_directionalProblem hq hP₁ τ hE hE') _
    rw [h₁]
    exact (JoinedOuterCalculus.directional_word_cons_time
      (q.isTorusTime_directionalProblem hq hP₁ τ hE hE') b F).symm
  have hrot : ∑ j, |p.rot j| * q.orderNormOuter none (p.D 0 (p.Y j (p.W b F))) =
      ∑ r : Fin 3, q.orderOuter none (q.outerField (some (some r))
        (derivationWord q.lineLetter b (F : Smooth))) := by
    rw [Fintype.sum_sum_type]
    have h₂ (u : Unit) : |p.rot (Sum.inl u)| = 0 := abs_zero
    have h₃ (r : Fin 3) : |p.rot (Sum.inr r)| = 1 := abs_one
    simp only [h₂, h₃, zero_mul, one_mul, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun r _ => congrArg (q.orderOuter none) ?_
    refine (q.coe_lineProblem_letter hq hP₁ τ hE hE' (Sum.inr r) (p.W b F)).trans ?_
    rw [hW]
    rfl
  unfold JoinedOuterCalculus.orderTerm
  rw [hrot, Fintype.sum_option, Fintype.sum_option, Fintype.sum_option]
  have h₀ : q.orderNormOuter none (p.D 0 (p.W b F)) =
      q.orderOuter none (derivationWord q.lineLetter b (F : Smooth)) := congrArg (q.orderOuter none) hW
  have h₁ : q.orderNormOuter none (p.D (0 + 1) (p.W b F)) =
      q.orderOuter none (joinedSmoothRadial (derivationWord q.lineLetter b (F : Smooth))) :=
    congrArg (q.orderOuter none) (congrArg joinedSmoothRadial hW)
  have h₂ : q.orderNormOuter none (p.D 0 (p.D₀ (p.W b F))) =
      q.orderOuter none (q.outerField (some none) (derivationWord q.lineLetter b (F : Smooth))) :=
    congrArg (q.orderOuter none) hD
  rw [h₀, h₁, h₂]
  change _ + (_ + (_ + _)) = _
  rw [← add_assoc, ← add_assoc]
  rfl

/-- The directional norm of order `m + 1` on the outer interval from the ordered norm of order `m`. -/
theorem lineOuterNorm_succ_le (m : ℕ) (F : smallPeriodic) :
    q.lineOuterNorm (m + 1) (F : Smooth) ≤ Fintype.card (LineOuterWord (m + 1)) *
      (q.lineProblem hq hP₁ τ hE hE').orderNorm (q.orderNormOuter none) m F := by
  set p := q.lineProblem hq hP₁ τ hE hE' with hp
  refine q.smallJet_le_of_lineOrdered (q.orderOuter none) (m + 1) _ fun n b hnb => ?_
  cases n with
  | succ n =>
    have h₁ := orderTerm_le p.toJoinedOuterCalculus (q.orderNormOuter none) F (m := m) (n := n)
      (b := b) (by omega)
    refine le_trans ?_ h₁
    have h₂ : q.orderOuter none (q.lineOrdered (n + 1) b (F : Smooth)) =
        q.orderNormOuter none (p.D (n + 1) (p.W b F)) :=
      (congrArg (q.orderOuter none) (q.coe_lineProblem_ordered hq hP₁ τ hE hE' (n + 1) b F)).symm
    rw [h₂]
    unfold JoinedOuterCalculus.orderTerm
    have h₃ := apply_nonneg (q.orderNormOuter none) (p.D n (p.W b F))
    have h₄ := apply_nonneg (q.orderNormOuter none) (p.D n (p.D₀ (p.W b F)))
    have h₅ : 0 ≤ ∑ j, |p.rot j| * q.orderNormOuter none (p.D n (p.Y j (p.W b F))) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (apply_nonneg _ _)
    linarith only [h₃, h₄, h₅]
  | zero =>
    have hkey (k : Option (Option (Option (Fin 3)))) (b' : List (Unit ⊕ Fin 3)) (hb' : b'.length ≤ m) :
        q.orderOuter none (q.outerComponent k (derivationWord q.lineLetter b' (F : Smooth))) ≤
          p.orderNorm (q.orderNormOuter none) m F :=
      (Finset.single_le_sum (f := fun k => q.orderOuter none (q.outerComponent k
        (derivationWord q.lineLetter b' (F : Smooth)))) (fun _ _ => apply_nonneg _ _)
          (Finset.mem_univ k)).trans (q.sum_component_lineWord_le F b' hb')
    rcases b with - | ⟨j, b⟩
    · exact hkey none [] (Nat.zero_le m)
    · have hb : b.length ≤ m := by
        rw [List.length_cons] at hnb
        omega
      rcases j with u | r
      · exact hkey (some (some none)) b hb
      · exact hkey (some (some (some r))) b hb

end Norm

end JoinedParams

end NLW
