module

public import NLW.Radial.JoinedLinearOrderDirections

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sources and perturbations of the commuted equations

Section 5.5. Adapters from the joined problem to the abstract commuted problem on the periodic
pairs. The substantive result is `orderProblem_source`: the norm `ℋ_m` of the source bounds the
outer derivatives in `SourceBound`. Its ball bound is a premise, a constant `C ≥ 1` bounding the
ball words of order at most `m` by `ℋ_m`; such a constant is supplied by
`exists_tangential_le_sourceNorm` (`JoinedLinearOrderSource`) under `JoinedLinearOrderRange`. The
other two results only transfer hypotheses. `orderProblem_basic` rewrites the basic estimate
`JoinedLinearOrderBasic` in the operator slots of the commuted problem; that estimate is obtained in
`JoinedLinearBasicOrder`, `JoinedLinearBasicClosed` and `JoinedLinearMainBasic`.
`orderProblem_small` assumes `JoinedLinearOrderPerturbation`: it takes its two commutator bounds as
they are and passes its uncut outer bound to the form with the cutoff `θ`. Those bounds are proved
for small operators of order `m ≥ 10` in `JoinedLinearOrderSmallBound`. -/

public section

open Finset MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- The assertion that the basic estimate (5.40) holds for the regularized joined operator with the
terms `j₀ ≤ m`, for the energy `orderEnergy c₁`, the weight of the center `i` and the constants `C₀`
and `Cb`. -/
@[expose] def JoinedLinearOrderBasic (q : JoinedParams) (P₁ : Smooth) (E : JoinedSmallOperator) (τ : ℝ)
    (m c₁ : ℕ) (i : Option UnitSphere) (C₀ Cb : ℝ) : Prop :=
  ∀ j₀ ≤ m, ∀ z ∈ q.fieldSpace, q.ε * q.orderEnergy c₁ i z ≤
    C₀ * q.orderOuter i (q.smoothOperator P₁ E τ j₀ z).2 +
      Cb * q.orderBall i (q.smoothOperator P₁ E τ j₀ z).1

namespace JoinedParams

variable (q : JoinedParams) (hq : JoinedLinearOrderRange q) {P₁ : Smooth} (hP₁ : P₁ ∈ smallPeriodic)
  (τ : ℝ) {E : JoinedSmallOperator} (hE : E.OuterForall (· ∈ smallPeriodic))
  (hE' : E.BallForall (· ∈ joinedLinearBallPeriodic))

/-- The weighted norm of the ball on the periodic functions. -/
@[expose] noncomputable def orderNormBall (i : Option UnitSphere) :
    Seminorm ℝ joinedLinearBallPeriodic :=
  subalgebraSeminorm (q.orderBall i) joinedLinearBallPeriodic

theorem coe_orderProblem_ballPart (l : ℕ) (b : List Letters) (f : joinedLinearBallPeriodic) :
    (((q.orderProblem hq hP₁ τ hE hE').ballPart l b f : joinedLinearBallPeriodic) : Ball) =
      if l = 0 then ballFieldWord (joinedBallLetter q.S) b f else 0 := by
  cases l with
  | zero => exact q.coe_orderProblem_word hq hP₁ τ hE hE' b f
  | succ l => rfl

theorem coe_orderProblem_ordered (n : ℕ) (b : List Letters) (u : smallPeriodic) :
    (((q.orderCalculus hq hP₁ τ).D n ((q.orderCalculus hq hP₁ τ).W b u) : smallPeriodic) : Smooth) =
      derivationPower joinedSmoothRadial n (derivationWord (joinedSmoothLetter q.S) b (u : Smooth)) :=
  ((q.calculus P₁ τ).coe_restrict_D (q.calculus_stable hq hP₁ τ) n _).trans
    (congrArg _ ((q.calculus P₁ τ).coe_restrict_W (q.calculus_stable hq hP₁ τ) b u))

theorem coe_orderProblem_cutoff (l n : ℕ) (b : List Letters) (u : smallPeriodic) :
    (((q.orderCalculus hq hP₁ τ).θ ^ l * (q.orderCalculus hq hP₁ τ).D n
      ((q.orderCalculus hq hP₁ τ).W b u) : smallPeriodic) : Smooth) = q.orderTheta ^ l *
        derivationPower joinedSmoothRadial n (derivationWord (joinedSmoothLetter q.S) b (u : Smooth)) := by
  have h₁ : (((q.orderCalculus hq hP₁ τ).θ ^ l : smallPeriodic) : Smooth) = q.orderTheta ^ l :=
    SubmonoidClass.coe_pow _ _
  refine Eq.trans (?_ : _ = (((q.orderCalculus hq hP₁ τ).θ ^ l : smallPeriodic) : Smooth) *
    (((q.orderCalculus hq hP₁ τ).D n ((q.orderCalculus hq hP₁ τ).W b u) : smallPeriodic) : Smooth)) ?_
  · rfl
  · rw [h₁, q.coe_orderProblem_ordered]

/-- The commuted pairs of the problem are the commuted pairs of (5.42). -/
theorem coe_orderProblem_pair (z : joinedLinearBallPeriodic × smallPeriodic) (l : ℕ) (b : List Letters) :
    ((((q.orderProblem hq hP₁ τ hE hE').pair z l b).1 : Ball),
      (((q.orderProblem hq hP₁ τ hE hE').pair z l b).2 : Smooth)) =
        q.orderPair ((z.1 : Ball), (z.2 : Smooth)) l b :=
  Prod.ext (q.coe_orderProblem_ballPart hq hP₁ τ hE hE' l b z.1)
    (q.coe_orderProblem_cutoff hq hP₁ τ l l b z.2)

theorem coe_orderProblem_perturbation (z : joinedLinearBallPeriodic × smallPeriodic) :
    (((q.orderProblem hq hP₁ τ hE hE').Ex z : smallPeriodic) : Smooth) =
        q.orderOuterPerturbation E τ ((z.1 : Ball), (z.2 : Smooth)) ∧
      (((q.orderProblem hq hP₁ τ hE hE').Eb z : joinedLinearBallPeriodic) : Ball) =
        q.orderBallPerturbation E τ ((z.1 : Ball), (z.2 : Smooth)) := ⟨rfl, rfl⟩

/-- The powers of the cutoff do not increase the outer norm. -/
theorem orderOuter_theta_pow_le (i : Option UnitSphere) (l : ℕ) (u : Smooth) :
    q.orderOuter i (q.orderTheta ^ l * u) ≤ q.orderOuter i u := by
  have h := joinedWeightedSeminorm_le (q.outerMeasure_memLp i) (c := 1) (q.orderTheta ^ l * u) u
    (Filter.Eventually.of_forall fun z => by
      change |joinedOuterTheta q.ε z.1 ^ l * (u : Outer → ℝ) z| ≤ _
      rw [abs_mul, one_mul, abs_of_nonneg (pow_nonneg (joinedOuterTheta_nonneg _ _) l)]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (pow_le_one₀ (joinedOuterTheta_nonneg _ _) (joinedOuterTheta_le_one _ _)))
  rwa [one_mul] at h

/-- An adapter: the hypothesis `JoinedLinearOrderBasic`, rewritten in the operator slots of the
commuted problem, is its `BasicEstimate`. No estimate is proved here. -/
theorem orderProblem_basic {m c₁ : ℕ} {i : Option UnitSphere} {C₀ Cb : ℝ}
    (h : JoinedLinearOrderBasic q P₁ E τ m c₁ i C₀ Cb) :
    (q.orderProblem hq hP₁ τ hE hE').BasicEstimate (q.orderNormOuter i) (q.orderNormBall i)
      (q.orderEnergyPair c₁ i) q.orderAdmissible m q.ε C₀ Cb := fun j hj z hz => by
  obtain ⟨h₁, h₂⟩ := q.orderProblem_apply hq hP₁ τ hE hE' j z
  have h₃ := h j hj _ hz
  rw [← h₁, ← h₂] at h₃
  exact h₃

/-- The `SourceBound` of the commuted problem with `C` times the norm `ℋ_m`. The bound of the outer
derivatives is proved here. The bound of the ball words is the premise `hC` with `C ≥ 1`, supplied
by `exists_tangential_le_sourceNorm` under `JoinedLinearOrderRange`. -/
theorem orderProblem_source {m : ℕ} {C : ℝ} (i₀ i : Option UnitSphere) (hC₁ : 1 ≤ C)
    (hC : ∀ (h : Ball × Smooth) (b : List Letters), b.length ≤ m →
      q.orderBall i (ballFieldWord (joinedBallLetter q.S) b h.1) ≤ C * q.sourceNorm i (q.sourceJet m i₀ h))
    (h : joinedLinearBallPeriodic × smallPeriodic) :
    (q.orderProblem hq hP₁ τ hE hE').SourceBound (q.orderNormOuter i) (q.orderNormBall i) m h
      (C * q.sourceNorm i (q.sourceJet m i₀ ((h.1 : Ball), (h.2 : Smooth)))) := by
  have hN := q.sourceNorm_nonneg m i₀ i ((h.1 : Ball), (h.2 : Smooth))
  refine ⟨fun n b hb => ?_, fun l b hb => ?_⟩
  · refine le_trans (le_of_eq (congrArg (q.orderOuter i)
      (q.coe_orderProblem_cutoff hq hP₁ τ n n b h.2))) ?_
    exact ((q.orderOuter_theta_pow_le i n _).trans
      (q.ordered_le_sourceNorm i hb i₀ ((h.1 : Ball), (h.2 : Smooth)))).trans
        (le_mul_of_one_le_left hN hC₁)
  · refine le_trans (le_of_eq (congrArg (q.orderBall i)
      (q.coe_orderProblem_ballPart hq hP₁ τ hE hE' l b h.1))) ?_
    split_ifs with hl
    · exact hC ((h.1 : Ball), (h.2 : Smooth)) b (by omega)
    · rw [map_zero]
      exact mul_nonneg (zero_le_one.trans hC₁) hN

/-- An adapter: assuming `JoinedLinearOrderPerturbation`, one has the `SmallBound` of the commuted
problem. The two commutator bounds are assumed as they are; the uncut outer bound is passed to the
form with the cutoff. They are proved in `exists_joinedLinearOrder_perturbation`
(`JoinedLinearOrderSmallBound`). -/
theorem orderProblem_small {m : ℕ} {i : Option UnitSphere} {z : joinedLinearBallPeriodic × smallPeriodic}
    {R : ℝ} (h : JoinedLinearOrderPerturbation q E τ m i ((z.1 : Ball), (z.2 : Smooth)) R) :
    (q.orderProblem hq hP₁ τ hE hE').SmallBound (q.orderNormOuter i) (q.orderNormBall i) m z R := by
  set p := q.orderProblem hq hP₁ τ hE hE'
  have hEx (w : joinedLinearBallPeriodic × smallPeriodic) := q.coe_orderProblem_perturbation hq hP₁ τ hE hE' w
  refine ⟨fun n b hb => ?_, fun l b hb => ?_, fun l b hb => ?_⟩
  · refine le_trans (le_of_eq (congrArg (q.orderOuter i)
      (q.coe_orderProblem_cutoff hq hP₁ τ n n b (p.Ex z)))) ?_
    rw [(hEx z).1]
    exact (q.orderOuter_theta_pow_le i n _).trans (h.outer n b (by omega))
  · refine le_trans (le_of_eq (congrArg (q.orderOuter i) ?_)) (h.outer_comm l b hb)
    have h₁ := q.coe_orderProblem_cutoff hq hP₁ τ l l b (p.Ex z)
    have h₂ := (hEx (p.pair z l b)).1
    rw [(hEx z).1] at h₁
    rw [q.coe_orderProblem_pair hq hP₁ τ hE hE'] at h₂
    exact congrArg₂ (· - ·) h₁ h₂
  · refine le_trans (le_of_eq (congrArg (q.orderBall i) ?_)) (h.ball_comm l b hb)
    have h₁ := q.coe_orderProblem_ballPart hq hP₁ τ hE hE' l b (p.Eb z)
    have h₂ := (hEx (p.pair z l b)).2
    rw [(hEx z).2] at h₁
    rw [q.coe_orderProblem_pair hq hP₁ τ hE hE'] at h₂
    exact congrArg₂ (· - ·) h₁ h₂

end JoinedParams

end NLW
