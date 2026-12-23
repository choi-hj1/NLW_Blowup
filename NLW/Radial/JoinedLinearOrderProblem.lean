module

public import NLW.Radial.JoinedLinearOrderInterior
public import NLW.Radial.JoinedLinearDefsPeriodic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The commuted equations of the joined problem on the periodic fields

Section 5.5. The regularized joined operator of (5.37), with the small operator on both sides of the
interface, is written as a `JoinedCommutedProblem` on the algebras of functions of period one in the
torus variables, under `JoinedLinearOrderRange`, for a periodic `P₁` and a small operator which
preserves periodicity. The admissible pairs are the smooth joined fields, and the commuted fields of
(5.42) are again smooth joined fields. The energy used in the estimates of higher order is defined.
-/

public section

open Finset MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- The module structure of the periodic functions on the ball, as a shortcut. -/
noncomputable instance JoinedLinearOrderProblem.instModuleBall : Module ℝ joinedLinearBallPeriodic :=
  Algebra.toModule

/-- The module structure of the periodic functions on the outer interval, as a shortcut. -/
noncomputable instance JoinedLinearOrderProblem.instModuleOuter : Module ℝ smallPeriodic := Algebra.toModule

/-- A linear map between algebras which maps one subalgebra to another. -/
@[expose] def subalgebraMap {A A' : Type*} [CommRing A] [Algebra ℝ A] [CommRing A'] [Algebra ℝ A']
    {B : Subalgebra ℝ A} {B' : Subalgebra ℝ A'} (T : A →ₗ[ℝ] A') (h : ∀ a ∈ B, T a ∈ B') :
    B →ₗ[ℝ] B' where
  toFun a := ⟨T a, h a a.2⟩
  map_add' a b := Subtype.ext (map_add T (a : A) b)
  map_smul' c a := Subtype.ext (map_smul T c (a : A))

namespace JoinedParams

variable (q : JoinedParams) (hq : JoinedLinearOrderRange q) {P₁ : Smooth} (hP₁ : P₁ ∈ smallPeriodic)
  (τ : ℝ) {E : JoinedSmallOperator} (hE : E.OuterForall (· ∈ smallPeriodic))
  (hE' : E.BallForall (· ∈ joinedLinearBallPeriodic))

/-- The regularized joined operator on the periodic pairs. -/
@[expose] noncomputable def orderProblem :
    JoinedCommutedProblem Letters smallPeriodic joinedLinearBallPeriodic where
  toJoinedOuterCalculus := q.orderCalculus hq hP₁ τ
  Yb j := subalgebraRestrict (joinedBallLetter q.S j).toLinearMap
    fun _ h => joinedBallLetter_mem_periodic q.S j h
  Lb := subalgebraRestrict q.ballOperator fun _ h => q.ballOperator_mem_periodic h
  Ex := LinearMap.coprod
    (subalgebraMap (q.sourceTransition ∘ₗ q.averagedBall E τ) fun _ h =>
      q.sourceTransition_periodic (q.averagedBall_periodic hE' τ h))
    (subalgebraMap (q.averagedOuter E τ) fun _ h => q.averagedOuter_periodic hE τ h)
  Eb := LinearMap.coprod
    (subalgebraMap (q.averagedBall E τ) fun _ h => q.averagedBall_periodic hE' τ h)
    (subalgebraMap (q.sourceToBall ∘ₗ q.averagedOuter E τ) fun _ h =>
      q.sourceToBall_periodic (q.averagedOuter_periodic hE τ h))
  Yb_Lb j f := Subtype.ext
    (joinedBallLetter_actualOperator q.isBallProfile q.α q.ε q.Ω q.S j (f : Ball))

/-- The smooth joined fields as pairs of periodic functions. -/
@[expose] def orderAdmissible : Set (joinedLinearBallPeriodic × smallPeriodic) :=
  {z | ((z.1 : Ball), (z.2 : Smooth)) ∈ q.fieldSpace}

/-- The operator of the commuted problem is the regularized joined operator of the definitions. -/
theorem orderProblem_apply (j₀ : ℕ) (z : joinedLinearBallPeriodic × smallPeriodic) :
    let p := q.orderProblem hq hP₁ τ hE hE'
    let w := q.smoothOperator P₁ E τ j₀ ((z.1 : Ball), (z.2 : Smooth))
    ((p.L z.2 + p.T j₀ z.2 + p.Ex z : smallPeriodic) : Smooth) = w.2 ∧
      ((p.Lb z.1 + p.Eb z : joinedLinearBallPeriodic) : Ball) = w.1 := by
  have hs := q.calculus_stable hq hP₁ τ
  constructor
  · change (((q.calculus P₁ τ).restrict hs).L z.2 : Smooth) +
      (((q.calculus P₁ τ).restrict hs).T j₀ z.2 : Smooth) +
        (q.sourceTransition (q.averagedBall E τ z.1) + q.averagedOuter E τ z.2) = _
    rw [JoinedOuterCalculus.coe_restrict_L, JoinedOuterCalculus.coe_restrict_T, smoothOperator_snd,
      add_assoc _ (q.averagedOuter E τ _), add_comm (q.averagedOuter E τ _)]
  · change q.ballOperator (z.1 : Ball) + (q.averagedBall E τ z.1 +
      q.sourceToBall (q.averagedOuter E τ z.2)) = _
    rw [smoothOperator_fst, add_assoc]

theorem coe_orderProblem_word (b : List Letters) (f : joinedLinearBallPeriodic) :
    (((q.orderProblem hq hP₁ τ hE hE').ballWord b f : joinedLinearBallPeriodic) : Ball) =
      ballFieldWord (joinedBallLetter q.S) b f := by
  induction b with
  | nil => rfl
  | cons j b ih => exact congrArg (joinedBallLetter q.S j) ih

/-- The commuted fields of (5.42), for every `l` and every word `b`, are smooth joined fields if the
given pair is one. -/
theorem orderAdmissible_pair {z : joinedLinearBallPeriodic × smallPeriodic}
    (hz : z ∈ q.orderAdmissible) (l : ℕ) (b : List Letters) :
    (q.orderProblem hq hP₁ τ hE hE').pair z l b ∈ q.orderAdmissible := by
  have hs := q.calculus_stable hq hP₁ τ
  have hK := q.K_pos
  have hC : IsClosed (q.overlap)ᶜ := isOpen_Ioo.isClosed_compl
  set p := q.orderProblem hq hP₁ τ hE hE'
  refine ⟨(p.pair z l b).1.2, (p.pair z l b).2.2, ?_⟩
  have hfield : (((p.pair z l b).2 : smallPeriodic) : Smooth) =
      (q.calculus P₁ τ).θ ^ l * derivationPower joinedSmoothRadial l
        (derivationWord (joinedSmoothLetter q.S) b (z.2 : Smooth)) :=
    (q.calculus P₁ τ).coe_restrict_field hs z.2 l b
  change ((((p.pair z l b).1 : joinedLinearBallPeriodic) : Ball),
    (((p.pair z l b).2 : smallPeriodic) : Smooth)) ∈ joinedAdmissible q.left q.overlap q.transition
  rw [hfield]
  obtain ⟨-, -, h₀, hT⟩ := hz
  cases l with
  | zero =>
    have hball : (((p.pair z 0 b).1 : joinedLinearBallPeriodic) : Ball) =
        ballFieldWord (joinedBallLetter q.S) b z.1 := q.coe_orderProblem_word hq hP₁ τ hE hE' b z.1
    rw [hball]
    have hword (b : List Letters) (f : Ball) : derivationWord (joinedSmoothLetter q.S) b
        (q.transition f) = q.transition (ballFieldWord (joinedBallLetter q.S) b f) := by
      induction b with
      | nil => rfl
      | cons j b ih =>
        rw [derivationWord_cons, ih, q.letter_transition]
        rfl
    refine ⟨fun y => ?_, fun y hy => ?_⟩
    · have h (b : List Letters) (y : Cell) :
          (derivationWord (joinedSmoothLetter q.S) b (z.2 : Smooth) : Outer → ℝ) (q.left, y) = 0 := by
        induction b generalizing y with
        | nil => exact h₀ y
        | cons j b ih => exact joinedSmoothLetter_eq_zero_at ih q.S j y
      change (((q.calculus P₁ τ).θ ^ 0 * derivationWord (joinedSmoothLetter q.S) b (z.2 : Smooth) :
        Smooth) : Outer → ℝ) _ = 0
      rw [pow_zero, one_mul]
      exact h b y
    · have h := JoinedRadialSupport.word hC hT q.S b
      rw [map_sub, hword] at h
      have h₁ := h y hy
      change (((q.calculus P₁ τ).θ ^ 0 * derivationWord (joinedSmoothLetter q.S) b (z.2 : Smooth) -
        q.transition (ballFieldWord (joinedBallLetter q.S) b z.1) : Smooth) : Outer → ℝ) y = 0
      rw [pow_zero, one_mul]
      exact h₁
  | succ l =>
    have hzero {y : Outer} (h : joinedOuterTheta q.ε y.1 = 0) (u : Smooth) :
        (((q.calculus P₁ τ).θ ^ (l + 1) * u : Smooth) : Outer → ℝ) y = 0 := by
      change joinedOuterTheta q.ε y.1 ^ (l + 1) * (u : Outer → ℝ) y = 0
      rw [h, zero_pow (Nat.succ_ne_zero l), zero_mul]
    refine ⟨fun y => hzero (joinedOuterTheta_eq_zero hK (Or.inl ?_)) _, fun y hy => ?_⟩
    · change 1 + q.ε * (-3 * q.K / q.ε) ≤ _
      rw [mul_div_cancel₀ _ q.eps_pos.ne']
      have h₁ := hq.four_le_K
      change 1 + -3 * q.K ≤ -2 * q.K
      linarith only [h₁]
    · have hy₁ := (q.mem_overlap.1 (not_not.1 hy)).1
      have h₂ := hzero (y := y) (joinedOuterTheta_eq_zero hK (Or.inr (by
        change 4 / 5 * q.K ≤ _
        linarith only [hy₁, hK])))
        (derivationPower joinedSmoothRadial (l + 1)
          (derivationWord (joinedSmoothLetter q.S) b (z.2 : Smooth)))
      have h₃ : (q.transition 0 : Outer → ℝ) y = 0 := by rw [map_zero]; rfl
      change _ - (q.transition 0 : Outer → ℝ) y = 0
      rw [h₃, sub_zero]
      exact h₂

/-- The energy of a pair `(f, F)` for the weight of the center `i`: the square root of `ε⁻¹ ε ^ c₁
(‖f‖² + ‖D_a f‖² + ∑ ‖E_i f‖²) + ‖F_x‖² + λ / K ‖∂_Ω F‖² + λ ∑ ‖X_i F‖²` (`D_a` is the derivative in
the slow time), with `λ = ε ^ (3/64)`, the norm over `{κ ≥ K}` for `f` and over the outer interval
for `F`. -/
@[expose] noncomputable def orderEnergy (c₁ : ℕ) (i : Option UnitSphere) : Ball × Smooth → ℝ :=
  joinedActualEnergy (q.calculus 0 0) (q.orderOuter i)
    (fun f => q.ε ^ c₁ * ∑ a, q.orderBall i (q.ballComponent a f) ^ 2) q.ε

theorem orderEnergy_nonneg (c₁ : ℕ) (i : Option UnitSphere) (z : Ball × Smooth) :
    0 ≤ q.orderEnergy c₁ i z := Real.sqrt_nonneg _

end JoinedParams

end NLW
