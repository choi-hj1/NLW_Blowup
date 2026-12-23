module

public import NLW.Acoustic.JoinedLinearLineClass
public import NLW.Acoustic.JoinedLinearLinePhysical
import NLW.Radial.JoinedLinearBallActual
import NLW.Radial.JoinedLinearBallPairing
import NLW.Radial.JoinedLinearDefsPeriodic

/-! # Periodicity of the coefficients of the extended operator

Proposition 5.3(ii): the extended operator is an operator on the torus times a compact ball. The
base operators on the ball and on the outer interval have coefficients which do not depend on the
angles, the wave `P₁` and the small operator are periodic, and the change of representation is a
translation in the angles. Hence the coefficients in the physical representation are periodic.
-/

public section

open Finset
open scoped ContDiff

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace LineCoefficients

variable {I K A : Type*} [Fintype I] [CommRing A] [Algebra ℝ A] {X : I → Derivation ℝ A A}
  {P : Subalgebra ℝ A}

theorem All.pull {e : LineCoefficients I A} (he : e.All (· ∈ P)) (hX : ∀ i, ∀ a ∈ P, X i a ∈ P)
    {n : I → K → A} (hn : ∀ i k, n i k ∈ P) : (e.pull n X).All (· ∈ P) :=
  ⟨fun k l => sum_mem fun i _ => sum_mem fun j _ => mul_mem (he.1 i j) (mul_mem (hn i k) (hn j l)),
    fun l => add_mem (sum_mem fun i _ => sum_mem fun j _ => mul_mem (he.1 i j) (hX i _ (hn j l)))
      (sum_mem fun i _ => mul_mem (he.2.1 i) (hn i l)), he.2.2⟩

theorem All.comp (hX : ∀ i, ∀ a ∈ P, X i a ∈ P) {a b : I → A} (ha : ∀ i, a i ∈ P)
    (hb : ∀ i, b i ∈ P) : (LineCoefficients.comp X a b).All (· ∈ P) :=
  ⟨fun i j => mul_mem (ha i) (hb j), fun j => sum_mem fun i _ => mul_mem (ha i) (hX i _ (hb j)),
    zero_mem _⟩

omit [Fintype I] in
theorem All.add {e e' : LineCoefficients I A} (he : e.All (· ∈ P)) (he' : e'.All (· ∈ P)) :
    (e.add e').All (· ∈ P) :=
  ⟨fun i j => add_mem (he.1 i j) (he'.1 i j), fun i => add_mem (he.2.1 i) (he'.2.1 i),
    add_mem he.2.2 he'.2.2⟩

omit [Fintype I] in
theorem All.ofField {a : I → A} (ha : ∀ i, a i ∈ P) :
    (LineCoefficients.ofField a).All (· ∈ P) :=
  ⟨fun _ _ => zero_mem _, ha, zero_mem _⟩

end LineCoefficients

/-- A function on the cover which does not depend on the angles is periodic. -/
theorem line_mem_of_snd {f : Ball} (h : ∀ y y' : Cell, y.2 = y'.2 → (f : Cell → ℝ) y = (f : Cell → ℝ) y') :
    f ∈ joinedLinearBallPeriodic := fun _ y => h _ y (add_zero y.2)

/-- A function on the outer interval which does not depend on the angles is periodic. -/
theorem line_mem_of_radial {F : Smooth}
    (h : ∀ x (y y' : Cell), y.2 = y'.2 → (F : Outer → ℝ) (x, y) = (F : Outer → ℝ) (x, y')) :
    F ∈ smallPeriodic := fun n z => by
  have h₁ : z + smallTorusUnit n = (z.1, z.2 + joinedLinearTorusUnit n) := Prod.ext (add_zero _) rfl
  rw [h₁]
  exact h z.1 _ z.2 (add_zero z.2.2)

section BallRegion

variable (q : JoinedParams)

private theorem ballField_mem (i : Option (Fin 3)) (a : Ball) (ha : a ∈ joinedLinearBallPeriodic) :
    q.ballField i a ∈ joinedLinearBallPeriodic := q.ballComponent_mem_periodic (some i) ha

private theorem ballDown_mem (i : Option (Fin 3)) (k : Fin 4) :
    lineBallDown i k ∈ joinedLinearBallPeriodic := by
  rcases i with _ | i <;> refine Fin.cases ?_ (fun k => ?_) k
  · exact one_mem _
  · exact zero_mem _
  · exact zero_mem _
  · refine line_mem_of_snd fun y y' h => ?_
    change (if i = k then (joinedHyperboloidTime y.2)⁻¹ else 0) - y.2 i * y.2 k *
      ((joinedHyperboloidTime y.2)⁻¹ ^ 2 * (1 + joinedHyperboloidTime y.2)⁻¹) = _
    rw [h]
    rfl

private theorem ballBase_mem : q.lineBallBase.All (· ∈ joinedLinearBallPeriodic) := by
  have hX := ballField_mem q
  have hr {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (he : Function.Even f) :
      ballRadialFunction f hf he ∈ joinedLinearBallPeriodic := fun i y => by
    change f (acousticChartRadius 0 (y.2 + 0)) = f (acousticChartRadius 0 y.2)
    rw [add_zero]
  have hEu (j : Fin 3) : joinedLinearEulerCoefficient j ∈ joinedLinearBallPeriodic :=
    line_mem_of_snd fun y y' h => congrArg (fun Y : Space =>
      (joinedLinearEulerCoefficient j : Cell → ℝ) ((0, 0), Y)) h
  have hFr (j : Fin 3) : joinedLinearFrameCoefficient j ∈ joinedLinearBallPeriodic :=
    line_mem_of_snd fun y y' h => congrArg (fun Y : Space =>
      (joinedLinearFrameCoefficient j : Cell → ℝ) ((0, 0), Y)) h
  have hE (j : Option (Fin 3)) : JoinedParams.lineEulerRow j ∈ joinedLinearBallPeriodic := by
    rcases j with _ | j
    · exact zero_mem _
    · exact hEu j
  have hT (j : Option (Fin 3)) : JoinedParams.lineTimeRow j ∈ joinedLinearBallPeriodic := by
    rcases j with _ | j
    · exact one_mem _
    · exact zero_mem _
  have hC (i : Fin 3) (j : Option (Fin 3)) :
      JoinedParams.lineConstantRow i j ∈ joinedLinearBallPeriodic := by
    rcases j with _ | j
    · exact zero_mem _
    · refine sub_mem ?_ (mul_mem (hFr i) (hEu j))
      split
      · exact one_mem _
      · exact zero_mem _
  have hV (j : Option (Fin 3)) : q.lineVelocityRow j ∈ joinedLinearBallPeriodic :=
    mul_mem (hr _ _) (hE j)
  have ha (t : ℝ) : algebraMap ℝ Ball t ∈ joinedLinearBallPeriodic :=
    joinedLinearBallPeriodic.algebraMap_mem t
  exact ((((((LineCoefficients.All.comp hX (hC 0) (hC 0)).add (.comp hX (hC 1) (hC 1))).add
    (.comp hX (hC 2) (hC 2))).add (.comp hX hE hE)).add ((LineCoefficients.All.ofField hE).scale
      (ha 2))).add ((LineCoefficients.All.comp hX hV hV).scale (neg_mem (hr _ _)))).add
        (((LineCoefficients.All.ofField hV).scale (neg_mem (hr _ _))).add
          (((LineCoefficients.All.comp hX hV hT).scale (neg_mem (mul_mem (ha 2) (ha _)))).add
            ((LineCoefficients.All.comp hX hT hT).scale (neg_mem (mul_mem (ha _) (hr _ _))))))

/-- The coefficients of the operator on the ball in the physical fields are periodic. -/
theorem linePhysBall_periodic {E : JoinedSmallOperator}
    (hE : E.BallForall (· ∈ joinedLinearBallPeriodic)) :
    (q.linePhysBall E).All (· ∈ joinedLinearBallPeriodic) :=
  ((ballBase_mem q).add (e' := E.lineBall) hE).pull (ballField_mem q) ballDown_mem

end BallRegion

section OuterRegion

variable {q : JoinedParams} (c : LineChart q)

private theorem outerBase_mem {P₁ : Smooth} (hP : P₁ ∈ smallPeriodic) :
    (q.lineOuterBase P₁).All (· ∈ smallPeriodic) := by
  have hr {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) := radialFunction_mem_smallPeriodic hg
  have ha (t : ℝ) : algebraMap ℝ Smooth t ∈ smallPeriodic := smallPeriodic.algebraMap_mem t
  refine ⟨fun i j => ?_, fun i => ?_, neg_mem (hr q.contDiff_outerQ)⟩
  · rcases i with _ | _ | i <;> rcases j with _ | _ | j
    · exact add_mem (hr q.contDiff_outerP) hP
    · exact zero_mem _
    · exact zero_mem _
    · exact ha _
    · exact zero_mem _
    · exact zero_mem _
    · exact zero_mem _
    · exact zero_mem _
    · change (if i = j then (1 / 4 : ℝ) • (q.calculus P₁ 0).b else 0) ∈ smallPeriodic
      split
      · exact smallPeriodic.smul_mem (hr q.contDiff_outerB) _
      · exact zero_mem _
  · rcases i with _ | i
    · exact sub_mem (add_mem (radial_mem_smallPeriodic (hr q.contDiff_outerP)) (radial_mem_smallPeriodic hP)) (ha _)
    · exact zero_mem _

private theorem outerDown_mem (i : Option (Option (Fin 3))) (k : Fin 4) :
    c.outerDown i k ∈ smallPeriodic := by
  have hr {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) := radialFunction_mem_smallPeriodic hg
  have hω (j : Fin 3) : lineOuterCoordinate j ∈ smallPeriodic := fun l z =>
    congrArg (fun y : Space => y j) (add_zero z.2.2)
  have hite (Q : Prop) [Decidable Q] (j : Fin 3) :
      (if Q then lineOuterCoordinate j else 0) ∈ smallPeriodic := by
    split
    · exact hω j
    · exact zero_mem _
  rcases i with _ | _ | i <;> refine Fin.cases ?_ (fun k => ?_) k
  · exact hr (contDiff_const.mul (contDiff_infty_iff_deriv.mp c.contDiff_phase).2)
  · exact mul_mem (hr _) (hω k)
  · exact smallPeriodic.algebraMap_mem _
  · exact zero_mem _
  · exact zero_mem _
  · exact mul_mem (hr _) (sub_mem (hite _ _) (hite _ _))

/-- The coefficients of the conjugated outer operator in the physical fields are periodic. -/
theorem LineChart.physOuter_periodic {P₁ : Smooth} (hP : P₁ ∈ smallPeriodic) {E : JoinedSmallOperator}
    (hE : E.OuterForall (· ∈ smallPeriodic)) : (c.physOuter P₁ E).All (· ∈ smallPeriodic) := by
  have hX (i) (a) (ha : a ∈ smallPeriodic) := q.outerField_periodic i ha
  exact ((((outerBase_mem hP).add (e' := E.lineOuter) hE).conj hX
    (radialFunction_mem_smallPeriodic _)).pull hX (outerDown_mem c))

end OuterRegion

end NLW
