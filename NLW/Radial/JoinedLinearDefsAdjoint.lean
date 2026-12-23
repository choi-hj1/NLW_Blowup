module

public import NLW.Radial.JoinedLinearDefsMeasure
public import NLW.Radial.JoinedLinearDefsWeak
import all NLW.Radial.JoinedHighOrderCloseModel
import all NLW.Radial.JoinedLinearDefsKernel
import all NLW.Radial.SmallProductRotation
import NLW.Radial.JoinedLinearDefsBallField
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Integration by parts for the letters

Section 5.1. The torus derivatives and `∂_x` are derivatives along translations, and the rotations
preserve the area of the sphere. The frame of the ball is a combination of constant fields with
smooth coefficients. Hence for the unweighted measures each of these letters satisfies formal
integration by parts against smooth tests with compact support (`JoinedLinearAdjoint`). The
statements give the existence of the adjoint test, not its formula. No adjointness on a Hilbert
space is claimed.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- Integration by parts along translations which preserve the measure. -/
theorem joinedLinearAdjoint_translation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {M₀ : Measure E}
    [IsFiniteMeasureOnCompacts M₀] (v : E)
    (hv : ∀ t : ℝ, MeasurePreserving (fun z => z + t • v) M₀ M₀) (U : Set E) :
    JoinedLinearAdjoint M₀ U (joinedAffineDerivation v 0) := by
  refine joinedLinearAdjoint_of_flow fun g hg => integral_flow_derivative_eq_zero
    (Φ := fun t z => z + t • v) (by fun_prop) hv (fun z => by simp) (fun t z => by simp)
      (fun g z t => ?_) hg
  have h₁ := ((joinedSmoothAlgebra_contDiff g).differentiable (by simp) (z + t • v)).hasFDerivAt
  have h₂ : HasDerivAt (fun t : ℝ => z + t • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add z
  refine (h₁.comp_hasDerivAt t h₂).congr_deriv ?_
  change _ = fderiv ℝ (g : E → ℝ) (z + t • v) (v + 0)
  rw [add_zero]

private theorem torus_invariant : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant :=
  Measure.prod.instIsAddRightInvariant

section BallLetters

theorem joinedLinearAdjoint_ballLetter (U : Set Cell) (j : Letters) :
    JoinedLinearAdjoint (volume : Measure Cell) U (joinedLinearBallLetter j) := by
  have h₁ := torus_invariant
  have h₂ : (volume : Measure Cell).IsAddRightInvariant := Measure.prod.instIsAddRightInvariant
  have hc (v : Cell) := joinedLinearAdjoint_translation (M₀ := (volume : Measure Cell)) v
    (fun t => measurePreserving_add_right _ _) U
  cases j with
  | inl i => exact hc _
  | inr i =>
    have hE : ballEulerField = joinedLinearCoordinate 0 • ballConstantField (ballFrame 0) +
        joinedLinearCoordinate 1 • ballConstantField (ballFrame 1) +
          joinedLinearCoordinate 2 • ballConstantField (ballFrame 2) := Derivation.ext fun f => by
      rw [ballEulerField_eq_constant, Fin.sum_univ_three]
      rfl
    have h : JoinedLinearAdjoint (volume : Measure Cell) U ballEulerField := by
      rw [hE]
      exact (((hc _).smul _).add ((hc _).smul _)).add ((hc _).smul _)
    exact (hc _).add (h.smul _)

end BallLetters

section OuterLetters

/-- The unweighted measure of the outer variables: Lebesgue measure in `x` and in the angles times
the area of the sphere of radius `S`. -/
@[expose] noncomputable def joinedLinearOuterBase (S : ℝ) : Measure Outer :=
  (volume : Measure ℝ).prod ((volume : Measure (ℝ × ℝ)).prod (smallSphereMeasure S))

instance JoinedLinearDefsAdjoint.isFiniteMeasureOnCompacts (S : ℝ) :
    IsFiniteMeasureOnCompacts (joinedLinearOuterBase S) := by
  unfold joinedLinearOuterBase
  infer_instance

instance JoinedLinearDefsAdjoint.sFinite (S : ℝ) : SFinite (joinedLinearOuterBase S) := by
  unfold joinedLinearOuterBase
  infer_instance

private theorem measurePreserving_sphere (S : ℝ) (i : Fin 3) (s : ℝ) :
    MeasurePreserving (smallFlow i s) (smallSphereMeasure S) (smallSphereMeasure S) := by
  have hn (y : Space) : ‖smallFlow i s y‖ = ‖y‖ := norm_flow i s y
  refine ⟨(smallFlow i s).continuous.measurable, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply (smallFlow i s).continuous.measurable hA]
  have h := lintegral_sphere_rotation S hn (φ := A.indicator 1) (measurable_one.indicator hA)
  rw [lintegral_indicator_one hA] at h
  rw [← h, ← lintegral_indicator_one ((smallFlow i s).continuous.measurable hA)]
  rfl

theorem joinedLinearAdjoint_outerLetter (S : ℝ) (U : Set Outer) (j : Option Letters) :
    JoinedLinearAdjoint (joinedLinearOuterBase S) U
      (j.elim joinedSmoothRadial (joinedSmoothLetter S)) := by
  have h₁ := torus_invariant
  have hid : MeasurePreserving (id : Space → Space) (smallSphereMeasure S) (smallSphereMeasure S) :=
    MeasurePreserving.id _
  have hshift (a : ℝ) (b : ℝ × ℝ) : MeasurePreserving (fun z : Outer => z + ((a, b, 0) : Outer))
      (joinedLinearOuterBase S) (joinedLinearOuterBase S) := by
    have h := (measurePreserving_add_right (volume : Measure ℝ) a).prod
      ((measurePreserving_add_right (volume : Measure (ℝ × ℝ)) b).prod hid)
    refine (congrArg (fun T : Outer → Outer => MeasurePreserving T (joinedLinearOuterBase S)
      (joinedLinearOuterBase S)) (funext fun z => ?_)).mp h
    exact Prod.ext rfl (Prod.ext rfl (add_zero _).symm)
  rcases j with - | i | i
  · refine joinedLinearAdjoint_translation _ (fun t => ?_) U
    have h := hshift t 0
    simpa using h
  · refine joinedLinearAdjoint_translation _ (fun t => ?_) U
    have h := hshift 0 (t • (if i = 0 then ((1 : ℝ), (0 : ℝ)) else (0, 1)))
    simpa using h
  · refine joinedLinearAdjoint_of_flow fun g hg => integral_flow_derivative_eq_zero
      (Φ := fun t z => (z.1, z.2.1, smallFlow i (S⁻¹ * t) z.2.2)) ?_ (fun t => ?_) (fun z => ?_)
        (fun t z => ?_) (fun g z t => ?_) hg
    · have h : Continuous fun p : ℝ × Outer => smallFlow i (S⁻¹ * p.1) p.2.2.2 :=
        ((continuous_smallFlow i).comp (continuous_const.mul continuous_fst)).clm_apply
          (continuous_snd.comp (continuous_snd.comp continuous_snd))
      exact (continuous_fst.comp continuous_snd).prodMk
        ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk h)
    · exact (MeasurePreserving.id (volume : Measure ℝ)).prod
        ((MeasurePreserving.id (volume : Measure (ℝ × ℝ))).prod (measurePreserving_sphere S i _))
    · simp [smallFlow_apply]
    · rw [mul_neg, smallFlow_neg_apply]
    · set y := z.2.2 with hy
      have h₁ := ((joinedSmoothAlgebra_contDiff g).differentiable (by simp)
        (z.1, z.2.1, smallFlow i (S⁻¹ * t) y)).hasFDerivAt
      have h₂ : HasDerivAt (fun t : ℝ => smallFlow i (S⁻¹ * t) y)
          (S⁻¹ • joinedRotation i (smallFlow i (S⁻¹ * t) y)) t := by
        have h := (hasDerivAt_smallFlow i (S⁻¹ * t) y).scomp t ((hasDerivAt_id t).const_mul S⁻¹)
        refine h.congr_deriv ?_
        rw [mul_one, smallFlow_apply, map_add, map_add, map_smul, map_smul, rotation_cube]
        module
      have h₃ : HasDerivAt (fun t : ℝ => ((z.1, z.2.1, smallFlow i (S⁻¹ * t) y) : Outer))
          (0, 0, S⁻¹ • joinedRotation i (smallFlow i (S⁻¹ * t) y)) t :=
        (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk h₂)
      refine (h₁.comp_hasDerivAt t h₃).congr_deriv ?_
      change _ = fderiv ℝ (g : Outer → ℝ) (z.1, z.2.1, smallFlow i (S⁻¹ * t) y)
        (0 + joinedOuterRotation S i (z.1, z.2.1, smallFlow i (S⁻¹ * t) y))
      rw [zero_add, joinedOuterRotation_apply]

end OuterLetters

end NLW
