module

public import NLW.Acoustic.ShiftedOuterSystemRealization
public import NLW.Acoustic.ShiftedWordLimitAssembly
public import NLW.Acoustic.ShiftedTorusContinuation
import all NLW.Acoustic.ShiftedTorusContinuation
import all NLW.Cauchy.Sphere
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Ring

/-! # Tangential derivatives of continuous acoustic matrix multipliers -/

public section

namespace NLW

open Filter

local notation "X" => OuterTorus × UnitSphere
local notation "flow" => fun J i s => torusSphereTransform
  (shiftedAcousticTangentialPhase i s) (shiftedAcousticTangentialRotation J i s)

local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

private theorem finite_trial_rot_plane_add (i j : Fin 3) (hij : i ≠ j)
    (r s : ℝ) (x : Space) :
    rotPlane i j hij (r + s) x = rotPlane i j hij r (rotPlane i j hij s x) := by
  apply PiLp.ext
  intro k
  simp only [rot_plane_apply, ite_eq_right hij, ite_eq_right hij.symm, Real.sin_add, Real.cos_add]
  split_ifs <;> ring

private theorem finite_trial_multiplier_flow_add (J : ℝ) (i : ShiftedAcousticTangentialLetter)
    (r s : ℝ) (x : X) :
    flow J i (r + s) x = flow J i r (flow J i s x) := by
  let θ := shiftedAcousticTangentialPhase i
  let Q := shiftedAcousticTangentialRotation J i
  have hθ : θ (r + s) = θ s + θ r := by
    rw [add_comm r s]
    cases i with
    | inl i =>
      simp only [θ, shiftedAcousticTangentialPhase, outerPhaseShift, mul_add, AddCircle.coe_add,
        Prod.mk_add_mk]
    | inr i => simp [θ, shiftedAcousticTangentialPhase]
  have hQ (y : Space) : Q (r + s) y = Q r (Q s y) := by
    cases i with
    | inl i => rfl
    | inr i =>
      change rotPlane i (i + 1) (ne_fin_three_succ i) (J⁻¹ * (r + s)) y = _
      rw [mul_add]
      exact finite_trial_rot_plane_add _ _ _ _ _ _
  apply Prod.ext
  · change x.1 + θ (r + s) = (x.1 + θ s) + θ r
    rw [hθ, add_assoc]
  · exact Subtype.ext (hQ x.2)

/-- A continuous matrix field with pointwise derivative at zero along one
tangential flow has the corresponding shifted coefficient derivative on the
acoustic section space. The coefficient derivative is taken in operator norm. -/
theorem hasShiftedCoefficientDeriv_continuous_matrix_multiplier
    (J : ℝ) (i : ShiftedAcousticTangentialLetter)
    (A B : C(X, Fin 6 → Fin 6 → ℝ))
    (h : ∀ x, HasDerivAt (fun s => A (flow J i s x)) (B x) 0) :
    HasShiftedCoefficientDeriv J i
      (continuousMatrixMultiplier (ν := outerTransverseMeasure) A)
      (continuousMatrixMultiplier (ν := outerTransverseMeasure) B) := by
  have hpoint (s : ℝ) (x : X) :
      HasDerivAt (fun r => A (flow J i r x)) (B (flow J i s x)) s := by
    have hbase : HasDerivAt (fun r => A (flow J i r (flow J i s x)))
        (B (flow J i s x)) (s - s) := by
      rw [sub_self]
      exact h (flow J i s x)
    have ht := hbase.comp_sub_const s s
    refine ht.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    change A (flow J i r x) = A (flow J i (r - s) (flow J i s x))
    rw [← finite_trial_multiplier_flow_add, sub_add_cancel]
  have hd := hasDerivAt_shifted_outer_multiplier_of_pointwise J i A B hpoint
  have hzero : A.comp (flow J i 0) = A := by
    ext x : 1
    change A (flow J i 0 x) = A x
    congr 1
    cases i <;> simp [shiftedAcousticTangentialPhase, shiftedAcousticTangentialRotation,
      torusSphereTransform, sphereMap, outerPhaseShift]
    change (x.1 + (0 : OuterTorus), x.2) = x
    rw [add_zero]
  refine ⟨fun s => continuousMatrixMultiplier (A.comp (flow J i s)),
    congrArg (continuousMatrixMultiplier (ν := outerTransverseMeasure)) hzero, hd, ?_⟩
  intro u
  exact Eventually.of_forall fun s => shifted_acoustic_pullback_matrix_multiplier _ _ A u

end NLW
