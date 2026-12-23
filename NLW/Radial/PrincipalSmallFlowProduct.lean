module

public import NLW.Radial.PrincipalSmallSpace
public import NLW.Radial.OuterAverage
public import NLW.Radial.JoinPairings
public import NLW.Cauchy.Rotation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The radial, phase and rotation flows on the outer interval

Section 5.3 (the fields `Y_i`), and Lemma 5.6. The derivatives `∂ₓ`, `∂_Ω` and the three rotations
divided by the angular radius are the generators of continuous measure-preserving flows on the
product of the line, the phase torus and the sphere. The line replaces the outer interval: the
operators and tests are supported away from the left endpoint, and the field is continued through
the interface in the same coordinates.
-/

public section

open MeasureTheory Set

namespace NLW

section Product

variable {X Z : Type*} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Z]
  [MeasurableSpace Z] {μ : Measure X} {ν : Measure Z}

/-- A flow in the first factor. -/
@[expose] def SmallPointFlow.fst [SFinite μ] [SFinite ν] (φ : SmallPointFlow X μ) :
    SmallPointFlow (X × Z) (μ.prod ν) where
  map t z := (φ.map t z.1, z.2)
  continuous_map := (φ.continuous_map.comp (continuous_fst.prodMk
    (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)
  map_zero z := Prod.ext (φ.map_zero z.1) rfl
  map_add s t z := Prod.ext (φ.map_add s t z.1) rfl
  measurePreserving t := (φ.measurePreserving t).prod (MeasurePreserving.id ν)

/-- A flow in the second factor. -/
@[expose] def SmallPointFlow.snd [SFinite μ] [SFinite ν] (φ : SmallPointFlow Z ν) :
    SmallPointFlow (X × Z) (μ.prod ν) where
  map t z := (z.1, φ.map t z.2)
  continuous_map := (continuous_fst.comp continuous_snd).prodMk (φ.continuous_map.comp
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  map_zero z := Prod.ext rfl (φ.map_zero z.2)
  map_add s t z := Prod.ext rfl (φ.map_add s t z.2)
  measurePreserving t := (MeasurePreserving.id μ).prod (φ.measurePreserving t)

/-- A flow preserves every multiple of its measure. -/
@[expose] def SmallPointFlow.smul (φ : SmallPointFlow X μ) (c : NNReal) :
    SmallPointFlow X (c • μ) where
  map := φ.map
  continuous_map := φ.continuous_map
  map_zero := φ.map_zero
  map_add := φ.map_add
  measurePreserving t := (φ.measurePreserving t).smul_measure (c : ENNReal)

end Product

/-- Translation of the radial line. -/
@[expose] def smallLineFlow : SmallPointFlow ℝ volume where
  map t x := x + t
  continuous_map := continuous_snd.add continuous_fst
  map_zero := add_zero
  map_add s t x := (add_assoc x s t).symm
  measurePreserving t := measurePreserving_add_right volume t

/-- The phase flow with velocity `Ω`. -/
@[expose] noncomputable def smallPhaseFlow (Ω : ℝ × ℝ) :
    SmallPointFlow OuterTorus outerTorusMeasure where
  map t θ := θ + outerPhaseShift Ω t
  continuous_map := continuous_snd.add <| Continuous.comp
    (((AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id)).prodMk
      ((AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id))) continuous_fst
  map_zero θ := by simp [outerPhaseShift]
  map_add s t θ := by
    simp only [outerPhaseShift, mul_add, AddCircle.coe_add]
    rw [add_assoc]
    rfl
  measurePreserving t := by
    unfold outerTorusMeasure
    exact (measurePreserving_add_right volume _).prod (measurePreserving_add_right volume _)

/-- The two indices of each of the coordinate planes `(0, 1)`, `(1, 2)`, `(2, 0)` are different. -/
theorem smallPlane_ne (k : Fin 3) : k ≠ k + 1 := by decide +revert

private theorem rotPlane_add (i j : Fin 3) (h : i ≠ j) (s t : ℝ) (x : Space) :
    rotPlane i j h (s + t) x = rotPlane i j h t (rotPlane i j h s x) := by
  apply PiLp.ext
  intro k
  simp only [rot_plane_apply, ite_true, ite_eq_right h.symm, Real.cos_add, Real.sin_add]
  split_ifs <;> ring

/-- The rotation in the plane `(k, k + 1)` with speed `S⁻¹`. -/
@[expose] noncomputable def smallRotationFlow (S : ℝ) (k : Fin 3) :
    SmallPointFlow UnitSphere sphereProb where
  map t y := sphereMap (rotPlane k (k + 1) (smallPlane_ne k) (S⁻¹ * t)) y
  continuous_map := Continuous.subtype_mk ((continuous_rot_plane k (k + 1) (smallPlane_ne k)).comp
    ((continuous_const.mul continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))) _
  map_zero y := Subtype.ext <| by
    change rotPlane k (k + 1) (smallPlane_ne k) (S⁻¹ * 0) (y : Space) = y
    rw [mul_zero, rot_plane_zero_apply]
  map_add s t y := Subtype.ext <| by
    change rotPlane k (k + 1) (smallPlane_ne k) (S⁻¹ * (s + t)) (y : Space) = _
    rw [mul_add, rotPlane_add]
    rfl
  measurePreserving t := measurePreserving_sphereMap _

/-- The indices of the derivatives on the outer interval: `none` for `∂ₓ`, `some none` for `∂_Ω`,
and `some (some k)` for the rotation in the plane `(k, k + 1)` divided by the angular radius. -/
abbrev SmallDirection := Option (Option (Fin 3))

/-- The product of the radial line, the phase torus and the sphere. -/
abbrev SmallLine := ℝ × (OuterTorus × UnitSphere)

/-- The measure of the outer interval, extended to the line. -/
@[expose] noncomputable def smallLineMeasure (S : ℝ) : Measure SmallLine :=
  (volume : Measure ℝ).prod (joinedAngularArea S • outerTransverseMeasure)

/-- The flows of `∂ₓ`, `∂_Ω` and the scaled rotations. -/
@[expose] noncomputable def smallOuterFlow (S : ℝ) (Ω : ℝ × ℝ) :
    SmallDirection → SmallPointFlow SmallLine (smallLineMeasure S)
  | none => smallLineFlow.fst
  | some none => (((smallPhaseFlow Ω).fst (ν := sphereProb)).smul (joinedAngularArea S)).snd
  | some (some k) =>
      (((smallRotationFlow S k).snd (μ := outerTorusMeasure)).smul (joinedAngularArea S)).snd

theorem smallOuterFlow_radial (S : ℝ) (Ω : ℝ × ℝ) (t : ℝ) (z : SmallLine) :
    (smallOuterFlow S Ω none).map t z = (z.1 + t, z.2) := rfl

theorem smallOuterFlow_phase (S : ℝ) (Ω : ℝ × ℝ) (t : ℝ) (z : SmallLine) :
    (smallOuterFlow S Ω (some none)).map t z = (z.1, z.2.1 + outerPhaseShift Ω t, z.2.2) := rfl

theorem smallOuterFlow_rotation (S : ℝ) (Ω : ℝ × ℝ) (k : Fin 3) (t : ℝ) (z : SmallLine) :
    (smallOuterFlow S Ω (some (some k))).map t z =
      (z.1, z.2.1, sphereMap (rotPlane k (k + 1) (smallPlane_ne k) (S⁻¹ * t)) z.2.2) := rfl

/-- The radial flow commutes with all the flows. -/
theorem smallOuterFlow_radial_comm (S : ℝ) (Ω : ℝ × ℝ) (i : SmallDirection) (s t : ℝ)
    (z : SmallLine) : (smallOuterFlow S Ω none).map s ((smallOuterFlow S Ω i).map t z) =
      (smallOuterFlow S Ω i).map t ((smallOuterFlow S Ω none).map s z) := by
  rcases i with _ | _ | k
  · exact Prod.ext (add_right_comm z.1 t s) rfl
  · rfl
  · rfl

/-- The phase flow commutes with all the flows. -/
theorem smallOuterFlow_phase_comm (S : ℝ) (Ω : ℝ × ℝ) (i : SmallDirection) (s t : ℝ)
    (z : SmallLine) : (smallOuterFlow S Ω (some none)).map s ((smallOuterFlow S Ω i).map t z) =
      (smallOuterFlow S Ω i).map t ((smallOuterFlow S Ω (some none)).map s z) := by
  rcases i with _ | _ | k
  · rfl
  · exact Prod.ext rfl (Prod.ext (add_right_comm z.2.1 _ _) rfl)
  · rfl

end NLW
