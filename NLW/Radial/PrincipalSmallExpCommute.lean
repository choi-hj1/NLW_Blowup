module

public import NLW.Radial.PrincipalSmallRotation

import all NLW.Radial.PrincipalSmallExpPlane
import all NLW.Radial.PrincipalSmallRotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The average over the rotations commutes with all rotations

Appendix B.1. The rotation with vector `v` conjugates the rotation with vector `w` to the rotation
with the rotated vector. Hence the average over a law which is invariant under the isometries
commutes with the flow of every rotation vector, not only with the three scaled rotations.
-/

public section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NLW

private theorem cross_jacobi (v a b : Space) : smallCross v (smallCross a b) =
    smallCross (smallCross v a) b + smallCross a (smallCross v b) := by
  ext i
  rw [PiLp.add_apply]
  simp only [smallCross_apply]
  fin_cases i <;> simp <;> ring

private theorem hasDerivAt_cross {a b : ℝ → Space} {a' b' : Space} {t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) : HasDerivAt (fun t => smallCross (a t) (b t))
      (smallCross a' (b t) + smallCross (a t) b') t := by
  let L : Space →ₗ[ℝ] (Space →L[ℝ] Space) :=
    { toFun := smallCross
      map_add' := smallCross_add
      map_smul' := smallCross_smul }
  have h : HasDerivAt (fun t => smallCross (a t)) (smallCross a') t :=
    L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ha
  exact h.clm_apply hb

/-- The rotation with vector `v` preserves the cross product. -/
theorem smallExp_smallCross (v a b : Space) :
    smallExp v (smallCross a b) = smallCross (smallExp v a) (smallExp v b) := by
  have hγ (t : ℝ) : HasDerivAt (fun t : ℝ => smallCross (smallExp (t • v) a) (smallExp (t • v) b))
      (smallCross v (smallCross (smallExp (t • v) a) (smallExp (t • v) b))) t := by
    rw [cross_jacobi]
    exact hasDerivAt_cross (hasDerivAt_smallExp v a t) (hasDerivAt_smallExp v b t)
  have h := exp_unique hγ 1
  simp only [one_smul, zero_smul, smallExp_zero] at h
  exact h.symm

/-- The rotation with vector `v` conjugates the rotation with vector `w` to the rotation with the
rotated vector. -/
theorem smallExp_smallExp (v w z : Space) :
    smallExp v (smallExp w z) = smallExp (smallExp v w) (smallExp v z) := by
  have hγ (t : ℝ) : HasDerivAt (fun t : ℝ => smallExp v (smallExp (t • w) z))
      (smallCross (smallExp v w) (smallExp v (smallExp (t • w) z))) t := by
    rw [← smallExp_smallCross]
    exact (smallExp v).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_smallExp w z t)
  have h := exp_unique hγ 1
  simpa only [one_smul, zero_smul, smallExp_zero] using h

/-- The flow of the rotation vector `v` conjugates the flow of the vector `w` to the flow of the
rotated vector. -/
theorem smallExpFlow_smallExpFlow (S : ℝ) (v w : Space) (s t : ℝ) (y : UnitSphere) :
    (smallExpFlow S (smallExp ((S⁻¹ * s) • v) w)).map t ((smallExpFlow S v).map s y) =
      (smallExpFlow S v).map s ((smallExpFlow S w).map t y) := by
  apply Subtype.ext
  change smallExp ((S⁻¹ * t) • smallExp ((S⁻¹ * s) • v) w) (smallExp ((S⁻¹ * s) • v) y) =
    smallExp ((S⁻¹ * s) • v) (smallExp ((S⁻¹ * t) • w) y)
  rw [smallExp_smallExp _ ((S⁻¹ * t) • w), map_smul]

private theorem auxFlow_conj (S : ℝ) (Ω Ω' : ℝ × ℝ) (v w : SmallVector) (s t : ℝ) (z : SmallLine) :
    (smallAuxFlow S Ω' (some (smallVectorMap (smallExp ((S⁻¹ * s) • (v : Space))) w))).map t
        ((smallAuxFlow S Ω (some v)).map s z) =
      (smallAuxFlow S Ω (some v)).map s ((smallAuxFlow S Ω' (some w)).map t z) := by
  rw [smallAuxFlow_rotation, smallAuxFlow_rotation, smallAuxFlow_rotation, smallAuxFlow_rotation]
  exact congrArg (fun y => (z.1, z.2.1, y)) (smallExpFlow_smallExpFlow S v w s t z.2.2)

variable {S τ : ℝ} {Ω Ω' : ℝ × ℝ} {ν : Measure SmallVector} [IsProbabilityMeasure ν]

/-- The average over the rotations commutes with the flow of every rotation vector. -/
theorem smallRotationMean_vector (hν : SmallRotationLaw ν) (v : SmallVector) (t : ℝ)
    (u : Lp ℝ 2 (smallLineMeasure S)) :
    (smallAuxFlow S Ω (some v)).lpFlow.act t (smallRotationMean S Ω' τ ν u) =
      smallRotationMean S Ω' τ ν ((smallAuxFlow S Ω (some v)).lpFlow.act t u) := by
  let F := (smallAuxFlow S Ω (some v)).lpFlow.act t
  have hT := continuous_smallRotationMember S Ω' τ
  have h₁ : F (smallRotationMean S Ω' τ ν u) = ∫ w, F (smallRotationMember S Ω' τ w u) ∂ν :=
    map_smallFamilyAverage ν (T := smallRotationMember S Ω' τ) hT F.toContinuousLinearMap u
  have hc : Continuous fun w => F (smallRotationMember S Ω' τ w u) := F.continuous.comp (hT u)
  rw [h₁, ← integral_vectorMap hν (smallExp ((S⁻¹ * t) • (v : Space))) hc]
  exact integral_congr_ae (ae_of_all _ fun w => SmallPointFlow.lpFlow_conj
    (smallAuxFlow S Ω (some v))
    (smallAuxFlow S Ω' (some (smallVectorMap (smallExp ((S⁻¹ * t) • (v : Space))) w)))
    (smallAuxFlow S Ω (some v)) (smallAuxFlow S Ω' (some w)) (auxFlow_conj S Ω Ω' v w t τ) u)

end NLW
