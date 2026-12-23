module

public import NLW.Radial.PrincipalSmallOuter
public import Mathlib.Analysis.Normed.Algebra.Exponential

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Small rotations in exponential coordinates

Appendix B.1: the kernel of the averages over rotations depends only on the angle of the rotation,
that is, on the length of its vector in exponential coordinates on the rotation group. The rotation
with vector `v` is the exponential of the cross product with `v`. The exponential along a line is a
flow on the sphere. That a rotation in a coordinate plane conjugates the rotation with vector `v` to
the one with the rotated vector is proved in `NLW.Radial.PrincipalSmallExpPlane`
(`rotPlane_smallExp`).
-/

public section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NLW

private noncomputable def crossLinear (v : Space) : Space →ₗ[ℝ] Space where
  toFun z := WithLp.toLp 2 fun i => v (i + 1) * z (i + 2) - v (i + 2) * z (i + 1)
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply]
    ring
  map_smul' r x := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The cross product with `v`. -/
noncomputable def smallCross (v : Space) : Space →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap (crossLinear v)

theorem smallCross_apply (v z : Space) (i : Fin 3) :
    smallCross v z i = v (i + 1) * z (i + 2) - v (i + 2) * z (i + 1) := by
  unfold smallCross
  rfl

theorem smallCross_smul (r : ℝ) (v : Space) : smallCross (r • v) = r • smallCross v := by
  ext z i
  change _ = r * smallCross v z i
  rw [smallCross_apply, smallCross_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
    smul_eq_mul]
  ring

theorem smallCross_add (v w : Space) : smallCross (v + w) = smallCross v + smallCross w := by
  ext z i
  change _ = smallCross v z i + smallCross w z i
  rw [smallCross_apply, smallCross_apply, smallCross_apply, PiLp.add_apply, PiLp.add_apply]
  ring

theorem continuous_smallCross : Continuous smallCross := by
  let f : Space →ₗ[ℝ] (Space →L[ℝ] Space) :=
    { toFun := smallCross
      map_add' := smallCross_add
      map_smul' := smallCross_smul }
  exact f.continuous_of_finiteDimensional

/-- The cross product is orthogonal to its second factor. -/
theorem inner_smallCross_self (v z : Space) : ⟪z, smallCross v z⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [smallCross_apply, Real.inner_apply]
  change z 0 * (v 1 * z 2 - v 2 * z 1) + z 1 * (v 2 * z 0 - v 0 * z 2) +
    z 2 * (v 0 * z 1 - v 1 * z 0) = 0
  ring

private theorem hasDerivAt_exp_cross (v z : Space) (t : ℝ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • smallCross v) z)
      (smallCross v (NormedSpace.exp (t • smallCross v) z)) t :=
  ((ContinuousLinearMap.apply ℝ Space z).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (smallCross v) t))

private theorem exp_cross_zero : NormedSpace.exp (smallCross 0) = ContinuousLinearMap.id ℝ Space := by
  have h : smallCross 0 = 0 := by
    ext z i
    change smallCross 0 z i = 0
    simp only [smallCross_apply, PiLp.zero_apply, zero_mul, sub_self]
  rw [h, NormedSpace.exp_zero, ContinuousLinearMap.one_def]

private theorem norm_exp_cross (v z : Space) : ‖NormedSpace.exp (smallCross v) z‖ = ‖z‖ := by
  let f : ℝ → ℝ := fun t => ‖NormedSpace.exp (t • smallCross v) z‖ ^ 2
  have hf (t : ℝ) : HasDerivAt f 0 t := by
    refine (hasDerivAt_exp_cross v z t).norm_sq.congr_deriv ?_
    rw [inner_smallCross_self, mul_zero]
  have h : ‖NormedSpace.exp ((1 : ℝ) • smallCross v) z‖ ^ 2 =
      ‖NormedSpace.exp ((0 : ℝ) • smallCross v) z‖ ^ 2 :=
    is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt) (fun t => (hf t).deriv) 1 0
  rw [← smallCross_smul, ← smallCross_smul, one_smul, zero_smul, exp_cross_zero] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

private theorem exp_cross_add (v : Space) (s t : ℝ) :
    NormedSpace.exp (smallCross ((s + t) • v)) =
      (NormedSpace.exp (smallCross (t • v))).comp (NormedSpace.exp (smallCross (s • v))) := by
  let _ : NormedAlgebra ℚ (Space →L[ℝ] Space) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hc : Commute (smallCross (t • v)) (smallCross (s • v)) := by
    change smallCross (t • v) * smallCross (s • v) = smallCross (s • v) * smallCross (t • v)
    ext z i
    change smallCross (t • v) (smallCross (s • v) z) i = smallCross (s • v) (smallCross (t • v) z) i
    simp only [smallCross_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [add_smul, add_comm, smallCross_add, NormedSpace.exp_add_of_commute hc]
  rfl

private theorem exp_cross_neg (v z : Space) :
    NormedSpace.exp (smallCross (-v)) (NormedSpace.exp (smallCross v) z) = z := by
  have h := exp_cross_add v 1 (-1)
  rw [add_neg_cancel, zero_smul, exp_cross_zero, one_smul, neg_one_smul] at h
  exact (DFunLike.congr_fun h z).symm

/-- The rotation with vector `v`. -/
noncomputable def smallExp (v : Space) : Space ≃ₗᵢ[ℝ] Space where
  toLinearEquiv :=
    { (NormedSpace.exp (smallCross v) : Space →L[ℝ] Space).toLinearMap with
      invFun := (NormedSpace.exp (smallCross (-v)) : Space →L[ℝ] Space)
      left_inv := exp_cross_neg v
      right_inv := fun z => by
        have h := exp_cross_neg (-v) z
        rw [neg_neg] at h
        exact h }
  norm_map' := norm_exp_cross v

theorem smallExp_apply (v z : Space) : smallExp v z = NormedSpace.exp (smallCross v) z := by
  unfold smallExp
  rfl

theorem smallExp_zero (z : Space) : smallExp 0 z = z := by
  rw [smallExp_apply, exp_cross_zero]
  rfl

theorem smallExp_add_smul (v z : Space) (s t : ℝ) :
    smallExp ((s + t) • v) z = smallExp (t • v) (smallExp (s • v) z) := by
  rw [smallExp_apply, smallExp_apply, smallExp_apply, exp_cross_add]
  rfl

theorem continuous_smallExp : Continuous fun z : Space × Space => smallExp z.1 z.2 := by
  let _ : NormedAlgebra ℚ (Space →L[ℝ] Space) := NormedAlgebra.restrictScalars ℚ ℝ _
  simp only [smallExp_apply]
  exact ((NormedSpace.exp_continuous.comp continuous_smallCross).comp continuous_fst).clm_apply
    continuous_snd

theorem hasDerivAt_smallExp (v z : Space) (t : ℝ) : HasDerivAt (fun t : ℝ => smallExp (t • v) z)
    (smallCross v (smallExp (t • v) z)) t := by
  simp only [smallExp_apply, smallCross_smul]
  exact hasDerivAt_exp_cross v z t

/-- The flow of rotations with vector `t v / S` on the sphere. -/
@[expose] noncomputable def smallExpFlow (S : ℝ) (v : Space) :
    SmallPointFlow UnitSphere sphereProb where
  map t y := sphereMap (smallExp ((S⁻¹ * t) • v)) y
  continuous_map := Continuous.subtype_mk (continuous_smallExp.comp
    (((continuous_const.mul continuous_fst).smul continuous_const).prodMk
      (continuous_subtypeVal.comp continuous_snd))) _
  map_zero y := Subtype.ext <| by
    change smallExp ((S⁻¹ * 0) • v) (y : Space) = y
    rw [mul_zero, zero_smul, smallExp_zero]
  map_add s t y := Subtype.ext <| by
    change smallExp ((S⁻¹ * (s + t)) • v) (y : Space) = _
    rw [mul_add, smallExp_add_smul]
    rfl
  measurePreserving t := measurePreserving_sphereMap _

private theorem cross_eq_sum (v z : Space) : smallCross v z =
    ∑ k : Fin 3, v (k + 2) • (z k • EuclideanSpace.basisFun (Fin 3) ℝ (k + 1) -
      z (k + 1) • EuclideanSpace.basisFun (Fin 3) ℝ k) := by
  ext i
  rw [smallCross_apply, Fin.sum_univ_three]
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply] <;> ring

/-- The derivative of a smooth function along the flow of rotations. -/
theorem hasDerivAt_smallExpFlow (S : ℝ) {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) (v : Space)
    (y : UnitSphere) (t : ℝ) : HasDerivAt (fun t => g ((smallExpFlow S v).map t y))
      (∑ k : Fin 3, v (k + 2) * scaledAngularWord S [(k, k + 1)] g ((smallExpFlow S v).map t y))
      t := by
  let z : Space := (smallExpFlow S v).map t y
  have h₁ := (hasDerivAt_smallExp v (y : Space) (S⁻¹ * t)).scomp t
    ((hasDerivAt_id' t).const_mul S⁻¹)
  have h₂ := ((hg.differentiable (by simp)) z).hasFDerivAt.comp_hasDerivAt t h₁
  refine h₂.congr_deriv ?_
  change fderiv ℝ g z ((S⁻¹ * 1) • smallCross v z) = _
  rw [mul_one, map_smul, cross_eq_sum, map_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul]
  change S⁻¹ * (v (k + 2) * angularDerivative k (k + 1) g z) =
    v (k + 2) * (S⁻¹ * angularDerivative k (k + 1) g z)
  ring

end NLW
