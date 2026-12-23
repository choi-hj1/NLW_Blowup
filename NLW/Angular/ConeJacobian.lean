module

public import NLW.Statement
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Change of variables in the northern radial cone

The parameter coordinates are radius, then the two coordinates of the projection of
a unit vector onto the equatorial plane. Both sides use three-dimensional Euclidean volume.
-/

public section

open Set MeasureTheory
open scoped ENNReal Matrix

namespace NLW

/-- The open domain of the northern cone chart, in radius and disk coordinates. -/
@[expose] def northConeDomain : Set Space :=
  {p | 0 < p 0 ∧ p 1 ^ 2 + p 2 ^ 2 < 1}

/-- The open half-space on the northern side of the equatorial plane. -/
@[expose] def northHalfSpace : Set Space :=
  {q | 0 < q 2}

/-- The height of the unit vector above the equatorial disk. -/
@[expose] noncomputable def northConeHeight (p : Space) : ℝ :=
  Real.sqrt (1 - p 1 ^ 2 - p 2 ^ 2)

/-- The northern cone chart multiplies the unit vector over the disk by its radius. -/
@[expose] noncomputable def northCone (p : Space) : Space :=
  p 0 • !₂[p 1, p 2, northConeHeight p]

/-- On the positive-height half-space, take the radius and the projected unit coordinates. -/
@[expose] noncomputable def northConeInverse (q : Space) : Space :=
  !₂[‖q‖, q 0 / ‖q‖, q 1 / ‖q‖]

/-- The chart domain is open. -/
theorem isOpen_northConeDomain : IsOpen northConeDomain := by
  exact (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).inter
    (isOpen_lt (((EuclideanSpace.proj 1).continuous.pow 2).add
      ((EuclideanSpace.proj 2).continuous.pow 2)) continuous_const)

private theorem northCone_radicand_pos {p : Space} (hp : p ∈ northConeDomain) :
    0 < 1 - p 1 ^ 2 - p 2 ^ 2 :=
  by
    rw [sub_sub]
    exact sub_pos.mpr hp.2

/-- The hemisphere height is strictly positive throughout the chart domain. -/
theorem northConeHeight_pos {p : Space} (hp : p ∈ northConeDomain) :
    0 < northConeHeight p :=
  Real.sqrt_pos.2 (northCone_radicand_pos hp)

private theorem northConeHeight_sq {p : Space} (hp : p ∈ northConeDomain) :
    northConeHeight p ^ 2 = 1 - p 1 ^ 2 - p 2 ^ 2 :=
  Real.sq_sqrt (northCone_radicand_pos hp).le

private theorem space_norm_sq (q : Space) : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- The Euclidean length of the cone chart value is its radius coordinate. -/
theorem norm_northCone {p : Space} (hp : p ∈ northConeDomain) : ‖northCone p‖ = p 0 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hp.1.le, space_norm_sq]
  change (p 0 * p 1) ^ 2 + (p 0 * p 2) ^ 2 + (p 0 * northConeHeight p) ^ 2 = p 0 ^ 2
  rw [mul_pow, mul_pow, mul_pow, northConeHeight_sq hp]
  ring

/-- The cone chart takes its open domain into the positive-height half-space. -/
theorem mapsTo_northCone : MapsTo northCone northConeDomain northHalfSpace :=
  fun _ hp => mul_pos hp.1 (northConeHeight_pos hp)

/-- The inverse takes the positive-height half-space into the chart domain. -/
theorem mapsTo_northConeInverse : MapsTo northConeInverse northHalfSpace northConeDomain := by
  intro q hq
  change 0 < q 2 at hq
  have hn : 0 < ‖q‖ := norm_pos_iff.mpr (fun he => hq.ne' (by rw [he]; rfl))
  refine ⟨hn, ?_⟩
  change (q 0 / ‖q‖) ^ 2 + (q 1 / ‖q‖) ^ 2 < 1
  rw [div_pow, div_pow, ← add_div, div_lt_one (pow_pos hn 2), space_norm_sq]
  exact lt_add_of_pos_right _ (sq_pos_of_pos hq)

/-- Recover the parameter point from its cone chart value. -/
theorem northConeInverse_northCone {p : Space} (hp : p ∈ northConeDomain) :
    northConeInverse (northCone p) = p := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact norm_northCone hp
  · change p 0 * p 1 / ‖northCone p‖ = p 1
    rw [norm_northCone hp, mul_div_cancel_left₀ _ hp.1.ne']
  · change p 0 * p 2 / ‖northCone p‖ = p 2
    rw [norm_northCone hp, mul_div_cancel_left₀ _ hp.1.ne']

/-- Applying the chart to the inverse recovers every point of positive height. -/
theorem northCone_northConeInverse {q : Space} (hq : q ∈ northHalfSpace) :
    northCone (northConeInverse q) = q := by
  have hp := mapsTo_northConeInverse hq
  have hn : 0 < ‖q‖ := hp.1
  have hx : (northCone (northConeInverse q)) 0 = q 0 := by
    change ‖q‖ * (q 0 / ‖q‖) = q 0
    exact mul_div_cancel₀ _ hn.ne'
  have hy : (northCone (northConeInverse q)) 1 = q 1 := by
    change ‖q‖ * (q 1 / ‖q‖) = q 1
    exact mul_div_cancel₀ _ hn.ne'
  have hz : (northCone (northConeInverse q)) 2 = q 2 := by
    rw [← sq_eq_sq₀ (mapsTo_northCone hp).le (show 0 ≤ q 2 from le_of_lt hq)]
    have hnorm := norm_northCone hp
    change ‖northCone (northConeInverse q)‖ = ‖q‖ at hnorm
    have hsq := congrArg (fun t : ℝ => t ^ 2) hnorm
    rw [space_norm_sq, space_norm_sq, hx, hy] at hsq
    exact add_left_cancel hsq
  apply PiLp.ext
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

/-- The northern cone chart is injective on its domain. -/
theorem injOn_northCone : InjOn northCone northConeDomain := by
  intro p hp q hq he
  rw [← northConeInverse_northCone hp, ← northConeInverse_northCone hq, he]

/-- The northern cone chart fills precisely the open positive-height half-space. -/
theorem image_northCone : northCone '' northConeDomain = northHalfSpace := by
  refine Subset.antisymm (mapsTo_northCone.image_subset) ?_
  intro q hq
  exact ⟨northConeInverse q, mapsTo_northConeInverse hq, northCone_northConeInverse hq⟩

/-- The matrix of the northern cone differential in the standard Euclidean bases. -/
@[expose] noncomputable def northConeMatrix (p : Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![p 1, p 0, 0;
     p 2, 0, p 0;
     northConeHeight p, -(p 0 * p 1) / northConeHeight p, -(p 0 * p 2) / northConeHeight p]

/-- The continuous linear differential represented by the cone Jacobian matrix. -/
@[expose] noncomputable def northConeDifferential (p : Space) : Space →L[ℝ] Space :=
  (northConeMatrix p).toEuclideanLin.toContinuousLinearMap

/-- The cone map has the stated Fréchet derivative throughout the open chart domain. -/
theorem hasFDerivAt_northCone {p : Space} (hp : p ∈ northConeDomain) :
    HasFDerivAt northCone (northConeDifferential p) p := by
  let P (i : Fin 3) : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  have hcoord (i : Fin 3) : HasFDerivAt (fun q : Space => q i) (P i) p :=
    (P i).hasFDerivAt
  have hheight := (((hasFDerivAt_const (c := (1 : ℝ)) p).sub ((hcoord 1).pow 2)).sub
    ((hcoord 2).pow 2)).sqrt (northCone_radicand_pos hp).ne'
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have hpi : HasFDerivAt (fun q => e (northCone q))
      (e.toContinuousLinearMap.comp (northConeDifferential p)) p := by
    apply hasFDerivAt_pi''
    intro i
    fin_cases i
    · convert (hcoord 0).mul (hcoord 1) using 1
      · rfl
      ext v
      change ((northConeMatrix p) *ᵥ v.ofLp) 0 = p 0 * v 1 + p 1 * v 0
      simp only [northConeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    · convert (hcoord 0).mul (hcoord 2) using 1
      · rfl
      ext v
      change ((northConeMatrix p) *ᵥ v.ofLp) 1 = p 0 * v 2 + p 2 * v 0
      simp only [northConeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    · convert (hcoord 0).mul hheight using 1
      · rfl
      ext v
      change ((northConeMatrix p) *ᵥ v.ofLp) 2 =
        p 0 * ((1 / (2 * northConeHeight p)) *
          (0 - (2 • p 1 ^ (2 - 1)) * v 1 - (2 • p 2 ^ (2 - 1)) * v 2)) +
          northConeHeight p * v 0
      simp only [northConeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Nat.reduceSub, pow_one, two_smul]
      field_simp [(northConeHeight_pos hp).ne']
      ring
  have he : (e.symm : (Fin 3 → ℝ) → Space) ∘ (fun q => e (northCone q)) = northCone :=
    funext fun q => e.symm_apply_apply (northCone q)
  simpa only [ContinuousLinearEquiv.coe_coe, he, ← ContinuousLinearMap.comp_assoc,
    ContinuousLinearEquiv.coe_symm_comp_coe, ContinuousLinearMap.id_comp] using
    e.symm.toContinuousLinearMap.hasFDerivAt.comp p hpi

/-- The determinant of the cone differential is radius squared divided by hemisphere height. -/
theorem det_northConeDifferential {p : Space} (hp : p ∈ northConeDomain) :
    (northConeDifferential p).det = p 0 ^ 2 / northConeHeight p := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  change LinearMap.det ((northConeMatrix p).toEuclideanLin) = _
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  rw [← LinearMap.det_toMatrix b, LinearMap.toMatrix_toLin, Matrix.det_fin_three]
  simp only [northConeMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, sub_zero, add_zero]
  field_simp [(northConeHeight_pos hp).ne']
  linear_combination (p 0 ^ 2) * northConeHeight_sq hp

/-- The absolute determinant of the actual Fréchet derivative is the cone volume density. -/
theorem abs_det_fderiv_northCone {p : Space} (hp : p ∈ northConeDomain) :
    |(fderiv ℝ northCone p).det| = p 0 ^ 2 / northConeHeight p := by
  rw [(hasFDerivAt_northCone hp).fderiv, det_northConeDifferential hp,
    abs_of_nonneg (div_nonneg (sq_nonneg _) (northConeHeight_pos hp).le)]

/-- Northern cone substitution for Bochner integrals with standard Euclidean volume. -/
theorem integral_northHalfSpace_eq_northCone {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : Space → F) :
    (∫ q in northHalfSpace, g q) =
      ∫ p in northConeDomain, (p 0 ^ 2 / northConeHeight p) • g (northCone p) := by
  rw [← image_northCone]
  calc
    _ = ∫ p in northConeDomain, |(fderiv ℝ northCone p).det| • g (northCone p) :=
      integral_image_eq_integral_abs_det_fderiv_smul volume isOpen_northConeDomain.measurableSet
        (f' := fderiv ℝ northCone) (fun _ hp => by
          rw [(hasFDerivAt_northCone hp).fderiv]
          exact (hasFDerivAt_northCone hp).hasFDerivWithinAt) injOn_northCone g
    _ = _ := setIntegral_congr_fun isOpen_northConeDomain.measurableSet fun _ hp => by
      rw [abs_det_fderiv_northCone hp]

/-- Northern cone substitution for nonnegative Lebesgue integrals. -/
theorem lintegral_northHalfSpace_eq_northCone (g : Space → ℝ≥0∞) :
    (∫⁻ q in northHalfSpace, g q) =
      ∫⁻ p in northConeDomain, ENNReal.ofReal (p 0 ^ 2 / northConeHeight p) * g (northCone p) := by
  rw [← image_northCone]
  calc
    _ = ∫⁻ p in northConeDomain, ENNReal.ofReal |(fderiv ℝ northCone p).det| * g (northCone p) :=
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume isOpen_northConeDomain.measurableSet
        (f' := fderiv ℝ northCone) (fun _ hp => by
          rw [(hasFDerivAt_northCone hp).fderiv]
          exact (hasFDerivAt_northCone hp).hasFDerivWithinAt) injOn_northCone g
    _ = _ := setLIntegral_congr_fun isOpen_northConeDomain.measurableSet fun _ hp => by
      rw [abs_det_fderiv_northCone hp]

end NLW
