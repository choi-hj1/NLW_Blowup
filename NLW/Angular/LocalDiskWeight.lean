module

public import NLW.Angular.Determinant
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exponential weights on planar disks

The Cartesian coordinates carry product Lebesgue measure. The disk radius
and the gradient length use the Euclidean metric.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped Gradient

/-- The exponential localization weight centered at a point in the plane. -/
@[expose] noncomputable def localDiskWeight (center y : ℝ × ℝ) : ℝ :=
  Real.exp (-Real.sqrt (planarNormSq (y - center)))

/-- The open Euclidean disk in Cartesian coordinates. -/
@[expose] def localDisk (center : ℝ × ℝ) (radius : ℝ) : Set (ℝ × ℝ) :=
  {y | Real.sqrt (planarNormSq (y - center)) < radius}

/-- Euclidean length in the product coordinates agrees with the (L^2) norm. -/
theorem sqrt_planarNormSq_eq_norm_toLp (y : ℝ × ℝ) :
    Real.sqrt (planarNormSq y) = ‖WithLp.toLp 2 y‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp [planarNormSq, Real.norm_eq_abs]

/-- The logarithm of the weight is minus the Euclidean distance to the center. -/
theorem log_localDiskWeight (center y : ℝ × ℝ) :
    Real.log (localDiskWeight center y) = -Real.sqrt (planarNormSq (y - center)) :=
  Real.log_exp _

/-- The localization weight is strictly positive. -/
theorem localDiskWeight_pos (center y : ℝ × ℝ) : 0 < localDiskWeight center y :=
  Real.exp_pos _

/-- The localization weight is at most one. -/
theorem localDiskWeight_le_one (center y : ℝ × ℝ) : localDiskWeight center y ≤ 1 := by
  rw [localDiskWeight, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))

/-- The localization weight is continuous in the spatial variable. -/
theorem continuous_localDiskWeight (center : ℝ × ℝ) :
    Continuous (localDiskWeight center) := by
  unfold localDiskWeight planarNormSq
  fun_prop

/-- Euclidean disks are measurable for product Lebesgue measure. -/
theorem measurableSet_localDisk (center : ℝ × ℝ) (radius : ℝ) :
    MeasurableSet (localDisk center radius) := by
  have h : Continuous (fun y : ℝ × ℝ => Real.sqrt (planarNormSq (y - center))) := by
    unfold planarNormSq
    fun_prop
  exact (isOpen_lt h continuous_const).measurableSet

/-- On the closed unit disk about the weight center, the weight lies in `[exp (-1), 1]`. -/
theorem localDiskWeight_bounds_of_unit (center y : ℝ × ℝ)
    (hy : Real.sqrt (planarNormSq (y - center)) ≤ 1) :
    Real.exp (-1) ≤ localDiskWeight center y ∧ localDiskWeight center y ≤ 1 :=
  ⟨Real.exp_le_exp.mpr (neg_le_neg hy), localDiskWeight_le_one center y⟩

private theorem integrable_exp_neg_half_abs :
    Integrable (fun x : ℝ => Real.exp (-(|x| / 2))) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  constructor
  · refine (integrableOn_congr_fun (fun x hx => ?_) measurableSet_Iic).mpr
      (integrableOn_exp_mul_Iic (a := 1 / 2) (by norm_num) 0)
    rw [abs_of_nonpos (mem_Iic.mp hx)]
    congr 1
    ring
  · refine (integrableOn_congr_fun (fun x hx => ?_) measurableSet_Ioi).mpr
      (integrableOn_exp_mul_Ioi (a := -(1 / 2)) (by norm_num) 0)
    rw [abs_of_nonneg (mem_Ioi.mp hx).le]
    congr 1
    ring

private theorem integral_exp_neg_half_abs :
    (∫ x : ℝ, Real.exp (-(|x| / 2))) = 4 := by
  rw [integral_comp_abs (f := fun t : ℝ => Real.exp (-(t / 2)))]
  have h : (∫ x : ℝ in Ioi 0, Real.exp (-(x / 2))) = 2 := by
    have he : (fun x : ℝ => Real.exp (-(x / 2))) =
        fun x => Real.exp (-(1 / 2) * x) := by
      ext x
      congr 1
      ring
    rw [he, integral_exp_mul_Ioi (by norm_num)]
    norm_num
  rw [h]
  norm_num

private theorem localDiskWeight_le_prod (center y : ℝ × ℝ) :
    localDiskWeight center y ≤
      Real.exp (-(|y.1 - center.1| / 2)) * Real.exp (-(|y.2 - center.2| / 2)) := by
  let z := y - center
  have hsq : (Real.sqrt (planarNormSq z)) ^ 2 = planarNormSq z :=
    Real.sq_sqrt (by unfold planarNormSq; positivity)
  have h₁ : |z.1| ≤ Real.sqrt (planarNormSq z) := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, hsq, planarNormSq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h₂ : |z.2| ≤ Real.sqrt (planarNormSq z) := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, hsq, planarNormSq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change -Real.sqrt (planarNormSq z) ≤ -(|z.1| / 2) + -(|z.2| / 2)
  linarith only [h₁, h₂]

/-- The localization weight is integrable on the entire plane for every center. -/
theorem integrable_localDiskWeight (center : ℝ × ℝ) :
    Integrable (localDiskWeight center) := by
  have hprod := (integrable_exp_neg_half_abs.comp_sub_right center.1).mul_prod
    (integrable_exp_neg_half_abs.comp_sub_right center.2)
  rw [← Measure.volume_eq_prod] at hprod
  refine hprod.mono' (continuous_localDiskWeight center).aestronglyMeasurable ?_
  exact ae_of_all _ fun y => by
    simpa only [Real.norm_eq_abs, abs_of_pos (localDiskWeight_pos center y)] using
      localDiskWeight_le_prod center y

/-- The total mass on the plane is bounded by the numerical constant sixteen. -/
theorem integral_localDiskWeight_le (center : ℝ × ℝ) :
    (∫ y, localDiskWeight center y) ≤ 16 := by
  let f (x : ℝ) := Real.exp (-(|x| / 2))
  have hprod := (integrable_exp_neg_half_abs.comp_sub_right center.1).mul_prod
    (integrable_exp_neg_half_abs.comp_sub_right center.2)
  rw [← Measure.volume_eq_prod] at hprod
  calc
    (∫ y, localDiskWeight center y) ≤
        ∫ y : ℝ × ℝ, f (y.1 - center.1) * f (y.2 - center.2) :=
      integral_mono (integrable_localDiskWeight center) hprod (localDiskWeight_le_prod center)
    _ = 16 := by
      rw [Measure.volume_eq_prod,
        integral_prod_mul (fun x => f (x - center.1)) (fun x => f (x - center.2)),
        integral_sub_right_eq_self f center.1, integral_sub_right_eq_self f center.2]
      rw [show (∫ x, f x) = 4 from integral_exp_neg_half_abs]
      norm_num

/-- Every disk has weight mass between zero and sixteen, uniformly in both centers and radius. -/
theorem integral_localDiskWeight_on_disk_bounds (center diskCenter : ℝ × ℝ) (radius : ℝ) :
    0 ≤ (∫ y in localDisk diskCenter radius, localDiskWeight center y) ∧
    (∫ y in localDisk diskCenter radius, localDiskWeight center y) ≤ 16 := by
  have hnonneg : ∀ y, 0 ≤ localDiskWeight center y :=
    fun y => (localDiskWeight_pos center y).le
  exact ⟨integral_nonneg hnonneg, (integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ hnonneg) (integrable_localDiskWeight center)).trans
      (integral_localDiskWeight_le center)⟩

/-- Weighted and unweighted integrals of nonnegative densities are equivalent on the unit disk. -/
theorem integral_localDiskWeight_mul_unit_bounds (center : ℝ × ℝ) (f : ℝ × ℝ → ℝ)
    (hf : IntegrableOn f (localDisk center 1)) (hf₀ : ∀ y ∈ localDisk center 1, 0 ≤ f y) :
    Real.exp (-1) * (∫ y in localDisk center 1, f y) ≤
      (∫ y in localDisk center 1, localDiskWeight center y * f y) ∧
    (∫ y in localDisk center 1, localDiskWeight center y * f y) ≤
      ∫ y in localDisk center 1, f y := by
  have hs := measurableSet_localDisk center 1
  have hg : IntegrableOn (fun y => localDiskWeight center y * f y) (localDisk center 1) := by
    apply hf.norm.mono' ((continuous_localDiskWeight center).aestronglyMeasurable.mul
      hf.aestronglyMeasurable)
    exact ae_of_all _ fun y => by
      change ‖localDiskWeight center y * f y‖ ≤ ‖f y‖
      rw [norm_mul, Real.norm_of_nonneg (localDiskWeight_pos center y).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (localDiskWeight_le_one center y)
  constructor
  · rw [← integral_const_mul]
    refine setIntegral_mono_on (hf.const_mul _) hg hs fun y hy => ?_
    exact mul_le_mul_of_nonneg_right
      (localDiskWeight_bounds_of_unit center y
        (show Real.sqrt (planarNormSq (y - center)) < 1 from hy).le).1 (hf₀ y hy)
  · refine setIntegral_mono_on hg hf hs fun y hy => ?_
    exact mul_le_of_le_one_left (hf₀ y hy) (localDiskWeight_le_one center y)

/-- The log weight is globally one-Lipschitz for the Euclidean metric. -/
theorem lipschitzWith_log_localDiskWeight (center : ℝ × ℝ) :
    LipschitzWith 1 (fun y : WithLp 2 (ℝ × ℝ) => Real.log (localDiskWeight center y.ofLp)) := by
  have h : (fun y : WithLp 2 (ℝ × ℝ) => Real.log (localDiskWeight center y.ofLp)) =
      fun y => -‖y - WithLp.toLp 2 center‖ := by
    ext y
    rw [log_localDiskWeight, sqrt_planarNormSq_eq_norm_toLp, WithLp.toLp_sub]
  rw [h]
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simpa only [Real.dist_eq, neg_sub_neg, NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs,
    sub_sub_sub_cancel_right, norm_sub_rev y x] using
    abs_norm_sub_norm_le (y - WithLp.toLp 2 center) (x - WithLp.toLp 2 center)

/-- The weight itself is globally one-Lipschitz for the Euclidean metric. -/
theorem lipschitzWith_localDiskWeight (center : ℝ × ℝ) :
    LipschitzWith 1 (fun y : WithLp 2 (ℝ × ℝ) => localDiskWeight center y.ofLp) := by
  have he : LipschitzOnWith 1 Real.exp (Iic 0) := by
    refine (convex_Iic (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) fun x hx => ?_
    change ‖Real.exp x‖ ≤ (1 : ℝ)
    rw [Real.norm_of_nonneg (Real.exp_pos x).le, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mem_Iic.mp hx)
  let g (y : WithLp 2 (ℝ × ℝ)) := Real.log (localDiskWeight center y.ofLp)
  have hg (y : WithLp 2 (ℝ × ℝ)) : g y ∈ Iic 0 := by
    change Real.log (localDiskWeight center y.ofLp) ≤ 0
    rw [log_localDiskWeight]
    exact neg_nonpos.mpr (Real.sqrt_nonneg _)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h := (he.dist_le_mul (g x) (hg x) (g y) (hg y)).trans
    (mul_le_mul_of_nonneg_left ((lipschitzWith_log_localDiskWeight center).dist_le_mul x y)
      (NNReal.coe_nonneg _))
  simpa only [g, Real.exp_log (localDiskWeight_pos center _), NNReal.coe_one, one_mul] using h

/-- The log weight is differentiable away from the weight center. -/
theorem differentiableAt_log_localDiskWeight (center : ℝ × ℝ) (y : WithLp 2 (ℝ × ℝ))
    (hy : y ≠ WithLp.toLp 2 center) :
    DifferentiableAt ℝ (fun z : WithLp 2 (ℝ × ℝ) => Real.log (localDiskWeight center z.ofLp)) y := by
  simp_rw [log_localDiskWeight, sqrt_planarNormSq_eq_norm_toLp, WithLp.toLp_sub,
    WithLp.toLp_ofLp]
  have h : DifferentiableAt ℝ (fun z : WithLp 2 (ℝ × ℝ) => z - WithLp.toLp 2 center) y :=
    differentiableAt_id.sub_const _
  exact (DifferentiableAt.norm ℝ h (sub_ne_zero.mpr hy)).neg

/-- In the Euclidean structure, the logarithmic gradient has length at most one. -/
theorem norm_gradient_log_localDiskWeight_le (center : ℝ × ℝ) (y : WithLp 2 (ℝ × ℝ)) :
    ‖∇ (fun z : WithLp 2 (ℝ × ℝ) => Real.log (localDiskWeight center z.ofLp)) y‖ ≤ 1 := by
  simpa [gradient] using
    (norm_fderiv_le_of_lipschitz ℝ (x₀ := y) (lipschitzWith_log_localDiskWeight center))

/-- Away from the center the weight has the derivative given by the exponential chain rule. -/
theorem hasFDerivAt_localDiskWeight (center : ℝ × ℝ) (y : WithLp 2 (ℝ × ℝ))
    (hy : y ≠ WithLp.toLp 2 center) :
    HasFDerivAt (fun z : WithLp 2 (ℝ × ℝ) => localDiskWeight center z.ofLp)
      (localDiskWeight center y.ofLp •
        fderiv ℝ (fun z : WithLp 2 (ℝ × ℝ) => Real.log (localDiskWeight center z.ofLp)) y) y := by
  simpa only [Real.exp_log (localDiskWeight_pos center _)] using
    (differentiableAt_log_localDiskWeight center y hy).hasFDerivAt.exp

/-- Away from the center the weight has gradient length bounded by the weight itself. -/
theorem norm_gradient_localDiskWeight_le (center : ℝ × ℝ) (y : WithLp 2 (ℝ × ℝ))
    (hy : y ≠ WithLp.toLp 2 center) :
    ‖∇ (fun z : WithLp 2 (ℝ × ℝ) => localDiskWeight center z.ofLp) y‖ ≤
      localDiskWeight center y.ofLp := by
  rw [gradient, (hasFDerivAt_localDiskWeight center y hy).fderiv, map_smul, norm_smul,
    Real.norm_of_nonneg (localDiskWeight_pos center y.ofLp).le]
  exact mul_le_of_le_one_right (localDiskWeight_pos center y.ofLp).le
    (norm_gradient_log_localDiskWeight_le center y)

end NLW
