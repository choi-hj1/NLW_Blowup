module

public import NLW.Cauchy.ConeOperator
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring
import NLW.Cauchy.ExpWeight

/-! # Exponentially weighted Duhamel integration on the unit cone -/

public section

open MeasureTheory Set

namespace NLW

/-- The exponential time weight on the unit backward cone. -/
@[expose] noncomputable def coneExp (c : ℝ) : C(UnitCone, ℝ) :=
  ⟨fun z => Real.exp (c * z.val.1),
    Real.continuous_exp.comp (continuous_const.mul (continuous_fst.comp continuous_subtypeVal))⟩

/-- Evaluation of the exponential time weight. -/
@[simp] theorem coneExp_apply (c : ℝ) (z : UnitCone) : coneExp c z = Real.exp (c * z.val.1) := rfl

/-- The exponential weight at the opposite rate is its multiplicative inverse. -/
@[simp] theorem coneExp_mul_neg (c : ℝ) : coneExp c * coneExp (-c) = 1 := by
  ext z
  simp only [mul_apply, one_apply, coneExp_apply, ← Real.exp_add,
    neg_mul, add_neg_cancel, Real.exp_zero]

/-- Applying the weight and its inverse to a cone field recovers the field. -/
@[simp] theorem coneExp_mul_coneExp_neg_mul (c : ℝ) (f : C(UnitCone, ℝ)) :
    coneExp c * (coneExp (-c) * f) = f := by
  rw [← mul_assoc, coneExp_mul_neg, one_mul]

/-- Retarded integration conjugated by the exponential time weight. -/
noncomputable def weightedCone (c : ℝ) : C(UnitCone, ℝ) →L[ℝ] C(UnitCone, ℝ) :=
  (ContinuousLinearMap.mul ℝ C(UnitCone, ℝ) (coneExp (-c))).comp
    (coneDuhamel.comp (ContinuousLinearMap.mul ℝ C(UnitCone, ℝ) (coneExp c)))

/-- Evaluation of the conjugated Duhamel operator. -/
theorem weightedCone_apply (c : ℝ) (f : C(UnitCone, ℝ)) :
    weightedCone c f = coneExp (-c) * coneDuhamel (coneExp c * f) := by
  simp only [weightedCone, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']

/-- Passing an exponential weight through Duhamel integration amounts to using
the conjugated operator on the weighted source. -/
theorem coneExp_mul_coneDuhamel (c : ℝ) (f : C(UnitCone, ℝ)) :
    coneExp (-c) * coneDuhamel f = weightedCone c (coneExp (-c) * f) := by
  rw [weightedCone_apply, coneExp_mul_coneExp_neg_mul]

private theorem norm_weightedCone_pointwise_le {c : ℝ} (hc : 0 < c)
    (f : C(UnitCone, ℝ)) (z : UnitCone) : ‖weightedCone c f z‖ ≤ (1 / c) * ‖f‖ := by
  let t := z.val.1
  let mean := fun s : ℝ =>
    ∫ η : UnitSphere, (coneExp c * f) (coneSample z (projIcc 0 1 zero_le_one s) η) ∂sphereProb
  have hmean {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖mean s‖ ≤ ‖f‖ * Real.exp (c * (s * t)) := by
    have hsample (η : UnitSphere) :
        ‖(coneExp c * f) (coneSample z (projIcc 0 1 zero_le_one s) η)‖ ≤
          ‖f‖ * Real.exp (c * (s * t)) := by
      rw [mul_apply, norm_mul, coneExp_apply, Real.norm_of_nonneg (Real.exp_nonneg _),
        coneSample_fst, projIcc_of_mem _ hs, mul_comm ‖f‖]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (Real.exp_nonneg _)
    simpa only [mean, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using
      norm_integral_le_of_norm_le_const (μ := sphereProb) (Filter.Eventually.of_forall hsample)
  have hlen : volume.real (Ioc (0 : ℝ) 1) = 1 := by
    simp only [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
  rw [weightedCone_apply, mul_apply, coneExp_apply, coneDuhamel_apply, ← mul_assoc,
    ← integral_const_mul]
  change ‖∫ s in Ioc (0 : ℝ) 1, (Real.exp (-c * t) * t ^ 2) * ((1 - s) * mean s)‖ ≤ _
  calc
    _ ≤ (1 / c * ‖f‖) * volume.real (Ioc (0 : ℝ) 1) := by
      refine norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top fun s hs => ?_
      have hs' : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
      have hy : |mean s| ≤ ‖f‖ * Real.exp (c * (s * t)) := by
        simpa only [Real.norm_eq_abs] using hmean hs'
      simp only [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _),
        Real.norm_of_nonneg (sq_nonneg t), Real.norm_of_nonneg (sub_nonneg.mpr hs.2),
        Real.norm_eq_abs]
      calc
        _ = Real.exp (-c * t) * (t ^ 2 * (1 - s) * |mean s|) := by ring
        _ ≤ _ := by
          rw [mul_comm (1 / c)]
          exact exp_volterra_mul_abs_le ⟨z.property.1, z.property.2.1⟩ hc hs' (norm_nonneg f) hy
    _ = _ := by rw [hlen, mul_one]

/-- The exponential conjugation bounds the Duhamel operator by the reciprocal
of the positive weight rate. -/
theorem norm_weightedCone_le {c : ℝ} (hc : 0 < c) : ‖weightedCone c‖ ≤ 1 / c := by
  refine (weightedCone c).opNorm_le_bound (one_div_nonneg.mpr hc.le) fun f => ?_
  exact (ContinuousMap.norm_le _ (mul_nonneg (one_div_nonneg.mpr hc.le) (norm_nonneg f))).2
    (norm_weightedCone_pointwise_le hc f)

end NLW
