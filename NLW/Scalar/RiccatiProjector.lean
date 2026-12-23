module

public import NLW.Scalar.RiccatiFrame

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Riccati sign metrics

The two sign metrics for the frozen angle matrix are expressed directly on
the open unit disk. Their differentiated transport identities use the graph
residual from the Riccati frame.
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

/-- The metric counting the first sign in frozen angle coordinates. -/
@[expose] noncomputable def riccatiMetric (z : ℂ) : Mat :=
  (1 - ‖z‖ ^ 2)⁻¹ • !![1, -conj z; -z, z * conj z]

/-- The metric counting the other sign, obtained by subtracting the current. -/
@[expose] noncomputable def riccatiOtherMetric (z : ℂ) : Mat :=
  riccatiMetric z - riccatiCurrent

/-- The real-linear directional derivative of the sign metric. The first term
differentiates the inverse denominator and the second differentiates the numerator. -/
@[expose] noncomputable def riccatiMetricDeriv (z : ℂ) : ℂ →ₗ[ℝ] Mat where
  toFun v :=
    ((v * conj z + z * conj v) / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2) •
      !![1, -conj z; -z, z * conj z] +
    (1 - ‖z‖ ^ 2)⁻¹ • !![0, -conj v; -v, v * conj z + z * conj v]
  map_add' u v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Complex.real_smul, div_eq_mul_inv] <;> ring
  map_smul' r v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Complex.real_smul, div_eq_mul_inv] <;> ring

/-- The entrywise formula for the real-linear directional derivative. -/
theorem riccati_metric_deriv_apply (z v : ℂ) :
    riccatiMetricDeriv z v =
      ((v * conj z + z * conj v) / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2) •
        !![1, -conj z; -z, z * conj z] +
      (1 - ‖z‖ ^ 2)⁻¹ • !![0, -conj v; -v, v * conj z + z * conj v] := rfl

private theorem ofReal_gap (z : ℂ) :
    ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = 1 - z * conj z := by
  rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, Complex.mul_conj']

private theorem complex_gap_ne_zero {z : ℂ} (hz : ‖z‖ < 1) :
    1 - z * conj z ≠ 0 := by
  rw [← ofReal_gap, Complex.ofReal_ne_zero]
  exact (sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg z)).2 hz)).ne'

/-- Along a real differentiable curve in the open disk, the first sign metric
has derivative given by its real-linear directional formula. -/
theorem hasDerivAt_riccati_metric {g : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hg : HasDerivAt g v t) (hz : ‖g t‖ < 1) :
    HasDerivAt (fun s => riccatiMetric (g s)) (riccatiMetricDeriv (g t) v) t := by
  have hc : HasDerivAt (fun s => conj (g s)) (conj v) t :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hg
  have hprod : HasDerivAt (fun s => g s * conj (g s))
      (v * conj (g t) + g t * conj v) t := hg.mul hc
  have hscale : HasDerivAt (fun s => (((1 - ‖g s‖ ^ 2)⁻¹ : ℝ) : ℂ))
      ((v * conj (g t) + g t * conj v) / ((1 - ‖g t‖ ^ 2 : ℝ) : ℂ) ^ 2) t := by
    simp only [Complex.ofReal_inv, ofReal_gap]
    have h := (hprod.const_sub (1 : ℂ)).inv (complex_gap_ne_zero hz)
    rw [neg_neg] at h
    exact h
  change HasDerivAt (fun s i j => riccatiMetric (g s) i j) (fun i j => _) t
  simp only [hasDerivAt_pi, Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals
    simp only [riccatiMetric, riccati_metric_deriv_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.real_smul, smul_eq_mul, mul_one, mul_zero, add_zero]
  · exact hscale
  · exact hscale.mul hc.neg
  · exact hscale.mul hg.neg
  · exact hscale.mul hprod

/-- The other sign metric has the same directional derivative because the current is constant. -/
theorem hasDerivAt_riccati_other_metric {g : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hg : HasDerivAt g v t) (hz : ‖g t‖ < 1) :
    HasDerivAt (fun s => riccatiOtherMetric (g s)) (riccatiMetricDeriv (g t) v) t :=
  (hasDerivAt_riccati_metric hg hz).sub_const riccatiCurrent

/-- The transport residual of the first sign metric is exactly its directional
derivative applied to the scalar Riccati residual. -/
theorem riccati_metric_frozen_residual (k d : ℝ) {z : ℂ} (hz : ‖z‖ < 1) (v : ℂ) :
    riccatiMetricDeriv z v + (riccatiAngleMatrix k d)ᴴ * riccatiMetric z +
        riccatiMetric z * riccatiAngleMatrix k d =
      riccatiMetricDeriv z (riccatiResidual k d z v) := by
  have hgap := complex_gap_ne_zero hz
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [riccati_metric_deriv_apply, riccatiMetric, riccatiAngleMatrix, riccatiResidual,
      Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.real_smul, smul_eq_mul, Complex.ofReal_inv, ofReal_gap] <;>
    simp [Complex.conj_I, map_ofNat] <;>
    field_simp [hgap] <;> ring

/-- The other sign metric has the same transport residual by skewness for the current. -/
theorem riccati_other_metric_frozen_residual (k d : ℝ) {z : ℂ} (hz : ‖z‖ < 1) (v : ℂ) :
    riccatiMetricDeriv z v + (riccatiAngleMatrix k d)ᴴ * riccatiOtherMetric z +
        riccatiOtherMetric z * riccatiAngleMatrix k d =
      riccatiMetricDeriv z (riccatiResidual k d z v) := by
  calc
    _ = (riccatiMetricDeriv z v + (riccatiAngleMatrix k d)ᴴ * riccatiMetric z +
          riccatiMetric z * riccatiAngleMatrix k d) -
        ((riccatiAngleMatrix k d)ᴴ * riccatiCurrent + riccatiCurrent * riccatiAngleMatrix k d) := by
      rw [riccatiOtherMetric, mul_sub, sub_mul]
      abel
    _ = _ := by rw [riccati_angle_matrix_current, sub_zero, riccati_metric_frozen_residual k d hz v]

end NLW
