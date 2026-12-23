module

public import NLW.Angular.CoordinateChart
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Metric density of the spherical projection chart -/

public section

open scoped InnerProductSpace

namespace NLW

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- The projection chart metric in the standard orthonormal basis of the plane. -/
@[expose] noncomputable def projectionChartMetricMatrix (J : ℝ) (y : E) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => projectionChartMetric J y (e i) (e j)

/-- The density determined by the projection chart metric. -/
@[expose] noncomputable def projectionChartDensity (J : ℝ) (y : E) : ℝ :=
  Real.sqrt (projectionChartMetricMatrix J y).det

/-- On the open projection disk the metric determinant is the squared radius
divided by the squared height. -/
theorem det_projection_chart_metric_matrix {J : ℝ} {y : E} (hy : ‖y‖ < J) :
    (projectionChartMetricMatrix J y).det = J ^ 2 / projectionChartHeight J y ^ 2 := by
  have entry (i j : Fin 2) :
      projectionChartMetricMatrix J y i j =
        (if i = j then 1 else 0) + y i * y j / (J ^ 2 - ‖y‖ ^ 2) := by
    change projectionChartMetric J y (e i) (e j) = _
    rw [projection_chart_metric_eq hy,
      orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal i j]
    simp only [EuclideanSpace.inner_basisFun_real]
  have hden : J ^ 2 - ‖y‖ ^ 2 ≠ 0 :=
    (sub_pos.mpr (pow_lt_pow_left₀ hy (norm_nonneg y) two_ne_zero)).ne'
  have hnorm : ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [Matrix.det_fin_two, entry 0 0, entry 1 1, entry 0 1, entry 1 0,
    projection_chart_height_sq hy.le]
  simp only [ite_true, ite_eq_right h01, ite_eq_right h01.symm, zero_add]
  field_simp [hden]
  rw [hnorm]
  ring

/-- On the open projection disk the density is the radius divided by the height. -/
theorem projection_chart_density_eq {J : ℝ} {y : E} (hJ : 0 < J) (hy : ‖y‖ < J) :
    projectionChartDensity J y = J / projectionChartHeight J y := by
  rw [projectionChartDensity, det_projection_chart_metric_matrix hy, ← div_pow,
    Real.sqrt_sq (div_nonneg hJ.le (projection_chart_height_pos hy).le)]

/-- On the closed disk of half the radius the density lies between one and two. -/
theorem projection_chart_density_bounds {J : ℝ} {y : E} (hJ : 0 < J) (hy : ‖y‖ ≤ J / 2) :
    1 ≤ projectionChartDensity J y ∧ projectionChartDensity J y ≤ 2 := by
  have hy' : ‖y‖ < J := hy.trans_lt (by linarith only [hJ])
  have hh := projection_chart_height_pos hy'
  have hs := projection_chart_height_sq hy'.le
  have hn := pow_le_pow_left₀ (norm_nonneg y) hy 2
  rw [projection_chart_density_eq hJ hy']
  constructor
  · apply (le_div_iff₀ hh).mpr
    rw [one_mul]
    exact le_of_sq_le_sq (by rw [hs]; exact sub_le_self _ (sq_nonneg _)) hJ.le
  · apply (div_le_iff₀ hh).mpr
    apply le_of_sq_le_sq _ (mul_nonneg zero_le_two hh.le)
    rw [mul_pow, hs]
    nlinarith only [hn, sq_nonneg J]

end NLW
