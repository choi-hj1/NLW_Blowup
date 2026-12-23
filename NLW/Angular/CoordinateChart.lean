module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Orthogonal-projection coordinates on the upper sphere

The height function determines the upper spherical graph and its tangent metric.
The inverse of that metric is a rank-one correction of the Euclidean pairing.
-/

public section

open scoped ContDiff InnerProductSpace

namespace NLW

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The height of the upper spherical graph over the projection plane. -/
@[expose] noncomputable def projectionChartHeight (J : ℝ) (y : E) : ℝ :=
  Real.sqrt (J ^ 2 - ‖y‖ ^ 2)

private theorem projection_chart_radicand_pos {J : ℝ} {y : E} (hy : ‖y‖ < J) :
    0 < J ^ 2 - ‖y‖ ^ 2 :=
  sub_pos.mpr (pow_lt_pow_left₀ hy (norm_nonneg _) two_ne_zero)

/-- Height is positive in the open projection disk. -/
theorem projection_chart_height_pos {J : ℝ} {y : E} (hy : ‖y‖ < J) :
    0 < projectionChartHeight J y :=
  Real.sqrt_pos.mpr (projection_chart_radicand_pos hy)

/-- Squared height is the scalar radicand throughout the closed projection disk. -/
theorem projection_chart_height_sq {J : ℝ} {y : E} (hy : ‖y‖ ≤ J) :
    projectionChartHeight J y ^ 2 = J ^ 2 - ‖y‖ ^ 2 :=
  Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hy 2))

/-- The graph point has squared Euclidean length (J^2) on the closed projection disk. -/
theorem projection_chart_sphere_identity {J : ℝ} {y : E} (hy : ‖y‖ ≤ J) :
    ‖y‖ ^ 2 + projectionChartHeight J y ^ 2 = J ^ 2 := by
  rw [projection_chart_height_sq hy, add_sub_cancel]

/-- The height is differentiable to every order at each point in the open disk. -/
theorem contDiffAt_projection_chart_height {n : WithTop ℕ∞} {J : ℝ} {y : E}
    (hy : ‖y‖ < J) : ContDiffAt ℝ n (projectionChartHeight J) y :=
  (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt
    (projection_chart_radicand_pos hy).ne'

/-- The height derivative is the inner product with the base point scaled by the
negative reciprocal of the height. -/
theorem hasFDerivAt_projection_chart_height {J : ℝ} {y : E} (hy : ‖y‖ < J) :
    HasFDerivAt (projectionChartHeight J)
      ((-(projectionChartHeight J y)⁻¹) • innerSL ℝ y) y := by
  have hd := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_sub (J ^ 2)
  refine (hd.sqrt (projection_chart_radicand_pos hy).ne').congr_fderiv ?_
  ext v
  simp only [smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul, two_nsmul]
  change (1 / (2 * projectionChartHeight J y)) * -(⟪y, v⟫_ℝ + ⟪y, v⟫_ℝ) =
    -(projectionChartHeight J y)⁻¹ * ⟪y, v⟫_ℝ
  field_simp [(projection_chart_height_pos hy).ne']
  ring

/-- The action of the Fréchet derivative on a planar tangent vector. -/
theorem fderiv_projection_chart_height_apply {J : ℝ} {y : E} (hy : ‖y‖ < J) (v : E) :
    fderiv ℝ (projectionChartHeight J) y v = -⟪y, v⟫_ℝ / projectionChartHeight J y := by
  rw [(hasFDerivAt_projection_chart_height hy).fderiv, smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-- The derivative of the spherical graph lifts a planar vector by the height derivative. -/
theorem fderiv_projection_chart_graph_apply {J : ℝ} {y : E} (hy : ‖y‖ < J) (v : E) :
    fderiv ℝ (fun x : E => (x, projectionChartHeight J x)) y v =
      (v, -⟪y, v⟫_ℝ / projectionChartHeight J y) := by
  have hgraph : HasFDerivAt (fun x : E => (x, projectionChartHeight J x))
      ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ (projectionChartHeight J) y)) y :=
    (hasFDerivAt_id y).prodMk
      (hasFDerivAt_projection_chart_height hy).differentiableAt.hasFDerivAt
  rw [hgraph.fderiv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    fderiv_projection_chart_height_apply hy]

/-- The Euclidean graph pairing of the tangent lifts ((v,dh_y(v))) and
((w,dh_y(w))). -/
@[expose] noncomputable def projectionChartMetric (J : ℝ) (y v w : E) : ℝ :=
  ⟪v, w⟫_ℝ +
    fderiv ℝ (projectionChartHeight J) y v * fderiv ℝ (projectionChartHeight J) y w

/-- The spherical graph metric is the Euclidean pairing plus a rank-one term. -/
theorem projection_chart_metric_eq {J : ℝ} {y : E} (hy : ‖y‖ < J) (v w : E) :
    projectionChartMetric J y v w =
      ⟪v, w⟫_ℝ + ⟪y, v⟫_ℝ * ⟪y, w⟫_ℝ / (J ^ 2 - ‖y‖ ^ 2) := by
  simp only [projectionChartMetric, fderiv_projection_chart_height_apply hy, neg_div, neg_mul_neg,
    div_mul_div_comm, ← pow_two, projection_chart_height_sq hy.le]

/-- The inverse-metric map, using the Euclidean pairing to identify vectors and covectors. -/
@[expose] noncomputable def projectionChartInverseMetricMap (J : ℝ) (y v : E) : E :=
  v - (⟪y, v⟫_ℝ / J ^ 2) • y

/-- Applying the inverse-metric map in the first slot of the graph metric gives the
Euclidean pairing. -/
theorem projection_chart_metric_inverse {J : ℝ} {y : E} (hy : ‖y‖ < J) (v w : E) :
    projectionChartMetric J y (projectionChartInverseMetricMap J y v) w = ⟪v, w⟫_ℝ := by
  have hJ : J ≠ 0 := ((norm_nonneg y).trans_lt hy).ne'
  have hrad := (projection_chart_radicand_pos hy).ne'
  rw [projection_chart_metric_eq hy]
  simp only [projectionChartInverseMetricMap, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [hJ, hrad]
  ring

/-- The inverse metric on two covectors has the negative rank-one correction. -/
theorem projection_chart_inverse_metric_bilinear {J : ℝ} {y : E}
    (hy : ‖y‖ < J) (v w : E) :
    projectionChartMetric J y (projectionChartInverseMetricMap J y v)
        (projectionChartInverseMetricMap J y w) =
      ⟪v, w⟫_ℝ - ⟪y, v⟫_ℝ * ⟪y, w⟫_ℝ / J ^ 2 := by
  rw [projection_chart_metric_inverse hy]
  simp only [projectionChartInverseMetricMap, inner_sub_right, real_inner_smul_right]
  rw [real_inner_comm v y]
  ring

/-- The squared length of a covector in the inverse metric. -/
theorem projection_chart_inverse_metric_quadratic {J : ℝ} {y : E}
    (hy : ‖y‖ < J) (v : E) :
    projectionChartMetric J y (projectionChartInverseMetricMap J y v)
        (projectionChartInverseMetricMap J y v) =
      ‖v‖ ^ 2 - ⟪y, v⟫_ℝ ^ 2 / J ^ 2 := by
  rw [projection_chart_inverse_metric_bilinear hy, real_inner_self_eq_norm_sq, pow_two ⟪y, v⟫_ℝ]

/-- On a closed disk strictly inside the sphere, the height has Lipschitz bound
(b / sqrt{J^2-b^2}). -/
theorem abs_projection_chart_height_sub_le {J b : ℝ} {y z : E}
    (hb : b < J) (hy : ‖y‖ ≤ b) (hz : ‖z‖ ≤ b) :
    |projectionChartHeight J y - projectionChartHeight J z| ≤
      (b / Real.sqrt (J ^ 2 - b ^ 2)) * ‖y - z‖ := by
  have hb₀ : 0 ≤ b := (norm_nonneg y).trans hy
  have hrad : 0 < J ^ 2 - b ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ hb hb₀ two_ne_zero)
  have hs : 0 < Real.sqrt (J ^ 2 - b ^ 2) := Real.sqrt_pos.mpr hrad
  have height_ge {x : E} (hx : ‖x‖ ≤ b) :
      Real.sqrt (J ^ 2 - b ^ 2) ≤ projectionChartHeight J x :=
    Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) _)
  have hsum : 2 * Real.sqrt (J ^ 2 - b ^ 2) ≤
      projectionChartHeight J y + projectionChartHeight J z := by
    rw [two_mul]
    exact add_le_add (height_ge hy) (height_ge hz)
  have hprod :
      |projectionChartHeight J y - projectionChartHeight J z| *
          (projectionChartHeight J y + projectionChartHeight J z) =
        |‖y‖ - ‖z‖| * (‖y‖ + ‖z‖) := by
    have hheightSum := add_nonneg (hs.le.trans (height_ge hy)) (hs.le.trans (height_ge hz))
    rw [← abs_of_nonneg hheightSum, ← abs_mul,
      ← abs_of_nonneg (add_nonneg (norm_nonneg y) (norm_nonneg z)), ← abs_mul]
    simp only [mul_comm (_ - _) (_ + _), ← sq_sub_sq, projection_chart_height_sq (hy.trans hb.le),
      projection_chart_height_sq (hz.trans hb.le)]
    rw [show J ^ 2 - ‖y‖ ^ 2 - (J ^ 2 - ‖z‖ ^ 2) = -(‖y‖ ^ 2 - ‖z‖ ^ 2) by ring, abs_neg]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hs).mpr
  have hbound := calc
    |projectionChartHeight J y - projectionChartHeight J z| *
        (2 * Real.sqrt (J ^ 2 - b ^ 2)) ≤
        |projectionChartHeight J y - projectionChartHeight J z| *
          (projectionChartHeight J y + projectionChartHeight J z) :=
      mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = |‖y‖ - ‖z‖| * (‖y‖ + ‖z‖) := hprod
    _ ≤ ‖y - z‖ * (2 * b) :=
      mul_le_mul (abs_norm_sub_norm_le y z) (by rw [two_mul]; exact add_le_add hy hz)
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  linarith only [hbound]

/-- On the closed disk of radius (J/10), the height is (1/9)-Lipschitz. -/
theorem lipschitzOnWith_projection_chart_height {J : ℝ} (hJ : 0 < J) :
    LipschitzOnWith (1 / 9) (projectionChartHeight J) (Metric.closedBall 0 (J / 10)) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro y hy z hz
  rw [mem_closedBall_zero_iff] at hy hz
  have hb : J / 10 < J := by linarith only [hJ]
  have hs : 0 < Real.sqrt (J ^ 2 - (J / 10) ^ 2) :=
    Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_pow_left₀ hb (by positivity) two_ne_zero))
  have hlow : (9 / 10 : ℝ) * J ≤ Real.sqrt (J ^ 2 - (J / 10) ^ 2) := by
    have hsq : ((9 / 10 : ℝ) * J) ^ 2 ≤ J ^ 2 - (J / 10) ^ 2 := by
      nlinarith only [sq_nonneg J]
    calc
      _ = Real.sqrt (((9 / 10 : ℝ) * J) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ _ := Real.sqrt_le_sqrt hsq
  have hratio : (J / 10) / Real.sqrt (J ^ 2 - (J / 10) ^ 2) ≤ 1 / 9 := by
    apply (div_le_iff₀ hs).mpr
    linarith only [hlow]
  simp only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one]
  exact (abs_projection_chart_height_sub_le hb hy hz).trans
    (mul_le_mul_of_nonneg_right hratio (norm_nonneg _))

end NLW
