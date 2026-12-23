module

public import NLW.Acoustic.VanishCloseHighFaceCutoff
public import NLW.Acoustic.VanishCloseHighFaceFormula

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The compact chart of the root of the metric and of the test

Section 8.7, (8.13) on the face `k = ∞`: at a fixed time the root of the metric, the test of the
relative magnitude and their derivative data are expressed in the chart variables, for every
reference frequency `r > 0`. The bracket is identified in `VanishCloseHighFaceDerivative`
(`highPoisson_root_test`).

* `highCoeffAt`, `highChartAt`: the chart point of a position and a covector.
* `highChartAt_test`: the test.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "RayR" => ResolvedRayPhase Space
local notation "eb" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The one-jet of the metric and of the drift at a point of space and time. -/
@[expose] def highCoeffAt (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space) (z : FT) : HighCoeff :=
  (fun i j ↦ b i j z, fun k i j ↦ fderiv ℝ (b i j) z (0, eb k), fun i j ↦ fderiv ℝ (b i j) z (1, 0),
    B z, fun k ↦ fderiv ℝ B z (0, eb k))

/-- The chart point of the position `y` and the covector `r x` at the time `t`, for the scale `h` of the
relative magnitude, the cutoff frequency `R` and the reference frequency `r`. -/
@[expose] def highChartAt (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space) (θ : TorusPhase)
    (h R ν r t : ℝ) (w : Space × Space) : HighChart :=
  (highCoeffAt b B (t, w.1), (θ, w.1, h * r / (1 + h * r), r / (r + R), ν), (w.2, r⁻¹))

/-- The root of the metric at a fixed time, in the radian covector. -/
@[expose] def highRootAt (b : Fin 3 → Fin 3 → FT → ℝ) (t : ℝ) (w : Space × Space) : ℝ :=
  √(1 + HighChart.quad (fun i j ↦ b i j (t, w.1)) w.2)

theorem quad_smul (b : Fin 3 → Fin 3 → ℝ) (r : ℝ) (x : Space) :
    HighChart.quad b (r • x) = r ^ 2 * HighChart.quad b x := by
  simp only [HighChart.quad, Finset.mul_sum, PiLp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

variable {b : Fin 3 → Fin 3 → FT → ℝ} {B : FT → Space} {θ : TorusPhase} {h R ν r t : ℝ}

theorem highChartAt_lengthSq (w : Space × Space) :
    (highChartAt b B θ h R ν r t w).lengthSq =
      r⁻¹ ^ 2 + HighChart.quad (fun i j ↦ b i j (t, w.1)) w.2 := rfl

/-- The root of the metric is the reference frequency times the metric length of the chart. -/
theorem highRootAt_eq (hr : 0 < r) (w : Space × Space) :
    highRootAt b t (w.1, r • w.2) = r * (highChartAt b B θ h R ν r t w).length := by
  change √(1 + HighChart.quad (fun i j ↦ b i j (t, w.1)) (r • w.2)) = _
  rw [quad_smul, HighChart.length, highChartAt_lengthSq,
    show 1 + r ^ 2 * HighChart.quad (fun i j ↦ b i j (t, w.1)) w.2 =
      r ^ 2 * (r⁻¹ ^ 2 + HighChart.quad (fun i j ↦ b i j (t, w.1)) w.2) by field_simp,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]

private theorem one_sub_ratio (hh : 0 < h) (hr : 0 < r) :
    1 - h * r / (1 + h * r) = 1 / (1 + h * r) := by
  have : 0 < 1 + h * r := by positivity
  field_simp
  ring

/-- The compact radius of the chart point. -/
theorem highChartAt_radius (hh : 0 < h) (hr : 0 < r) (c : ℝ) (w : Space × Space) :
    (highChartAt b B θ h R ν r t w).radius c = c * h * highRootAt b t (w.1, r • w.2) /
      (1 + c * h * highRootAt b t (w.1, r • w.2)) := by
  rw [highRootAt_eq (B := B) (θ := θ) (h := h) (R := R) (ν := ν) hr w]
  generalize hl : (highChartAt b B θ h R ν r t w).length = l
  change h * r / (1 + h * r) * (c * (highChartAt b B θ h R ν r t w).length) /
    (1 - h * r / (1 + h * r) + h * r / (1 + h * r) *
      (c * (highChartAt b B θ h R ν r t w).length)) = _
  have hd : 0 < 1 + h * r := by positivity
  rw [hl, one_sub_ratio hh hr, div_mul_eq_mul_div, ← add_div, div_div_div_cancel_right₀ hd.ne']
  congr 1 <;> ring

/-- The cutoff of the chart point. -/
theorem highChartAt_cutoff (hR : 0 < R) (hr : 0 < r) (w : Space × Space) :
    (highChartAt b B θ h R ν r t w).cutoff = vanishCloseFrequencyCutoff R (r • w.2) := by
  have hs : 0 < r + R := add_pos hr hR
  have h₁ : 1 - r / (r + R) = R / (r + R) := by
    field_simp
    ring
  change Real.smoothTransition (4 * ((1 - r / (r + R)) ^ 2 / ((1 - r / (r + R)) ^ 2 +
    (r / (r + R)) ^ 2 * ‖w.2‖ ^ 2)) - 1) = Real.smoothTransition _
  rw [h₁, norm_smul, Real.norm_of_nonneg hr.le]
  congr 3
  field_simp

/-- The direction of the chart point. -/
theorem highChartAt_direction (hr : 0 < r) (x : Space) : ‖r • x‖⁻¹ • (r • x) = ‖x‖⁻¹ • x := by
  rw [norm_smul, Real.norm_of_nonneg hr.le, mul_inv, smul_smul, mul_right_comm,
    inv_mul_cancel₀ hr.ne', one_mul]

/-- The test at the chart point. -/
theorem highChartAt_test (hh : 0 < h) (hR : 0 < R) (hr : 0 < r) (c : ℝ) (f : RayR → ℝ)
    (w : Space × Space) : highChartTest c f (highChartAt b B θ h R ν r t w) =
      vanishCloseHighProduct (vanishCloseFrequencyCutoff R) f θ (c * h) (highRootAt b t)
        (w.1, r • w.2) := by
  unfold highChartTest vanishCloseHighProduct
  rw [highChartAt_cutoff hR hr]
  congr 2
  change (θ, w.1, (highChartAt b B θ h R ν r t w).radius c, ‖w.2‖⁻¹ • w.2) = _
  rw [highChartAt_radius hh hr, ← highChartAt_direction hr w.2]

/-- The derivative of the direction at the chart point. -/
theorem highChartAt_turn (hr : 0 < r) (w : Space × Space) (v : Space) :
    vanishCloseDirectionDeriv (r • w.2) (r • v) = (highChartAt b B θ h R ν r t w).turn v := by
  rw [vanishCloseDirectionDeriv_apply, highChartAt_direction hr]
  change _ = ‖w.2‖⁻¹ • (v - ⟪‖w.2‖⁻¹ • w.2, v⟫_ℝ • (‖w.2‖⁻¹ • w.2))
  rw [real_inner_smul_right, mul_smul, ← smul_sub, smul_smul, norm_smul,
    Real.norm_of_nonneg hr.le, mul_inv, mul_right_comm, inv_mul_cancel₀ hr.ne', one_mul]

/-- The derivative of the cutoff at the chart point. -/
theorem highChartAt_cutoffDeriv (hR : 0 < R) (hr : 0 < r) (w : Space × Space) (v : Space) :
    fderiv ℝ (vanishCloseFrequencyCutoff R) (r • w.2) (r • v) =
      (highChartAt b B θ h R ν r t w).cutoffDeriv v := by
  have hs : 0 < r + R := add_pos hr hR
  have h₁ : 1 - r / (r + R) = R / (r + R) := by
    field_simp
    ring
  let ξ := r • w.2
  have hd : 0 < R ^ 2 + ‖ξ‖ ^ 2 := by positivity
  have hn : HasFDerivAt (fun x : Space ↦ R ^ 2 + ‖x‖ ^ 2) (2 • innerSL ℝ ξ) ξ :=
    (hasStrictFDerivAt_norm_sq ξ).hasFDerivAt.const_add _
  have hq : HasFDerivAt (fun x : Space ↦ 4 * (R ^ 2 / (R ^ 2 + ‖x‖ ^ 2)) - 1)
      ((4 * (R ^ 2 * -((R ^ 2 + ‖ξ‖ ^ 2) ^ 2)⁻¹)) • (2 • innerSL ℝ ξ)) ξ := by
    have h := ((((hasDerivAt_inv hd.ne').const_mul (R ^ 2)).const_mul 4).sub_const 1).comp_hasFDerivAt
      ξ hn
    exact h
  have hst : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (4 * (R ^ 2 / (R ^ 2 + ‖ξ‖ ^ 2)) - 1))
        (4 * (R ^ 2 / (R ^ 2 + ‖ξ‖ ^ 2)) - 1) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  have hc : fderiv ℝ (vanishCloseFrequencyCutoff R) ξ = _ := (hst.comp_hasFDerivAt ξ hq).fderiv
  have hnorm : ‖ξ‖ = r * ‖w.2‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
  change fderiv ℝ (vanishCloseFrequencyCutoff R) ξ (r • v) = _
  rw [hc]
  change deriv Real.smoothTransition (4 * (R ^ 2 / (R ^ 2 + ‖ξ‖ ^ 2)) - 1) *
    (4 * (R ^ 2 * -((R ^ 2 + ‖ξ‖ ^ 2) ^ 2)⁻¹) * (2 • ⟪r • w.2, r • v⟫_ℝ)) =
    deriv Real.smoothTransition (4 * ((1 - r / (r + R)) ^ 2 / ((1 - r / (r + R)) ^ 2 +
      (r / (r + R)) ^ 2 * ‖w.2‖ ^ 2)) - 1) * (4 * (-((1 - r / (r + R)) ^ 2 * ((r / (r + R)) ^ 2 *
        (2 * ⟪w.2, v⟫_ℝ))) / ((1 - r / (r + R)) ^ 2 + (r / (r + R)) ^ 2 * ‖w.2‖ ^ 2) ^ 2))
  have he : (R / (r + R)) ^ 2 / ((R / (r + R)) ^ 2 + (r / (r + R)) ^ 2 * ‖w.2‖ ^ 2) =
      R ^ 2 / (R ^ 2 + ‖ξ‖ ^ 2) := by
    rw [hnorm]
    field_simp
  have hd' : 0 < R ^ 2 + (r * ‖w.2‖) ^ 2 := by positivity
  rw [h₁, he, real_inner_smul_left, real_inner_smul_right, nsmul_eq_mul, hnorm]
  congr 1
  push_cast
  have h₂ : (R / (r + R)) ^ 2 + (r / (r + R)) ^ 2 * ‖w.2‖ ^ 2 =
      (R ^ 2 + (r * ‖w.2‖) ^ 2) / (r + R) ^ 2 := by
    field_simp
  rw [h₂]
  field_simp

end NLW
