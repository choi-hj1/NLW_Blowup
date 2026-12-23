module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transverse time averages

The fundamental theorem of calculus controls the time average of the angular
Laplacian restricted to a comparison curve by a derivative residual and an
endpoint term.
-/

public section

open Set

namespace NLW

/-- If a signal plus twice the derivative of a primitive has a bounded residual
after adding a constant, its shifted average is bounded by the residual and
twice the absolute endpoint change divided by the interval length. -/
theorem abs_interval_average_add_le_of_hasDerivAt
    {R D G : ℝ → ℝ} {T c E : ℝ} (hT : 0 < T)
    (hD : ContinuousOn D (Icc 0 T)) (hG : ContinuousOn G (Icc 0 T))
    (hderiv : ∀ a ∈ Icc 0 T, HasDerivAt R (D a) a)
    (hres : ∀ a ∈ Icc 0 T, |G a + c + 2 * D a| ≤ E) :
    |(∫ a in 0..T, G a) / T + c| ≤ 2 * |R T - R 0| / T + E := by
  have hu : uIcc (0 : ℝ) T = Icc 0 T := uIcc_of_le hT.le
  have hDi := hD.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hT.le
  have hGi := hG.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hT.le
  have hFTC : (∫ a in 0..T, D a) = R T - R 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a ha ↦ hderiv a (hu ▸ ha)) hDi
  let F (a : ℝ) := G a + c + 2 * D a
  have hF : |(∫ a in 0..T, F a)| ≤ E * T := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := F) (a := 0) (b := T) (C := E) fun a ha ↦ by
        rw [Real.norm_eq_abs]
        exact hres a (hu ▸ uIoc_subset_uIcc ha)
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hT] using h
  have hsplit : (∫ a in 0..T, F a) = (∫ a in 0..T, G a) + T * c + 2 * (R T - R 0) := by
    change (∫ a in 0..T, (G a + c) + 2 * D a) = _
    rw [intervalIntegral.integral_add (hGi.add intervalIntegrable_const) (hDi.const_mul 2),
      intervalIntegral.integral_add hGi intervalIntegrable_const, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, hFTC, sub_zero, smul_eq_mul]
  have hmean : (∫ a in 0..T, G a) / T + c =
      ((∫ a in 0..T, F a) - 2 * (R T - R 0)) / T := by
    rw [hsplit, add_sub_cancel_right, add_div, mul_div_cancel_left₀ _ hT.ne']
  rw [hmean, abs_div, abs_of_pos hT]
  calc
    _ ≤ (|(∫ a in 0..T, F a)| + |2 * (R T - R 0)|) / T :=
      div_le_div_of_nonneg_right (by
        simpa only [sub_zero, zero_sub, abs_neg] using
          abs_sub_le (∫ a in 0..T, F a) 0 (2 * (R T - R 0))) hT.le
    _ ≤ (E * T + 2 * |R T - R 0|) / T := by
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
      exact div_le_div_of_nonneg_right (add_le_add_left hF _) hT.le
    _ = _ := by rw [add_div, mul_div_cancel_right₀ _ hT.ne', add_comm]

/-- The angular Laplacian sampled along a comparison curve has time average
within an explicit error of `-4 * L`. The derivative of the restricted `R` is
given by `Ra + speed * Rκ`, and the speed error is measured relative to
`κ - 1 / R`. -/
theorem abs_transverse_average_add_le
    {R Ra Rκ κ speed G : ℝ → ℝ} {T M B e e' δ L : ℝ} (hT : 0 < T)
    (hD : ContinuousOn (fun a ↦ Ra a + speed a * Rκ a) (Icc 0 T))
    (hG : ContinuousOn G (Icc 0 T))
    (hderiv : ∀ a ∈ Icc 0 T, HasDerivAt R (Ra a + speed a * Rκ a) a)
    (hR : ∀ a ∈ Icc 0 T, |R a| ≤ M)
    (hRκ : ∀ a ∈ Icc 0 T, |Rκ a| ≤ B)
    (hspeed : ∀ a ∈ Icc 0 T, |speed a - (κ a - 1 / R a)| ≤ e)
    (hmodel : ∀ a ∈ Icc 0 T,
      |Ra a + (κ a - 1 / R a) * Rκ a + G a / 2 + δ * R a + 2 * L| ≤ e') :
    |(∫ a in 0..T, G a) / T + 4 * L| ≤ 4 * M / T + 2 * (e * B + e' + |δ| * M) := by
  have hres (a : ℝ) (ha : a ∈ Icc 0 T) :
      |G a + 4 * L + 2 * (Ra a + speed a * Rκ a)| ≤ 2 * (e * B + e' + |δ| * M) := by
    have hdrift : |(speed a - (κ a - 1 / R a)) * Rκ a| ≤ e * B := by
      rw [abs_mul]
      exact mul_le_mul (hspeed a ha) (hRκ a ha) (abs_nonneg _) ((abs_nonneg _).trans (hspeed a ha))
    have hdamping : |δ * R a| ≤ |δ| * M := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hR a ha) (abs_nonneg _)
    let drift := (speed a - (κ a - 1 / R a)) * Rκ a
    let residual := Ra a + (κ a - 1 / R a) * Rκ a + G a / 2 + δ * R a + 2 * L
    have heq : G a + 4 * L + 2 * (Ra a + speed a * Rκ a) =
        2 * (drift + residual - δ * R a) := by
      dsimp only [drift, residual]
      ring
    rw [heq, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have htriangle : |drift + residual - δ * R a| ≤ |drift + residual| + |δ * R a| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (drift + residual) 0 (δ * R a)
    exact htriangle.trans
      (add_le_add ((abs_add_le drift residual).trans (add_le_add hdrift (hmodel a ha))) hdamping)
  have htriangle : |R T - R 0| ≤ |R T| + |R 0| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (R T) 0 (R 0)
  have hend : |R T - R 0| ≤ M + M :=
    htriangle.trans (add_le_add (hR T ⟨hT.le, le_rfl⟩) (hR 0 ⟨le_rfl, hT.le⟩))
  calc
    _ ≤ 2 * |R T - R 0| / T + 2 * (e * B + e' + |δ| * M) :=
      abs_interval_average_add_le_of_hasDerivAt hT hD hG hderiv hres
    _ ≤ 4 * M / T + 2 * (e * B + e' + |δ| * M) := by
      apply add_le_add_left
      apply div_le_div_of_nonneg_right _ hT.le
      linarith only [hend]

end NLW
