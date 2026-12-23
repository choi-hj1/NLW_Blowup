module

public import NLW.Angular.HeatDuhamel
public import NLW.Angular.HeatTrace

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Scalar heat inverse with a prescribed trace coefficient -/

public section

namespace NLW

/-- Add the homogeneous heat correction with coefficient
`F + 4 * μ * heatModeInverse μ b a g a` to the forced heat inverse. -/
@[expose] noncomputable def heatModeWithTrace (μ b a : ℝ) (g : ℝ → ℝ) (F x : ℝ) : ℝ :=
  heatModeInverse μ b a g x +
    heatTraceMode μ b a (F + 4 * μ * heatModeInverse μ b a g a) x

/-- The corrected heat mode solves the forced heat equation at every time. -/
theorem hasDerivAt_heatModeWithTrace {μ b a F x : ℝ} {g : ℝ → ℝ} (hg : Continuous g) :
    HasDerivAt (heatModeWithTrace μ b a g F)
      (g x - μ * heatModeWithTrace μ b a g F x) x := by
  unfold heatModeWithTrace
  convert (hasDerivAt_heat_mode_inverse hg).add
    (hasDerivAt_heatTraceMode μ b a (F + 4 * μ * heatModeInverse μ b a g a) x) using 1
  ring

/-- At the base time, the eigenvalue-weighted trace equals the input minus
the low-frequency part of the correction coefficient. -/
theorem neg_four_mul_heatModeWithTrace_at_base (μ b a : ℝ) (g : ℝ → ℝ) (F : ℝ) :
    -4 * μ * heatModeWithTrace μ b a g F a =
      F - spectralCutoff (b * μ) * (F + 4 * μ * heatModeInverse μ b a g a) := by
  rw [heatModeWithTrace, mul_add, neg_four_mul_heatTraceMode]
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul]
  ring

/-- The Duhamel contribution to the low-frequency trace error is bounded by
`8 * |heatModeInverse μ b a g a| / b`. -/
theorem abs_spectralCutoff_mul_heatModeInverse_le {μ b a : ℝ} (g : ℝ → ℝ)
    (hμ : 0 ≤ μ) (hb : 1 ≤ b) :
    |spectralCutoff (b * μ) * 4 * μ * heatModeInverse μ b a g a| ≤
      8 * |heatModeInverse μ b a g a| / b := by
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  by_cases hsupport : 2 ≤ b * μ
  · have hcut : spectralCutoff (b * μ) = 0 :=
      spectralCutoff_eq_zero (by rwa [abs_of_nonneg (mul_nonneg hbpos.le hμ)])
    simp only [hcut, zero_mul, abs_zero]
    exact div_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) hbpos.le
  · have hcut := spectralCutoff_mem_Icc (b * μ)
    simp only [abs_mul, abs_of_nonneg hcut.1, abs_of_nonneg hμ,
      abs_of_nonneg (by norm_num : 0 ≤ (4 : ℝ))]
    apply (le_div_iff₀ hbpos).mpr
    calc
      spectralCutoff (b * μ) * 4 * μ * |heatModeInverse μ b a g a| * b =
          spectralCutoff (b * μ) * (4 * (b * μ) * |heatModeInverse μ b a g a|) := by ring
      _ ≤ 4 * (b * μ) * |heatModeInverse μ b a g a| :=
        mul_le_of_le_one_left
          (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hbpos.le hμ)) (abs_nonneg _))
          hcut.2
      _ ≤ 4 * 2 * |heatModeInverse μ b a g a| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_of_not_ge hsupport) (by norm_num)) (abs_nonneg _)
      _ = 8 * |heatModeInverse μ b a g a| := by norm_num

end NLW
