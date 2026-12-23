module

public import NLW.Angular.HomogeneousHeat
public import NLW.Angular.KernelRotation

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rotation and time derivatives of the homogeneous heat correction -/

public section

open Set
open scoped ContDiff

namespace NLW

private theorem abs_heatTraceMode_one_le {μ b a x : ℝ}
    (hμ : 0 ≤ μ) (hb : 0 < b) (hx : a ≤ x) :
    |heatTraceMode μ b a 1 x| ≤ b / 4 := by
  by_cases hgap : b * μ ≤ 1
  · have hcut := spectralCutoff_eq_one (x := b * μ)
      (by rwa [abs_of_nonneg (mul_nonneg hb.le hμ)])
    simpa only [heatTraceMode, hcut, sub_self, mul_zero, zero_div, zero_mul, abs_zero]
      using (show 0 ≤ b / 4 by positivity)
  · have hμpos : 0 < μ := lt_of_le_of_ne hμ (fun he => hgap (by simp [← he]))
    have hcut := spectralCutoff_mem_Icc (b * μ)
    have hcut₀ := sub_nonneg.mpr hcut.2
    have hcut₁ := sub_le_self (1 : ℝ) hcut.1
    have hexp : Real.exp (-μ * (x - a)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ) (sub_nonneg.mpr hx))
    unfold heatTraceMode
    rw [mul_one, abs_div, abs_of_pos hμpos, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_pos (Real.exp_pos _), abs_of_nonneg hcut₀]
    apply (div_le_iff₀ hμpos).mpr
    calc
      _ ≤ (1 / 4 : ℝ) * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp (by norm_num)) hcut₁ hcut₀ (by norm_num)
      _ ≤ (1 / 4 : ℝ) * (b * μ) := by
        rw [mul_one, mul_one]
        exact le_mul_of_one_le_right (by norm_num) (le_of_not_ge hgap)
      _ = _ := by ring

private theorem exists_trace_source_majorant {F : Space → ℝ} (hf : ContDiff ℝ ∞ F) (a : ℝ) :
    ∃ M : ℕ → ℝ, Summable M ∧
      ∀ (l : ℕ) (y : UnitSphere), |heatSourceMode (fun _ => F) y l a| ≤ M l := by
  obtain ⟨C, _, hC⟩ := exists_bound_zonalIntegral_legendre_mul_pow hf 3
  have hsum : Summable (fun l : ℕ => ((1 + (l : ℝ)) ^ 2)⁻¹) := by
    have h := (Real.summable_nat_pow_inv (p := 2)).2 (by norm_num)
    have hshift := h.comp_injective Nat.succ_injective
    change Summable (fun l : ℕ => ((l.succ : ℝ) ^ 2)⁻¹) at hshift
    simpa only [Nat.cast_succ, add_comm (1 : ℝ)] using hshift
  refine ⟨fun l => 2 * C * ((1 + (l : ℝ)) ^ 2)⁻¹, hsum.mul_left _, ?_⟩
  intro l y
  rw [heatSourceMode, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (l : ℝ) + 1)]
  apply (mul_le_mul_of_nonneg_right (show 2 * (l : ℝ) + 1 ≤ 2 * (1 + l) by linarith)
    (abs_nonneg _)).trans
  dsimp only
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ = 2 * (|zonalIntegral (legendre l) F (y : Space)| * (1 + (l : ℝ)) ^ 3) := by ring
    _ ≤ 2 * C := mul_le_mul_of_nonneg_left (hC l y) zero_le_two

/-- Differentiation along a plane rotation transfers to the angular derivative
of the datum of the homogeneous heat correction. -/
theorem hasDerivAt_angularHeatTraceAdjustment_rotPlane {r b a x : ℝ} {F : Space → ℝ}
    (hf : ContDiff ℝ ∞ F) (hb : 0 < b) (hx : a ≤ x)
    (i j : Fin 3) (hij : i ≠ j) (y : UnitSphere) (s : ℝ) :
    HasDerivAt (fun z => angularHeatTraceAdjustment r b a F x
      (sphereMap (rotPlane i j hij z) y))
      (angularHeatTraceAdjustment r b a (angularDerivative i j F) x
        (sphereMap (rotPlane i j hij s) y)) s := by
  let R (z : ℝ) := sphereMap (rotPlane i j hij z) y
  let w (l : ℕ) := heatTraceMode (zonalEigen r l) b a 1 x
  have hw (l : ℕ) : |w l| ≤ b / 4 :=
    abs_heatTraceMode_one_le (by unfold zonalEigen; positivity) hb hx
  have hmode (l : ℕ) (c : ℝ) : heatTraceMode (zonalEigen r l) b a c x = w l * c := by
    simp only [w, heatTraceMode, mul_one]
  let G (l : ℕ) (z : ℝ) := heatTraceMode (zonalEigen r l) b a
    (heatSourceMode (fun _ => F) (R z) l a) x
  let D (l : ℕ) (z : ℝ) := heatTraceMode (zonalEigen r l) b a
    (heatSourceMode (fun _ => angularDerivative i j F) (R z) l a) x
  have hD (l : ℕ) (z : ℝ) : HasDerivAt (G l) (D l z) z := by
    simp only [G, D, hmode, heatSourceMode, R]
    exact ((hasDerivAt_zonalIntegral_rotPlane (contDiff_legendre l).continuous hf
      i j hij (y : Space) z).const_mul (2 * (l : ℝ) + 1)).const_mul (w l)
  obtain ⟨M, hM, hbound⟩ := exists_trace_source_majorant (contDiff_angular_derivative hf i j) a
  have hDmajor (l : ℕ) (z : ℝ) : ‖D l z‖ ≤ (b / 4) * M l := by
    rw [Real.norm_eq_abs]
    simp only [D, hmode, abs_mul]
    exact mul_le_mul (hw l) (hbound l (R z)) (abs_nonneg _) (by positivity)
  exact hasDerivAt_tsum (hM.mul_left _) hD hDmajor
    (angularHeatTraceAdjustment_summable hf hb hx (R s)).1 s

/-- The corrected heat evolution solves the homogeneous equation on the
closed half-line, with the spherical Laplacian transferred to the datum. -/
theorem angularHeatTraceAdjustment_solves_on_Ici {r b a x : ℝ} {F : Space → ℝ}
    (hf : ContDiff ℝ ∞ F) (hb : 0 < b) (hx : a ≤ x) (y : UnitSphere) :
    HasDerivWithinAt (fun t => angularHeatTraceAdjustment r b a F t y)
      (r ^ 2 * angularHeatTraceAdjustment r b a (sphericalLaplaceAt F) x y) (Ici a) x := by
  refine (hasDerivWithinAt_angularHeatTraceAdjustment hf hb hx y).congr_deriv ?_
  rw [angularHeatTraceAdjustment, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  let c := heatSourceMode (fun _ => F) y l a
  have hmode := neg_four_mul_heatTraceMode (zonalEigen r l) b a c x
  rw [← hmode, heatSourceMode_sphericalLaplaceAt (f := fun _ => F) hf y l]
  simp only [heatTraceMode, zonalEigen, one_pow, one_mul, c]
  ring

theorem angularHeatTraceAdjustment_solves {r b a x : ℝ} {F : Space → ℝ}
    (hf : ContDiff ℝ ∞ F) (hb : 0 < b) (hx : a < x) (y : UnitSphere) :
    HasDerivAt (fun t => angularHeatTraceAdjustment r b a F t y)
      (r ^ 2 * angularHeatTraceAdjustment r b a (sphericalLaplaceAt F) x y) x :=
  (angularHeatTraceAdjustment_solves_on_Ici hf hb hx.le y).hasDerivAt (Ici_mem_nhds hx)

end NLW
