module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pointwise flux estimates for the physical energy of wave differences -/

public section

open scoped InnerProductSpace

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The magnitude of the wave flux paired with `h` is bounded by the norm of `h`
times the physical energy density. -/
theorem abs_wave_flux_le (g h : E) (v z : ℝ) :
    |v * ⟪h, g⟫_ℝ| ≤ ‖h‖ * (v ^ 2 + ‖g‖ ^ 2 + z ^ 2) / 2 := by
  have hyoung : |v| * ‖g‖ ≤ (v ^ 2 + ‖g‖ ^ 2 + z ^ 2) / 2 := by
    rw [← sq_abs v]
    nlinarith only [sq_nonneg (|v| - ‖g‖), sq_nonneg z]
  calc
    |v * ⟪h, g⟫_ℝ| = |v| * |⟪h, g⟫_ℝ| := abs_mul _ _
    _ ≤ |v| * (‖h‖ * ‖g‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm h g) (abs_nonneg v)
    _ = ‖h‖ * (|v| * ‖g‖) := by ring
    _ ≤ ‖h‖ * ((v ^ 2 + ‖g‖ ^ 2 + z ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left hyoung (norm_nonneg h)
    _ = ‖h‖ * (v ^ 2 + ‖g‖ ^ 2 + z ^ 2) / 2 := by ring

private theorem abs_wave_flux_le_neg_weight_time (g h : E) (v z : ℝ) {w_t : ℝ}
    (hwt : w_t ≤ -‖h‖) :
    |v * ⟪h, g⟫_ℝ| ≤ -(w_t * (v ^ 2 + ‖g‖ ^ 2 + z ^ 2) / 2) := by
  have henergy : 0 ≤ v ^ 2 + ‖g‖ ^ 2 + z ^ 2 :=
    add_nonneg (add_nonneg (sq_nonneg v) (sq_nonneg ‖g‖)) (sq_nonneg z)
  have hnorm : ‖h‖ ≤ -w_t := by linarith only [hwt]
  have hmul := mul_le_mul_of_nonneg_right hnorm henergy
  have hflux := abs_wave_flux_le g h v z
  linarith only [hmul, hflux]

/-- The weight contribution to the derivative minus divergence of the weighted
energy current is nonpositive if the time derivative is at most `-‖h‖`. -/
theorem weighted_wave_flux_sub_nonpos (g h : E) (v z : ℝ) {w_t : ℝ}
    (hwt : w_t ≤ -‖h‖) :
    w_t * (v ^ 2 + ‖g‖ ^ 2 + z ^ 2) / 2 - v * ⟪h, g⟫_ℝ ≤ 0 := by
  have hflux := neg_le_of_abs_le (abs_wave_flux_le_neg_weight_time g h v z hwt)
  linarith only [hflux]

/-- The same condition on the weight controls the other sign of the spatial flux. -/
theorem weighted_wave_flux_add_nonpos (g h : E) (v z : ℝ) {w_t : ℝ}
    (hwt : w_t ≤ -‖h‖) :
    w_t * (v ^ 2 + ‖g‖ ^ 2 + z ^ 2) / 2 + v * ⟪h, g⟫_ℝ ≤ 0 := by
  have hflux := (le_abs_self (v * ⟪h, g⟫_ℝ)).trans
    (abs_wave_flux_le_neg_weight_time g h v z hwt)
  linarith only [hflux]

/-- The moving boundary of a ball shrinking at unit speed contributes the outward
normal flux minus the energy density. This contribution is nonpositive. -/
theorem wave_flux_sub_energy_nonpos_of_unit_normal (g n : E) (v z : ℝ)
    (hn : ‖n‖ = 1) :
    v * ⟪n, g⟫_ℝ - (v ^ 2 + ‖g‖ ^ 2 + z ^ 2) / 2 ≤ 0 := by
  have hwt : (-1 : ℝ) ≤ -‖n‖ := by rw [hn]
  have hflux := weighted_wave_flux_add_nonpos g n v z hwt
  linarith only [hflux]

/-- The expanded pointwise derivative minus divergence is bounded by `2 * C`
times the weighted physical energy density when the unweighted reaction term is
at most `C * (z ^ 2 + v ^ 2)`. For a wave equation `z_tt - Δz = source`, the
reaction term is `v * (source + z)`. -/
theorem weighted_wave_energy_deriv_sub_div_le (g h : E) (v z : ℝ)
    {w w_t C reaction : ℝ} (hw : 0 ≤ w) (hwt : w_t ≤ -‖h‖) (hC : 0 ≤ C)
    (hreaction : reaction ≤ C * (z ^ 2 + v ^ 2)) :
    w_t * (v ^ 2 + ‖g‖ ^ 2 + z ^ 2) / 2 - v * ⟪h, g⟫_ℝ + w * reaction ≤
      2 * C * (w * ((v ^ 2 + ‖g‖ ^ 2 + z ^ 2) / 2)) := by
  have hflux := weighted_wave_flux_sub_nonpos g h v z hwt
  have hsum : z ^ 2 + v ^ 2 ≤ v ^ 2 + ‖g‖ ^ 2 + z ^ 2 := by
    linarith only [sq_nonneg ‖g‖]
  calc
    _ ≤ 0 + w * (C * (z ^ 2 + v ^ 2)) :=
      add_le_add hflux (mul_le_mul_of_nonneg_left hreaction hw)
    _ = w * C * (z ^ 2 + v ^ 2) := by ring
    _ ≤ w * C * (v ^ 2 + ‖g‖ ^ 2 + z ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg hw hC)
    _ = 2 * C * (w * ((v ^ 2 + ‖g‖ ^ 2 + z ^ 2) / 2)) := by ring

end NLW
