module

public import NLW.Radial.Coefficients
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Quantitative forcing in the scaled radial equation -/

public section

namespace NLW

private theorem radial_aux_bounds {x : ℝ} (hx : x ≤ 1 / 2) :
    0 ≤ (3 - 2 * x) / (2 - x) ∧ (3 - 2 * x) / (2 - x) ≤ 2 := by
  have hden : 0 < 2 - x := by linarith only [hx]
  exact ⟨div_nonneg (by linarith only [hx]) hden.le, (div_le_iff₀ hden).mpr (by ring_nf; norm_num)⟩

/-- The correction to the leading scaled radial coefficient is bounded by twice
the product of the scaling parameter and the scaled inverse radius. -/
theorem abs_radialP_correction_le {α κ R : ℝ} (hα : 0 < α) (hκ : 0 < κ)
    (hscale : α * κ * R ≤ 1 / 2) :
    |radialP α κ R - (κ - 1 / R)| ≤ 2 * α * κ := by
  obtain ⟨haux₀, haux₂⟩ := radial_aux_bounds hscale
  rw [radialP, add_sub_cancel_left, abs_of_nonneg (mul_nonneg (mul_nonneg hα.le hκ.le) haux₀)]
  calc
    _ ≤ α * κ * 2 := mul_le_mul_of_nonneg_left haux₂ (mul_nonneg hα.le hκ.le)
    _ = _ := by ring

/-- The scaled forcing coefficient is at least `L`. Its absolute difference
from `2 * L` is controlled by both small scaling products and the remaining
radial correction. -/
theorem radialC_forcing_bounds {α L κ R : ℝ} (hα : 0 < α) (hL : 0 < L)
    (hκ : 0 < κ) (hR : 0 < R)
    (hscale : α * κ * R ≤ 1 / 2) (hLscale : α * L * κ ≤ 1 / 2) :
    L ≤ radialC α L κ R ∧
      |radialC α L κ R - 2 * L| ≤ 4 * L * (α * κ * R + α * L * κ) + 2 * α * R := by
  let x := α * κ * R
  let y := α * L * κ
  let A := (3 - 2 * x) / (2 - x)
  have hx : 0 ≤ x := mul_nonneg (mul_nonneg hα.le hκ.le) hR.le
  have hy : 0 ≤ y := mul_nonneg (mul_nonneg hα.le hL.le) hκ.le
  have hden : 0 < 1 - y := by change 0 < 1 - α * L * κ; linarith only [hLscale]
  have hhalf : (1 / 2 : ℝ) ≤ 1 - y := by change _ ≤ 1 - α * L * κ; linarith only [hLscale]
  have hx_half : x ≤ 1 / 2 := hscale
  have hA : 0 ≤ A ∧ A ≤ 2 := radial_aux_bounds hx_half
  have hcorr : 0 ≤ α * R * A := mul_nonneg (mul_nonneg hα.le hR.le) hA.1
  have hbase : L ≤ 2 * L * (1 - x) / (1 - y) := by
    apply (le_div_iff₀ hden).mpr
    calc
      L * (1 - y) ≤ L := mul_le_of_le_one_right hL.le (sub_le_self _ hy)
      _ ≤ L * (2 * (1 - x)) := le_mul_of_one_le_right hL.le (by linarith only [hx_half])
      _ = _ := by ring
  have hbase_eq : 2 * L * (1 - x) / (1 - y) - 2 * L = 2 * L * (y - x) / (1 - y) := by
    apply (eq_div_iff hden.ne').mpr
    rw [sub_mul, div_mul_cancel₀ _ hden.ne']
    ring
  have hbase_diff : |2 * L * (1 - x) / (1 - y) - 2 * L| ≤ 4 * L * (x + y) := by
    rw [hbase_eq, abs_div, abs_mul, abs_of_nonneg (mul_nonneg zero_le_two hL.le),
      abs_of_nonneg hden.le]
    have hdiff : |y - x| ≤ x + y := abs_le.mpr ⟨by linarith only [hy], by linarith only [hx]⟩
    calc
      _ ≤ (2 * L * (x + y)) / (1 - y) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiff (mul_nonneg zero_le_two hL.le)) hden.le
      _ ≤ (2 * L * (x + y)) / (1 / 2) := div_le_div_of_nonneg_left
        (mul_nonneg (mul_nonneg zero_le_two hL.le) (add_nonneg hx hy)) (by norm_num) hhalf
      _ = _ := by ring
  change L ≤ 2 * L * (1 - x) / (1 - y) + α * R * A ∧
    |2 * L * (1 - x) / (1 - y) + α * R * A - 2 * L| ≤ 4 * L * (x + y) + 2 * α * R
  refine ⟨hbase.trans (le_add_of_nonneg_right hcorr), ?_⟩
  rw [add_sub_right_comm]
  calc
    _ ≤ |2 * L * (1 - x) / (1 - y) - 2 * L| + |α * R * A| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_of_nonneg hcorr]
      apply add_le_add hbase_diff
      calc
        α * R * A ≤ α * R * 2 := mul_le_mul_of_nonneg_left hA.2 (mul_nonneg hα.le hR.le)
        _ = _ := by ring

/-- The scaled radial balance gives the absolute forcing estimate for the
damped transport equation. -/
theorem abs_radial_transport_forcing_le {α L κ R d : ℝ}
    (hα : 0 < α) (hL : 0 < L) (hκ : 0 < κ) (hR : 0 < R)
    (hscale : α * κ * R ≤ 1 / 2) (hLscale : α * L * κ ≤ 1 / 2)
    (hP : radialP α κ R ≤ κ) (hd : 0 < d)
    (hbalance : radialP α κ R * d = 2 * κ * radialC α L κ R) :
    |2 * L * (-2 * κ) + d * (κ - 1 / R)| ≤
      d * (2 * α * κ + κ / L * (4 * L * (α * κ * R + α * L * κ) + 2 * α * R)) := by
  obtain ⟨hCL, hCdiff⟩ := radialC_forcing_bounds hα hL hκ hR hscale hLscale
  have hPdiff := abs_radialP_correction_le hα hκ hscale
  have hdL : 2 * L ≤ d := by
    apply le_of_mul_le_mul_left (a := κ) _ hκ
    calc
      κ * (2 * L) = (2 * κ) * L := by ring
      _ ≤ (2 * κ) * radialC α L κ R :=
        mul_le_mul_of_nonneg_left hCL (mul_nonneg zero_le_two hκ.le)
      _ = radialP α κ R * d := hbalance.symm
      _ ≤ κ * d := mul_le_mul_of_nonneg_right hP hd.le
  have hκd : 2 * κ ≤ d * (κ / L) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hL).mpr
    calc
      2 * κ * L = κ * (2 * L) := by ring
      _ ≤ κ * d := mul_le_mul_of_nonneg_left hdL hκ.le
      _ = d * κ := mul_comm _ _
  have hsplit : 2 * L * (-2 * κ) + d * (κ - 1 / R) =
      d * ((κ - 1 / R) - radialP α κ R) + (2 * κ) * (radialC α L κ R - 2 * L) := by
    calc
      _ = d * ((κ - 1 / R) - radialP α κ R) + (radialP α κ R * d - 4 * L * κ) := by ring
      _ = _ := by rw [hbalance]; ring
  rw [hsplit]
  calc
    _ ≤ |d * ((κ - 1 / R) - radialP α κ R)| + |(2 * κ) * (radialC α L κ R - 2 * L)| :=
      abs_add_le _ _
    _ ≤ d * (2 * α * κ) + (2 * κ) * (4 * L * (α * κ * R + α * L * κ) + 2 * α * R) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hd.le, abs_of_nonneg (mul_nonneg zero_le_two hκ.le),
        abs_sub_comm (κ - 1 / R)]
      exact add_le_add (mul_le_mul_of_nonneg_left hPdiff hd.le)
        (mul_le_mul_of_nonneg_left hCdiff (mul_nonneg zero_le_two hκ.le))
    _ ≤ d * (2 * α * κ) + (d * (κ / L)) * (4 * L * (α * κ * R + α * L * κ) + 2 * α * R) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hκd ((abs_nonneg _).trans hCdiff))
    _ = _ := by ring

end NLW
