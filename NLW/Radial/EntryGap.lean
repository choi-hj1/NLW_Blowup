module

public import NLW.Radial.CutScale
public import NLW.Radial.Range

import Mathlib.Tactic.Ring

/-! # The radial entry gap

For sufficiently small epsilon, an endpoint below eight times the radial cutoff
lies beyond the entry radius and has ratio greater than twice the entry ratio.
-/

public section

open Filter Set
open scoped Topology

namespace NLW

/-- For fixed positive `A` and `D`, the radial entry and endpoint bounds yield
strict radius ordering, a reciprocal cutoff bound, and a factor-two ratio gap.
The smallness threshold for `ε` is uniform in `α`, `L`, the radii, and `v`. -/
theorem eventually_radial_entry_gap {A D : ℝ} (hA : 0 < A) (hD : 0 < D) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ (α L : ℝ), 0 < α → 0 < L → ∀ (a b : ℝ) (v : ℝ → ℝ),
        radialKappa α L a = D / ε → radialRatio α L v a ≤ A * ε →
        radialKappa α L b ≤ 8 * radialCut ε →
        1 < radialKappa α L b * radialRatio α L v b →
        a < b ∧ 1 / (8 * radialCut ε) ≤ radialRatio α L v b ∧
          radialRatio α L v a < radialRatio α L v b / 2 := by
  have hsmall := tendsto_mul_radialCut_zero.eventually
    (Iio_mem_nhds (div_pos zero_lt_one (mul_pos (by norm_num : (0 : ℝ) < 16) hA)))
  filter_upwards [eventually_mem_nhdsWithin, eventually_eight_mul_radialCut_lt_div hD,
    hsmall] with ε hε hcutScale hεsmall
  intro α L hα hL a b v hκa hRa hκb hprod
  have hεpos : 0 < ε := hε
  have hcut : 0 < 8 * radialCut ε := mul_pos (by norm_num) (radialCut_pos hεpos)
  have hab : a < b := by
    apply lt_of_not_ge
    intro hba
    have hκ := antitone_radial_kappa hα hL hba
    rw [hκa] at hκ
    exact (hκ.trans hκb).not_gt hcutScale
  have hRb : 0 < radialRatio α L v b :=
    pos_of_mul_pos_right (zero_lt_one.trans hprod) (radial_kappa_pos hα hL).le
  have hRbCut : 1 / (8 * radialCut ε) < radialRatio α L v b := by
    apply (div_lt_iff₀' hcut).mpr
    exact hprod.trans_le (mul_le_mul_of_nonneg_right hκb hRb.le)
  have hentry : 2 * (A * ε) < 1 / (8 * radialCut ε) := by
    apply (lt_div_iff₀ hcut).mpr
    calc
      2 * (A * ε) * (8 * radialCut ε) = (ε * radialCut ε) * (16 * A) := by ring
      _ < 1 := (lt_div_iff₀ (mul_pos (by norm_num) hA)).mp hεsmall
  refine ⟨hab, hRbCut.le, (lt_div_iff₀ zero_lt_two).mpr ?_⟩
  rw [mul_comm (radialRatio α L v a) 2]
  exact (mul_le_mul_of_nonneg_left hRa zero_le_two).trans_lt (hentry.trans hRbCut)

end NLW
