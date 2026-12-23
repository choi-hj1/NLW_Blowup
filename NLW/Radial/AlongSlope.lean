module

public import NLW.Radial.ClockInterval
public import NLW.Radial.Midpoint
import Mathlib.Tactic.Ring

/-! # The quantitative radial expansion along a positive slope trajectory -/

public section

open Set

namespace NLW

/-- At a terminal point whose clock value exceeds twice the entry clock value,
the radial expansion has an exponentially damped endpoint error and an explicit
forcing and truncation error. The terminal clock is still positive, with its
product with kappa between one and the entry deficit bound. -/
theorem abs_radial_kappa_sub_expansion_le_along_slope
    (n : ℕ) {α L a b B : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < L) (ha : 0 < a) (hab : a < b) (hB : 0 < B)
    (hv : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧
      0 < deriv v t ∧
      ((1 - (1 + 2 * α) * (v t) ^ 2) / (1 - (v t) ^ 2)) * deriv v t =
        2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t))
    (hdeficit : 1 - v a ≤ B * α) (hscale : L * radialKappa α L a ≤ 1)
    (hαhalf : α ≤ 1 / 2) (hαB : α * B ≤ 1 / 2)
    (hhalf : radialRatio α L v a < radialRatio α L v b / 2) :
    let κ := radialKappa α L
    let r := radialRatio α L v
    1 < κ b * r b ∧ κ b * r b ≤ B ∧ 0 < r b ∧
      |κ b - radialExpansion (2 * L) n (r b)| ≤
        (κ a + |radialExpansion (2 * L) n (r b / 2)|) * Real.exp (-r b / (4 * L)) +
          (α * (6 + 6 * B) / L +
            ((n + 1).factorial : ℝ) * (2 * L) ^ (n + 1) / (r b / 2) ^ (n + 2)) := by
  intro κ r
  have hclock := radial_clock_interval (b := b) hα hL ha hv hdeficit hscale hαhalf hαB
  obtain ⟨_, _, _, hra, _, _, _⟩ := hclock a ⟨le_rfl, hab.le⟩
  obtain ⟨_, hLower, hUpper, hrb, _, _, _⟩ := hclock b ⟨hab.le, le_rfl⟩
  refine ⟨hLower, hUpper, hrb, ?_⟩
  have hκd (t : ℝ) : DifferentiableAt ℝ κ t :=
    (hasDerivAt_radial_kappa α L t).differentiableAt
  have hrd (t : ℝ) (ht : t ∈ Icc a b) : DifferentiableAt ℝ r t :=
    (hclock t ht).2.2.2.2.1
  have hE : 0 ≤ α * (6 + 6 * B) / L := by
    exact div_nonneg (mul_nonneg hα.le
      (add_nonneg (by norm_num) (mul_nonneg (by norm_num) hB.le))) hL.le
  have h := abs_sub_radialExpansion_le_of_midpoint (κ := κ) (r := r) (B := κ a) n hab
    (mul_pos zero_lt_two hL) hE
    (fun t _ ↦ (hκd t).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hrd t ht).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hκd t).differentiableWithinAt)
    (fun t ht ↦ (hrd t (Ioo_subset_Icc_self ht)).differentiableWithinAt)
    hra hhalf
    (fun t ht ↦ (hclock t (Ioo_subset_Icc_self ht)).2.2.2.2.2.1.le)
    (fun t ht ↦ (hclock t (Ioo_subset_Icc_self ht)).2.2.2.2.2.2)
    (fun t ht ↦ by
      have hbnd := (hclock t ht).1
      rw [abs_of_pos hbnd.1]
      exact hbnd.2)
  simpa only [show 2 * (2 * L) = 4 * L by ring] using h

end NLW
