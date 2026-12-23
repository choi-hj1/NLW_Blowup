module

public import NLW.Radial.Scaled
import NLW.Radial.Range
import NLW.Radial.Forcing
import NLW.Radial.SmallError
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Uniform bounds and forcing for the radial clock on a forward interval -/

public section

open Set

namespace NLW

/-- The entry bounds propagate on every later closed interval. In the original
radial variable, the approximate damped equation has error bounded by the
positive clock derivative times the uniform small parameter. -/
theorem radial_clock_interval {α L a b B : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < L) (ha : 0 < a)
    (hv : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧
      0 < deriv v t ∧
      ((1 - (1 + 2 * α) * (v t) ^ 2) / (1 - (v t) ^ 2)) * deriv v t =
        2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t))
    (hdeficit : 1 - v a ≤ B * α) (hscale : L * radialKappa α L a ≤ 1)
    (hαhalf : α ≤ 1 / 2) (hαB : α * B ≤ 1 / 2) :
    let κ := radialKappa α L
    let r := radialRatio α L v
    ∀ t ∈ Icc a b, (0 < κ t ∧ κ t ≤ κ a) ∧ 1 < κ t * r t ∧ κ t * r t ≤ B ∧
      0 < r t ∧ DifferentiableAt ℝ r t ∧ 0 < deriv r t ∧
      |2 * L * deriv κ t + deriv r t * (κ t - 1 / r t)| ≤
        deriv r t * (α * (6 + 6 * B) / L) := by
  intro κ r t ht
  have hmono : MonotoneOn v (Ioi (0 : ℝ)) :=
    (strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
      (fun s hs ↦ (hv s hs).1.continuousAt.continuousWithinAt) (by
        rw [interior_Ioi]
        exact fun s hs ↦ (hv s hs).2.2.2.1)).monotoneOn
  have htpos : 0 < t := ha.trans_le ht.1
  obtain ⟨hκ, hLκ, hκr⟩ := radial_range hα hL ha ht.1 hscale hdeficit
    (hmono (mem_Ioi.mpr ha) (mem_Ioi.mpr htpos) ht.1)
  obtain ⟨hvDiff, hvPos, hvUpper, _, hvEq⟩ := hv t htpos
  obtain ⟨hr, hrDiff, _, hP, _, hODE, hrDeriv, hκrLower⟩ :=
    radial_scaled_clock hα hL htpos hvDiff hvPos hvUpper hvEq
  refine ⟨hκ, hκrLower, hκr, hr, hrDiff, hrDeriv, ?_⟩
  have hrHalf : α * κ t * r t ≤ 1 / 2 := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hκr hα.le).trans hαB
  have hκHalf : α * L * κ t ≤ 1 / 2 := by
    rw [mul_assoc]
    exact (mul_le_of_le_one_right hα.le hLκ).trans hαhalf
  have hforcing := abs_radial_transport_forcing_le hα hL hκ.1 hr hrHalf hκHalf
    hP hrDeriv hODE
  have hsmall := radial_small_error_le hα hL hκ.1 hr hκr hLκ
  change |2 * L * deriv (radialKappa α L) t + deriv r t * (κ t - 1 / r t)| ≤ _
  rw [(hasDerivAt_radial_kappa α L t).deriv]
  exact hforcing.trans (mul_le_mul_of_nonneg_left hsmall hrDeriv.le)

end NLW
