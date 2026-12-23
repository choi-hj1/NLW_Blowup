module

public import NLW.Radial.Coordinates
public import NLW.Radial.Entry

import Mathlib.Tactic.Ring

/-!
# Quantitative radial range

Bounds for the scaled coordinate and slope ratio beyond a reference radius,
together with the exact coordinate and the scale bound at logarithmic entry.
-/

public section

open Filter Set
open scoped Topology

namespace NLW

/-- With positive scale parameters, the radial coordinate decreases with radius. -/
theorem antitone_radial_kappa {α L : ℝ} (hα : 0 < α) (hL : 0 < L) :
    Antitone (radialKappa α L) := by
  intro a ξ haξ
  unfold radialKappa
  exact div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left haξ (neg_nonpos.mpr zero_le_two)))
    (mul_pos hα hL).le

/-- Multiplying the radial ratio by `κ` leaves the slope deficit divided by `α`. -/
theorem radial_kappa_mul_radial_ratio {α L ξ : ℝ} (v : ℝ → ℝ)
    (hα : 0 < α) (hL : 0 < L) :
    radialKappa α L ξ * radialRatio α L v ξ = (1 - v ξ) / α := by
  have hκ : 0 < radialKappa α L ξ := radial_kappa_pos hα hL
  rw [radialRatio, ← mul_div_assoc, mul_comm (radialKappa α L ξ) (1 - v ξ),
    mul_comm α (radialKappa α L ξ), ← div_div, mul_div_cancel_right₀ _ hκ.ne']

/-- Beyond the reference radius, the coordinate stays positive and the entry
bounds for `κ`, `L * κ`, and `κ * R` propagate. -/
theorem radial_range {α L a ξ B : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < L) (_ha : 0 < a) (haξ : a ≤ ξ)
    (hscale : L * radialKappa α L a ≤ 1) (hdeficit : 1 - v a ≤ B * α)
    (hv : v a ≤ v ξ) :
    (0 < radialKappa α L ξ ∧ radialKappa α L ξ ≤ radialKappa α L a) ∧
      L * radialKappa α L ξ ≤ 1 ∧ radialKappa α L ξ * radialRatio α L v ξ ≤ B := by
  have hκle := antitone_radial_kappa hα hL haξ
  refine ⟨⟨radial_kappa_pos hα hL, hκle⟩,
    (mul_le_mul_of_nonneg_left hκle hL.le).trans hscale, ?_⟩
  rw [radial_kappa_mul_radial_ratio v hα hL]
  exact (div_le_iff₀ hα).mpr ((sub_le_sub_left hv 1).trans hdeficit)

/-- At the logarithmic entry radius, the scaled coordinate is exactly `D / ε`. -/
theorem radial_kappa_radial_entry_xi {α ℓ D ε : ℝ}
    (hα : 0 < α) (hℓ : 0 < ℓ) (hD : 0 < D) (hε : 0 < ε) :
    radialKappa α (ε ^ 2 * ℓ) (radialEntryXi α ℓ D ε) = D / ε := by
  have hden : 0 < α * (ε ^ 2 * ℓ) := mul_pos hα (mul_pos (pow_pos hε _) hℓ)
  rw [radialKappa, exp_neg_two_mul_radialEntryXi hα hℓ hD hε,
    mul_div_cancel_left₀ _ hden.ne']

/-- The product of the scale and the entry coordinate is at most one for all
sufficiently small positive `ε`. -/
theorem eventually_mul_radial_entry_kappa_le_one {ℓ D : ℝ} (hℓ : 0 < ℓ) (hD : 0 < D) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), (ε ^ 2 * ℓ) * (D / ε) ≤ 1 := by
  have hprod : 0 < ℓ * D := mul_pos hℓ hD
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 / (ℓ * D) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (div_pos zero_lt_one hprod))
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  filter_upwards [hsmall, hpos] with ε hεsmall hε
  rw [← mul_div_assoc, show (ε ^ 2 * ℓ) * D = ε * (ε * (ℓ * D)) by ring,
    mul_div_cancel_left₀ _ hε.ne']
  exact ((lt_div_iff₀ hprod).mp hεsmall).le

end NLW
