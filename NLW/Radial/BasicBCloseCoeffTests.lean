module

public import NLW.Radial.BasicBCloseCoeffPhase

/-! # Properties of the actual coefficient `P₁`

Section 5.4, (5.40), and Section 6.1, (5.7) (the large coefficient in the proof of Lemma 6.2). The
coefficient is the actual `P₁ = χ(κ) (1/R_b - 1/R^app)` (`basicBCoeff`). This module proves its `C²`
regularity and compact support from lower bounds `R_b, R^app ≥ m₀/κ` and the right matching `R^app =
R_b`, and that `ε^{1/8} < 1/2` for all small `ε`.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace SchwartzMap Topology

namespace NLW

private local instance instCompactSpaceUnitSphereBasicBCloseCoeffTests :
    CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

local notation "Y" => OuterTorus × UnitSphere

section Lower

variable {ε K m₀ : ℝ} {Rb : ℝ → ℝ} {Ra : ℝ → C(Y, ℝ)}

/-- Section 6.1: `C²` regularity of the actual coefficient. It uses the assumed radial `C²` inputs
`hRbD`, `hRaD` on `κ > 1/2`; the lower bounds `R_b, R^app ≥ m₀/κ` only discharge positivity. -/
theorem contDiff_basicBCoeff_of_lower (he : 0 < ε) (hsmall : ε ^ (1 / 8 : ℝ) < 1 / 2)
    (hm₀ : 0 < m₀) (hRbl : ∀ κ, 1 / 2 < κ → m₀ ≤ κ * Rb κ)
    (hRal : ∀ κ, 1 / 2 < κ → ∀ z, m₀ ≤ κ * Ra κ z)
    (hRbD : ContDiffOn ℝ 2 Rb (Ioi (1 / 2))) (hRaD : ContDiffOn ℝ 2 Ra (Ioi (1 / 2))) :
    ContDiff ℝ 2 (basicBCoeff ε Rb Ra) :=
  contDiff_basicBCoeff he hsmall (fun κ hκ => pos_of_le_mul_basicBCoeff hκ hm₀ (hRbl κ hκ))
    (fun κ hκ z => pos_of_le_mul_basicBCoeff hκ hm₀ (hRal κ hκ z)) hRbD hRaD

/-- Section 6.1: compact support of the actual coefficient, from the cutoff and the right matching
`R^app = R_b`; the lower bound only discharges positivity. -/
theorem hasCompactSupport_basicBCoeff_of_lower (he : 0 < ε)
    (hsmall : ε ^ (1 / 8 : ℝ) < 1 / 2) (hm₀ : 0 < m₀)
    (hRal : ∀ κ, 1 / 2 < κ → ∀ z, m₀ ≤ κ * Ra κ z)
    (hright : ∀ κ, K / 2 ≤ κ → ∀ z, Ra κ z = Rb κ) :
    HasCompactSupport (basicBCoeff ε Rb Ra) :=
  hasCompactSupport_basicBCoeff he hsmall.le
    (fun κ hκ z => pos_of_le_mul_basicBCoeff hκ hm₀ (hRal κ hκ z)) hright

/-- The smallness `ε^{1/8} < 1/2` assumed with `0 < ε` in the restated
estimate holds for all small `ε`. -/
theorem eventually_rpow_one_eighth_lt_half :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ^ (1 / 8 : ℝ) < 1 / 2 := by
  have h := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 8)).tendsto 0
  rw [Real.zero_rpow (by norm_num)] at h
  exact (h.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by norm_num))

end Lower

end NLW
