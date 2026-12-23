module

public import NLW.Acoustic.VanishCloseAssembleFaceLaw
public import NLW.Acoustic.VanishCloseHighFaceEndpoint

import NLW.Scalar.RoundedExponentPowerBounds
import all NLW.Acoustic.OddExponentParameter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The limit-measure input from the inputs of the assembly

(2.5), Table 1 and Corollary 7.2. The order of the constants is: the numerical constants `Cβ`, `M`,
`C₀`; the scale `ℓ`; then all small `ε`; the odd exponent within one of `oddExponentParameter ℓ ε`;
the base family; the damping `δ`; and last the sequences.

* `eventually_graphJoinPlateauLimitMeasuresVanish_of_assembleInputs`: the endpoint.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

/-- (2.5), Corollary 7.2 and the proof of Proposition 8.1. There are numerical constants `Cβ`, `M₁`,
`C₁` such that for all `M ≥ M₁`, `C₀ ≥ C₁`, `ℓ > 0` and all small `ε`, for every odd `p` within one
of `oddExponentParameter ℓ ε` and every base family, the inputs of `VanishCloseAssembleInputs` for
all small damping imply the limit-measure hypothesis for all small damping. These inputs are the
base inputs, the geometry of the controlled paths over balls slightly larger than that of the tests,
the low limits and the transport identity at positive magnitudes. -/
theorem eventually_graphJoinPlateauLimitMeasuresVanish_of_assembleInputs :
    ∃ Cβ : ℝ, 0 < Cβ ∧ ∃ M₁ C₁ : ℝ, 10 ^ 8 ≤ M₁ ∧ 4 / 3 ≤ C₁ ∧
    ∀ {M C₀ : ℝ}, M₁ ≤ M → C₁ ≤ C₀ → ∀ {ℓ : ℝ}, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      let α : ℝ := 2 / ((p : ℝ) - 1)
      let R := fullConeSimilarityRadius α (ε ^ 2 * ℓ)
      ∀ (hR : 1 < R) (Ω : Angles) (L₁ L₂ : ℝ) (base : ℝ → Slow → ℝ) (η ηw : ℝ), 0 < η → 0 < ηw →
      ∀ (Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (κ : ℝ), 0 < κ →
        ContDiff ℝ ∞ Bcomp →
        (∀ q ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (q, y) x)) →
        (∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, VanishCloseAssembleInputs M C₀ Cβ p (ε⁻¹ • Ω)
          conditionalBlowupSlowEquiv conditionalBlowupWaveEquiv L₁ L₂ δ
          (one_lt_conditionalBlowupRadius hR) (conditionalBlowupRadius_lt hR).le η (base δ) ηw Bcomp) →
        ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, GraphJoinPlateauLimitMeasuresVanish p (ε⁻¹ • Ω)
          conditionalBlowupSlowEquiv conditionalBlowupWaveEquiv L₁ L₂ δ
          (one_lt_conditionalBlowupRadius hR) R η (base δ) ηw Bcomp := by
  obtain ⟨Cβ, hCβ, hend⟩ := eventually_graphJoinPlateauLimitMeasuresVanish_of_highFace
  obtain ⟨M₁, hM₁, C₁, hC₁, p₀, hp₀, hlaw⟩ := exists_assembleFace_faceLawInputs
    (G := EuclideanSpace ℝ (Fin 5)) (Y := EuclideanSpace ℝ (Fin 6))
  refine ⟨Cβ, hCβ, max M₁ (10 ^ 8), max C₁ (4 / 3), le_max_right _ _, le_max_right _ _, ?_⟩
  intro M C₀ hM hC₀ ℓ hℓ
  have hε₀ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 200 / ((p₀ : ℝ) + 1) :=
    (eventually_lt_nhds (by positivity)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hend ((le_max_right _ _).trans hM) ((le_max_right _ _).trans hC₀) hℓ,
    eventually_three_lt_radial_scale hℓ, eventually_roundedOddExponent_le_pow_div_hundred hℓ 0,
    eventually_roundedOddExponent_le_pow_div_hundred hℓ 1, hε₀] with ε h hlarge hpow hpow₁ hsmall
  intro p hp hround α R hR Ω L₁ L₂ base η ηw hη hηw Bcomp κ hκ hB hEll ⟨δ₁, hδ₁, hI⟩
  have hα : α ≤ 1 / 100 := by simpa only [pow_zero] using hpow p hp hround
  have hα₁ : α ≤ ε / 100 := by simpa only [pow_one] using hpow₁ p hp hround
  have hp₁ : (0 : ℝ) < (p : ℝ) - 1 := by
    have h := hround
    unfold oddExponentParameter at h
    linarith only [(abs_le.mp h).1, hlarge]
  have hpp₀ : p₀ ≤ p := by
    have hq : (0 : ℝ) < (p₀ : ℝ) + 1 := by positivity
    have h : 2 / ((p : ℝ) - 1) < 2 / ((p₀ : ℝ) + 1) := by
      have h' : 200 / ((p₀ : ℝ) + 1) = 100 * (2 / ((p₀ : ℝ) + 1)) := by ring
      change α < _
      linarith only [hα₁, hsmall, h']
    have h' := (div_lt_div_iff_of_pos_left two_pos hp₁ hq).mp h
    have h'' : (p₀ : ℝ) ≤ p := by linarith only [h']
    exact_mod_cast h''
  exact h p hp hround hR Ω L₁ L₂ base η ηw hη hηw Bcomp κ hκ hB hEll ⟨min δ₁ (1 / 2),
    lt_min hδ₁ (by norm_num), fun δ hδ ↦ hlaw ((le_max_left _ _).trans hM) ((le_max_left _ _).trans hC₀) hp hpp₀
      hκ hB hEll hηw ((hδ.2.trans (min_le_right _ _)).trans_lt (by norm_num))
      (three_quarters_le_graphTrialDensityRate_add hδ.1.le hα)
      (hI δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩)⟩

end NLW
