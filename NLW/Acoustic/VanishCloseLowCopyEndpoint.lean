module

public import NLW.Acoustic.VanishCloseLowCopyFace
public import NLW.Acoustic.VanishCloseOrderedEndpoint
import NLW.Scalar.RoundedExponentPowerBounds
import all NLW.Acoustic.OddExponentParameter
import all NLW.Scalar.WeylPolynomialTests

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The limit-measure input with the low system of the actual oscillator

(2.5), Section 8.11, Sections 8.3 and 8.8, Proposition 7.1 and Corollary 7.2. The order of the
constants is: the numerical phase constant `Cβ`; the path threshold `M` and the current bound `C₀`;
the scale `ℓ`; then `ε`; then the odd exponent within one of `oddExponentParameter ℓ ε`; then the
base family; then the damping `δ`.

* `eventually_graphJoinPlateauLimitMeasuresVanish_of_lowCopyFace`: the endpoint. The laws of the two
  low copies and the phase are not inputs, and the lower bound on the exponent follows from the
  smallness of `ε`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

/-- (2.5), the proof of Proposition 8.1 for the sequences of Section 8.11, and Corollary 7.2. There
is a numerical `Cβ` such that, for all `M ≥ 1`, `C₀ ≥ 4 / 3`, `ℓ > 0` and all small `ε`, every odd
`p` within one of `oddExponentParameter ℓ ε` and every base family, the face data of
`GraphJoinPlateauLowCopyFaceData` for all small damping imply the limit-measure hypothesis for all
small damping. -/
theorem eventually_graphJoinPlateauLimitMeasuresVanish_of_lowCopyFace :
    ∃ Cβ : ℝ, 0 < Cβ ∧ ∀ {M C₀ : ℝ}, 1 ≤ M → 4 / 3 ≤ C₀ → ∀ {ℓ : ℝ}, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      let α : ℝ := 2 / ((p : ℝ) - 1)
      let R := fullConeSimilarityRadius α (ε ^ 2 * ℓ)
      ∀ (hR : 1 < R) (Ω : Angles) (L₁ L₂ : ℝ) (base : ℝ → Slow → ℝ) (η ηw : ℝ), 0 < η → 0 < ηw →
      ∀ (Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (κ : ℝ), 0 < κ →
        ContDiff ℝ ∞ Bcomp →
        (∀ q ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (q, y) x)) →
        (∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, GraphJoinPlateauFaceLawVanishingInputs
          (GraphJoinPlateauLowCopyFace M C₀ Cβ p Bcomp) p (ε⁻¹ • Ω) conditionalBlowupSlowEquiv
          conditionalBlowupWaveEquiv L₁ L₂ δ (one_lt_conditionalBlowupRadius hR) R η (base δ) ηw
          Bcomp) →
        ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, GraphJoinPlateauLimitMeasuresVanish p (ε⁻¹ • Ω)
          conditionalBlowupSlowEquiv conditionalBlowupWaveEquiv L₁ L₂ δ
          (one_lt_conditionalBlowupRadius hR) R η (base δ) ηw Bcomp := by
  obtain ⟨p₀, Cβ, hCβ, hface⟩ := GraphJoinPlateauLowCopyFace.exists_sign_measures_eq_zero
  refine ⟨Cβ, hCβ, ?_⟩
  intro M C₀ hM hC₀ ℓ hℓ
  have hε₀ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 200 / ((p₀ : ℝ) + 1) :=
    (eventually_lt_nhds (by positivity)).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_three_lt_radial_scale hℓ,
    eventually_roundedOddExponent_le_pow_div_hundred hℓ 0,
    eventually_roundedOddExponent_le_pow_div_hundred hℓ 1, hε₀] with ε hlarge hpow hpow₁ hsmall
  intro p hp hround α R hR Ω L₁ L₂ base η ηw hη hηw Bcomp κ hκ hBcomp hell ⟨δ₁, hδ₁, hI⟩
  have hα : α ≤ 1 / 100 := by simpa only [pow_zero] using hpow p hp hround
  have hα₁ : α ≤ ε / 100 := by simpa only [pow_one] using hpow₁ p hp hround
  have hround' := hround
  unfold oddExponentParameter at hround'
  have hp5 : (5 : ℝ) < p := by linarith only [(abs_le.mp hround').1, hlarge]
  have hp₁ : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hp5]
  have hα₀ : 0 < α := div_pos two_pos hp₁
  have hp7 : 7 ≤ p := by
    have h5 : 5 < p := by exact_mod_cast hp5
    obtain ⟨k, hk⟩ := hp
    omega
  have hpp₀ : p₀ ≤ p := by
    have hq : (0 : ℝ) < (p₀ : ℝ) + 1 := by positivity
    have h : 2 / ((p : ℝ) - 1) < 2 / ((p₀ : ℝ) + 1) := by
      have h' : 200 / ((p₀ : ℝ) + 1) = 100 * (2 / ((p₀ : ℝ) + 1)) := by ring
      change α < _
      linarith only [hα₁, hsmall, h']
    have h' := (div_lt_div_iff_of_pos_left two_pos hp₁ hq).mp h
    have h'' : (p₀ : ℝ) ≤ p := by linarith only [h']
    exact_mod_cast h''
  refine ⟨min δ₁ (1 / 2), lt_min hδ₁ (by norm_num), fun δ hδ ↦ ?_⟩
  have hδ' : δ < 1 := (hδ.2.trans (min_le_right _ _)).trans_lt (by norm_num)
  refine graph_join_plateau_limit_measures_vanish_of_supported_face hp7 hp hδ.1
    (one_lt_conditionalBlowupRadius hR) hη hηw hκ hBcomp hell ?_
    (hI δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩)
  intro o c hc q m hq hm hfaces hdir hball hF
  exact hface hBcomp.continuous hq hm hpp₀ hp hα₀.le hM hC₀ hδ'
    ((three_quarters_le_graphTrialDensityRate_add hδ.1.le hα).trans hc) hfaces hdir hball hF

end NLW
