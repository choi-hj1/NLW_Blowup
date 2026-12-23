module

public import NLW.Acoustic.VanishCloseHighFaceData
public import NLW.Acoustic.VanishCloseLowCopyEndpoint
import NLW.Scalar.RoundedExponentPowerBounds
import all NLW.Acoustic.OddExponentParameter
import all NLW.Scalar.WeylPolynomialTests

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The limit-measure input with the identities of the paper on `k = ∞`

(2.5), Table 1, Corollary 7.2 and steps 2 and 3 of the proof of Proposition 8.1. The order of the
constants is that of `eventually_graphJoinPlateauLimitMeasuresVanish_of_lowCopyFace`. The numerical
path threshold is `M ≥ 10⁸ = 10 / l₀`, chosen before the scale `ε`; the paper takes `k_+ > 10⁹`.

* `GraphJoinPlateauFaceLawVanishingInputs.of_shift`: replacing the face law for the shifts that
  occur.
* `eventually_graphJoinPlateauLimitMeasuresVanish_of_highFace`: the endpoint, without the collapsed
  identity on the whole face `k = ∞`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- The face-law inputs for one face law give those for another one which it implies for all shifts
at least that of the basic extraction. -/
theorem GraphJoinPlateauFaceLawVanishingInputs.of_shift
    {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
    {Face Face' : (o d c : ℝ) → Measure (Carrier o) → Measure (Carrier o) → Prop} {p : ℕ}
    {rate : Angles} {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave} {L₁ L₂ δ : ℝ} {r : ℝ} {hr : 1 < r}
    {R ε : ℝ} {base : Slow → ℝ} {η : ℝ} {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    (I : GraphJoinPlateauFaceLawVanishingInputs Face p rate eG eW L₁ L₂ δ hr R ε base η Bcomp)
    (h : ∀ o c, graphTrialDensityRate p δ + 100 * δ ≤ c → ∀ p m : Measure (Carrier o),
      Face o δ c p m → Face' o δ c p m) :
    GraphJoinPlateauFaceLawVanishingInputs Face' p rate eG eW L₁ L₂ δ hr R ε base η Bcomp where
  trial := fun M P g corr wave t₀ h₀ b μ hData ↦ by
    have hI := I.trial M P g corr wave t₀ h₀ b μ hData
    refine ⟨fun s u hs ht hres hz ↦ ?_, fun i S ↦ h _ _ S.cStar_mem.1 _ _ (hI.2 i S)⟩
    intro σ μ p m hσ hμ hp hm hsplit hd hpair
    exact h _ _ le_rfl _ _ (hI.1 s u hs ht hres hz σ μ p m hσ hμ hp hm hsplit hd hpair)

/-- (2.5), Section 8.11, steps 2 and 3 of the proof of Proposition 8.1, and Corollary 7.2. There is
a numerical `Cβ` such that, for all `M ≥ 10⁸`, `C₀ ≥ 4 / 3`, `ℓ > 0` and all small `ε`, every odd
`p` within one of `oddExponentParameter ℓ ε` and every base family, the face data of
`GraphJoinPlateauHighFaceData` for all small damping imply the limit-measure hypothesis for all
small damping. The face data are hypotheses here. -/
theorem eventually_graphJoinPlateauLimitMeasuresVanish_of_highFace :
    ∃ Cβ : ℝ, 0 < Cβ ∧ ∀ {M C₀ : ℝ}, 10 ^ 8 ≤ M → 4 / 3 ≤ C₀ → ∀ {ℓ : ℝ}, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      let α : ℝ := 2 / ((p : ℝ) - 1)
      let R := fullConeSimilarityRadius α (ε ^ 2 * ℓ)
      ∀ (hR : 1 < R) (Ω : Angles) (L₁ L₂ : ℝ) (base : ℝ → Slow → ℝ) (η ηw : ℝ), 0 < η → 0 < ηw →
      ∀ (Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (κ : ℝ), 0 < κ →
        ContDiff ℝ ∞ Bcomp →
        (∀ q ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (q, y) x)) →
        (∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, GraphJoinPlateauFaceLawVanishingInputs
          (GraphJoinPlateauHighFace M C₀ Cβ p Bcomp) p (ε⁻¹ • Ω) conditionalBlowupSlowEquiv
          conditionalBlowupWaveEquiv L₁ L₂ δ (one_lt_conditionalBlowupRadius hR) R η (base δ) ηw
          Bcomp) →
        ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, GraphJoinPlateauLimitMeasuresVanish p (ε⁻¹ • Ω)
          conditionalBlowupSlowEquiv conditionalBlowupWaveEquiv L₁ L₂ δ
          (one_lt_conditionalBlowupRadius hR) R η (base δ) ηw Bcomp := by
  obtain ⟨Cβ, hCβ, hlow⟩ := eventually_graphJoinPlateauLimitMeasuresVanish_of_lowCopyFace
  refine ⟨Cβ, hCβ, ?_⟩
  intro M C₀ hM hC₀ ℓ hℓ
  have hM₁ : 1 ≤ M := le_trans (by norm_num) hM
  filter_upwards [hlow hM₁ hC₀ hℓ, eventually_roundedOddExponent_le_pow_div_hundred hℓ 0]
    with ε h hpow
  intro p hp hround α R hR Ω L₁ L₂ base η ηw hη hηw Bcomp κ hκ hBcomp hell ⟨δ₁, hδ₁, hI⟩
  have hα : α ≤ 1 / 100 := by simpa only [pow_zero] using hpow p hp hround
  refine h p hp hround hR Ω L₁ L₂ base η ηw hη hηw Bcomp κ hκ hBcomp hell
    ⟨min δ₁ (1 / 2), lt_min hδ₁ (by norm_num), fun δ hδ ↦ ?_⟩
  have hδ' : δ < 1 := (hδ.2.trans (min_le_right _ _)).trans_lt (by norm_num)
  exact (hI δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩).of_shift fun o c hc _ _ hF ↦
    hF.toLowCopyFace hBcomp.continuous hM (by linarith only [hC₀]) hδ.1.le hδ'
      ((three_quarters_le_graphTrialDensityRate_add hδ.1.le hα).trans hc)

end NLW
