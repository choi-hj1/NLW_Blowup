module

public import NLW.Acoustic.GraphCarrierPairingAssembly
public import NLW.Acoustic.ConditionalFiniteTimeBlowup
public import NLW.Acoustic.TimeLineOutwardGluing
import all NLW.Acoustic.GraphCarrierPairingAssembly

/-! # The interior solve on the time line

Theorem 3(ii). This module defines `TimeLineOutwardInteriorSolve`, an interior solve (in the paper
it is given by Proposition 5.3(ii), for the extended interior operator with the Dirichlet condition
on an artificial boundary) exact on the cylinder over a ball of radius `r₁`, with no condition
imposed on the sphere of radius `r₁`. It is a definition of a hypothesis and nothing is proved here.
It is derived from the extension hypothesis `TimeLineOutwardInteriorExtension` in
`TimeLineOutwardInteriorSolve` (`timeLineOutwardInteriorSolve_of_extension` and its base-profile
version).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Ω[" B "]" => SProd.sprod (Set.univ : Set ℝ) B
local notation "μ[" B "]" => volume.restrict (Ω[B])

/-- Theorem 3(ii), interior step: for every admissible graph `ψ` and compatible order-40 source `F`
on the cylinder over the ball of radius `R`, an order-41 jet on the cylinder over the smaller ball
of radius `r₁` solves the time-line equation there, with a uniform bound. No condition is imposed on
the sphere of radius `r₁`. In the paper this is the restriction of the solution given by Proposition
5.3(ii) for the extended interior operator, which solves the true equation for `ŝ ≤ ŝ₁ + 1/4`. -/
@[expose] def TimeLineOutwardInteriorSolve (α r₁ R : ℝ) (profile : ℝ → ST → ℝ) : Prop :=
  ∃ δmax > (0 : ℝ), ∃ γmax > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ),
    ∀ δ ∈ Icc 0 δmax, ∀ γ : ℝ, |γ| ≤ γmax → ∀ ψ : ST → ℝ,
      ContDiffOn ℝ (48 : ℕ) ψ (Ω[Metric.ball (0 : Space) R]) →
      (∀ j ≤ (48 : ℕ), ∀ z ∈ Ω[Metric.ball (0 : Space) R],
        ‖iteratedFDerivWithin ℝ j (ψ - profile δ) (Ω[Metric.ball (0 : Space) R]) z‖ ≤ ε) →
      ∀ F : AcousticSegmentJet 40 univ (Metric.ball (0 : Space) R),
        (∀ (a b : AcousticMultiIndex 40) (i : Fin 4), a.IsSuccessor b i →
          AcousticSegmentIBP (Ω[Metric.ball (0 : Space) R]) i (F a) (F b)) →
        ∃ U : AcousticSegmentJet 41 univ (Metric.ball (0 : Space) r₁),
          (∀ (a b : AcousticMultiIndex 41) (i : Fin 4), a.IsSuccessor b i →
            AcousticSegmentIBP (Ω[Metric.ball (0 : Space) r₁]) i (U a) (U b)) ∧
          (∀ᵐ z ∂μ[Metric.ball (0 : Space) r₁],
            ∑ q, graphTrialTimeLineCoefficient α δ γ ψ q z *
              U (acousticTubeJetMultiIndex (k := 41) (by decide) q) z =
              F (AcousticMultiIndex.zero 40) z) ∧
          ‖U‖ ≤ C * ‖F‖

end NLW
