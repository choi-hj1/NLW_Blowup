module

public import NLW.Acoustic.VanishCloseAssembleFaceCore
public import NLW.Acoustic.VanishCloseAssembleFaceRestrict
public import NLW.Acoustic.VanishCloseAssembleFaceSlots
public import NLW.Acoustic.VanishCloseAssembleFaceVelocity
public import NLW.Acoustic.VanishClosePositiveBasic
public import NLW.Acoustic.VanishCloseRowsEvolution

import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Acoustic.VanishCloseGapExtractionFace
import all NLW.Acoustic.VanishCloseLowLimitJoined
import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.WeylPolynomialTests
import NLW.Acoustic.GraphJoinRealizedSigned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The face data of the basic sequence

Corollary 7.2 and step 1 of the proof of Proposition 8.1, for the sequences of the basic estimate in
Section 8.11. The extracted sign measures use a velocity cut off at `H ⟨ξ⟩ ≈ 1`. For the transport
identity the cutoff of the velocity is moved to `H ⟨ξ⟩ ≈ η` with small `η`, which changes the
current but not the position measure. With the ratio `r` of the metric root to the Euclidean root,
the position measure of the paper is `r² μ₀` and the current is `r (p' - m')`.

* `VanishCloseAssembleBasic`: an extraction with the cutoff at `η`, with its sign measures.

The face data themselves, from the path geometry, the absence of mass on `k = ∞`, the low limits and
(8.13) at positive magnitudes, are `exists_assembleFace_basic` in
`VanishCloseAssembleFaceBasicFace`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexOrder ContDiff InnerProductSpace NNReal ENNReal SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Ray" => (Fin 11 → ℝ)
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- An extraction with the fast angle, along a subsequence `ϑ` of a basic sequence, of the pair `(Λ_y w, P₁ D w)`
with the transition of `P₁` at `H ⟨ξ⟩ ≈ η`, with the positive and negative parts `p`, `m` of its matrix
measure. -/
structure VanishCloseAssembleBasic {outer : ℝ} (ho : 0 < outer)
    (Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (δ : ℝ) (rate : ℝ × ℝ) (L₁ L₂ : ℝ) (h : ℕ → ℝ)
    (v : ℕ → CT → ℂ) (D : ℕ → Fin 3 → CT → ℝ) (η : ℝ) (ϑ : ℕ → ℕ) (μ : Fin 4 → Measure (Carrier outer))
    (p m : Measure (Carrier outer)) : Prop where
  strictMono : StrictMono ϑ
  extraction : Nonempty (VanishCloseGapFastExtraction ho Bcomp
    (fun _ ↦ graphJoinLargeRebasedPhase rate L₁ L₂ 0) (fun n ↦ carrierScale (h (ϑ n)) δ)
    (fun n ↦ vanishCloseGapAngle δ (h (ϑ n))) (fun n ↦ rowsBracketField (v (ϑ n)))
    (fun n ↦ vanishClosePositiveTransport η (carrierScale (h (ϑ n)) δ) (D (ϑ n)) (v (ϑ n))) μ)
  finite_plus : IsFiniteMeasure p
  finite_minus : IsFiniteMeasure m
  sum : p + m = (1 / 2 : ℝ≥0) • (μ 0 + μ 1)
  difference : p + (1 / 2 : ℝ≥0) • (μ 0 + μ 1) = m + (1 / 2 : ℝ≥0) • μ 3

/-- The position measure of a basic extraction in the normalization of the metric root. -/
@[expose] def assembleFacePosition {outer : ℝ} (L : GraphJoinPlateauLimitSymbols (outer + 1))
    (μ : Measure (Carrier outer)) : Measure (Carrier outer) :=
  assembleFaceWeighted μ fun x ↦ vanishCloseGapMetricRatio L x ^ 2

/-- The current of a basic extraction in the normalization of the metric root. -/
@[expose] def assembleFaceCurrent {outer : ℝ} (L : GraphJoinPlateauLimitSymbols (outer + 1))
    (p m : Measure (Carrier outer)) (s : Bool) : Measure (Carrier outer) :=
  assembleFaceWeighted (if s then p else m) (vanishCloseGapMetricRatio L)

private theorem weighted_restrict {outer : ℝ} (μ : Measure (Carrier outer)) (r : (Carrier outer) → ℝ)
    {R A : Set (Carrier outer)} (hA : MeasurableSet A) (hAR : A ⊆ R) :
    ((assembleFaceWeighted μ r).restrict R).real A = (assembleFaceWeighted μ r).real A := by
  rw [measureReal_restrict_apply hA, inter_eq_left.mpr hAR]

end NLW
