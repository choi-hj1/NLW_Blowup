module

public import NLW.Acoustic.GraphJoinBasicInputs

/-! # Next basic graph-join vanishing inputs

This module continues `NLW.Acoustic.GraphJoinBasicInputs` by discharging the
unit-band vanishing input and the countable finite-magnitude exhaustion input
inside `graph_join_basic_unsigned_trace_eq_zero_of_band_and_exhaustion` from
the signed weak-law hypotheses on each slice.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Ray" => (Fin 11 → ℝ)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- Step 2 of the proof of Proposition 8.1, for the basic sequences of Section 8.11: discharge the
unit-band vanishing input of `graph_join_basic_unsigned_trace_eq_zero_of_band_and_exhaustion` via
`graph_join_basic_unit_band_eq_zero_of_signed_weak_law`. -/
theorem graph_join_basic_unsigned_trace_eq_zero_of_unit_band_signed_weak_law
    {p : ℕ} (hpodd : Odd p) (hp : 7 ≤ p)
    {outer δ : ℝ} (hδ : 0 ≤ δ)
    {μ η : Fin 4 → Measure (Carrier outer)}
    [IsFiniteMeasure (η 0)] [IsFiniteMeasure (η 1)]
    {μP μM : Measure (Carrier outer)} [IsFiniteMeasure μP] [IsFiniteMeasure μM]
    (hsum : μP + μM = (1 / 2 : ℝ≥0) • (μ 0 + μ 1))
    (hdir : ∀ᵐ x ∂(μP + μM), ‖x.val.2.2.1‖ = 1)
    (hfaces : ∀ᵐ x ∂(μP + μM), x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1)
    {φ : ℝ → ℝ≥0} (hφ : Measurable φ) (hφ₀ : φ 0 = 1) (hφ₁ : ∀ t, φ t ≤ 1)
    {K : Set Ray} (hK : IsCompact K) (hunit : ∀ x ∈ K, x 10 = 1)
    (hKface : ∀ x ∈ graphJoinInfiniteFrequencyFace outer, ‖x.val.2.2.1‖ = 1 →
      φ x.val.2.2.2.2 ≠ 0 → graphJoinRayCoordinates (fun _ ↦ 1) x.val ∈ K)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {b : P × (TorusPhase × Space) → Space →L[ℝ] Space}
    {Bmom : P × (TorusPhase × Space) → Space}
    (p₀ : P) (Ω : ℝ × ℝ) (hb : ContDiff ℝ 1 b) (hBmom : ContDiff ℝ 1 Bmom)
    {M : ℝ}
    (hpos : ∀ x ∈ K, 0 < ⟪b (p₀, (logFaceRayToResolved x).1, (logFaceRayToResolved x).2.1)
      (logFaceRayToResolved x).2.2.2, (logFaceRayToResolved x).2.2.2⟫_ℝ)
    {S : Set (TorusRayPhase Space)}
    (hfin : ∀ j : ℕ, logFaceRescaledMeasure (μP + μM) (graphJoinFiniteLogFace outer)
      (fun x ↦ graphJoinRayCoordinates graphJoinCompactMagnitude x.val)
      (fun x ↦ logFaceMagnitudeCutoff j x.val.2.2.2.1) = 0)
    (hscale : ∀ x ∈ graphJoinEndFaceSet outer φ,
      x.val.2.2.2.1 = 1 → x.val.2.2.2.2 ≠ 0 →
      ∃ D ∈ 𝓝[graphJoinFaceSet outer] x, Nonempty (GraphJoinRayTube outer μP μM D))
    (hends : ∀ x ∈ graphJoinEndFaceSet outer φ,
      x.val.2.2.2.2 = 0 → x.val.2.2.2.1 ≠ 1 → x.val.2.2.2.1 ∉ Ioo (0 : ℝ) 1 →
      ∃ D ∈ 𝓝[graphJoinEndFaceSet outer φ] x, Nonempty (GraphJoinRayTube outer μP μM D))
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    {Bpair : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    {phase : ℕ → ℝ → WeylPhaseAmbient} {H N : ℕ → ℝ → ℝ}
    {Z Y : ℕ → ST → ℂ} :
    let c := graphTrialDensityRate p δ + 100 * δ
    let k := graphJoinLimitMagnitude b p₀
    let mom := graphJoinLimitMomentum Bmom p₀
    let A := logFaceRayField k mom Ω δ c
    let Φ := logFaceRayToTorus k
    let s := graphJoinInfiniteFrequencyFace outer
    let g (x : ↥(Carrier outer)) := graphJoinRayCoordinates (fun _ ↦ 1) x.val
    let ψ (x : ↥(Carrier outer)) := φ x.val.2.2.2.2
    let ν := logFaceRescaledMeasure (μP + μM) s g ψ
    let νP := logFaceRescaledMeasure μP s g ψ
    let νM := logFaceRescaledMeasure μM s g ψ
    let L (f : Ray → ℝ) (x : Ray) (w : ℝ) :=
      fderiv ℝ f x (A x w).1 + (A x w).2 * f x
    let Pair (n : ℕ) (u : ST → ℂ) :=
      evaluatedWeylPairing (volume : Measure ℝ) Bpair χ ρ (fun _ ↦ 1) (phase n) (H n) (N n) u
    Continuous (fun z : Ray × ℝ ↦ A z.1 z.2) →
    MapsTo Φ K S →
    torusBandPathGeometry S k (torusRayVelocity k mom Ω δ) M →
    (∀ (C : ℝ≥0) (x : ℝ → Ray) (w : ℝ → ℝ),
      LipschitzWith C x → MapsTo x univ K → Measurable w →
      (∀ᵐ t ∂volume, |w t| ≤ 1 ∧ HasDerivAt x (A (x t) (w t)).1 t) →
      rayFixedSignAbove (k ∘ (Φ ∘ x)) w M) →
    (∀ f, ContDiff ℝ ∞ f →
      (∫ x, L f x 0 ∂ν) +
        ((∫ x, (L f x 1 - L f x 0) ∂νP) -
          (∫ x, (L f x 1 - L f x 0) ∂νM)) = 0) →
    (∀ j, Tendsto (fun n ↦ Pair n (weylLpPolarization (Z n) 0 j)) atTop
      (𝓝 ((η j).real univ))) →
    (∀ j {Q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ Q →
      Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) Bpair χ ρ Q
        (phase (σ n)) (H (σ n)) (N (σ n)) (weylLpPolarization (Z (σ n)) (Y (σ n)) j))
        atTop (𝓝 (∫ x : Carrier outer, Q x ∂μ j))) →
    η 0 + η 1 = 0 := by
  intro c k mom A Φ s g ψ ν νP νM L Pair hA hS geo hsign hweak hη hpair
  have hband := graph_join_basic_unit_band_eq_zero_of_signed_weak_law
    hpodd hp hδ hdir hφ hφ₁ hK hunit hKface p₀ Ω hb hBmom hpos hA hS geo hsign hweak
  exact graph_join_basic_unsigned_trace_eq_zero_of_band_and_exhaustion
    hsum hfaces hφ hφ₀ hband hfin hscale hends hσ hη hpair

/-- Step 1 of the proof of Proposition 8.1, for the basic sequences of Section 8.11: discharge the
countable finite-magnitude exhaustion input of
`graph_join_basic_unsigned_trace_eq_zero_of_band_and_exhaustion` via
`graph_join_basic_finite_log_eq_zero_of_signed_weak_law`. -/
theorem graph_join_basic_unsigned_trace_eq_zero_of_finite_exhaustion_signed_weak_law
    {p : ℕ} (hpodd : Odd p) (hp : 7 ≤ p)
    {outer δ : ℝ} (hδ : 0 ≤ δ)
    {μ η : Fin 4 → Measure (Carrier outer)}
    [IsFiniteMeasure (η 0)] [IsFiniteMeasure (η 1)]
    {μP μM : Measure (Carrier outer)} [IsFiniteMeasure μP] [IsFiniteMeasure μM]
    (hsum : μP + μM = (1 / 2 : ℝ≥0) • (μ 0 + μ 1))
    (hdir : ∀ᵐ x ∂(μP + μM), ‖x.val.2.2.1‖ = 1)
    (hfaces : ∀ᵐ x ∂(μP + μM), x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1)
    {φ : ℝ → ℝ≥0} (hφ : Measurable φ) (hφ₀ : φ 0 = 1)
    (hband : logFaceRescaledMeasure (μP + μM) (graphJoinInfiniteFrequencyFace outer)
      (fun x ↦ graphJoinRayCoordinates (fun _ ↦ 1) x.val)
      (fun x ↦ φ x.val.2.2.2.2) = 0)
    (hψ₁ : ∀ j : ℕ, ∀ t, logFaceMagnitudeCutoff j t ≤ 1)
    {K : ℕ → Set Ray} (hK : ∀ j, IsCompact (K j))
    (hKface : ∀ j x, x ∈ graphJoinFiniteLogFace outer → ‖x.val.2.2.1‖ = 1 →
      logFaceMagnitudeCutoff j x.val.2.2.2.1 ≠ 0 →
      graphJoinRayCoordinates graphJoinCompactMagnitude x.val ∈ K j)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {b : P × (TorusPhase × Space) → Space →L[ℝ] Space}
    {Bmom : P × (TorusPhase × Space) → Space}
    (p₀ : P) (Ω : ℝ × ℝ) (hb : ContDiff ℝ 1 b) (hBmom : ContDiff ℝ 1 Bmom)
    {κ Cp M : ℕ → ℝ} (hκ : ∀ j, 0 < κ j)
    (hmag : ∀ j x, x ∈ K j → x 10 / κ j ∈ Icc 1 (Cp j))
    (hpos : ∀ j x, x ∈ K j → 0 < ⟪b (p₀, (logFaceRayToResolved x).1, (logFaceRayToResolved x).2.1)
      (logFaceRayToResolved x).2.2.2, (logFaceRayToResolved x).2.2.2⟫_ℝ)
    {S : ℕ → Set (TorusRayPhase Space)}
    (hscale : ∀ x ∈ graphJoinEndFaceSet outer φ,
      x.val.2.2.2.1 = 1 → x.val.2.2.2.2 ≠ 0 →
      ∃ D ∈ 𝓝[graphJoinFaceSet outer] x, Nonempty (GraphJoinRayTube outer μP μM D))
    (hends : ∀ x ∈ graphJoinEndFaceSet outer φ,
      x.val.2.2.2.2 = 0 → x.val.2.2.2.1 ≠ 1 → x.val.2.2.2.1 ∉ Ioo (0 : ℝ) 1 →
      ∃ D ∈ 𝓝[graphJoinEndFaceSet outer φ] x, Nonempty (GraphJoinRayTube outer μP μM D))
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    {Bpair : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    {phase : ℕ → ℝ → WeylPhaseAmbient} {H N : ℕ → ℝ → ℝ}
    {Z Y : ℕ → ST → ℂ} :
    let c := graphTrialDensityRate p δ + 100 * δ
    let k := graphJoinLimitMagnitude b p₀
    let mom := graphJoinLimitMomentum Bmom p₀
    let A := logFaceRayField k mom Ω δ c
    let Φ := logFaceRayToTorus k
    let s := graphJoinFiniteLogFace outer
    let g (x : ↥(Carrier outer)) := graphJoinRayCoordinates graphJoinCompactMagnitude x.val
    let ψ (j : ℕ) (x : ↥(Carrier outer)) := logFaceMagnitudeCutoff j x.val.2.2.2.1
    let ν (j : ℕ) := logFaceRescaledMeasure (μP + μM) s g (ψ j)
    let νP (j : ℕ) := logFaceRescaledMeasure μP s g (ψ j)
    let νM (j : ℕ) := logFaceRescaledMeasure μM s g (ψ j)
    let L (f : Ray → ℝ) (x : Ray) (w : ℝ) :=
      fderiv ℝ f x (A x w).1 + (A x w).2 * f x
    let Pair (n : ℕ) (u : ST → ℂ) :=
      evaluatedWeylPairing (volume : Measure ℝ) Bpair χ ρ (fun _ ↦ 1) (phase n) (H n) (N n) u
    Continuous (fun z : Ray × ℝ ↦ A z.1 z.2) →
    (∀ j, MapsTo Φ (K j) (S j)) →
    (∀ j, torusBandPathGeometry (S j) (fun q ↦ k q / κ j) (torusRayVelocity k mom Ω δ) (M j)) →
    (∀ j (C : ℝ≥0) (x : ℝ → Ray) (w : ℝ → ℝ),
      LipschitzWith C x → MapsTo x univ (K j) → Measurable w →
      (∀ᵐ t ∂volume, |w t| ≤ 1 ∧ HasDerivAt x (A (x t) (w t)).1 t) →
      rayFixedSignAbove ((fun q ↦ k q / κ j) ∘ (Φ ∘ x)) w (M j)) →
    (∀ j f, ContDiff ℝ ∞ f →
      (∫ x, L f x 0 ∂ν j) +
        ((∫ x, (L f x 1 - L f x 0) ∂νP j) -
          (∫ x, (L f x 1 - L f x 0) ∂νM j)) = 0) →
    (∀ j, Tendsto (fun n ↦ Pair n (weylLpPolarization (Z n) 0 j)) atTop
      (𝓝 ((η j).real univ))) →
    (∀ j {Q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ Q →
      Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) Bpair χ ρ Q
        (phase (σ n)) (H (σ n)) (N (σ n)) (weylLpPolarization (Z (σ n)) (Y (σ n)) j))
        atTop (𝓝 (∫ x : Carrier outer, Q x ∂μ j))) →
    η 0 + η 1 = 0 := by
  intro c k mom A Φ s g ψ ν νP νM L Pair hA hS geo hsign hweak hη hpair
  have hfin (j : ℕ) := graph_join_basic_finite_log_eq_zero_of_signed_weak_law
    hpodd hp hδ hdir j (hψ₁ j) (hK j) (hKface j) p₀ Ω hb hBmom
    (hκ j) (hmag j) (hpos j) hA (hS j) (geo j) (hsign j) (hweak j)
  exact graph_join_basic_unsigned_trace_eq_zero_of_band_and_exhaustion
    hsum hfaces hφ hφ₀ hband hfin hscale hends hσ hη hpair

/-- Section 8.11 and step 1 of the proof of Proposition 8.1: discharge both the unit-band vanishing
input and the countable finite-magnitude exhaustion input of
`graph_join_basic_unsigned_trace_eq_zero_of_band_and_exhaustion` from the signed weak-law hypotheses
on the unit band slice and on every slice of the finite-magnitude exhaustion. -/
theorem graph_join_basic_unsigned_trace_eq_zero_of_signed_weak_laws
    {p : ℕ} (hpodd : Odd p) (hp : 7 ≤ p)
    {outer δ : ℝ} (hδ : 0 ≤ δ)
    {μ η : Fin 4 → Measure (Carrier outer)}
    [IsFiniteMeasure (η 0)] [IsFiniteMeasure (η 1)]
    {μP μM : Measure (Carrier outer)} [IsFiniteMeasure μP] [IsFiniteMeasure μM]
    (hsum : μP + μM = (1 / 2 : ℝ≥0) • (μ 0 + μ 1))
    (hdir : ∀ᵐ x ∂(μP + μM), ‖x.val.2.2.1‖ = 1)
    (hfaces : ∀ᵐ x ∂(μP + μM), x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1)
    {φ : ℝ → ℝ≥0} (hφ : Measurable φ) (hφ₀ : φ 0 = 1) (hφ₁ : ∀ t, φ t ≤ 1)
    {Kband : Set Ray} (hKband : IsCompact Kband) (hunit : ∀ x ∈ Kband, x 10 = 1)
    (hKbandFace : ∀ x ∈ graphJoinInfiniteFrequencyFace outer, ‖x.val.2.2.1‖ = 1 →
      φ x.val.2.2.2.2 ≠ 0 → graphJoinRayCoordinates (fun _ ↦ 1) x.val ∈ Kband)
    (hψ₁ : ∀ j : ℕ, ∀ t, logFaceMagnitudeCutoff j t ≤ 1)
    {Kfin : ℕ → Set Ray} (hKfin : ∀ j, IsCompact (Kfin j))
    (hKfinFace : ∀ j x, x ∈ graphJoinFiniteLogFace outer → ‖x.val.2.2.1‖ = 1 →
      logFaceMagnitudeCutoff j x.val.2.2.2.1 ≠ 0 →
      graphJoinRayCoordinates graphJoinCompactMagnitude x.val ∈ Kfin j)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {b : P × (TorusPhase × Space) → Space →L[ℝ] Space}
    {Bmom : P × (TorusPhase × Space) → Space}
    (p₀ : P) (Ω : ℝ × ℝ) (hb : ContDiff ℝ 1 b) (hBmom : ContDiff ℝ 1 Bmom)
    {Mband : ℝ}
    (hposBand : ∀ x ∈ Kband, 0 < ⟪b (p₀, (logFaceRayToResolved x).1, (logFaceRayToResolved x).2.1)
      (logFaceRayToResolved x).2.2.2, (logFaceRayToResolved x).2.2.2⟫_ℝ)
    {κ Cp Mfin : ℕ → ℝ} (hκ : ∀ j, 0 < κ j)
    (hmag : ∀ j x, x ∈ Kfin j → x 10 / κ j ∈ Icc 1 (Cp j))
    (hposFin : ∀ j x, x ∈ Kfin j →
      0 < ⟪b (p₀, (logFaceRayToResolved x).1, (logFaceRayToResolved x).2.1)
        (logFaceRayToResolved x).2.2.2, (logFaceRayToResolved x).2.2.2⟫_ℝ)
    {Sband : Set (TorusRayPhase Space)} {Sfin : ℕ → Set (TorusRayPhase Space)}
    (hscale : ∀ x ∈ graphJoinEndFaceSet outer φ,
      x.val.2.2.2.1 = 1 → x.val.2.2.2.2 ≠ 0 →
      ∃ D ∈ 𝓝[graphJoinFaceSet outer] x, Nonempty (GraphJoinRayTube outer μP μM D))
    (hends : ∀ x ∈ graphJoinEndFaceSet outer φ,
      x.val.2.2.2.2 = 0 → x.val.2.2.2.1 ≠ 1 → x.val.2.2.2.1 ∉ Ioo (0 : ℝ) 1 →
      ∃ D ∈ 𝓝[graphJoinEndFaceSet outer φ] x, Nonempty (GraphJoinRayTube outer μP μM D))
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    {Bpair : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    {phase : ℕ → ℝ → WeylPhaseAmbient} {H N : ℕ → ℝ → ℝ}
    {Z Y : ℕ → ST → ℂ} :
    let c := graphTrialDensityRate p δ + 100 * δ
    let k := graphJoinLimitMagnitude b p₀
    let mom := graphJoinLimitMomentum Bmom p₀
    let A := logFaceRayField k mom Ω δ c
    let Φ := logFaceRayToTorus k
    let sBand := graphJoinInfiniteFrequencyFace outer
    let gBand (x : ↥(Carrier outer)) := graphJoinRayCoordinates (fun _ ↦ 1) x.val
    let ψBand (x : ↥(Carrier outer)) := φ x.val.2.2.2.2
    let νBand := logFaceRescaledMeasure (μP + μM) sBand gBand ψBand
    let νPBand := logFaceRescaledMeasure μP sBand gBand ψBand
    let νMBand := logFaceRescaledMeasure μM sBand gBand ψBand
    let sFin := graphJoinFiniteLogFace outer
    let gFin (x : ↥(Carrier outer)) := graphJoinRayCoordinates graphJoinCompactMagnitude x.val
    let ψFin (j : ℕ) (x : ↥(Carrier outer)) := logFaceMagnitudeCutoff j x.val.2.2.2.1
    let νFin (j : ℕ) := logFaceRescaledMeasure (μP + μM) sFin gFin (ψFin j)
    let νPFin (j : ℕ) := logFaceRescaledMeasure μP sFin gFin (ψFin j)
    let νMFin (j : ℕ) := logFaceRescaledMeasure μM sFin gFin (ψFin j)
    let L (f : Ray → ℝ) (x : Ray) (w : ℝ) :=
      fderiv ℝ f x (A x w).1 + (A x w).2 * f x
    let Pair (n : ℕ) (u : ST → ℂ) :=
      evaluatedWeylPairing (volume : Measure ℝ) Bpair χ ρ (fun _ ↦ 1) (phase n) (H n) (N n) u
    Continuous (fun z : Ray × ℝ ↦ A z.1 z.2) →
    MapsTo Φ Kband Sband →
    torusBandPathGeometry Sband k (torusRayVelocity k mom Ω δ) Mband →
    (∀ (C : ℝ≥0) (x : ℝ → Ray) (w : ℝ → ℝ),
      LipschitzWith C x → MapsTo x univ Kband → Measurable w →
      (∀ᵐ t ∂volume, |w t| ≤ 1 ∧ HasDerivAt x (A (x t) (w t)).1 t) →
      rayFixedSignAbove (k ∘ (Φ ∘ x)) w Mband) →
    (∀ f, ContDiff ℝ ∞ f →
      (∫ x, L f x 0 ∂νBand) +
        ((∫ x, (L f x 1 - L f x 0) ∂νPBand) -
          (∫ x, (L f x 1 - L f x 0) ∂νMBand)) = 0) →
    (∀ j, MapsTo Φ (Kfin j) (Sfin j)) →
    (∀ j, torusBandPathGeometry (Sfin j) (fun q ↦ k q / κ j) (torusRayVelocity k mom Ω δ) (Mfin j)) →
    (∀ j (C : ℝ≥0) (x : ℝ → Ray) (w : ℝ → ℝ),
      LipschitzWith C x → MapsTo x univ (Kfin j) → Measurable w →
      (∀ᵐ t ∂volume, |w t| ≤ 1 ∧ HasDerivAt x (A (x t) (w t)).1 t) →
      rayFixedSignAbove ((fun q ↦ k q / κ j) ∘ (Φ ∘ x)) w (Mfin j)) →
    (∀ j f, ContDiff ℝ ∞ f →
      (∫ x, L f x 0 ∂νFin j) +
        ((∫ x, (L f x 1 - L f x 0) ∂νPFin j) -
          (∫ x, (L f x 1 - L f x 0) ∂νMFin j)) = 0) →
    (∀ j, Tendsto (fun n ↦ Pair n (weylLpPolarization (Z n) 0 j)) atTop
      (𝓝 ((η j).real univ))) →
    (∀ j {Q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ Q →
      Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) Bpair χ ρ Q
        (phase (σ n)) (H (σ n)) (N (σ n)) (weylLpPolarization (Z (σ n)) (Y (σ n)) j))
        atTop (𝓝 (∫ x : Carrier outer, Q x ∂μ j))) →
    η 0 + η 1 = 0 := by
  intro c k mom A Φ sBand gBand ψBand νBand νPBand νMBand
    sFin gFin ψFin νFin νPFin νMFin L Pair
    hA hSband geoBand hsignBand hweakBand hSfin geoFin hsignFin hweakFin hη hpair
  have hband := graph_join_basic_unit_band_eq_zero_of_signed_weak_law
    hpodd hp hδ hdir hφ hφ₁ hKband hunit hKbandFace p₀ Ω hb hBmom
    hposBand hA hSband geoBand hsignBand hweakBand
  exact graph_join_basic_unsigned_trace_eq_zero_of_finite_exhaustion_signed_weak_law
    hpodd hp hδ hsum hdir hfaces hφ hφ₀ hband hψ₁ hKfin hKfinFace p₀ Ω hb hBmom
    hκ hmag hposFin hscale hends hσ hA hSfin geoFin hsignFin hweakFin hη hpair

end NLW
