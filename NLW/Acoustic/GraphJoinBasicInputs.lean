module

public import NLW.Acoustic.GraphJoinBasicVanishing

/-! # Basic graph-join vanishing inputs

This module discharges the first elementary inputs to
`NLW.Acoustic.GraphJoinBasicVanishing` using the existing project lemmas:
the shift-scale positivity inequality for odd exponents `p ≥ 7`, the unit
normalization of the logarithmic band slice, the specialization to the
countable finite-magnitude exhaustion, and the transfer from the signed
pairing limits of `exists_graph_join_basic_signed_limit_on_unit_faces` to
the unsigned diagonal trace.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Ray" => (Fin 11 → ℝ)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- Section 8.10, steps 1 and 2 of the proof of Proposition 8.1: specialize
`graph_join_basic_log_face_eq_zero_of_signed_weak_law` to the basic shift `graphTrialDensityRate p δ
+ 100 * δ` for odd `p ≥ 7`, discharging the strict shift-scale positivity condition. -/
theorem graph_join_basic_log_face_eq_zero_of_odd_power
    {p : ℕ} (_hpodd : Odd p) (hp : 7 ≤ p)
    {outer δ : ℝ} (hδ : 0 ≤ δ)
    {μP μM : Measure (Carrier outer)} [IsFiniteMeasure μP] [IsFiniteMeasure μM]
    (hdir : ∀ᵐ x ∂(μP + μM), ‖x.val.2.2.1‖ = 1)
    {s : Set (Carrier outer)} (hs : MeasurableSet s)
    {g : ↥(Carrier outer) → Ray} (hg : Measurable g)
    {φ : ↥(Carrier outer) → ℝ≥0} (hφ : Measurable φ) (hφ₁ : ∀ x, φ x ≤ 1)
    {K : Set Ray} (hK : IsCompact K)
    (hKface : ∀ x ∈ s, ‖x.val.2.2.1‖ = 1 → φ x ≠ 0 → g x ∈ K)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {b : P × (TorusPhase × Space) → Space →L[ℝ] Space}
    {B : P × (TorusPhase × Space) → Space}
    (p₀ : P) (Ω : ℝ × ℝ) (hb : ContDiff ℝ 1 b) (hB : ContDiff ℝ 1 B)
    {κ Cp M : ℝ} (hκ : 0 < κ) (hmag : ∀ x ∈ K, x 10 / κ ∈ Icc 1 Cp)
    (hpos : ∀ x ∈ K, 0 < ⟪b (p₀, (logFaceRayToResolved x).1, (logFaceRayToResolved x).2.1)
      (logFaceRayToResolved x).2.2.2, (logFaceRayToResolved x).2.2.2⟫_ℝ)
    {S : Set (TorusRayPhase Space)} :
    let c := graphTrialDensityRate p δ + 100 * δ
    let k := graphJoinLimitMagnitude b p₀
    let mom := graphJoinLimitMomentum B p₀
    let A := logFaceRayField k mom Ω δ c
    let Φ := logFaceRayToTorus k
    let ν := logFaceRescaledMeasure (μP + μM) s g φ
    let νP := logFaceRescaledMeasure μP s g φ
    let νM := logFaceRescaledMeasure μM s g φ
    let L (f : Ray → ℝ) (x : Ray) (w : ℝ) :=
      fderiv ℝ f x (A x w).1 + (A x w).2 * f x
    Continuous (fun z : Ray × ℝ ↦ A z.1 z.2) →
    MapsTo Φ K S →
    torusBandPathGeometry S (fun q ↦ k q / κ) (torusRayVelocity k mom Ω δ) M →
    (∀ (C : ℝ≥0) (x : ℝ → Ray) (w : ℝ → ℝ),
      LipschitzWith C x → MapsTo x univ K → Measurable w →
      (∀ᵐ t ∂volume, |w t| ≤ 1 ∧ HasDerivAt x (A (x t) (w t)).1 t) →
      rayFixedSignAbove ((fun q ↦ k q / κ) ∘ (Φ ∘ x)) w M) →
    (∀ f, ContDiff ℝ ∞ f →
      (∫ x, L f x 0 ∂ν) +
        ((∫ x, (L f x 1 - L f x 0) ∂νP) -
          (∫ x, (L f x 1 - L f x 0) ∂νM)) = 0) →
    ν = 0 := by
  intro c k mom A Φ ν νP νM L hA hS geo hsign hweak
  exact graph_join_basic_log_face_eq_zero_of_signed_weak_law
    hdir hs hg hφ hφ₁ hK hKface p₀ Ω hb hB hκ hmag hpos
    (graph_join_basic_shift_sub_scale_pos hp hδ) hA hS geo hsign hweak

/-- Step 2 of the proof of Proposition 8.1, for the basic sequences of Section 8.11: specialize
`graph_join_basic_log_face_eq_zero_of_odd_power` to the unit band slice, discharging the positive
lower magnitude bound and compact interval bound. -/
theorem graph_join_basic_unit_band_eq_zero_of_signed_weak_law
    {p : ℕ} (hpodd : Odd p) (hp : 7 ≤ p)
    {outer δ : ℝ} (hδ : 0 ≤ δ)
    {μP μM : Measure (Carrier outer)} [IsFiniteMeasure μP] [IsFiniteMeasure μM]
    (hdir : ∀ᵐ x ∂(μP + μM), ‖x.val.2.2.1‖ = 1)
    {φ : ℝ → ℝ≥0} (hφ : Measurable φ) (hφ₁ : ∀ t, φ t ≤ 1)
    {K : Set Ray} (hK : IsCompact K) (hunit : ∀ x ∈ K, x 10 = 1)
    (hKface : ∀ x ∈ graphJoinInfiniteFrequencyFace outer, ‖x.val.2.2.1‖ = 1 →
      φ x.val.2.2.2.2 ≠ 0 → graphJoinRayCoordinates (fun _ ↦ 1) x.val ∈ K)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {b : P × (TorusPhase × Space) → Space →L[ℝ] Space}
    {B : P × (TorusPhase × Space) → Space}
    (p₀ : P) (Ω : ℝ × ℝ) (hb : ContDiff ℝ 1 b) (hB : ContDiff ℝ 1 B)
    {M : ℝ}
    (hpos : ∀ x ∈ K, 0 < ⟪b (p₀, (logFaceRayToResolved x).1, (logFaceRayToResolved x).2.1)
      (logFaceRayToResolved x).2.2.2, (logFaceRayToResolved x).2.2.2⟫_ℝ)
    {S : Set (TorusRayPhase Space)} :
    let c := graphTrialDensityRate p δ + 100 * δ
    let k := graphJoinLimitMagnitude b p₀
    let mom := graphJoinLimitMomentum B p₀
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
    ν = 0 := by
  intro c k mom A Φ s g ψ ν νP νM L hA hS geo hsign hweak
  have hmag : ∀ x ∈ K, x 10 / 1 ∈ Icc 1 1 := fun x hx ↦ by
    rw [hunit x hx, div_one]
    exact ⟨le_rfl, le_rfl⟩
  have hgeo' : torusBandPathGeometry S (fun q ↦ k q / 1) (torusRayVelocity k mom Ω δ) M := by
    simpa only [div_one] using geo
  have hsign' : ∀ (C : ℝ≥0) (x : ℝ → Ray) (w : ℝ → ℝ),
      LipschitzWith C x → MapsTo x univ K → Measurable w →
      (∀ᵐ t ∂volume, |w t| ≤ 1 ∧ HasDerivAt x (A (x t) (w t)).1 t) →
      rayFixedSignAbove ((fun q ↦ k q / 1) ∘ (Φ ∘ x)) w M := by
    simpa only [div_one] using hsign
  exact graph_join_basic_log_face_eq_zero_of_odd_power hpodd hp hδ hdir
    measurableSet_graphJoinInfiniteFrequencyFace
    ((measurable_graphJoinRayCoordinates measurable_const).comp measurable_subtypeVal)
    (hφ.comp measurable_carrier_l) (fun x ↦ hφ₁ x.val.2.2.2.2) hK hKface
    p₀ Ω hb hB zero_lt_one hmag hpos hA hS hgeo' hsign' hweak

/-- Step 1 of the proof of Proposition 8.1, for the basic sequences of Section 8.11: specialize
`graph_join_basic_log_face_eq_zero_of_odd_power` to the `j`-th slice of the countable
finite-magnitude exhaustion `logFaceMagnitudeCutoff`. -/
theorem graph_join_basic_finite_log_eq_zero_of_signed_weak_law
    {p : ℕ} (hpodd : Odd p) (hp : 7 ≤ p)
    {outer δ : ℝ} (hδ : 0 ≤ δ)
    {μP μM : Measure (Carrier outer)} [IsFiniteMeasure μP] [IsFiniteMeasure μM]
    (hdir : ∀ᵐ x ∂(μP + μM), ‖x.val.2.2.1‖ = 1)
    (j : ℕ) (hψ₁ : ∀ t, logFaceMagnitudeCutoff j t ≤ 1)
    {K : Set Ray} (hK : IsCompact K)
    (hKface : ∀ x ∈ graphJoinFiniteLogFace outer, ‖x.val.2.2.1‖ = 1 →
      logFaceMagnitudeCutoff j x.val.2.2.2.1 ≠ 0 →
      graphJoinRayCoordinates graphJoinCompactMagnitude x.val ∈ K)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {b : P × (TorusPhase × Space) → Space →L[ℝ] Space}
    {B : P × (TorusPhase × Space) → Space}
    (p₀ : P) (Ω : ℝ × ℝ) (hb : ContDiff ℝ 1 b) (hB : ContDiff ℝ 1 B)
    {κ Cp M : ℝ} (hκ : 0 < κ) (hmag : ∀ x ∈ K, x 10 / κ ∈ Icc 1 Cp)
    (hpos : ∀ x ∈ K, 0 < ⟪b (p₀, (logFaceRayToResolved x).1, (logFaceRayToResolved x).2.1)
      (logFaceRayToResolved x).2.2.2, (logFaceRayToResolved x).2.2.2⟫_ℝ)
    {S : Set (TorusRayPhase Space)} :
    let c := graphTrialDensityRate p δ + 100 * δ
    let k := graphJoinLimitMagnitude b p₀
    let mom := graphJoinLimitMomentum B p₀
    let A := logFaceRayField k mom Ω δ c
    let Φ := logFaceRayToTorus k
    let s := graphJoinFiniteLogFace outer
    let g (x : ↥(Carrier outer)) := graphJoinRayCoordinates graphJoinCompactMagnitude x.val
    let ψ (x : ↥(Carrier outer)) := logFaceMagnitudeCutoff j x.val.2.2.2.1
    let ν := logFaceRescaledMeasure (μP + μM) s g ψ
    let νP := logFaceRescaledMeasure μP s g ψ
    let νM := logFaceRescaledMeasure μM s g ψ
    let L (f : Ray → ℝ) (x : Ray) (w : ℝ) :=
      fderiv ℝ f x (A x w).1 + (A x w).2 * f x
    Continuous (fun z : Ray × ℝ ↦ A z.1 z.2) →
    MapsTo Φ K S →
    torusBandPathGeometry S (fun q ↦ k q / κ) (torusRayVelocity k mom Ω δ) M →
    (∀ (C : ℝ≥0) (x : ℝ → Ray) (w : ℝ → ℝ),
      LipschitzWith C x → MapsTo x univ K → Measurable w →
      (∀ᵐ t ∂volume, |w t| ≤ 1 ∧ HasDerivAt x (A (x t) (w t)).1 t) →
      rayFixedSignAbove ((fun q ↦ k q / κ) ∘ (Φ ∘ x)) w M) →
    (∀ f, ContDiff ℝ ∞ f →
      (∫ x, L f x 0 ∂ν) +
        ((∫ x, (L f x 1 - L f x 0) ∂νP) -
          (∫ x, (L f x 1 - L f x 0) ∂νM)) = 0) →
    ν = 0 := by
  intro c k mom A Φ s g ψ ν νP νM L hA hS geo hsign hweak
  exact graph_join_basic_log_face_eq_zero_of_odd_power hpodd hp hδ hdir
    measurableSet_graphJoinFiniteLogFace
    ((measurable_graphJoinRayCoordinates measurable_graphJoinCompactMagnitude).comp
      measurable_subtypeVal)
    ((isMagnitudeIntervalCutoff_logFaceMagnitudeCutoff j).measurable.comp measurable_carrier_u)
    (fun x ↦ hψ₁ x.val.2.2.2.1) hK hKface p₀ Ω hb hB hκ hmag hpos hA hS geo hsign hweak

/-- Proof of Proposition 8.1, for the basic sequences of Section 8.11: combine
`graph_join_basic_trace_eq_zero_of_band_and_exhaustion` with
`graph_join_basic_unsigned_trace_eq_zero_of_signed_subsequence` so that the constant-symbol pairing
limits directly kill the unsigned diagonal trace. -/
theorem graph_join_basic_unsigned_trace_eq_zero_of_band_and_exhaustion
    {outer : ℝ} {μ η : Fin 4 → Measure (Carrier outer)}
    [IsFiniteMeasure (η 0)] [IsFiniteMeasure (η 1)]
    {μP μM : Measure (Carrier outer)} [IsFiniteMeasure μP] [IsFiniteMeasure μM]
    (hsum : μP + μM = (1 / 2 : ℝ≥0) • (μ 0 + μ 1))
    (hfaces : ∀ᵐ x ∂(μP + μM), x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1)
    {φ : ℝ → ℝ≥0} (hφ : Measurable φ) (hφ₀ : φ 0 = 1)
    (hband : logFaceRescaledMeasure (μP + μM) (graphJoinInfiniteFrequencyFace outer)
      (fun x ↦ graphJoinRayCoordinates (fun _ ↦ 1) x.val)
      (fun x ↦ φ x.val.2.2.2.2) = 0)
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
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    {phase : ℕ → ℝ → WeylPhaseAmbient} {H N : ℕ → ℝ → ℝ}
    {Z Y : ℕ → ST → ℂ} :
    let P (n : ℕ) (u : ST → ℂ) :=
      evaluatedWeylPairing (volume : Measure ℝ) B χ ρ (fun _ ↦ 1) (phase n) (H n) (N n) u
    (∀ j, Tendsto (fun n ↦ P n (weylLpPolarization (Z n) 0 j)) atTop
      (𝓝 ((η j).real univ))) →
    (∀ j {Q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ Q →
      Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B χ ρ Q
        (phase (σ n)) (H (σ n)) (N (σ n)) (weylLpPolarization (Z (σ n)) (Y (σ n)) j))
        atTop (𝓝 (∫ x : Carrier outer, Q x ∂μ j))) →
    η 0 + η 1 = 0 := by
  intro P hη hpair
  have hμ : μ 0 + μ 1 = 0 :=
    graph_join_basic_trace_eq_zero_of_band_and_exhaustion hsum hfaces hφ hφ₀
      hband hfin hscale hends
  have hlim (j : Fin 4) :
      Tendsto (fun n ↦ P (σ n) (weylLpPolarization (Z (σ n)) (Y (σ n)) j)) atTop
        (𝓝 ((μ j).real univ)) := by
    have h := hpair j (Q := fun _ ↦ (1 : ℝ)) contDiff_const
    simpa only [integral_const, smul_eq_mul, mul_one] using h
  exact graph_join_basic_unsigned_trace_eq_zero_of_signed_subsequence hμ hσ hη hlim

end NLW
