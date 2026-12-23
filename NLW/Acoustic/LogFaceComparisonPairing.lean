module

public import NLW.Acoustic.LogFacePrincipalLimit
public import NLW.Acoustic.LogFaceMeasureIdentification
public import NLW.Acoustic.LogFacePlateauRows
public import NLW.Scalar.LogBandFixedExtraction

/-! # Fixed comparison pairing for the logarithmic band law

(8.34) and step 2 of the proof of Proposition 8.1.

This module defines the real fixed-band comparison pairing `W` from
`LogBandFixedExtraction` and verifies its inner limits (`hW`) and outer limit
(`hω`), together with the integral rewrite on `logFaceBandMeasure` from
`LogFaceMeasureIdentification`, a narrow-window bridge for the readout row from
`LogFacePlateauRows`, and the combined vanishing statement from
`eq_zero_of_bandActualBalance_of_comparison`.

The pointwise symbol-comparison bound `hcmp` (`|V - W| ≤ e J + ρ J m`) and the
identification of the polarized matrix limit with the scalar transport integral
against `logFaceBandMeasure` remain explicit hypotheses; they require matching
the extracted polarization measures with `S.μPlus` and `S.μMinus` and bounding
the replacement of the band metric normalization by the limiting metric.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate ContDiff FourierTransform InnerProductSpace Matrix
  NNReal ENNReal SchwartzMap Topology

namespace NLW

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))
local notation "Op" => PairL² →L[ℂ] PairL²

/-- Real part of the fixed-band polarized Weyl comparison pairing `W J m` from
`LogBandFixedExtraction`. -/
@[expose] def logBandComparisonPairing
    {P T : Type*} [MeasurableSpace T]
    (τ : Measure T) (B Blim : P × Space → Space →L[ℝ] Space) (χ ρ : Space → ℝ)
    (c' : ℝ) (F φ : ℝ → ℝ) (n w : ℕ → ℝ) (Q : P × Space × Space → Mat₂)
    (p : ℕ → T → P) (H N : ℕ → T → ℝ) (u : Fin 4 → ℕ → T × Space → ℂ)
    (J m : ℕ) : ℝ :=
  (polarizedCompactWeylPairing τ B χ ρ
    (logBandSmoothCompactMatrix Blim F φ c' (n J) (w J) Q) (p m) (H m) (N m)
    (fun j ↦ u j m)).re

/-- Real part of the inner limit `wlim J` of the fixed-band comparison pairing. -/
@[expose] def logBandComparisonLimit
    {P X : Type*} [MeasurableSpace X]
    (μ : Fin 4 → Measure X)
    (Blim : P × Space → Space →L[ℝ] Space) (c' : ℝ) (F φ : ℝ → ℝ)
    (n w : ℕ → ℝ) (Q : P × Space × Space → Mat₂)
    (e : X → P × Space × Space × (ℝ × ℝ)) (J : ℕ) : ℝ :=
  (∑ j, ∫ x, logBandSmoothCompactTest Blim F φ c' (n J) (w J)
    (fun y ↦ Matrix.trace (Q y * weylPolarizationMatrix (Pi.single j 1))) (e x) ∂μ j).re

/-- (8.34): for each fixed band index `J`, the real comparison pairing `logBandComparisonPairing`
converges as `m → ∞` to `logBandComparisonLimit`, establishing the hypothesis `hW` of
`eq_zero_of_bandActualBalance_of_comparison`. -/
theorem tendsto_logBandComparisonPairing
    {P T X V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [MeasurableSpace P] [BorelSpace P] [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Fin 4 → Measure X) [∀ j, IsFiniteMeasure (μ j)]
    {A : Set P} {K : Set Space} {B Blim : P × Space → Space →L[ℝ] Space}
    {χ ρ : Space → ℝ} {c c' ε R : ℝ}
    (hA : IsCompact A) (hK : IsCompact K) (hc : 0 < c) (hc' : 0 < c')
    (hEll : ∀ p ∈ A, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hBlim : ContDiff ℝ ∞ Blim)
    (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K) (hχ₀ : ∀ y, 0 ≤ χ y)
    (hρ : ContDiff ℝ ∞ ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1)
    (hε : 0 < ε) (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1)
    (e : C(X, P × Space × Space × (ℝ × ℝ))) (i : V → C(X, ℝ)) (hi : DenseRange i)
    (hcover : ∀ p ∈ A, ∀ y ∈ K, ∀ d, ‖d‖ ≤ 1 →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc (0 : ℝ) 1, ∃ x, e x = (p, y, d, s, l))
    (Qv : V → P × Space × Space × (ℝ × ℝ) → ℝ)
    (hQv : ∀ v, ContDiff ℝ ∞ (Qv v)) (he : ∀ v x, Qv v (e x) = i v x)
    (unit : V) (hunit : Qv unit = fun _ ↦ 1)
    {p : ℕ → T → P} {H N : ℕ → T → ℝ}
    (hp : ∀ m, Measurable (p m)) (hpA : ∀ m t, p m t ∈ A)
    (hHm : ∀ m, Measurable (H m)) (hH : ∀ m t, 0 ≤ H m t)
    (hNm : ∀ m, Measurable (N m)) (hN : ∀ m t, 0 < N m t)
    (u : Fin 4 → ℕ → T → 𝓢(Space, ℂ))
    (hu : ∀ j m, Measurable (fun x : T × Space ↦ u j m x.1 x.2))
    {F φ : ℝ → ℝ} (n w : ℕ → ℝ) {b : ℝ} (hw : ∀ J, 0 < w J) (hb : 0 ≤ b)
    (hF : ContDiff ℝ ∞ F) (hφ : ContDiff ℝ ∞ φ)
    (hr : ∀ t ≥ 1, F t = 1) (hφr : ∀ t ≥ b, φ t = 0)
    (Q : P × Space × Space → Mat₂) (hQ : ∀ i j, ContDiff ℝ ∞ (fun y ↦ Q y i j))
    (hfree : ∀ j, free_of_bounded_frequencies (τ.prod volume) (fun m (x : T × Space) ↦ u j m x.1 x.2))
    (hlim : ∀ j q, Tendsto (fun m ↦ evaluatedWeylPairing τ B χ ρ (Qv q) (p m) (H m) (N m)
      (fun x : T × Space ↦ u j m x.1 x.2)) atTop (𝓝 (∫ x, i q x ∂μ j))) :
    ∀ J, Tendsto
      (logBandComparisonPairing τ B Blim χ ρ c' F φ n w Q p H N
        (fun j m (x : T × Space) ↦ u j m x.1 x.2) J)
      atTop (𝓝 (logBandComparisonLimit μ Blim c' F φ n w Q e J)) := by
  intro J
  exact Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_polarized_logBand_fixed μ hA hK hc hc' hEll hB hBlim hχ hχK hχ₀
      hρ hρb hε hlo hhi e i hi hcover Qv hQv he unit hunit hp hpA hHm hH hNm hN
      u hu (hw J) hb hF hφ hr hφr Q hQ hfree hlim)

/-- (8.34): as `J → ∞`, the inner comparison limits converge to the real part of the polarized
matrix trace integral on the infinite-frequency face, using `tendsto_logBandFixed_trace_integrals`.
-/
theorem tendsto_logBandComparisonLimit
    {P X : Type*} [MeasurableSpace P] [MeasurableSpace X]
    (μ : Fin 4 → Measure X) [∀ j, IsFiniteMeasure (μ j)]
    {Blim : P × Space → Space →L[ℝ] Space} {F φ : ℝ → ℝ} {c' : ℝ}
    (n w : ℕ → ℝ) (Q : P × Space × Space → Mat₂)
    (e : X → P × Space × Space × (ℝ × ℝ))
    (hu : ∀ x, (e x).2.2.2.1 ≤ 1) (hum : Measurable (fun x ↦ (e x).2.2.2.1))
    (φc : X → ℝ≥0) (hφm : Measurable φc) (hφ₁ : ∀ x, (φc x : ℝ) ≤ 1)
    (hφe : ∀ x, (φc x : ℝ) = compactifyProfile φ 0 (e x).2.2.2.2)
    (g : X → P × Space × Space) (hgm : Measurable g)
    (hge : ∀ j, ∀ᵐ x ∂μ j, g x =
      ((e x).1, (e x).2.1, (Real.sqrt (positiveMetricFloor c'
        ⟪(e x).2.2.1, Blim ((e x).1, (e x).2.1) (e x).2.2.1⟫_ℝ))⁻¹ • (e x).2.2.1))
    (hQ : ∀ j, Measurable (fun y ↦ Matrix.trace (Q y * weylPolarizationMatrix (Pi.single j 1))))
    (D : Fin 4 → ℝ)
    (hD : ∀ j y, ‖Matrix.trace (Q y * weylPolarizationMatrix (Pi.single j 1))‖ ≤ D j)
    (hn : Tendsto n atTop atTop) (hw : ∀ J, 0 < w J) (hw₁ : ∀ᶠ J in atTop, w J ≤ 1)
    (hF : Measurable F) (hF₀ : ∀ t, 0 ≤ F t) (hF₁ : ∀ t, F t ≤ 1)
    (hFl : ∀ t ≤ -1, F t = 0) :
    let s := {x | (e x).2.2.2.1 = 1}
    Tendsto (logBandComparisonLimit μ Blim c' F φ n w Q e) atTop
      (𝓝 (∑ j, ∫ y, Matrix.trace (Q y * weylPolarizationMatrix (Pi.single j 1))
        ∂Measure.map g (((μ j).restrict s).withDensity fun x ↦ (φc x : ℝ≥0∞))).re) := by
  intro s
  exact Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_logBandFixed_trace_integrals μ n w Q e hu hum φc hφm hφ₁ hφe g hgm hge
      hQ D hD hn hw hw₁ hF hF₀ hF₁ hFl)

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {Fprof : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {gmet : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp Fprof gmet)

/-- Integral against the band-rescaled measure `S.logFaceBandMeasure φ` written
as a weighted integral over the infinite-frequency face of the carrier. -/
theorem integral_logFaceBandMeasure_eq {φ : ℝ → ℝ≥0} {G : (Fin 11 → ℝ) → ℝ}
    (hG : AEStronglyMeasurable G (S.logFaceBandMeasure φ)) :
    (∫ y, G y ∂S.logFaceBandMeasure φ) =
      ∫ x, G (graphJoinRayCoordinates (fun _ ↦ 1) x.val)
        ∂(((S.μPlus + S.μMinus).restrict (graphJoinInfiniteFrequencyFace outer)).withDensity
          fun x ↦ (φ x.val.2.2.2.2 : ℝ≥0∞)) :=
  integral_map
    ((measurable_graphJoinRayCoordinates measurable_const).comp measurable_subtypeVal).aemeasurable
    hG

/-- (8.34): when the real part of the polarized matrix trace limit agrees with the weighted integral
of a test integrand `G` over the infinite-frequency face, the outer limit `hω` identifies with `∫ y,
G y ∂S.logFaceBandMeasure φnn`. -/
theorem tendsto_logBandComparisonLimit_logFaceBandMeasure
    {P X : Type*} [MeasurableSpace P] [MeasurableSpace X]
    (μ : Fin 4 → Measure X) [∀ j, IsFiniteMeasure (μ j)]
    {Blim : P × Space → Space →L[ℝ] Space} {F φ : ℝ → ℝ} {c' : ℝ}
    (n w : ℕ → ℝ) (Q : P × Space × Space → Mat₂)
    (e : X → P × Space × Space × (ℝ × ℝ))
    (hu : ∀ x, (e x).2.2.2.1 ≤ 1) (hum : Measurable (fun x ↦ (e x).2.2.2.1))
    (φc : X → ℝ≥0) (hφm : Measurable φc) (hφ₁ : ∀ x, (φc x : ℝ) ≤ 1)
    (hφe : ∀ x, (φc x : ℝ) = compactifyProfile φ 0 (e x).2.2.2.2)
    (g : X → P × Space × Space) (hgm : Measurable g)
    (hge : ∀ j, ∀ᵐ x ∂μ j, g x =
      ((e x).1, (e x).2.1, (Real.sqrt (positiveMetricFloor c'
        ⟪(e x).2.2.1, Blim ((e x).1, (e x).2.1) (e x).2.2.1⟫_ℝ))⁻¹ • (e x).2.2.1))
    (hQ : ∀ j, Measurable (fun y ↦ Matrix.trace (Q y * weylPolarizationMatrix (Pi.single j 1))))
    (D : Fin 4 → ℝ)
    (hD : ∀ j y, ‖Matrix.trace (Q y * weylPolarizationMatrix (Pi.single j 1))‖ ≤ D j)
    (hn : Tendsto n atTop atTop) (hw : ∀ J, 0 < w J) (hw₁ : ∀ᶠ J in atTop, w J ≤ 1)
    (hF : Measurable F) (hF₀ : ∀ t, 0 ≤ F t) (hF₁ : ∀ t, F t ≤ 1)
    (hFl : ∀ t ≤ -1, F t = 0)
    {φnn : ℝ → ℝ≥0} {G : (Fin 11 → ℝ) → ℝ}
    (hG : AEStronglyMeasurable G (S.logFaceBandMeasure φnn))
    (hmatch :
      (∑ j, ∫ y, Matrix.trace (Q y * weylPolarizationMatrix (Pi.single j 1))
        ∂Measure.map g (((μ j).restrict {x | (e x).2.2.2.1 = 1}).withDensity
          fun x ↦ (φc x : ℝ≥0∞))).re =
      ∫ x, G (graphJoinRayCoordinates (fun _ ↦ 1) x.val)
        ∂(((S.μPlus + S.μMinus).restrict (graphJoinInfiniteFrequencyFace outer)).withDensity
          fun x ↦ (φnn x.val.2.2.2.2 : ℝ≥0∞))) :
    Tendsto (logBandComparisonLimit μ Blim c' F φ n w Q e) atTop
      (𝓝 (∫ y, G y ∂S.logFaceBandMeasure φnn)) := by
  have ht := tendsto_logBandComparisonLimit μ n w Q e hu hum φc hφm hφ₁ hφe g hgm hge
    hQ D hD hn hw hw₁ hF hF₀ hF₁ hFl
  dsimp only at ht
  rw [hmatch, ← S.integral_logFaceBandMeasure_eq hG] at ht
  exact ht

/-- (8.34): bridge from the readout pairing of `LogFacePlateauRows` to the narrow-window operator
pairing, packaged alongside the comparison limit. -/
theorem exists_bandReadout_narrowWindow_pairing
    {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α)
    (J : ℕ) (w : ℕ → ℝ) (Q : WeylTestAmbient → ℝ) (m : ℕ) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hH₁ : ∀ t ∈ tsupport χ, S.bandScale m t < 1)
    (hQ : ContDiff ℝ ∞ Q) (hQc : HasCompactSupport Q)
    (hnn : ∀ j ≥ J, n j ≠ 0)
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (he : ∀ p (ξ : Space), 0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j))
    {y₀ : Space} (hy₀ : y₀ ∉ (fun x : WeylTestAmbient ↦ x.2.1) '' tsupport Q) {T : ℝ → Op} :
    let R t y ξ := ((χ t * S.bandReadoutTime hn hα J w Q m (deriv (S.bandPhase m) t) t y ξ : ℝ) : ℂ)
    let q (t : ℝ) (y z : Space) := R t y ((S.bandScale m t)⁻¹ • z) • hillCurrentMatrix
    let l := S.σ m
    let U := graphJoinRadianState (gmet (S.h l) (S.s l)) (Fprof (S.h l)) δ (S.k l) (S.v l)
    let u : Fin 2 → FT → ℂ := ![U.1, U.2]
    (∀ j, Measurable (u j) ∧ MemLp (u j) 2 MFT) →
    (∀ᵐ t ∂(volume : Measure ℝ), RepresentsNarrowWindowWeyl y₀ (S.bandScale m t) (q t) (T t)) →
    ∃ Z : ℝ → PairL², (∀ᵐ t ∂(volume : Measure ℝ), ∀ j,
      (fun x ↦ u j (t, (2 * Real.pi : ℝ) • x)) =ᵐ[volume] (𝓕 (Z t j) : Lp ℂ 2 volume)) ∧
      Integrable (fun t ↦ ⟪Z t, T t (Z t)⟫_ℂ) ∧
      S.bandPair m (S.bandReadoutAmplitude hn hα J w Q m χ) =
        ((2 * Real.pi) ^ (3 : ℕ) • ∫ t, ⟪Z t, T t (Z t)⟫_ℂ).re :=
  S.bandReadoutPair_eq_integral_narrowWindow m hn hα J w Q hχ hχc hH₁ hQ hQc hnn hb he hy₀

/-- (8.34) and step 2 of the proof of Proposition 8.1: feed the fixed-band comparison pairing
`logBandComparisonPairing`, its inner limits `tendsto_logBandComparisonPairing` (`hW`), and its
outer limit `tendsto_logBandComparisonLimit_logFaceBandMeasure` (`hω`) directly into
`eq_zero_of_bandActualBalance_of_comparison` to obtain the vanishing of the transport integral
against `S.logFaceBandMeasure φnn`. -/
theorem integral_logFaceBandMeasure_eq_zero_of_comparison
    {P T X Vtype : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [MeasurableSpace P] [BorelSpace P] [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Fin 4 → Measure X) [∀ j, IsFiniteMeasure (μ j)]
    {Aset : Set P} {Ksp : Set Space} {B Blim : P × Space → Space →L[ℝ] Space}
    {χp ρp : Space → ℝ} {c_ell c' ε R : ℝ}
    (hAset : IsCompact Aset) (hKsp : IsCompact Ksp) (hc_ell : 0 < c_ell) (hc' : 0 < c')
    (hEll : ∀ p ∈ Aset, ∀ y v, c_ell * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hBlim : ContDiff ℝ ∞ Blim)
    (hχp : ContDiff ℝ ∞ χp) (hχpK : tsupport χp ⊆ Ksp) (hχp₀ : ∀ y, 0 ≤ χp y)
    (hρp : ContDiff ℝ ∞ ρp) (hρpb : ∀ ξ, |ρp ξ| ≤ 1)
    (hε : 0 < ε) (hlo : ∀ ξ, ‖ξ‖ < ε → ρp ξ = 0) (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρp ξ = 1)
    (eMap : C(X, P × Space × Space × (ℝ × ℝ))) (iMap : Vtype → C(X, ℝ)) (hiMap : DenseRange iMap)
    (hcover : ∀ p ∈ Aset, ∀ y ∈ Ksp, ∀ d, ‖d‖ ≤ 1 →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc (0 : ℝ) 1, ∃ x, eMap x = (p, y, d, s, l))
    (Qv : Vtype → P × Space × Space × (ℝ × ℝ) → ℝ)
    (hQv : ∀ v, ContDiff ℝ ∞ (Qv v)) (heMap : ∀ v x, Qv v (eMap x) = iMap v x)
    (unit : Vtype) (hunit : Qv unit = fun _ ↦ 1)
    {p : ℕ → T → P} {H Np : ℕ → T → ℝ}
    (hp : ∀ m, Measurable (p m)) (hpA : ∀ m t, p m t ∈ Aset)
    (hHm : ∀ m, Measurable (H m)) (hH : ∀ m t, 0 ≤ H m t)
    (hNpm : ∀ m, Measurable (Np m)) (hNp : ∀ m t, 0 < Np m t)
    (u : Fin 4 → ℕ → T → 𝓢(Space, ℂ))
    (hu : ∀ j m, Measurable (fun x : T × Space ↦ u j m x.1 x.2))
    {F φ : ℝ → ℝ} {n w : ℕ → ℝ} {b : ℝ}
    (hn : Tendsto n atTop atTop) (hw : ∀ J, 0 < w J) (hw₁ : ∀ᶠ J in atTop, w J ≤ 1)
    (hb : 0 ≤ b) (hF : ContDiff ℝ ∞ F) (hφ : ContDiff ℝ ∞ φ)
    (hF₀ : ∀ t, 0 ≤ F t) (hF₁ : ∀ t, F t ≤ 1)
    (hFl : ∀ t ≤ -1, F t = 0) (hFr : ∀ t ≥ 1, F t = 1) (hφr : ∀ t ≥ b, φ t = 0)
    (Qmat : P × Space × Space → Mat₂) (hQmat : ∀ i j, ContDiff ℝ ∞ (fun y ↦ Qmat y i j))
    (hscale : ∀ x, (eMap x).2.2.2.1 ≤ 1)
    (φc : X → ℝ≥0) (hφm : Measurable φc) (hφ₁ : ∀ x, (φc x : ℝ) ≤ 1)
    (hφe : ∀ x, (φc x : ℝ) = compactifyProfile φ 0 (eMap x).2.2.2.2)
    (gMap : X → P × Space × Space) (hgm : Measurable gMap)
    (hge : ∀ j, ∀ᵐ x ∂μ j, gMap x =
      ((eMap x).1, (eMap x).2.1, (Real.sqrt (positiveMetricFloor c'
        ⟪(eMap x).2.2.1, Blim ((eMap x).1, (eMap x).2.1) (eMap x).2.2.1⟫_ℝ))⁻¹ • (eMap x).2.2.1))
    (Dmat : Fin 4 → ℝ)
    (hDmat : ∀ j y, ‖Matrix.trace (Qmat y * weylPolarizationMatrix (Pi.single j 1))‖ ≤ Dmat j)
    (hfree : ∀ j, free_of_bounded_frequencies (τ.prod volume)
      (fun m (x : T × Space) ↦ u j m x.1 x.2))
    (hlim : ∀ j q, Tendsto (fun m ↦ evaluatedWeylPairing τ B χp ρp (Qv q) (p m) (H m) (Np m)
      (fun x : T × Space ↦ u j m x.1 x.2)) atTop (𝓝 (∫ x, iMap q x ∂μ j)))
    {φnn : ℝ → ℝ≥0} {G : (Fin 11 → ℝ) → ℝ}
    (hG : AEStronglyMeasurable G (S.logFaceBandMeasure φnn))
    (hmatch :
      (∑ j, ∫ y, Matrix.trace (Qmat y * weylPolarizationMatrix (Pi.single j 1))
        ∂Measure.map gMap (((μ j).restrict {x | (eMap x).2.2.2.1 = 1}).withDensity
          fun x ↦ (φc x : ℝ≥0∞))).re =
      ∫ x, G (graphJoinRayCoordinates (fun _ ↦ 1) x.val)
        ∂(((S.μPlus + S.μMinus).restrict (graphJoinInfiniteFrequencyFace outer)).withDensity
          fun x ↦ (φnn x.val.2.2.2.2 : ℝ≥0∞)))
    {α : ℝ} (hα : 0 < α) {Q : WeylTestAmbient → ℝ}
    {χ : ℕ → ℕ → ℝ → ℝ} {V rem r ρ τerr : ℕ → ℕ → ℝ} {c d e N : ℕ → ℝ} {D : ℝ}
    (hbal : ∀ J, ∀ᶠ m in atTop,
      V J m + S.bandTransitionRow hn hα J w Q m (χ J m) +
        S.bandTopRow hn hα J w Q m (χ J m) +
        S.bandReplacementRow hn hα J w Q m (χ J m) (V J m) + rem J m = 0)
    (hcmp : ∀ J, ∀ᶠ m in atTop,
      |V J m - logBandComparisonPairing τ B Blim χp ρp c' F φ n w Qmat p H Np
        (fun j m (x : T × Space) ↦ u j m x.1 x.2) J m| ≤ e J + ρ J m)
    (he : Tendsto e atTop (𝓝 0)) (hρ : ∀ J, Tendsto (ρ J) atTop (𝓝 0))
    (htrans : ∀ J, Tendsto (fun m ↦ S.bandTransitionRow hn hα J w Q m (χ J m)) atTop (𝓝 0))
    (hN : Tendsto N atTop atTop)
    (htop : ∀ J, ∀ᶠ m in atTop, |S.bandTopRow hn hα J w Q m (χ J m)| ≤ D / N m)
    (hc : Tendsto c atTop (𝓝 0)) (hr : ∀ J, Tendsto (r J) atTop (𝓝 0))
    (hprincipal : ∀ J, ∀ᶠ m in atTop,
      |S.bandPhysicalPrincipal hn hα J w Q m (χ J m) - V J m| ≤ c J + r J m)
    (hd : Tendsto d atTop (𝓝 0)) (hτ : ∀ J, Tendsto (τerr J) atTop (𝓝 0))
    (hrapid : ∀ J, ∀ᶠ m in atTop, |S.bandRapidRow hn hα J w Q m (χ J m)| ≤ d J + τerr J m)
    (hrem : ∀ J, Tendsto (rem J) atTop (𝓝 0)) :
    ∫ y, G y ∂S.logFaceBandMeasure φnn = 0 := by
  have hQmeas (j : Fin 4) :
      Measurable (fun y ↦ Matrix.trace (Qmat y * weylPolarizationMatrix (Pi.single j 1))) := by
    apply Continuous.measurable
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun k _ ↦
      (hQmat i k).continuous.mul continuous_const
  have hW := tendsto_logBandComparisonPairing μ hAset hKsp hc_ell hc' hEll hB hBlim hχp hχpK
    hχp₀ hρp hρpb hε hlo hhi eMap iMap hiMap hcover Qv hQv heMap unit hunit hp hpA hHm hH hNpm
    hNp u hu n w hw hb hF hφ hFr hφr Qmat hQmat hfree hlim
  have hω := S.tendsto_logBandComparisonLimit_logFaceBandMeasure μ n w Qmat eMap hscale
    eMap.continuous.snd.snd.snd.fst.measurable φc hφm hφ₁ hφe gMap hgm hge hQmeas Dmat hDmat
    hn hw hw₁ hF.continuous.measurable hF₀ hF₁ hFl hG hmatch
  exact S.eq_zero_of_bandActualBalance_of_comparison hn hα hW hω hbal hcmp he hρ htrans hN htop
    hc hr hprincipal hd hτ hrapid hrem

end GraphJoinFailureSequence
end NLW
