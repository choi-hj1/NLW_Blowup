module

public import NLW.Acoustic.GraphScalarEquation
public import NLW.Acoustic.CanonicalGraphClosure
public import NLW.Scalar.LocalWaveBootstrap
import NLW.Acoustic.GraphCoefficientSmooth

/-! # Weak time equations and canonical graph closure

The local Fourier bootstrap applies to the five coefficient families of the
canonical scalar graph polynomial. The resulting smooth correction is the
prescribed continuous inverse Fourier representative.
-/

public section

namespace NLW

open Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform RealInnerProductSpace Topology

local notation "ST" => ℝ × Space

/-- For a smooth spacetime field, its iterated time partial is the second
ordinary derivative on the fixed-space time slice. -/
theorem spacetime_time_partial_twice_eq_deriv_deriv
    {Ω : Set ST} (hΩ : IsOpen Ω) {q : ST → ℝ} (hq : ContDiffOn ℝ ∞ q Ω)
    {t : ℝ} {x : Space} (hz : (t, x) ∈ Ω) :
    spacetimeBasisPartial 0 (spacetimeBasisPartial 0 q) (t, x) =
      deriv (deriv (fun s ↦ q (s, x))) t := by
  have hpartial : ContDiffOn ℝ ∞ (spacetimeBasisPartial 0 q) Ω := by
    have hd := ((contDiffOn_infty_iff_fderiv_of_isOpen hΩ).mp hq).2
    exact hd.clm_apply contDiffOn_const
  exact (hasDerivAt_spacetime_time_slice_and_deriv hΩ
    (hq.differentiableOn (by simp)) (hpartial.differentiableOn (by simp))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hz).2.deriv.symm

/-- On an open timelike graph domain, the two weak time equations for the
canonical scalar polynomial and all local spatial Sobolev orders make the
prescribed continuous root smooth and give the normalized correction equation
at every point. -/
theorem smooth_graph_correction_of_weak_time_equations
    {I : Set ℝ} (hI : IsOpen I) {Ω : Set ST} (hΩ : IsOpen Ω) (hΩI : Ω ⊆ I ×ˢ univ)
    {p : ℕ} (hp : 1 < p) {ψ V q : ST → ℝ} {h δ ε : ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hh : 0 < h) (hε : 0 < ε)
    (hgap : ∀ z ∈ Ω, let g := gradient (fun y ↦ ψ (z.1, y)) z.2
      ‖g‖ + ε ≤ 1 - ⟪g, z.2⟫)
    (hw : ∀ z ∈ Ω, 0 < phaseGraphSlope 1 ψ z)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (graphScalarSpatial ψ i j) Ω)
    (hb : ∀ i, ContDiffOn ℝ ∞ (graphScalarMixed ψ i) Ω)
    (hc : ∀ i, ContDiffOn ℝ ∞ (graphScalarSpatialFirst ψ (graphCorrectionWeight p ψ h δ) i) Ω)
    (hd : ContDiffOn ℝ ∞ (graphScalarTimeFirst ψ (graphCorrectionWeight p ψ h δ)) Ω)
    (hf : ∀ l, ContDiffOn ℝ ∞ (graphScalarPower p ψ h δ V l) Ω)
    {u v : ℝ → Space → ℂ}
    (hu : Measurable (uncurry u)) (hv : Measurable (uncurry v))
    (hU : ∀ (n : ℕ) (K : Set ℝ), K ⊆ I → IsCompact K →
      MemLp (fun z : ST ↦ japaneseBracket z.2 ^ n • u z.1 z.2) 2
        ((volume.restrict K).prod volume))
    (hV : ∀ (n : ℕ) (K : Set ℝ), K ⊆ I → IsCompact K →
      MemLp (fun z : ST ↦ japaneseBracket z.2 ^ n • v z.1 z.2) 2
        ((volume.restrict K).prod volume))
    (htU : ∀ φ : ST → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ z, realSpatialJet u [] z * spacetimeBasisPartial 0 φ z) =
        -∫ z, realSpatialJet v [] z * φ z)
    (htV : ∀ φ : ST → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ z, realSpatialJet v [] z * spacetimeBasisPartial 0 φ z) =
        -∫ z, spacetimeWaveSource (graphScalarSpatial ψ) (graphScalarMixed ψ)
          (graphScalarSpatialFirst ψ (graphCorrectionWeight p ψ h δ))
          (graphScalarTimeFirst ψ (graphCorrectionWeight p ψ h δ))
          (graphScalarPower p ψ h δ V) (realSpatialJet u) (realSpatialJet v) z * φ z)
    (hq : ContinuousOn q Ω)
    (heq : (fun z : ST ↦ (𝓕⁻ (u z.1) z.2).re) =ᵐ[volume.restrict Ω] q) :
    ContDiffOn ℝ ∞ q Ω ∧
      let A := graphTrialAmplitude p ψ h δ
      let D := graphCorrectionWeight p ψ h δ
      ∀ z ∈ Ω,
        (graphWaveOperator ψ (fun r ↦ D r * q r) z +
            (p : ℝ) * (A z * V z) ^ (p - 1) * (D z * q z)) /
          graphCorrectionDenominator ψ D z =
        graphCorrectionTrialSource p ψ h δ V z -
          physicalNonlinearRemainder p (acousticScale h δ z.1) (physicalGraphSigma p ψ z)
            (V z) (q z) := by
  obtain ⟨hqSmooth, hTime⟩ := smooth_prescribed_inverse_fourier_wave_of_contDiffOn hI hΩ hΩI
    (graphScalarSpatial ψ) (graphScalarMixed ψ)
    (graphScalarSpatialFirst ψ (graphCorrectionWeight p ψ h δ))
    (graphScalarTimeFirst ψ (graphCorrectionWeight p ψ h δ))
    (graphScalarPower p ψ h δ V) ha hb hc hd hf hu hv hU hV htU htV hq heq
  refine ⟨hqSmooth, ?_⟩
  intro A D
  rintro ⟨t, x⟩ hz
  apply (canonical_graph_correction_eq_iff_scalar
    hΩ hp hψ hqSmooth hz hh hε (hgap _ hz) (hw _ hz)).2
  rw [spacetime_time_partial_twice_eq_deriv_deriv hΩ hqSmooth hz]
  simpa only [spacetimeWaveSource, spatialSliceWord_nil, add_assoc] using
    (hTime t x hz).deriv

/-- The weak canonical graph equation on a cylinder of radius greater than
one gives finite-time blowup at the same power, given the canonical profile
bounds, a quadratic trial estimate on the axis, and the weighted root bound. -/
theorem exists_forward_blowup_of_weak_graph_correction_quadratic
    {p : ℕ} (hp : 1 < p) {a₀ B R ε wMin wMax : ℝ} (hR : 1 < R)
    {ψ V q : ℝ × Space → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi a₀ ×ˢ ball 0 R))
    (hV : ContDiffOn ℝ ∞ V (Ioi a₀ ×ˢ ball 0 R))
    (hB : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R, |ψ z| ≤ B)
    (hε : 0 < ε) (hwMin : 0 < wMin) (hwMax : 0 < wMax)
    (hgap : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R,
      let g := gradient (fun y => ψ (z.1, y)) z.2
      ‖g‖ + ε ≤ 1 - ⟪g, z.2⟫)
    (hw : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R,
      wMin ≤ phaseGraphSlope 1 ψ z ∧ phaseGraphSlope 1 ψ z ≤ wMax)
    {h δ τ CV Cq : ℝ} {P : ℝ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hτ : 0 < τ)
    (hperiod : Periodic P τ) (hP : 0 < P 0)
    (hVQuadratic : ∀ a > a₀, |V (a, 0) - P (1 / (δ * acousticScale h δ a))| ≤
      CV * acousticScale h δ a ^ 2)
    (hqWeighted : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R,
      |q z| ≤ Cq * acousticScale h δ z.1 ^ (-20 : ℝ) * Real.exp (-100 * δ * z.1))
    {u v : ℝ → Space → ℂ}
    (hu : Measurable (uncurry u)) (hv : Measurable (uncurry v))
    (hU : ∀ (n : ℕ) (K : Set ℝ), K ⊆ Ioi a₀ → IsCompact K →
      MemLp (fun z : ST ↦ japaneseBracket z.2 ^ n • u z.1 z.2) 2
        ((volume.restrict K).prod volume))
    (hvSobolev : ∀ (n : ℕ) (K : Set ℝ), K ⊆ Ioi a₀ → IsCompact K →
      MemLp (fun z : ST ↦ japaneseBracket z.2 ^ n • v z.1 z.2) 2
        ((volume.restrict K).prod volume))
    (htU : ∀ φ : ST → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ (Ioi a₀ ×ˢ ball 0 R) →
      (∫ z, realSpatialJet u [] z * spacetimeBasisPartial 0 φ z) =
        -∫ z, realSpatialJet v [] z * φ z)
    (htV : ∀ φ : ST → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ (Ioi a₀ ×ˢ ball 0 R) →
      (∫ z, realSpatialJet v [] z * spacetimeBasisPartial 0 φ z) =
        -∫ z, spacetimeWaveSource (graphScalarSpatial ψ) (graphScalarMixed ψ)
          (graphScalarSpatialFirst ψ (graphCorrectionWeight p ψ h δ))
          (graphScalarTimeFirst ψ (graphCorrectionWeight p ψ h δ))
          (graphScalarPower p ψ h δ V) (realSpatialJet u) (realSpatialJet v) z * φ z)
    (hq : ContinuousOn q (Ioi a₀ ×ˢ ball 0 R))
    (heq : (fun z : ST ↦ (𝓕⁻ (u z.1) z.2).re) =ᵐ[volume.restrict (Ioi a₀ ×ˢ ball 0 R)] q) :
    ∃ (u₀ u₁ : Space → ℝ) (T : ℝ) (u : ℝ → Space → ℝ),
      ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
      ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧
      0 < T ∧ IsForwardSolution p u₀ u₁ T u ∧
      (¬ ∃ (S : ℝ) (v : ℝ → Space → ℝ),
        T < S ∧ IsForwardSolution p u₀ u₁ S v ∧
        ∀ t ∈ Ico 0 T, ∀ x, v t x = u t x) ∧
      (∀ M η : ℝ, 0 < η →
        ∃ t ∈ Ico 0 T, T - η < t ∧ ∃ x, M < |u t x|) := by
  have hΩ : IsOpen (Ioi a₀ ×ˢ ball (0 : Space) R) := isOpen_Ioi.prod isOpen_ball
  have hΩI : Ioi a₀ ×ˢ ball (0 : Space) R ⊆ Ioi a₀ ×ˢ univ :=
    fun _ hz ↦ ⟨hz.1, mem_univ _⟩
  have hwPos : ∀ z ∈ Ioi a₀ ×ˢ ball (0 : Space) R, 0 < phaseGraphSlope 1 ψ z :=
    fun z hz ↦ hwMin.trans_le (hw z hz).1
  obtain ⟨ha, hb, hc, hd, hf⟩ :=
    contDiffOn_graph_scalar_coefficients (δ := δ) hΩ hp hψ hV hh hε hgap hwPos
  obtain ⟨hqSmooth, hCorrection⟩ := smooth_graph_correction_of_weak_time_equations
    isOpen_Ioi hΩ hΩI hp hψ hh hε hgap hwPos
    ha hb hc hd hf hu hv hU hvSobolev htU htV hq heq
  exact exists_forward_blowup_of_canonical_graph_quadratic hp hR hψ hV hqSmooth
    hB hε hwMin hwMax hgap hw hh hδ hτ hperiod hP hVQuadratic hqWeighted hCorrection

end NLW
