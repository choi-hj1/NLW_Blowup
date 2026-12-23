module

public import NLW.Acoustic.GraphScalarEquation
public import NLW.Scalar.LocalWaveBootstrap
public import NLW.Scalar.PhysicalSource
import Mathlib.Tactic.Ring

/-! # The weak graph equation with the decoded fixed-point source -/

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff FourierTransform

local notation "ST" => ℝ × Space
local notation "JetFamily" => List (Fin 3) → ST → ℝ
local notation "μ[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)

/-- The spatial, mixed, and lower-order terms of the normalized linear graph
wave equation, including the linearized power. -/
@[expose] noncomputable def graphLinearWaveSource (p : ℕ) (ψ : ST → ℝ)
    (h δ : ℝ) (V : ST → ℝ) (U Q : JetFamily) (z : ST) : ℝ :=
  let A := graphTrialAmplitude p ψ h δ
  let D := graphCorrectionWeight p ψ h δ
  (∑ i, ∑ j, graphScalarSpatial ψ i j z * U [i, j] z) +
    (∑ i, graphScalarMixed ψ i z * Q [i] z) +
    (∑ i, graphScalarSpatialFirst ψ D i z * U [i] z) +
    graphScalarTimeFirst ψ D z * Q [] z -
    (graphWaveJetZero ψ D z + (p : ℝ) * (A z * V z) ^ (p - 1) * D z) /
      graphCorrectionDenominator ψ D z * U [] z

/-- Adding the trial source and subtracting the nonlinear remainder gives the
full graph wave polynomial. -/
theorem graph_linear_wave_source_add_trial_sub_remainder {p : ℕ} (hp : 1 < p)
    (ψ : ST → ℝ) (h δ : ℝ) (V : ST → ℝ) (U Q : JetFamily) (z : ST) :
    graphLinearWaveSource p ψ h δ V U Q z +
      (graphCorrectionTrialSource p ψ h δ V z -
        physicalNonlinearRemainder p (acousticScale h δ z.1) (physicalGraphSigma p ψ z)
          (V z) (U [] z)) =
      spacetimeWaveSource (graphScalarSpatial ψ) (graphScalarMixed ψ)
        (graphScalarSpatialFirst ψ (graphCorrectionWeight p ψ h δ))
        (graphScalarTimeFirst ψ (graphCorrectionWeight p ψ h δ))
        (graphScalarPower p ψ h δ V) U Q z := by
  rw [spacetimeWaveSource, sum_graph_scalar_power hp, graphLinearWaveSource]
  dsimp only
  ring

/-- The linear weak graph equation for the decoded fixed-point forcing implies
the weak graph wave polynomial identity on the ball where the inverse Fourier
residual and coefficients have the canonical physical values. -/
theorem weak_graph_wave_source_of_sourceDecode_nonproduct_fixedPoint
    {p : ℕ} (hp : 1 < p) {a₀ r h δ : ℝ} (hh : 0 < h)
    {ψ V : ST → ℝ} {f : ℝ → ℝ} {W : ST → ℝ}
    {F : Lp ℂ 2 (sourceTailMeasure a₀)} {c : ℕ → ℝ → Space → ℂ} {R : ST → ℂ}
    {q : Lp ℂ 2 (sourceTailMeasure a₀) → ℝ → Space → ℂ} {qHat' : ℝ → Space → ℂ}
    (hEq : ∀ᵐ z ∂sourceTailMeasure a₀,
      sourceDecode (acousticScale h δ) f W F z = R z -
        ∑ l ∈ Finset.Icc 2 p,
          nonproductProfile (acousticScale h δ) (c l) q (fun _ : Fin l ↦ F) z)
    (hR : ∀ᵐ a ∂μ[a₀], Integrable (fun ξ ↦ R (a, ξ)))
    (hc : ∀ l ∈ Finset.Icc 2 p, ∀ᵐ a ∂μ[a₀], Integrable (c l a))
    (hq : ∀ᵐ a ∂μ[a₀], Integrable (q F a))
    (hRh : ∀ᵐ a ∂μ[a₀], hermitian_ae (fun ξ ↦ R (a, ξ)))
    (hch : ∀ l ∈ Finset.Icc 2 p, ∀ᵐ a ∂μ[a₀], hermitian_ae (c l a))
    (hqh : ∀ᵐ a ∂μ[a₀], hermitian_ae (q F a))
    (hRball : ∀ᵐ a ∂μ[a₀], ∀ x ∈ ball (0 : Space) r,
      (𝓕⁻ (fun ξ ↦ R (a, ξ)) x).re = graphCorrectionTrialSource p ψ h δ V (a, x))
    (hcball : ∀ l ∈ Finset.Icc 2 p, ∀ᵐ a ∂μ[a₀], ∀ x ∈ ball (0 : Space) r,
      (𝓕⁻ (c l a) x).re =
        (p.choose l : ℝ) * physicalGraphSigma p ψ (a, x) ^ ((1 - (l : ℝ)) / 2) *
          V (a, x) ^ (p - l))
    (hlinear : ∀ φ : ST → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioi a₀ ×ˢ ball (0 : Space) r →
      (∫ z, realSpatialJet qHat' [] z * spacetimeBasisPartial 0 φ z) =
        -∫ z, (graphLinearWaveSource p ψ h δ V (realSpatialJet (q F))
            (realSpatialJet qHat') z +
          (𝓕⁻ (fun ξ ↦ sourceDecode (acousticScale h δ) f W F (z.1, ξ)) z.2).re) * φ z) :
    ∀ φ : ST → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioi a₀ ×ˢ ball (0 : Space) r →
      (∫ z, realSpatialJet qHat' [] z * spacetimeBasisPartial 0 φ z) =
        -∫ z, spacetimeWaveSource (graphScalarSpatial ψ) (graphScalarMixed ψ)
          (graphScalarSpatialFirst ψ (graphCorrectionWeight p ψ h δ))
          (graphScalarTimeFirst ψ (graphCorrectionWeight p ψ h δ))
          (graphScalarPower p ψ h δ V) (realSpatialJet (q F)) (realSpatialJet qHat') z * φ z := by
  have hdecoded :=
    ae_integrable_and_fourierInv_sourceDecode_real_of_nonproduct_fixedPoint
      hEq hR hc hq hRh hch hqh
  have hsource : ∀ᵐ a ∂μ[a₀], ∀ x ∈ ball (0 : Space) r,
      (𝓕⁻ (fun ξ ↦ sourceDecode (acousticScale h δ) f W F (a, ξ)) x).re =
        graphCorrectionTrialSource p ψ h δ V (a, x) -
          physicalNonlinearRemainder p (acousticScale h δ a) (physicalGraphSigma p ψ (a, x))
            (V (a, x)) (realSpatialJet (q F) [] (a, x)) := by
    filter_upwards [hdecoded, hRball, (eventually_all_finset (Finset.Icc 2 p)).2 hcball]
      with a ha hRa hca
    intro x hx
    have hH : 0 ≤ acousticScale h δ a := mul_nonneg hh.le (Real.exp_pos _).le
    rw [(ha.2 x).2, hRa x hx, physicalNonlinearRemainder]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [hca l hl x hx, Real.rpow_neg hH, Real.rpow_ofNat, realSpatialJet_nil]
    exact (mul_assoc _ _ _).symm
  have hlift : ∀ᵐ z : ST ∂volume.restrict (Ioi a₀ ×ˢ ball (0 : Space) r),
      ∀ x ∈ ball (0 : Space) r,
        (𝓕⁻ (fun ξ ↦ sourceDecode (acousticScale h δ) f W F (z.1, ξ)) x).re =
          graphCorrectionTrialSource p ψ h δ V (z.1, x) -
            physicalNonlinearRemainder p (acousticScale h δ z.1)
              (physicalGraphSigma p ψ (z.1, x)) (V (z.1, x))
              (realSpatialJet (q F) [] (z.1, x)) := by
    rw [Measure.volume_eq_prod ℝ Space, ← Measure.prod_restrict]
    exact (Measure.quasiMeasurePreserving_fst
      (ν := (volume : Measure Space).restrict (ball 0 r))).ae hsource
  intro φ hφ hcompact hs
  rw [hlinear φ hφ hcompact hs]
  congr 1
  apply integral_congr_ae
  have hΩ : MeasurableSet (Ioi a₀ ×ˢ ball (0 : Space) r) :=
    measurableSet_Ioi.prod isOpen_ball.measurableSet
  filter_upwards [(ae_restrict_iff' hΩ).1 hlift] with z hz
  by_cases hzΩ : z ∈ Ioi a₀ ×ˢ ball (0 : Space) r
  · rw [hz hzΩ z.2 hzΩ.2, graph_linear_wave_source_add_trial_sub_remainder hp]
  · have hzero : φ z = 0 := image_eq_zero_of_notMem_tsupport (fun hmem ↦ hzΩ (hs hmem))
    simp only [hzero, mul_zero]

end NLW
