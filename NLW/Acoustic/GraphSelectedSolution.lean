module

public import NLW.Acoustic.GraphDecodedSource
public import NLW.Acoustic.GraphFourierClosure

import NLW.Scalar.RealProducts
import NLW.Scalar.ResidualSlices

/-! # Forward blowup from a selected decoded graph solution -/

public section

namespace NLW

open Function MeasureTheory Metric Set
open scoped BigOperators ContDiff FourierTransform RealInnerProductSpace

local notation "ST" => ℝ × Space
local notation "FourierL2" => Lp ℂ 2 (volume : Measure Space)
local notation "μ[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)

section

variable {h δ C : ℝ} {K : ℕ → ℝ} {levels : ℝ → Finset ℕ} {Δ : ℕ → ℝ → ℝ}

local notation "H" => acousticScale h δ
local notation "f₀" => (fun a : ℝ ↦ 100 * δ * a)
local notation "Wsrc" => sourcePlusWeight levels K Δ f₀ H C
local notation "Wout" => (fun a (ξ : Space) ↦
  thresholdWeightOut (levels a) K (fun i ↦ Δ i a) (f₀ a) C (H a) (japaneseBracket ξ) *
    thresholdD4 (H a) (japaneseBracket ξ))

/-- The decoded convolution equation and the linear weak graph equation for one
selected source yield finite forward blowup at power `p`. The weighted bounds
and local Sobolev estimates concern the field of that source and its weak time
derivative. Real Fourier representations of the residual and coefficients and
joint Hermitian symmetry of the selected field give the slice symmetries used
to recover the nonlinear weak equation. -/
theorem exists_forward_blowup_of_selected_sourceDecode_nonproduct_fixedPoint
    {p : ℕ} (hp : 1 < p) {t₀ a₀ r B ε wMin wMax : ℝ} (hr : 1 < r)
    {ψ V : ST → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi a₀ ×ˢ ball 0 r))
    (hV : ContDiffOn ℝ ∞ V (Ioi a₀ ×ˢ ball 0 r))
    (hB : ∀ z ∈ Ioi a₀ ×ˢ ball 0 r, |ψ z| ≤ B)
    (hε : 0 < ε) (hwMin : 0 < wMin) (hwMax : 0 < wMax)
    (hgap : ∀ z ∈ Ioi a₀ ×ˢ ball 0 r,
      let g := gradient (fun y ↦ ψ (z.1, y)) z.2
      ‖g‖ + ε ≤ 1 - ⟪g, z.2⟫)
    (hw : ∀ z ∈ Ioi a₀ ×ˢ ball 0 r,
      wMin ≤ phaseGraphSlope 1 ψ z ∧ phaseGraphSlope 1 ψ z ≤ wMax)
    {τ CV : ℝ} {P : ℝ → ℝ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ht₀ : 0 ≤ t₀) (ha₀ : t₀ ≤ a₀)
    (hτ : 0 < τ) (hperiod : Periodic P τ) (hP : 0 < P 0)
    (hVQuadratic : ∀ a > a₀, |V (a, 0) - P (1 / (δ * H a))| ≤ CV * H a ^ 2)
    {F : Lp ℂ 2 (sourceTailMeasure a₀)} {c : ℕ → ℝ → Space → ℂ} {R : ST → ℂ}
    {q : Lp ℂ 2 (sourceTailMeasure a₀) → ℝ → Space → ℂ} {qHat' : ℝ → Space → ℂ}
    {residual : ℝ → Space → ℝ} {coeff : ℕ → ℝ → Space → ℝ} {D_R : ℝ}
    (hactive : ∀ i, Measurable (fun a ↦ if i ∈ levels a then Δ i a else 0))
    (hΔ : ∀ᵐ a ∂μ[t₀], ∀ i ∈ levels a, 0 ≤ Δ i a)
    (hEq : ∀ᵐ z ∂sourceTailMeasure a₀,
      sourceDecode H (sourceFullExponent levels Δ f₀) Wsrc F z =
        R z - ∑ l ∈ Finset.Icc 2 p, nonproductProfile H (c l) q (fun _ : Fin l ↦ F) z)
    (hR : Measurable R)
    (hRslice : ∀ᵐ a ∂μ[t₀],
      let u := fun ξ : Space ↦ (Wsrc (a, ξ) * d4 (H a) (japaneseBracket ξ)) • R (a, ξ)
      MemLp u 2 volume ∧ lpNorm u 2 volume ≤ D_R * Real.exp (f₀ a) * H a ^ 180)
    (hc : ∀ l ∈ Finset.Icc 2 p, Measurable (uncurry (c l)))
    (hcInt : ∀ l ∈ Finset.Icc 2 p, ∀ᵐ a ∂μ[t₀], Integrable (c l a))
    (hRreal : R =ᵐ[sourceTailMeasure t₀] fun z ↦ 𝓕 (fun x ↦ (residual z.1 x : ℂ)) z.2)
    (hcreal : ∀ l ∈ Finset.Icc 2 p, uncurry (c l) =ᵐ[sourceTailMeasure t₀]
      fun z ↦ 𝓕 (fun x ↦ (coeff l z.1 x : ℂ)) z.2)
    (hqHermitian : joint_hermitian_ae (sourceTailMeasure a₀) (uncurry (q F)))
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
          (𝓕⁻ (fun ξ ↦ sourceDecode H (sourceFullExponent levels Δ f₀) Wsrc F (z.1, ξ))
            z.2).re) * φ z)
    {M : ℝ} {U G : ℝ → FourierL2}
    (hu : Measurable (uncurry (q F))) (hv : Measurable (uncurry qHat'))
    (hUrep : ∀ᵐ a ∂μ[a₀], U a =ᵐ[volume] fun ξ ↦
      (fieldTimeWeight h δ a * fourierSobolevWeight ξ) • q F a ξ)
    (hGrep : ∀ᵐ a ∂μ[a₀], G a =ᵐ[volume] fun ξ ↦
      (fieldTimeWeight h δ a * fourierSobolevWeight ξ) •
        (qHat' a ξ + (80 * δ) • q F a ξ))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a₀ →
      (∫ a, deriv φ a • U a) = -(∫ a, φ a • G a))
    (hqSobolev : ∀ (n : ℕ) (J : Set ℝ), J ⊆ Ioi a₀ → IsCompact J →
      MemLp (fun z : ST ↦ japaneseBracket z.2 ^ n • q F z.1 z.2) 2
        ((volume.restrict J).prod volume))
    (hvSobolev : ∀ (n : ℕ) (J : Set ℝ), J ⊆ Ioi a₀ → IsCompact J →
      MemLp (fun z : ST ↦ japaneseBracket z.2 ^ n • qHat' z.1 z.2) 2
        ((volume.restrict J).prod volume))
    (hqWeighted : MemLp (fun z : ST ↦ Wout z.1 z.2 • q F z.1 z.2) 2 (sourceTailMeasure a₀))
    (hvWeighted : MemLp (fun z : ST ↦
      (Wout z.1 z.2 * (japaneseBracket z.2 + (H z.1)⁻¹)⁻¹) • qHat' z.1 z.2)
        2 (sourceTailMeasure a₀))
    (hM : lpNorm (fun z : ST ↦ Wout z.1 z.2 • q F z.1 z.2) 2 (sourceTailMeasure a₀) +
      lpNorm (fun z : ST ↦
        (Wout z.1 z.2 * (japaneseBracket z.2 + (H z.1)⁻¹)⁻¹) • qHat' z.1 z.2)
        2 (sourceTailMeasure a₀) ≤ M) :
    ∃ (u₀ u₁ : Space → ℝ) (T : ℝ) (u : ℝ → Space → ℝ),
      ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
      ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧
      0 < T ∧ IsForwardSolution p u₀ u₁ T u ∧
      (¬ ∃ (S : ℝ) (v : ℝ → Space → ℝ),
        T < S ∧ IsForwardSolution p u₀ u₁ S v ∧
        ∀ t ∈ Ico 0 T, ∀ x, v t x = u t x) ∧
      (∀ L η : ℝ, 0 < η →
        ∃ t ∈ Ico 0 T, T - η < t ∧ ∃ x, L < |u t x|) := by
  have htail : μ[a₀] ≤ μ[t₀] := Measure.restrict_mono_set volume (Ioi_subset_Ioi ha₀)
  have htailProd : sourceTailMeasure a₀ ≤ sourceTailMeasure t₀ :=
    Measure.prod_mono htail le_rfl
  have hRInt : ∀ᵐ a ∂μ[a₀], Integrable (fun ξ ↦ R (a, ξ)) :=
    ae_mono htail
      ((ae_integrable_residual_slice_of_weighted_bound hh hR hΔ hRslice).mono
        fun _ ha ↦ ha.1)
  have hqInt : ∀ᵐ a ∂μ[a₀], Integrable (q F a) := by
    filter_upwards [hUrep] with a ha
    have hweight : 0 < fieldTimeWeight h δ a :=
      mul_pos (Real.exp_pos _) (pow_pos (mul_pos hh (Real.exp_pos _)) _)
    have hscaled : Integrable (fun ξ ↦ fieldTimeWeight h δ a • q F a ξ) :=
      (integrable_fourier_of_ae_weighted (ha.mono fun ξ hξ ↦ by
        rw [hξ]
        simp only [smul_smul, mul_comm])).1
    exact (hscaled.smul (fieldTimeWeight h δ a)⁻¹).congr
      (.of_forall fun ξ ↦ by
        simp only [Pi.smul_apply, smul_smul, inv_mul_cancel₀ hweight.ne', one_smul])
  have hRs : ∀ᵐ a ∂μ[a₀], hermitian_ae (fun ξ ↦ R (a, ξ)) :=
    joint_hermitian_ae.ae_slice (ae_mono htailProd
      (joint_hermitian_ae_of_ae_fourier_ofReal hR hRreal))
  have hcs (l : ℕ) (hl : l ∈ Finset.Icc 2 p) : ∀ᵐ a ∂μ[a₀], hermitian_ae (c l a) :=
    joint_hermitian_ae.ae_slice (ae_mono htailProd
      (joint_hermitian_ae_of_ae_fourier_ofReal (hc l hl) (hcreal l hl)))
  have hnonlinear := weak_graph_wave_source_of_sourceDecode_nonproduct_fixedPoint hp hh hEq
    hRInt (fun l hl ↦ ae_mono htail (hcInt l hl)) hqInt hRs hcs hqHermitian.ae_slice
    hRball hcball hlinear
  exact exists_forward_blowup_of_regular_fourier_weak_graph_correction_quadratic hp hr
    hψ hV hB hε hwMin hwMax hgap hw hh hh₁ hδ (ht₀.trans ha₀) hτ hperiod hP hVQuadratic
    hactive hu hv (ae_mono htail hΔ) hUrep hGrep hweak hqSobolev hvSobolev hnonlinear
    hqWeighted hvWeighted hM

end

end NLW
