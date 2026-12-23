module

public import NLW.Acoustic.GraphWeakClosure
public import NLW.Scalar.SourceSmallField
import NLW.Acoustic.GraphWeakTime

/-! # Closure of the weak graph equation from regular Fourier data -/

public section

namespace NLW

open Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform RealInnerProductSpace

local notation "ST" => ℝ × Space
local notation "FourierL2" => Lp ℂ 2 (volume : Measure Space)
local notation "μ[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)

/-- The reciprocal Fourier time weight in the acoustic graph coordinates. -/
theorem fieldTimeWeight_inv_eq_acousticScale_rpow {h δ a : ℝ} (hh : 0 < h) :
    (fieldTimeWeight h δ a)⁻¹ =
      acousticScale h δ a ^ (-20 : ℝ) * Real.exp (-100 * δ * a) := by
  have hscale : 0 ≤ acousticScale h δ a :=
    mul_nonneg hh.le (Real.exp_pos _).le
  change (Real.exp (100 * δ * a) * acousticScale h δ a ^ (20 : ℕ))⁻¹ = _
  rw [mul_inv_rev, ← Real.exp_neg, Real.rpow_neg hscale, Real.rpow_ofNat]
  simp only [neg_mul]

/-- Regular weighted Fourier estimates and the Hilbert-valued weak time derivative
produce the continuous graph correction and its first weak time equation.
With the weak graph wave equation and the quadratic trial estimate, the local
Sobolev bootstrap gives a solution at power `p` that blows up in finite forward
time from smooth compactly supported initial data. -/
theorem exists_forward_blowup_of_regular_fourier_weak_graph_correction_quadratic
    {p : ℕ} (hp : 1 < p) {a₀ B R ε wMin wMax : ℝ} (hR : 1 < R)
    {ψ V : ST → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi a₀ ×ˢ ball 0 R))
    (hV : ContDiffOn ℝ ∞ V (Ioi a₀ ×ˢ ball 0 R))
    (hB : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R, |ψ z| ≤ B)
    (hε : 0 < ε) (hwMin : 0 < wMin) (hwMax : 0 < wMax)
    (hgap : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R,
      let g := gradient (fun y => ψ (z.1, y)) z.2
      ‖g‖ + ε ≤ 1 - ⟪g, z.2⟫)
    (hw : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R,
      wMin ≤ phaseGraphSlope 1 ψ z ∧ phaseGraphSlope 1 ψ z ≤ wMax)
    {h δ τ CV : ℝ} {P : ℝ → ℝ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ha₀ : 0 ≤ a₀) (hτ : 0 < τ)
    (hperiod : Periodic P τ) (hP : 0 < P 0)
    (hVQuadratic : ∀ a > a₀, |V (a, 0) - P (1 / (δ * acousticScale h δ a))| ≤
      CV * acousticScale h δ a ^ 2)
    {C M : ℝ} {K : ℕ → ℝ} {levels : ℝ → Finset ℕ} {Δ : ℕ → ℝ → ℝ}
    {qHat qHat' : ℝ → Space → ℂ} {F G : ℝ → FourierL2}
    (hactive : ∀ i, Measurable (fun a => if i ∈ levels a then Δ i a else 0))
    (hu : Measurable (uncurry qHat)) (hv : Measurable (uncurry qHat'))
    (hΔ : ∀ᵐ a ∂μ[a₀], ∀ i ∈ levels a, 0 ≤ Δ i a)
    (hFrep : ∀ᵐ a ∂μ[a₀], F a =ᵐ[volume] fun ξ =>
      (fieldTimeWeight h δ a * fourierSobolevWeight ξ) • qHat a ξ)
    (hGrep : ∀ᵐ a ∂μ[a₀], G a =ᵐ[volume] fun ξ =>
      (fieldTimeWeight h δ a * fourierSobolevWeight ξ) •
        (qHat' a ξ + (80 * δ) • qHat a ξ))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a₀ →
      (∫ a, deriv φ a • F a) = -(∫ a, φ a • G a))
    (hU : ∀ (n : ℕ) (J : Set ℝ), J ⊆ Ioi a₀ → IsCompact J →
      MemLp (fun z : ST ↦ japaneseBracket z.2 ^ n • qHat z.1 z.2) 2
        ((volume.restrict J).prod volume))
    (hvSobolev : ∀ (n : ℕ) (J : Set ℝ), J ⊆ Ioi a₀ → IsCompact J →
      MemLp (fun z : ST ↦ japaneseBracket z.2 ^ n • qHat' z.1 z.2) 2
        ((volume.restrict J).prod volume))
    (htV : ∀ φ : ST → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ioi a₀ ×ˢ ball 0 R) →
      (∫ z, realSpatialJet qHat' [] z * spacetimeBasisPartial 0 φ z) =
        -∫ z, spacetimeWaveSource (graphScalarSpatial ψ) (graphScalarMixed ψ)
          (graphScalarSpatialFirst ψ (graphCorrectionWeight p ψ h δ))
          (graphScalarTimeFirst ψ (graphCorrectionWeight p ψ h δ))
          (graphScalarPower p ψ h δ V) (realSpatialJet qHat) (realSpatialJet qHat') z * φ z) :
    let ρ := μ[a₀].prod (volume : Measure Space)
    let W := fun a (ξ : Space) =>
      thresholdWeightOut (levels a) K (fun i => Δ i a) (100 * δ * a) C
        (acousticScale h δ a) (japaneseBracket ξ) *
      thresholdD4 (acousticScale h δ a) (japaneseBracket ξ)
    let w := fun a ξ => W a ξ • qHat a ξ
    let w' := fun a ξ =>
      (W a ξ * (japaneseBracket ξ + (acousticScale h δ a)⁻¹)⁻¹) • qHat' a ξ
    MemLp (uncurry w) 2 ρ → MemLp (uncurry w') 2 ρ →
    lpNorm (uncurry w) 2 ρ + lpNorm (uncurry w') 2 ρ ≤ M →
    ∃ (u₀ u₁ : Space → ℝ) (T : ℝ) (u : ℝ → Space → ℝ),
      ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
      ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧
      0 < T ∧ IsForwardSolution p u₀ u₁ T u ∧
      (¬ ∃ (S : ℝ) (v : ℝ → Space → ℝ),
        T < S ∧ IsForwardSolution p u₀ u₁ S v ∧
        ∀ t ∈ Ico 0 T, ∀ x, v t x = u t x) ∧
      (∀ L η : ℝ, 0 < η →
        ∃ t ∈ Ico 0 T, T - η < t ∧ ∃ x, L < |u t x|) := by
  intro ρ W w w' hwLp hw'Lp hM
  obtain ⟨Q, _, hQ, hQrep, hQbound, _⟩ :=
    exists_continuous_small_field_of_regular_of_weak_deriv (C := C) hh hh₁ hδ ha₀
      hactive hu hv hΔ hwLp hw'Lp hM hFrep hGrep hweak
  let q : ST → ℝ := fun z => (Q z.1 z.2).re
  have hΩ : Ioi a₀ ×ˢ ball (0 : Space) R ⊆ Ioi a₀ ×ˢ univ :=
    fun _ hz => ⟨hz.1, mem_univ _⟩
  have hqTime :=
    hasWeakSpacetimePartialOn_realSpatialJet_time_of_scaled_weak_deriv
      hh hΩ hu hv hFrep hGrep hweak (hU 3) (hvSobolev 3)
  have hq : ContinuousOn q (Ioi a₀ ×ˢ ball 0 R) :=
    (Complex.continuous_re.comp_continuousOn hQ).mono hΩ
  have hqRep : (fun z : ST => (𝓕⁻ (qHat z.1) z.2).re) =ᵐ[
      volume.restrict (Ioi a₀ ×ˢ ball 0 R)] q := by
    have hjet := realSpatialJet_nil_ae_eq hΩ (q := q) (u := qHat)
      (hQrep.mono fun a ha y => congrArg Complex.re (ha.2 y).symm)
    exact hjet.mono fun z hz => (realSpatialJet_nil qHat z).symm.trans hz
  let Cq := (1 + fourierSobolevConstant * (2 + 80 * δ)) * M
  have hqWeighted : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R,
      |q z| ≤ Cq * acousticScale h δ z.1 ^ (-20 : ℝ) * Real.exp (-100 * δ * z.1) := by
    intro z hz
    calc
      |q z| ≤ ‖Q z.1 z.2‖ := Complex.abs_re_le_norm _
      _ ≤ ‖Q z.1‖ := (Q z.1).norm_coe_le_norm z.2
      _ ≤ (fieldTimeWeight h δ z.1)⁻¹ * Cq := hQbound z.1 hz.1
      _ = _ := by rw [fieldTimeWeight_inv_eq_acousticScale_rpow hh, mul_comm _ Cq, ← mul_assoc]
  exact exists_forward_blowup_of_weak_graph_correction_quadratic hp hR hψ hV hB
    hε hwMin hwMax hgap hw hh hδ hτ hperiod hP hVQuadratic hqWeighted
    hu hv hU hvSobolev hqTime.2.2 htV hq hqRep

end NLW
