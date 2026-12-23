module

public import NLW.Acoustic.GraphSelectedSolution
public import NLW.Scalar.TerminalJoinedIteration

import NLW.Scalar.FourierField
import NLW.Scalar.SliceMeasurable
import NLW.Scalar.WeakRegular

/-! # Forward blowup for the joined terminal selection -/

public section

namespace NLW

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal FourierTransform RealInnerProductSpace

local notation "ST" => ℝ × Space
local notation "FourierL2" => Lp ℂ 2 (volume : Measure Space)
local notation "μ[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "λ₀" => japaneseBracket
local notation "D" => (fun (H : ℝ → ℝ) n b u ↦ scalarTailDecay H λ₀ n b volume u)

/-- The physical cutoff, low-frequency symbol, smoothing error, and time
derivative symbols for one terminal join. The same symbols determine the
projected forcing and the localized field and velocity. -/
structure TerminalGraphCutoff (H : ℝ → ℝ) (b : ℝ) where
  χ : SchwartzMap Space ℂ
  ps : ST → ℝ
  es : ST → ℝ
  dps : ST → ℝ
  des : ST → ℝ
  measurable_ps : Measurable ps
  measurable_es : Measurable es
  measurable_dps : Measurable dps
  measurable_des : Measurable des
  complement_bound : ∃ B : ℝ, ∀ x, ‖1 - ps x‖ ≤ B
  corrected_complement_bound : ∃ B : ℝ, ∀ᵐ x ∂sourceTailMeasure b, ‖1 - ps x - es x‖ ≤ B
  complement_eq_zero : ∀ x, λ₀ x.2 < (H x.1 ^ 4)⁻¹ → 1 - ps x = 0
  error_decay : ∀ N j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂sourceTailMeasure b,
    ‖es x‖ ≤ C * H x.1 ^ (N : ℝ) * (λ₀ x.2 ^ j)⁻¹
  symbol_decay : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
    ‖ps x + es x‖ ≤ C * H x.1 ^ (-(5 * (j : ℝ))) * (λ₀ x.2 ^ j)⁻¹
  time_symbol_decay : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
    ‖dps x + des x‖ ≤ C * H x.1 ^ (-(5 * (j : ℝ))) * (λ₀ x.2 ^ j)⁻¹

/-- A scale-weighted second Fourier moment gives integrable slices and an
essential bound for the Fourier mass with the same scale weight. -/
theorem ae_integrable_and_memLp_top_fourier_mass_of_second_moment
    {μ : Measure ℝ} {H : ℝ → ℝ} (hH : Measurable H) (hHpos : ∀ᵐ a ∂μ, 0 < H a)
    {c : ℝ → Space → ℂ} (hc : Measurable (uncurry c)) {d B : ℝ}
    (hbound : ∀ᵐ a ∂μ, MemLp (fun ξ ↦ λ₀ ξ ^ 2 • c a ξ) 2 volume ∧
      lpNorm (fun ξ ↦ λ₀ ξ ^ 2 • c a ξ) 2 volume ≤ B * H a ^ (-d)) :
    (∀ᵐ a ∂μ, Integrable (c a)) ∧
      MemLp (fun a ↦ H a ^ d * lpNorm (c a) 1 volume) ∞ μ := by
  have hs : ∀ᵐ a ∂μ, Integrable (c a) ∧ H a ^ d * lpNorm (c a) 1 volume ≤ fourierL1Constant * B := by
    filter_upwards [hHpos, hbound] with a ha hca
    obtain ⟨hi, hnorm⟩ := integrable_fourier_of_memLp_japaneseBracket_sq_weighted hca.1
    rw [← lpNorm_one_eq_integral_norm hi.aestronglyMeasurable, Lp.norm_toLp, toReal_eLpNorm] at hnorm
    refine ⟨hi, ?_⟩
    calc
      _ ≤ H a ^ d * (fourierL1Constant * (B * H a ^ (-d))) :=
        mul_le_mul_of_nonneg_left
          (hnorm.trans (mul_le_mul_of_nonneg_left hca.2 fourierL1Constant_nonneg))
          (Real.rpow_nonneg ha.le _)
      _ = fourierL1Constant * B := by
        rw [show H a ^ d * (fourierL1Constant * (B * H a ^ (-d))) =
          (fourierL1Constant * B) * (H a ^ d * H a ^ (-d)) by ring,
          ← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero, mul_one]
  refine ⟨hs.mono fun _ ha ↦ ha.1, memLp_top_of_bound
    ((hH.pow_const d).mul (measurable_lpNorm_slice hc 1)).aestronglyMeasurable
    (fourierL1Constant * B) ?_⟩
  filter_upwards [hHpos, hs] with a ha hca
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ha.le _) lpNorm_nonneg)]
  exact hca.2

section

variable {h δ C : ℝ} {K : ℕ → ℝ} {levels : ℝ → Finset ℕ} {Δ : ℕ → ℝ → ℝ}

local notation "H" => sourceScheduleScale h δ
local notation "f₀" => (fun a : ℝ ↦ 100 * δ * a)
local notation "f" => sourceFullExponent levels Δ f₀
local notation "Wsrc" => sourcePlusWeight levels K Δ f₀ H C
local notation "Wout" => (fun a (ξ : Space) ↦
  thresholdWeightOut (levels a) K (fun i ↦ Δ i a) (f₀ a) C (H a) (λ₀ ξ) *
    thresholdD4 (H a) (λ₀ ξ))

/-- The decoded fixed point of the selected terminal join yields smooth,
compactly supported Cauchy data with finite forward blowup. The terminal
iteration establishes every local spatial Sobolev estimate for the selected
field and velocity. The weighted weak time derivative supplies the uniform
Fourier mass of the field, and the second coefficient moment supplies the
scale-weighted Fourier mass of the coefficients. -/
theorem exists_forward_blowup_of_joined_sourceDecode_nonproduct_fixedPoint
    {p : ℕ} (hp : 1 < p) {a₀ r B ε wMin wMax : ℝ} (hr : 1 < r)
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
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ha₀ : 0 ≤ a₀)
    (hτ : 0 < τ) (hperiod : Periodic P τ) (hP : 0 < P 0)
    (hVQuadratic : ∀ a > a₀, |V (a, 0) - P (1 / (δ * H a))| ≤ CV * H a ^ 2)
    {F F' : Lp ℂ 2 (sourceTailMeasure a₀)} {c : ℕ → ℝ → Space → ℂ} {R : ST → ℂ}
    {q : Lp ℂ 2 (sourceTailMeasure a₀) → ℝ → Space → ℂ} {qHat' : ℝ → Space → ℂ}
    {residual : ℝ → Space → ℝ} {coeff : ℕ → ℝ → Space → ℝ} {D_R : ℝ}
    (hactive : ∀ i, Measurable (fun a ↦ if i ∈ levels a then Δ i a else 0))
    (hΔ : ∀ᵐ a ∂μ[a₀], ∀ i ∈ levels a, 0 ≤ Δ i a)
    (hEq : ∀ᵐ z ∂sourceTailMeasure a₀, sourceDecode H f Wsrc F z =
      R z - ∑ l ∈ Finset.Icc 2 p, nonproductProfile H (c l) q (fun _ : Fin l ↦ F) z)
    (hR : Measurable R)
    (hRslice : ∀ᵐ a ∂μ[a₀],
      let u := fun ξ : Space ↦ (Wsrc (a, ξ) * d4 (H a) (λ₀ ξ)) • R (a, ξ)
      MemLp u 2 volume ∧ lpNorm u 2 volume ≤ D_R * Real.exp (f₀ a) * H a ^ 180)
    (hc : ∀ l ∈ Finset.Icc 2 p, Measurable (uncurry (c l)))
    (hRreal : R =ᵐ[sourceTailMeasure a₀] fun z ↦ 𝓕 (fun x ↦ (residual z.1 x : ℂ)) z.2)
    (hcreal : ∀ l ∈ Finset.Icc 2 p, uncurry (c l) =ᵐ[sourceTailMeasure a₀]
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
            (realSpatialJet qHat') z + (𝓕⁻ (fun ξ ↦ sourceDecode H f Wsrc F (z.1, ξ)) z.2).re) * φ z)
    {U G : ℝ → FourierL2}
    (hu : Measurable (uncurry (q F))) (hv : Measurable (uncurry qHat'))
    (hUrep : ∀ᵐ a ∂μ[a₀], U a =ᵐ[volume] fun ξ ↦
      (fieldTimeWeight h δ a * fourierSobolevWeight ξ) • q F a ξ)
    (hGrep : ∀ᵐ a ∂μ[a₀], G a =ᵐ[volume] fun ξ ↦
      (fieldTimeWeight h δ a * fourierSobolevWeight ξ) •
        (qHat' a ξ + (80 * δ) • q F a ξ))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a₀ →
      (∫ a, deriv φ a • U a) = -(∫ a, φ a • G a))
    (hqWeighted : MemLp (fun z : ST ↦ Wout z.1 z.2 • q F z.1 z.2) 2 (sourceTailMeasure a₀))
    (hvWeighted : MemLp (fun z : ST ↦
      (Wout z.1 z.2 * (λ₀ z.2 + (H z.1)⁻¹)⁻¹) • qHat' z.1 z.2) 2 (sourceTailMeasure a₀))
    {γ : ℝ} {A t : ℕ → ℝ} (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (hsmall : (↑(p + 1) : ℝ) * H a₀ ^ 2 ≤ 1)
    (hweight : ∀ᵐ x ∂sourceTailMeasure a₀, 1 ≤ sourceTimeWeight H x.1 * Wsrc x)
    {CR : ℕ → ℝ} {Cc : ℕ → ℕ → ℝ}
    (hCR : ∀ j, 0 ≤ CR j) (hCc : ∀ l ∈ Finset.Icc 2 p, ∀ j, 0 ≤ Cc l j)
    (hRderiv : ∀ j : ℕ, ∀ᵐ a ∂μ[a₀],
      MemLp (fun ξ ↦ λ₀ ξ ^ j • R (a, ξ)) 2 volume ∧
      lpNorm (fun ξ ↦ λ₀ ξ ^ j • R (a, ξ)) 2 volume ≤ CR j * H a ^ (-2 - (j : ℝ) / 2))
    (hcderiv : ∀ l ∈ Finset.Icc 2 p, ∀ j : ℕ, ∀ᵐ a ∂μ[a₀],
      MemLp (fun ξ ↦ λ₀ ξ ^ j • c l a ξ) 2 volume ∧
      lpNorm (fun ξ ↦ λ₀ ξ ^ j • c l a ξ) 2 volume ≤ Cc l j * H a ^ (-2 - (j : ℝ) / 2))
    (cutoff : TerminalGraphCutoff H a₀) {w dw z dz comm : ST → ℂ} {v : ℝ → Space → ℂ}
    (hwMeas : Measurable w) (hdw : Measurable dw) (hz : Measurable z) (hdz : Measurable dz)
    (hvMeas : Measurable (uncurry v))
    (hw₂ : MemLp w 2 (sourceTailMeasure a₀))
    (hwHigh : D H 0 a₀ ({x : ST | (H x.1 ^ 2)⁻¹ / 2 ≤ λ₀ x.2}.indicator w))
    (hdwNeg : ∀ J : Set ℝ, J ⊆ Ioi a₀ → IsCompact J →
      MemLp (fun x : ST ↦ (λ₀ x.2)⁻¹ • dw x) 2 ((volume.restrict J).prod volume))
    (hz₄ : MemLp (fun x ↦ (backwardWaveWeight h δ γ A t 0 x.1 * d4 (H x.1) (λ₀ x.2)) • z x)
      2 (sourceTailMeasure a₀))
    (hdz₃ : MemLp (fun x ↦ (backwardWaveWeight h δ γ A t 0 x.1 *
      (d4 (H x.1) (λ₀ x.2) * (λ₀ x.2)⁻¹)) • dz x) 2 (sourceTailMeasure a₀))
    (hvMoment : ∀ n : ℕ, ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ᵐ a ∂μ[a₀],
      Integrable (fun η ↦ λ₀ η ^ n * ‖v a η‖) ∧
      (∫ η, λ₀ η ^ n * ‖v a η‖) ≤ C * H a ^ (-L))
    (hcomm : ∀ n : ℕ, 4 ≤ n → D H n a₀ comm)
    (hcorrected : ∀ᵐ x ∂sourceTailMeasure a₀, sourceDecode H f Wsrc F' x =
      sourceDecode H f Wsrc F x - comm x - complexConvolution (v x.1) (fun ξ ↦ z (x.1, ξ)) x.2)
    (hgain : ∀ n : ℕ, 4 ≤ n →
      D H n a₀ (fun x ↦ (1 - cutoff.ps x - cutoff.es x) • sourceDecode H f Wsrc F' x) →
      D H (n + 1) a₀ z ∧ D H n a₀ dz)
    (hqrep : ∀ᵐ x ∂sourceTailMeasure a₀, q F x.1 x.2 =
      scalarLocalizedMultiplier cutoff.χ (fun y ↦ cutoff.ps y + cutoff.es y) w x.1 x.2 +
        scalarSpatialCutoffFourier cutoff.χ z x.1 x.2)
    (hq'rep : ∀ᵐ x ∂sourceTailMeasure a₀, qHat' x.1 x.2 =
      (scalarLocalizedMultiplier cutoff.χ (fun y ↦ cutoff.ps y + cutoff.es y) dw x.1 x.2 +
        scalarLocalizedMultiplier cutoff.χ (fun y ↦ cutoff.dps y + cutoff.des y) w x.1 x.2) +
        scalarSpatialCutoffFourier cutoff.χ dz x.1 x.2) :
    ∃ (u₀ u₁ : Space → ℝ) (T : ℝ) (u : ℝ → Space → ℝ),
      ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
      ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧
      0 < T ∧ IsForwardSolution p u₀ u₁ T u ∧
      (¬ ∃ (S : ℝ) (v : ℝ → Space → ℝ),
        T < S ∧ IsForwardSolution p u₀ u₁ S v ∧
        ∀ t ∈ Ico 0 T, ∀ x, v t x = u t x) ∧
      (∀ L η : ℝ, 0 < η →
        ∃ t ∈ Ico 0 T, T - η < t ∧ ∃ x, L < |u t x|) := by
  have hH : Measurable H := by unfold sourceScheduleScale; fun_prop
  have hHpos (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hf₀ : Measurable f₀ := by fun_prop
  have hf : Measurable f := measurable_sourceFullExponent levels hactive hf₀
  have hW : Measurable Wsrc :=
    measurable_thresholdWeightPlus_schedule_of_finite_levels levels K C hactive hf₀ hH
  have hHlt : H a₀ < 1 := by
    by_contra! ha
    have hpCast : 1 < (↑(p + 1) : ℝ) := by exact_mod_cast (show 1 < p + 1 by omega)
    have hsq : 1 ≤ H a₀ ^ 2 := one_le_pow₀ ha
    exact (not_lt_of_ge hsmall) (hpCast.trans_le (le_mul_of_one_le_right (by positivity) hsq))
  have hlog : 0 < Real.log (H a₀)⁻¹ := Real.log_pos ((one_lt_inv₀ (hHpos a₀)).2 hHlt)
  have htime : ∀ᵐ a ∂μ[a₀], a ∈ Ioi a₀ := ae_restrict_mem measurableSet_Ioi
  have hpos : ∀ᵐ x ∂sourceTailMeasure a₀, 0 < H x.1 ∧ H x.1 < 1 ∧ 0 < Wsrc x := by
    have hfst : QuasiMeasurePreserving Prod.fst (sourceTailMeasure a₀) μ[a₀] :=
      Measure.quasiMeasurePreserving_fst
    filter_upwards [hfst.ae htime] with x hx
    have ha : a₀ < x.1 := hx
    have hdec : H x.1 < H a₀ :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith only [mul_lt_mul_of_pos_left ha hδ])) hh
    exact ⟨hHpos x.1, hdec.trans hHlt, Real.exp_pos _⟩
  let M := lpNorm (fun x : ST ↦ Wout x.1 x.2 • q F x.1 x.2) 2 (sourceTailMeasure a₀) +
    lpNorm (fun x : ST ↦ (Wout x.1 x.2 * (λ₀ x.2 + (H x.1)⁻¹)⁻¹) • qHat' x.1 x.2)
      2 (sourceTailMeasure a₀)
  have hM : M ≤ M := le_rfl
  obtain ⟨hqSlice, _, _, _, _, hqBound, _, _⟩ :=
    field_spatial_and_mixed_norms_of_regular_of_weak_deriv
      hh hh₁ hδ.le ha₀ hactive hu hv hΔ hqWeighted hvWeighted hM hUrep hGrep hweak
  have hqi := hqSlice.mono fun _ ha ↦ ha.1
  have hqm : MemLp (fun a ↦ H a ^ (0 : ℝ) * lpNorm (q F a) 1 volume) ∞ μ[a₀] := by
    simp only [Real.rpow_zero, one_mul]
    refine memLp_top_of_bound (measurable_lpNorm_slice hu 1).aestronglyMeasurable
      ((h ^ 20)⁻¹ * ((1 + fourierSobolevConstant * (2 + 80 * δ)) * M)) ?_
    filter_upwards [hqBound, htime] with a hqa ha
    have hApos : 0 < fieldTimeWeight h δ a :=
      mul_pos (Real.exp_pos _) (pow_pos (hHpos a) _)
    have hAinv : (fieldTimeWeight h δ a)⁻¹ ≤ (h ^ 20)⁻¹ := by
      rw [fieldTimeWeight_inv_eq]
      apply mul_le_of_le_one_right (inv_nonneg.mpr (pow_nonneg hh.le _))
      exact Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg (mul_nonneg (by norm_num) hδ.le) (ha₀.trans ha.le)))
    rw [Real.norm_of_nonneg lpNorm_nonneg]
    calc
      _ = (fieldTimeWeight h δ a)⁻¹ * (fieldTimeWeight h δ a * lpNorm (q F a) 1 volume) := by
        rw [← mul_assoc, inv_mul_cancel₀ hApos.ne', one_mul]
      _ ≤ (h ^ 20)⁻¹ * ((1 + fourierSobolevConstant * (2 + 80 * δ)) * M) :=
        mul_le_mul hAinv hqa (mul_nonneg hApos.le lpNorm_nonneg)
          (inv_nonneg.mpr (pow_nonneg hh.le _))
  have hcs (l : ℕ) (hl : l ∈ Finset.Icc 2 p) :=
    ae_integrable_and_memLp_top_fourier_mass_of_second_moment hH (.of_forall hHpos) (hc l hl)
      (d := 3) (B := Cc l 2) (by
        have he : (-2 - ((2 : ℕ) : ℝ) / 2) = -(3 : ℝ) := by norm_num
        simpa only [he] using hcderiv l hl 2)
  have hci (l : ℕ) (hl : l ∈ Finset.Icc 2 p) := (hcs l hl).1
  have hcm (l : ℕ) (hl : l ∈ Finset.Icc 2 p) := (hcs l hl).2
  obtain ⟨B₀, hB₀⟩ := cutoff.complement_bound
  obtain ⟨B₁, hB₁⟩ := cutoff.corrected_complement_bound
  obtain ⟨hqSobolev, hvSobolev⟩ :=
    scalar_terminal_graph_sobolev_of_nonproduct_fixedPoint
      hh hh₁ hδ ha₀ ht hA hlog hsmall hEq hf hW hpos hweight hR hc hCR hCc hRderiv hcderiv
      hci hu hqi (by norm_num : (0 : ℝ) ≤ 3) (le_refl (0 : ℝ)) hcm hqm
      cutoff.measurable_ps cutoff.measurable_es cutoff.measurable_dps cutoff.measurable_des
      hB₀ hB₁ cutoff.complement_eq_zero cutoff.error_decay cutoff.symbol_decay cutoff.time_symbol_decay
      cutoff.χ hwMeas hdw hz hdz hvMeas hw₂ hwHigh hdwNeg hz₄ hdz₃ hvMoment hcomm hcorrected hgain
      hqrep hq'rep
  exact exists_forward_blowup_of_selected_sourceDecode_nonproduct_fixedPoint hp hr
    hψ hV hB hε hwMin hwMax hgap hw hh hh₁ hδ ha₀ le_rfl hτ hperiod hP hVQuadratic
    hactive hΔ hEq hR hRslice hc hci hRreal hcreal hqHermitian hRball hcball hlinear
    hu hv hUrep hGrep hweak hqSobolev hvSobolev hqWeighted hvWeighted hM

end

end NLW
