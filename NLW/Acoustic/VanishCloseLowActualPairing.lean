module

public import NLW.Acoustic.VanishCloseLowActualProduct
public import NLW.Acoustic.VanishCloseLowActualRows

import all NLW.Acoustic.VanishCloseLowPreHarmonic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pairings of the forcing with the divided tests

Step 1 of the proof of Lemma 8.11. The divided tests have order `-1`. Their pairing with a forcing
which is small in the norm with weight `⟨ξ⟩⁻¹` and a field bounded in `L²` is small.

* `norm_vanishCloseLowActualPairing_left_le`, `norm_vanishCloseLowActualPairing_right_le`: pairings
  of order `-1`.
* `exists_lowPreDividedAmplitude_le`: the amplitudes of the divided tests.
* `tendsto_vanishCloseLowActualForcing`: the limit for the divided tests.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "ν₀" => highSignedShiftMeasure
local notation "Slot" => WeylPhaseAmbient × Space × Space × ℝ
local notation "Metric₃" => (WeylPhaseAmbient × Space → Space →L[ℝ] Space)
local notation "Le" => VanishCloseLowActualLe

variable {q : ℝ → Space → Space → ℂ} {C a b : ℝ} {u v : FT → ℂ}

private theorem bracket_shift_le (x z : Space) :
    J (x - (1 / 2 : ℝ) • z) ≤ (2 * J z) * J x ∧ J (x + (1 / 2 : ℝ) • z) ≤ (2 * J z) * J x := by
  have h₁ : J ((1 / 2 : ℝ) • z) ≤ J z := by
    refine Real.sqrt_le_sqrt ?_
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    nlinarith only [sq_nonneg ‖z‖]
  have h₂ : J (-((1 / 2 : ℝ) • z)) ≤ J z := by rwa [japaneseBracket_neg]
  have hx := (japaneseBracket_pos x).le
  constructor
  · rw [sub_eq_add_neg]
    exact (japaneseBracket_add_le_mul x _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ two_pos.le) hx)
  · exact (japaneseBracket_add_le_mul x _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ two_pos.le) hx)

private theorem weighted_le (hq : ∀ t z x, ‖q t z x‖ ≤ C * (J x)⁻¹) (hC : 0 ≤ C) {t : ℝ}
    {z x : Space} {w : ℝ} (hw : 0 ≤ w) (hwx : w ≤ (2 * J z) * J x) :
    ‖(w : ℂ) * q t z x‖ ≤ (2 * J z) ^ (8 : ℕ) * C := by
  have hx := japaneseBracket_pos x
  have hz := one_le_japaneseBracket z
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
  calc w * ‖q t z x‖ ≤ ((2 * J z) * J x) * (C * (J x)⁻¹) :=
        mul_le_mul hwx (hq t z x) (norm_nonneg _) (by positivity)
    _ = (2 * J z) ^ 1 * C := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith only [hz]) (by norm_num)) hC

private theorem weight_zero (h : Le 0 v b) : MemLp v 2 MFT ∧ lpNorm v 2 MFT ≤ b := by
  have hv : spatialFourierWeight 0 v = v := by
    funext x
    simp only [spatialFourierWeight, Real.rpow_zero, one_smul]
  exact ⟨hv ▸ h.memLp, hv ▸ h.le⟩

private theorem weight_neg_one (x : FT) :
    (J x.2 : ℂ) * spatialFourierWeight (-1) u x = u x := by
  have hx : (J x.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (japaneseBracket_pos x.2).ne'
  rw [spatialFourierWeight, Real.rpow_neg_one, Complex.real_smul, Complex.ofReal_inv,
    mul_inv_cancel_left₀ hx]

/-- An amplitude of order `-1` pairs a field with weight `⟨ξ⟩⁻¹` on the left with a field in `L²`. -/
theorem norm_vanishCloseLowActualPairing_left_le
    (hqm : Measurable fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2)
    (hq : ∀ t z x, ‖q t z x‖ ≤ C * (J x)⁻¹) (hC : 0 ≤ C) (hu : Le (-1) u a) (hv : Le 0 v b) :
    ‖∫ x, highPhysicalMidpointKernel id q u v x ∂(Measure.prod ν₀ MFT)‖ ≤
      vanishCloseLowActualMoment * C * a * b := by
  have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous
  let Q (t : ℝ) (z x : Space) : ℂ := (J (x - (1 / 2 : ℝ) • z) : ℂ) * q t z x
  have hQm : Measurable fun p : ℝ × Space × Space ↦ Q p.1 p.2.1 p.2.2 :=
    (Complex.measurable_ofReal.comp (hJ.measurable.comp (by fun_prop))).mul hqm
  have he : highPhysicalMidpointKernel id q u v =
      highPhysicalMidpointKernel id Q (spatialFourierWeight (-1) u) v := by
    funext x
    have h₁ : x.2.2 - (1 / 2 : ℝ) • x.1 - (1 / 2 : ℝ) • x.1 = x.2.2 - x.1 := by module
    have h₂ := weight_neg_one (u := u) (x.2.1, x.2.2 - x.1)
    simp only [highPhysicalMidpointKernel, Q, id_eq, h₁]
    rw [← h₂]
    ring
  obtain ⟨hv₁, hv₂⟩ := weight_zero hv
  have hm : Measurable (spatialFourierWeight (-1) u) :=
    ((continuous_japaneseBracket_rpow (-1)).measurable.comp measurable_snd).smul hu.measurable
  have h := norm_integral_high_physical_midpoint_le (σ := ν₀) (τ := (volume : Measure ℝ))
    (s := id) (W := fun z ↦ (2 * J z) ^ (8 : ℕ) * C) (q := Q) measurable_id hQm
    (integrable_lowActual_bracket_pow_eight.mul_const C)
    (fun t z x ↦ weighted_le hq hC (japaneseBracket_pos _).le (bracket_shift_le x z).1)
    hm hv.measurable hu.memLp hv₁
  rw [he]
  refine h.trans ?_
  rw [integral_mul_const]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hu.le
    (mul_nonneg vanishCloseLowActualMoment_nonneg hC)) hv₂ lpNorm_nonneg
      (mul_nonneg (mul_nonneg vanishCloseLowActualMoment_nonneg hC) hu.nonneg)

/-- An amplitude of order `-1` pairs a field in `L²` with a field with weight `⟨ξ⟩⁻¹` on the
right. -/
theorem norm_vanishCloseLowActualPairing_right_le
    (hqm : Measurable fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2)
    (hq : ∀ t z x, ‖q t z x‖ ≤ C * (J x)⁻¹) (hC : 0 ≤ C) (hu : Le 0 u a) (hv : Le (-1) v b) :
    ‖∫ x, highPhysicalMidpointKernel id q u v x ∂(Measure.prod ν₀ MFT)‖ ≤
      vanishCloseLowActualMoment * C * a * b := by
  have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous
  let Q (t : ℝ) (z x : Space) : ℂ := (J (x + (1 / 2 : ℝ) • z) : ℂ) * q t z x
  have hQm : Measurable fun p : ℝ × Space × Space ↦ Q p.1 p.2.1 p.2.2 :=
    (Complex.measurable_ofReal.comp (hJ.measurable.comp (by fun_prop))).mul hqm
  have he : highPhysicalMidpointKernel id q u v =
      highPhysicalMidpointKernel id Q u (spatialFourierWeight (-1) v) := by
    funext x
    have h₁ : x.2.2 - (1 / 2 : ℝ) • x.1 + (1 / 2 : ℝ) • x.1 = x.2.2 := by module
    have h₂ := congrArg conj (weight_neg_one (u := v) x.2)
    rw [map_mul, Complex.conj_ofReal] at h₂
    simp only [highPhysicalMidpointKernel, Q, id_eq, h₁]
    rw [← h₂]
    ring
  obtain ⟨hu₁, hu₂⟩ := weight_zero hu
  have hm : Measurable (spatialFourierWeight (-1) v) :=
    ((continuous_japaneseBracket_rpow (-1)).measurable.comp measurable_snd).smul hv.measurable
  have h := norm_integral_high_physical_midpoint_le (σ := ν₀) (τ := (volume : Measure ℝ))
    (s := id) (W := fun z ↦ (2 * J z) ^ (8 : ℕ) * C) (q := Q) measurable_id hQm
    (integrable_lowActual_bracket_pow_eight.mul_const C)
    (fun t z x ↦ weighted_le hq hC (japaneseBracket_pos _).le (bracket_shift_le x z).2)
    hu.measurable hm hu₁ hv.memLp
  rw [he]
  refine h.trans ?_
  rw [integral_mul_const]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hu₂
    (mul_nonneg vanishCloseLowActualMoment_nonneg hC)) hv.le lpNorm_nonneg
      (mul_nonneg (mul_nonneg vanishCloseLowActualMoment_nonneg hC) hu.nonneg)

private theorem measurable_circle_zpow {θ : ℝ → Circle} (h : Continuous fun a ↦ (θ a : ℂ)) (n : ℤ) :
    Measurable fun x : ℝ × Space × Space ↦ ((θ x.1 ^ n : Circle) : ℂ) := by
  have hθ : Continuous θ := Topology.IsInducing.subtypeVal.continuous_iff.mpr h
  have hw : Continuous fun y : Circle ↦ ((y ^ n : Circle) : ℂ) :=
    continuous_subtypeVal.comp (continuous_zpow n)
  exact hw.measurable.comp (hθ.measurable.comp measurable_fst)

section Divided

variable {outer c δ : ℝ} {B : Metric₃} {phase : ℕ → ℝ → WeylPhaseAmbient} {H : ℕ → ℝ → ℝ}
  {θ : ℕ → ℝ → Circle} {g : Slot → ℂ}

private theorem contDiff_pad (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (lowPrePad g) :=
  hg.comp (by fun_prop)

private theorem measurable_orderTest (ho : 0 < outer) (hc : 0 < c) (hB : ContDiff ℝ ∞ B)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hS : VanishCloseLowScales δ phase H θ) (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    Measurable fun x : ℝ × Space × Space ↦ vanishCloseLowOrderTest (lowPreRadianMetric B)
      (lowPreSpaceCutoff ho) lowPreRadianCutoff (lowPrePad g) (phase k x.1) (H k x.1) x.2.1
        x.2.2 := by
  obtain ⟨hχ, -⟩ := lowPreSpaceCutoff_spec ho
  obtain ⟨hρ, hlo, -⟩ := lowPreRadianCutoff_spec
  have hc' : 0 < (2 * Real.pi)⁻¹ ^ 2 * c := by positivity
  have hEll' (t : ℝ) (y v : Space) := lowPreRadianMetric_lower hEll _ (hS.phase_mem k t) y v
  have h₁ := contDiff_lowPre_orderTest_time (G := lowPrePad g) hc'
    (contDiff_lowPreRadianMetric hB) hχ (contDiff_pad hg) hρ Real.two_pi_pos hlo
    (hS.phase_smooth k) (hS.scale_smooth k) (hS.scale_pos k) hEll'
  have h₂ : Measurable fun x : ℝ × Space × Space ↦ (x.1, x.2.2, x.2.1) :=
    measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst)
  have h₃ := h₁.continuous.measurable.comp h₂
  exact h₃

private theorem measurable_divided (ho : 0 < outer) (hc : 0 < c) (hB : ContDiff ℝ ∞ B)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hS : VanishCloseLowScales δ phase H θ) (hg : ContDiff ℝ ∞ g) (n : ℤ) (k : ℕ) :
    Measurable fun p : ℝ × Space × Space ↦
      lowPreDividedAmplitude ho B phase H θ g n k p.1 p.2.1 p.2.2 := by
  have h := (measurable_circle_zpow (hS.angle_smooth k).continuous n).mul
    (measurable_orderTest ho hc hB hEll hS hg k)
  exact measurable_lowPre_amplitude (S := fun t ξ y ↦ ((θ k t ^ n : Circle) : ℂ) *
    vanishCloseLowOrderTest (lowPreRadianMetric B) (lowPreSpaceCutoff ho) lowPreRadianCutoff
      (lowPrePad g) (phase k t) (H k t) ξ y) h

private theorem exists_divided_le (ho : 0 < outer) (hc : 0 < c) (hB : ContDiff ℝ ∞ B)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hS : VanishCloseLowScales δ phase H θ) (hg : ContDiff ℝ ∞ g) (n : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k t z x,
      ‖lowPreDividedAmplitude ho B phase H θ g n k t z x‖ ≤ C * (J x)⁻¹ := by
  obtain ⟨hχ, hχK⟩ := lowPreSpaceCutoff_spec ho
  obtain ⟨hρ, hlo, hhi⟩ := lowPreRadianCutoff_spec
  have hc' : 0 < (2 * Real.pi)⁻¹ ^ 2 * c := by positivity
  obtain ⟨C, hC, hb⟩ := exists_vanishCloseLowOrderTest_amplitude_bounds isCompact_weylPhaseTorus
    (isCompact_closedBall (0 : Space) (outer + 1)) hc' (lowPreRadianMetric_lower hEll)
    (contDiff_lowPreRadianMetric hB) hχ hχK (contDiff_pad hg) hρ Real.two_pi_pos hlo hhi
  refine ⟨C, hC, fun k t z x ↦ ?_⟩
  obtain ⟨b, h₁, -⟩ := hb (phase k t) (hS.phase_mem k t) (H k t) (hS.scale_pos k t)
  have h₂ := b.norm_le z x
  rw [h₁, Real.rpow_neg_one] at h₂
  rw [lowPreDividedAmplitude, lowPre_amplitude_mul, norm_mul, Circle.norm_coe, one_mul]
  exact h₂

/-- The amplitudes of the divided tests are measurable and of order `-1`, uniformly along the
sequence and in the time. -/
theorem exists_lowPreDividedAmplitude_le (ho : 0 < outer) (hc : 0 < c) (hB : ContDiff ℝ ∞ B)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hS : VanishCloseLowScales δ phase H θ) (hg : ContDiff ℝ ∞ g) (n : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k,
      (Measurable fun p : ℝ × Space × Space ↦
        lowPreDividedAmplitude ho B phase H θ g n k p.1 p.2.1 p.2.2) ∧
      ∀ t z x, ‖lowPreDividedAmplitude ho B phase H θ g n k t z x‖ ≤ C * (J x)⁻¹ := by
  obtain ⟨C, hC, hb⟩ := exists_divided_le ho hc hB hEll hS hg n
  exact ⟨C, hC, fun k ↦ ⟨measurable_divided ho hc hB hEll hS hg n k, hb k⟩⟩

end Divided

/-- Forcings which tend to zero with weight `⟨ξ⟩⁻¹` have vanishing pairings with the divided
tests. -/
theorem tendsto_vanishCloseLowActualForcing {outer c δ C : ℝ} (ho : 0 < outer) (hc : 0 < c)
    {B : Metric₃} (hB : ContDiff ℝ ∞ B)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    {phase : ℕ → ℝ → WeylPhaseAmbient} {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle}
    (hS : VanishCloseLowScales δ phase H θ) {g : Slot → ℂ} (hg : ContDiff ℝ ∞ g) (n : ℤ)
    {y L : ℕ → FT → ℂ} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (hy : ∀ k, Le 0 (y k) C)
    (hL : ∀ k, Le (-1) (L k) (ε k)) :
    Tendsto (fun k ↦ ∫ x, highPhysicalMidpointKernel id
      (lowPreDividedAmplitude ho B phase H θ g n k) (L k) (y k) x ∂(Measure.prod ν₀ MFT))
        atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ∫ x, highPhysicalMidpointKernel id
      (lowPreDividedAmplitude ho B phase H θ g n k) (y k) (L k) x ∂(Measure.prod ν₀ MFT))
        atTop (𝓝 0) := by
  obtain ⟨M, hM, hb⟩ := exists_lowPreDividedAmplitude_le ho hc hB hEll hS hg n
  constructor
  · refine squeeze_zero_norm (fun k ↦ norm_vanishCloseLowActualPairing_left_le (hb k).1 (hb k).2 hM
      (hL k) (hy k)) ?_
    simpa only [mul_zero, zero_mul] using
      (hε.const_mul (vanishCloseLowActualMoment * M)).mul_const C
  · refine squeeze_zero_norm (fun k ↦ norm_vanishCloseLowActualPairing_right_le (hb k).1 (hb k).2 hM
      (hy k) (hL k)) ?_
    simpa only [mul_zero] using hε.const_mul (vanishCloseLowActualMoment * M * C)

end NLW
