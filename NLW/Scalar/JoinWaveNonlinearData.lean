module

public import NLW.Acoustic.GraphUncutSource
public import NLW.Scalar.JoinWaveIteration

import NLW.Scalar.WeakRegular
import NLW.Scalar.SliceMeasurable
import NLW.Scalar.SmoothSchedule
import Mathlib.Tactic.Positivity

/-! # Fourier input data of the regular nonproduct fixed point -/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "E[" t "]" => Lp ℂ 2 (sourceTailMeasure t)
local notation "μ[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "λ₀" => japaneseBracket

/-- Fourier inputs to the nonlinear part of the terminal Sobolev iteration.
The two Fourier masses are essentially bounded with exponent zero. -/
structure JoinWaveNonlinearData (p : ℕ) (H : ℝ → ℝ) (a : ℝ)
    (R : ST → ℂ) (c : ℕ → ℝ → Space → ℂ) (q : ℝ → Space → ℂ)
    (CR : ℕ → ℝ) (Cc : ℕ → ℕ → ℝ) : Prop where
  measurable_residual : Measurable R
  measurable_coeff : ∀ l ∈ Finset.Icc 2 p, Measurable (uncurry (c l))
  measurable_field : Measurable (uncurry q)
  residual_moment_constants : ∀ j, 0 ≤ CR j
  coeff_moment_constants : ∀ l ∈ Finset.Icc 2 p, ∀ j, 0 ≤ Cc l j
  residual_moment : ∀ j : ℕ, ∀ᵐ s ∂μ[a],
    MemLp (fun ξ ↦ λ₀ ξ ^ j • R (s, ξ)) 2 volume ∧
      lpNorm (fun ξ ↦ λ₀ ξ ^ j • R (s, ξ)) 2 volume ≤ CR j * H s ^ (-2 - (j : ℝ) / 2)
  coeff_moment : ∀ l ∈ Finset.Icc 2 p, ∀ j : ℕ, ∀ᵐ s ∂μ[a],
    MemLp (fun ξ ↦ λ₀ ξ ^ j • c l s ξ) 2 volume ∧
      lpNorm (fun ξ ↦ λ₀ ξ ^ j • c l s ξ) 2 volume ≤ Cc l j * H s ^ (-2 - (j : ℝ) / 2)
  integrable_coeff : ∀ l ∈ Finset.Icc 2 p, ∀ᵐ s ∂μ[a], Integrable (c l s)
  integrable_field : ∀ᵐ s ∂μ[a], Integrable (q s)
  coeff_mass : ∀ l ∈ Finset.Icc 2 p,
    MemLp (fun s ↦ H s ^ (0 : ℝ) * lpNorm (c l s) 1 volume) ∞ μ[a]
  field_mass : MemLp (fun s ↦ H s ^ (0 : ℝ) * lpNorm (q s) 1 volume) ∞ μ[a]

section Graph

variable {p : ℕ} {h δ C t₀ : ℝ}
  {levels : ℝ → Finset ℕ} {K : ℕ → ℝ} {Δ : ℕ → ℝ → ℝ}

local notation "H" => sourceScheduleScale h δ
local notation "Wout" => (fun s (ξ : Space) ↦
  thresholdWeightOut (levels s) K (fun i ↦ Δ i s) (100 * δ * s) C (H s) (λ₀ ξ) *
    thresholdD4 (H s) (λ₀ ξ))

/-- The weak time derivative of the selected field yields integrable Fourier
slices and an essentially bounded unweighted Fourier mass. This holds for
every encoded source of the selection, including the actual fixed point. -/
theorem GraphRegularSelection.fourier_mass_memLp_top
    (sel : GraphRegularSelection h δ C t₀ levels K Δ)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ht₀ : 0 ≤ t₀)
    (hactive : ∀ i, Measurable (fun s ↦ if i ∈ levels s then Δ i s else 0))
    (hΔ : ∀ᵐ s ∂μ[t₀], ∀ i ∈ levels s, 0 ≤ Δ i s)
    {a : ℝ} (ha : t₀ ≤ a) (F : E[a]) :
    (∀ᵐ s ∂μ[a], Integrable (sel.q a F s)) ∧
      MemLp (fun s ↦ H s ^ (0 : ℝ) * lpNorm (sel.q a F s) 1 volume) ∞ μ[a] := by
  have hμ : μ[a] ≤ μ[t₀] := Measure.restrict_mono_set volume (Ioi_subset_Ioi ha)
  have hq := sel.measurable_q a ha F
  have hdq := sel.measurable_q' a ha F
  obtain ⟨hqWeighted, hdqWeighted⟩ := sel.weighted_memLp ha F
  obtain ⟨hUrep, hGrep, hweak⟩ := sel.scaled_weak_derivative ha F
  let M := lpNorm (fun x : ST ↦ Wout x.1 x.2 • sel.q a F x.1 x.2) 2 (sourceTailMeasure a) +
    lpNorm (fun x : ST ↦ (Wout x.1 x.2 * (λ₀ x.2 + (H x.1)⁻¹)⁻¹) • sel.q' a F x.1 x.2)
      2 (sourceTailMeasure a)
  obtain ⟨hslice, _, _, _, _, hbound, _, _⟩ :=
    field_spatial_and_mixed_norms_of_regular_of_weak_deriv hh hh₁ hδ.le (ht₀.trans ha) hactive
      hq hdq (ae_mono hμ hΔ) hqWeighted hdqWeighted (show M ≤ M from le_rfl) hUrep hGrep hweak
  refine ⟨hslice.mono fun _ hs ↦ hs.1, ?_⟩
  simp only [Real.rpow_zero, one_mul]
  refine memLp_top_of_bound (measurable_lpNorm_slice hq 1).aestronglyMeasurable
    ((h ^ 20)⁻¹ * ((1 + fourierSobolevConstant * (2 + 80 * δ)) * M)) ?_
  filter_upwards [hbound, ae_restrict_mem measurableSet_Ioi] with s hsbound hs
  have hWpos : 0 < fieldTimeWeight h δ s :=
    mul_pos (Real.exp_pos _) (pow_pos (mul_pos hh (Real.exp_pos _)) _)
  have hWinv : (fieldTimeWeight h δ s)⁻¹ ≤ (h ^ 20)⁻¹ := by
    rw [fieldTimeWeight_inv_eq]
    apply mul_le_of_le_one_right (inv_nonneg.mpr (pow_nonneg hh.le _))
    have hs₀ : 0 ≤ s := (ht₀.trans ha).trans hs.le
    exact Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (mul_nonneg (by norm_num) hδ.le) hs₀))
  rw [Real.norm_of_nonneg lpNorm_nonneg]
  calc
    _ = (fieldTimeWeight h δ s)⁻¹ * (fieldTimeWeight h δ s * lpNorm (sel.q a F s) 1 volume) := by
      rw [← mul_assoc, inv_mul_cancel₀ hWpos.ne', one_mul]
    _ ≤ (h ^ 20)⁻¹ * ((1 + fourierSobolevConstant * (2 + 80 * δ)) * M) :=
      mul_le_mul hWinv hsbound (mul_nonneg hWpos.le lpNorm_nonneg)
        (inv_nonneg.mpr (pow_nonneg hh.le _))

/-- The physical residual and polynomial source packet constructed from uncut
jets supplies all its moments on every later tail. Together with the weak
regular selection, this gives every Fourier input to the iteration. -/
theorem RegularGraphSourceData.joinWaveNonlinearData
    {graph : RegularGraphTrial h δ t₀}
    (src : RegularGraphSourceData p h δ C t₀ levels K Δ graph)
    (sel : GraphRegularSelection h δ C t₀ levels K Δ)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ht₀ : 0 ≤ t₀)
    (hactive : ∀ i, Measurable (fun s ↦ if i ∈ levels s then Δ i s else 0))
    (hΔ : ∀ᵐ s ∂μ[t₀], ∀ i ∈ levels s, 0 ≤ Δ i s)
    {a : ℝ} (ha : t₀ ≤ a) (F : E[a]) :
    JoinWaveNonlinearData p H a src.R src.c (sel.q a F) src.CR src.Cc := by
  have hμ : μ[a] ≤ μ[t₀] := Measure.restrict_mono_set volume (Ioi_subset_Ioi ha)
  obtain ⟨hqi, hqm⟩ := sel.fourier_mass_memLp_top hh hh₁ hδ ht₀ hactive hΔ ha F
  refine ⟨src.measurable_residual, src.measurable_coeff, sel.measurable_q a ha F,
    src.residual_moment_constants, src.coeff_moment_constants,
    fun j ↦ ae_mono hμ (src.residual_moment j),
    fun l hl j ↦ ae_mono hμ (src.coeff_moment l hl j),
    fun l hl ↦ ae_mono hμ ((src.coeff_slice l hl).mono fun _ hs ↦ hs.1),
    hqi, ?_, hqm⟩
  intro l hl
  simp only [Real.rpow_zero, one_mul]
  refine memLp_top_of_bound (measurable_lpNorm_slice (src.measurable_coeff l hl) 1).aestronglyMeasurable
    src.D ?_
  filter_upwards [ae_mono hμ (src.coeff_slice l hl)] with s hs
  simpa only [Real.norm_of_nonneg lpNorm_nonneg] using hs.2.2.1

end Graph

/-- The actual contracted source for the smooth schedule supplies the nonlinear
identity and Fourier inputs of the terminal Sobolev iteration. The base
exponent and plus weight are those of the join at (100\delta). -/
theorem exists_late_joinWave_nonproduct_fixedPoint_of_regular_graph
    {p : ℕ} {h δ C t₀ : ℝ} {K A t : ℕ → ℝ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ht₀ : 0 ≤ t₀)
    (hC : 1 ≤ C) (hK : ∀ i, 0 ≤ K i)
    (hgap : ∀ i, 10 ^ 5 * (p : ℝ) * C ^ 4 * K i < K (i + 1))
    (ht : ∀ i, 0 < t i)
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (graph : RegularGraphTrial h δ t₀) :
    let H := sourceScheduleScale h δ
    let levels := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB
    let Δ := smoothStageIncrement A t δ
    let plus := sourcePlusWeight levels K Δ (fun s ↦ 100 * δ * s) H C
    let expo := smoothLevelLimit (100 * δ) (δ / 32) A t
    (∀ᵐ s ∂μ[t₀], ∀ i ∈ levels s, 0 ≤ Δ i s ∧ Δ i s ≤ (δ / 32) * s) →
    (∀ᵐ s ∂μ[t₀], ∀ i ∈ levels s, K i ≤ Real.log (H s)⁻¹ ^ (1 / 16 : ℝ)) →
    ∀ (src : RegularGraphSourceData p h δ C t₀ levels K Δ graph)
      (sel : GraphRegularSelection h δ C t₀ levels K Δ),
    Measurable plus ∧ ∃ aStar ≥ t₀, ∀ a ≥ aStar,
      1 ≤ Real.log (H a)⁻¹ ∧ (↑(p + 1) : ℝ) * H a ^ 2 ≤ 1 ∧
      (∀ᵐ x ∂sourceTailMeasure a, 0 < H x.1 ∧ H x.1 < 1 ∧ 0 < plus x) ∧
      (∀ᵐ x ∂sourceTailMeasure a, 1 ≤ sourceTimeWeight H x.1 * plus x) ∧
      ∃ F : E[a], ‖F‖ ≤ 1 ∧ F ∈ jointHermitianSubspace μ[a] ∧
        (∀ᵐ x ∂sourceTailMeasure a, sourceDecode H expo plus F x =
          src.R x - ∑ l ∈ Finset.Icc 2 p,
            nonproductProfile H (src.c l) (sel.q a) (fun _ : Fin l ↦ F) x) ∧
        JoinWaveNonlinearData p H a src.R src.c (sel.q a F) src.CR src.Cc := by
  intro H levels Δ plus expo hΔ hcap src sel
  have hactive := measurable_smoothStageIncrement_active ht hB δ
  have hH : Measurable H := by
    change Measurable (fun s : ℝ ↦ h * Real.exp (-δ * s))
    fun_prop
  have hplus : Measurable plus :=
    measurable_thresholdWeightPlus_schedule_of_finite_levels levels K C hactive (by fun_prop) hH
  obtain ⟨T, hT₀, hfixed⟩ := exists_late_real_source_fixedPoint_of_regular_selection
    src.c src.R sel.q sel.q' sel.Q sel.P sel.P' hh hh₁ hδ ht₀ hC
    src.coeff_bound_nonneg src.residual_bound_nonneg hK hgap hactive hΔ hcap
    src.measurable_residual src.residual_slice src.measurable_coeff src.coeff_slice
    src.real_residual src.real_coeff sel.measurable_q sel.measurable_q' sel.weighted_rep
    sel.conj_reflection sel.regular_bound sel.locallyIntegrable_field sel.locallyIntegrable_derivative
    sel.field_rep sel.derivative_rep sel.weak_derivative
  obtain ⟨S, hS⟩ := eventually_atTop.mp (eventually_sourceScheduleScale_small_and_log_ge_one p hh hδ)
  refine ⟨hplus, max T S, hT₀.trans (le_max_left _ _), fun a ha ↦ ?_⟩
  have haT := (le_max_left T S).trans ha
  have haS := (le_max_right T S).trans ha
  have ha₀ := hT₀.trans haT
  have hμ : μ[a] ≤ μ[t₀] := Measure.restrict_mono_set volume (Ioi_subset_Ioi ha₀)
  have hΔ₀ : ∀ᵐ s ∂μ[t₀], ∀ i ∈ levels s, 0 ≤ Δ i s :=
    hΔ.mono fun _ hs i hi ↦ (hs i hi).1
  have hfst : QuasiMeasurePreserving Prod.fst (sourceTailMeasure a) μ[a] :=
    Measure.quasiMeasurePreserving_fst
  have htail : ∀ᵐ x ∂sourceTailMeasure a, x.1 ∈ Ioi a :=
    hfst.ae (ae_restrict_mem measurableSet_Ioi)
  have hpos : ∀ᵐ x ∂sourceTailMeasure a, 0 < H x.1 ∧ H x.1 < 1 ∧ 0 < plus x := by
    filter_upwards [htail] with x hx
    have hhx : 0 < H x.1 := mul_pos hh (Real.exp_pos _)
    have hlog : 0 < Real.log (H x.1)⁻¹ :=
      zero_lt_one.trans_le (hS x.1 (haS.trans hx.le)).2
    rw [Real.log_inv, Left.neg_pos_iff] at hlog
    exact ⟨hhx, (Real.log_neg_iff hhx).mp hlog, Real.exp_pos _⟩
  have hweight : ∀ᵐ x ∂sourceTailMeasure a, 1 ≤ sourceTimeWeight H x.1 * plus x := by
    filter_upwards [htail, hfst.ae (ae_mono hμ hΔ₀)] with x hx hinc
    exact one_le_sourceTimeWeight_mul_sourcePlusWeight x.2 hδ.le
      (ht₀.trans (ha₀.trans hx.le)) (hS x.1 (haS.trans hx.le)).2 hinc
  obtain ⟨F, _, hnorm, hreal, hEq, _⟩ := hfixed a haT
  have hf : sourceFullExponent levels Δ (fun s ↦ 100 * δ * s) = expo :=
    funext (sourceFullExponent_eq_smoothLevelLimit ht hB (100 * δ) δ)
  rw [hf] at hEq
  exact ⟨(hS a haS).2, (hS a haS).1, hpos, hweight, F, hnorm, hreal, hEq,
    src.joinWaveNonlinearData sel hh hh₁ hδ ht₀ hactive hΔ₀ ha₀ F⟩

end NLW
