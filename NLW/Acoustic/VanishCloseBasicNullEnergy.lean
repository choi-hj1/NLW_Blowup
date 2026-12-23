module

public import NLW.Acoustic.VanishCloseBasicNullNorms

import NLW.Acoustic.VanishCloseRowsEvolution
import NLW.Scalar.AdjointCarrierCycles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The large-shift norm of the cut test

Lemma 8.8. The symbol of the cutoff has size `ε ‖H ξ‖`, so the inverse scale is absorbed by one
derivative: the inverse-scale norm of the cut test is at most `ε` times the gradient norm of the
test. The other parts of the large-shift norm are bounded by the gradient norm and the truncated
velocity norm.

* `BasicNullPair.inverseScaleNorm_le`, `lowNorm_le`: the inverse-scale norms are small.
* `BasicNullPair.largeNorm_le`: the large-shift norm is bounded.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ContDiff

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Fo" => scalarSpatialFourier
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))

namespace BasicNullPair

variable {m : Space → ℂ} {ε h δ : ℝ} {v v' : CT → ℂ}

/-- The gradient norm and the truncated velocity norm of the test. -/
@[expose] def _root_.NLW.basicNullEnergy (h δ : ℝ) (v : CT → ℂ) : ℝ :=
  adjointBracketNorm v + adjointTruncatedTimeNorm (carrierScale h δ) v

private theorem measurable_bracket : Measurable fun p : ST ↦ scalarBracketFrequency p.2 := by
  unfold scalarBracketFrequency
  fun_prop

/-- A field dominated by a multiple of the density. -/
private theorem scalarL2Norm_le_energy (S : BasicNullPair m ε h δ v v') {f : ST → ℂ} (hf : Measurable f) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ p, ‖f p‖ ≤ C * basicNullDensity (carrierScale h δ) v p) :
    scalarL2Norm f ≤ C * basicNullEnergy h δ v := by
  have hHc : Continuous (carrierScale h δ) := by unfold carrierScale; fun_prop
  obtain ⟨hQ₂, hQn⟩ := memLp_basicNullDensity hHc (fun s ↦ (S.carrier_pos s).le) S.smooth S.compact
  rw [basicNull_scalarL2Norm_eq hf.aestronglyMeasurable]
  refine (basicNull_lpNorm_le hf.aestronglyMeasurable (hQ₂.const_mul C) hb).2.trans ?_
  rw [basicNull_lpNorm_const_mul hC]
  exact mul_le_mul_of_nonneg_left hQn hC

private theorem gradient_le_density (S : BasicNullPair m ε h δ v v') (p : ST) :
    scalarBracketFrequency p.2 * ‖Fo v p‖ ≤ basicNullDensity (carrierScale h δ) v p := by
  have h₁ := S.carrier_pos p.1
  have h₂ := one_le_bracketFrequency p.2
  exact le_add_of_nonneg_right (by positivity)

private theorem inverse_mul_le (S : BasicNullPair m ε h δ v v') (p : ST) :
    (carrierScale h δ p.1)⁻¹ * ‖Fo v' p‖ ≤ ε * basicNullDensity (carrierScale h δ) v p := by
  have hH := S.carrier_pos p.1
  have hε := S.const_nonneg
  rw [show Fo v' p = _ from S.fourier p.1 p.2, norm_mul, inv_mul_le_iff₀ hH]
  have h₁ := S.symbol.small (carrierScale h δ p.1 • p.2)
  rw [norm_smul, Real.norm_of_nonneg hH.le] at h₁
  calc _ ≤ ε * (carrierScale h δ p.1 * ‖p.2‖) * ‖Fo v p‖ := mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
    _ ≤ ε * (carrierScale h δ p.1 * scalarBracketFrequency p.2) * ‖Fo v p‖ := by
      have := norm_le_bracketFrequency p.2
      gcongr
    _ = carrierScale h δ p.1 * (ε * (scalarBracketFrequency p.2 * ‖Fo v p‖)) := by ring
    _ ≤ _ := by
      have := S.gradient_le_density p
      gcongr

/-- The inverse-scale norm of the cut test is small. -/
theorem inverseScaleNorm_le (S : BasicNullPair m ε h δ v v') :
    adjointInverseScaleNorm (carrierScale h δ) v' ≤ ε * basicNullEnergy h δ v := by
  have hH (s : ℝ) := S.carrier_pos s
  have hHc : Continuous fun x : CT ↦ (carrierScale h δ x.1)⁻¹ :=
    (by unfold carrierScale; fun_prop : Continuous fun x : CT ↦ carrierScale h δ x.1).inv₀ fun x ↦ (hH _).ne'
  let f (x : CT) : ℂ := (carrierScale h δ x.1)⁻¹ • v' x
  obtain ⟨hm, -, -, hn⟩ := memLp_scalarSpatialFourier_of_continuous (u := f) (hHc.smul S.smooth'.continuous)
    (S.compact'.mono fun x hx hz ↦ hx (by simp only [f, hz, smul_zero]))
  have he : adjointInverseScaleNorm (carrierScale h δ) v' = scalarL2Norm (Fo f) := by
    rw [basicNull_scalarL2Norm_eq hm.aestronglyMeasurable, hn]
    rfl
  rw [he]
  refine S.scalarL2Norm_le_energy hm S.const_nonneg fun p ↦ ?_
  rw [show Fo f p = (carrierScale h δ p.1)⁻¹ • Fo v' p from
    scalarSpatialFourier_time_smul (fun t ↦ (carrierScale h δ t)⁻¹) v' p, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (hH _).le)]
  exact S.inverse_mul_le p

/-- The low inverse-scale norm of the cut test is small. -/
theorem lowNorm_le (S : BasicNullPair m ε h δ v v') :
    adjointLowNorm (carrierScale h δ) v' ≤ ε * basicNullEnergy h δ v := by
  have hH (s : ℝ) := S.carrier_pos s
  have hHm : Measurable fun p : ST ↦ carrierScale h δ p.1 := by unfold carrierScale; fun_prop
  obtain ⟨hm, -, -, -⟩ := memLp_scalarSpatialFourier_of_continuous S.smooth'.continuous S.compact'
  refine S.scalarL2Norm_le_energy (f := fun p : ST ↦ (if carrierScale h δ p.1 * scalarBracketFrequency p.2 ≤ 2
    then (carrierScale h δ p.1)⁻¹ else 0) • Fo v' p) ?_ S.const_nonneg fun p ↦ ?_
  · exact (Measurable.ite (measurableSet_le (hHm.mul measurable_bracket) measurable_const) hHm.inv
      measurable_const).smul hm
  · refine le_trans ?_ (S.inverse_mul_le p)
    have := hH p.1
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    split_ifs
    · rw [Real.norm_of_nonneg (by positivity)]
    · rw [norm_zero]
      positivity

/-- The gradient norm of the cut test. -/
theorem bracketNorm_le (S : BasicNullPair m ε h δ v v') :
    adjointBracketNorm v' ≤ 2 * basicNullEnergy h δ v := by
  obtain ⟨hm, -, -, -⟩ := memLp_scalarSpatialFourier_of_continuous S.smooth'.continuous S.compact'
  refine S.scalarL2Norm_le_energy (f := fun p : ST ↦ scalarBracketFrequency p.2 • Fo v' p)
    (measurable_bracket.smul hm) zero_le_two fun p ↦ ?_
  have hJ := one_le_bracketFrequency p.2
  rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hJ), show Fo v' p = _ from S.fourier p.1 p.2, norm_mul]
  calc _ ≤ scalarBracketFrequency p.2 * (2 * ‖Fo v p‖) := by
        have := S.symbol.bound (carrierScale h δ p.1 • p.2)
        gcongr
    _ = 2 * (scalarBracketFrequency p.2 * ‖Fo v p‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (S.gradient_le_density p) zero_le_two

/-- The symbol against the truncated weight. -/
theorem norm_symbol_le (S : BasicNullPair m ε h δ v v') (p : ST) :
    ‖m (carrierScale h δ p.1 • p.2)‖ ≤ (2 + ε) * min 1 (carrierScale h δ p.1 * scalarBracketFrequency p.2) := by
  have hH := S.carrier_pos p.1
  have hε := S.const_nonneg
  have hJ := one_le_bracketFrequency p.2
  have h₁ := S.symbol.bound (carrierScale h δ p.1 • p.2)
  have h₂ := S.symbol.small (carrierScale h δ p.1 • p.2)
  rw [norm_smul, Real.norm_of_nonneg hH.le] at h₂
  rcases le_total 1 (carrierScale h δ p.1 * scalarBracketFrequency p.2) with hl | hl
  · rw [min_eq_left hl]
    linarith only [h₁, hε]
  · rw [min_eq_right hl]
    refine h₂.trans ?_
    have h₃ := mul_le_mul_of_nonneg_left (norm_le_bracketFrequency p.2) hH.le
    have h₄ : 0 ≤ carrierScale h δ p.1 * scalarBracketFrequency p.2 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left h₃ hε, h₄]

/-- The time derivative of the cut test. -/
theorem scalarL2Norm_time_le (S : BasicNullPair m ε h δ v v') :
    scalarL2Norm (scalarTimeDeriv v') ≤ (2 + ε + δ * ε) * basicNullEnergy h δ v := by
  have hδ := S.damping
  have hε := S.const_nonneg
  obtain ⟨hm, -, -, hn⟩ := memLp_scalarSpatialFourier_of_continuous (basicNull_smooth_time S.smooth').continuous
    (basicNull_compact_time S.compact')
  rw [← hn, ← basicNull_scalarL2Norm_eq hm.aestronglyMeasurable]
  refine S.scalarL2Norm_le_energy hm (by positivity) fun p ↦ ?_
  have hH := S.carrier_pos p.1
  have hJ := one_le_bracketFrequency p.2
  have h₁ := S.norm_time_sub_le p.1 p.2
  have h₂ : ‖m (carrierScale h δ p.1 • p.2) * Fo (scalarTimeDeriv v) p‖ ≤
      (2 + ε) * (min 1 (carrierScale h δ p.1 * scalarBracketFrequency p.2) * ‖Fo (scalarTimeDeriv v) p‖) := by
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (S.norm_symbol_le p) (norm_nonneg _)
  have h₃ : ‖Fo v p‖ ≤ basicNullDensity (carrierScale h δ) v p :=
    (le_mul_of_one_le_left (norm_nonneg _) hJ).trans (S.gradient_le_density p)
  have h₄ : min 1 (carrierScale h δ p.1 * scalarBracketFrequency p.2) * ‖Fo (scalarTimeDeriv v) p‖ ≤
      basicNullDensity (carrierScale h δ) v p := le_add_of_nonneg_left (by positivity)
  have h₅ : ‖Fo (scalarTimeDeriv v') p‖ ≤ δ * (ε * ‖Fo v p‖) +
      ‖m (carrierScale h δ p.1 • p.2) * Fo (scalarTimeDeriv v) p‖ := by
    have := norm_le_insert' (Fo (scalarTimeDeriv v') p) (m (carrierScale h δ p.1 • p.2) * Fo (scalarTimeDeriv v) p)
    linarith only [this, h₁]
  have h₆ : δ * (ε * ‖Fo v p‖) ≤ δ * (ε * basicNullDensity (carrierScale h δ) v p) := by gcongr
  have h₇ := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 2 + ε)
  linarith only [h₂, h₅, h₆, h₇]

/-- The large-shift norm of the cut test is bounded by the gradient norm and the truncated velocity norm. -/
theorem largeNorm_le (S : BasicNullPair m ε h δ v v') :
    adjointLargeNorm (carrierScale h δ) v' ≤ (4 + 2 * ε + δ * ε) * basicNullEnergy h δ v := by
  have h₁ := S.bracketNorm_le
  have h₂ := S.scalarL2Norm_time_le
  have h₃ := S.inverseScaleNorm_le
  unfold adjointLargeNorm
  linarith only [h₁, h₂, h₃]

end BasicNullPair

end NLW
