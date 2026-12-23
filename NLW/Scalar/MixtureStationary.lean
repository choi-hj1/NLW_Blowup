module

public import NLW.Scalar.NormalizedVelocity
public import NLW.Scalar.StationaryParts
import NLW.Scalar.PathDilution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The stationary mollified mixture law

The normalized current and source satisfy weak stationarity under the
probability law with the mixture density. The law is carried by the fixed
support of the auxiliary density, and the mean dilution penalty is the
auxiliary share of the total mass.
-/

public section

namespace NLW

open Function MeasureTheory Metric Set
open scoped ContDiff

variable {n : ℕ} {μ : Measure (Fin n → ℝ)} {η b : (Fin n → ℝ) → ℝ}
  {K : Set (Fin n → ℝ)} {r τ : ℝ}

/-- Lebesgue measure weighted by the normalized mollified mixture density. -/
@[expose] noncomputable def mollifiedMixtureMeasure (μ : Measure (Fin n → ℝ))
    (η b : (Fin n → ℝ) → ℝ) (τ : ℝ) : Measure (Fin n → ℝ) :=
  volume.withDensity (ENNReal.ofReal ∘ mollifiedMixtureDensity μ η b τ)

/-- The mixture law is a probability measure for unit-mass input and densities. -/
theorem isProbabilityMeasure_mollifiedMixtureMeasure [IsProbabilityMeasure μ]
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hη₀ : ∀ x, 0 ≤ η x)
    (hηm : (∫ x, η x) = 1) (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (hb₀ : ∀ x, 0 ≤ b x) (hbm : (∫ x, b x) = 1) (hτ : 0 ≤ τ) :
    IsProbabilityMeasure (mollifiedMixtureMeasure μ η b τ) := by
  have hηi : Integrable η := hη.continuous.integrable_of_hasCompactSupport hηc
  have hbi : Integrable b := hb.continuous.integrable_of_hasCompactSupport hbc
  have hmass : (∫ x, mollifiedMixtureDensity μ η b τ x) = 1 :=
    integral_mollifiedMixtureDensity hηi hbi hηm hbm hτ
  have hi : Integrable (mollifiedMixtureDensity μ η b τ) := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans hmass)
  have hn := mollifiedMixtureDensity_nonneg (μ := μ) hη₀ hb₀ hτ
  refine ⟨?_⟩
  rw [mollifiedMixtureMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp only [Function.comp_apply, ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn),
    hmass, ENNReal.ofReal_one]

/-- If the auxiliary density is positive on the closed thickening carrying the
convolution, its topological support is a fixed compact set carrying the mixture law. -/
theorem compact_concentration_mollifiedMixtureMeasure [IsFiniteMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηr : support η ⊆ ball 0 r) (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (hbpos : ∀ x ∈ cthickening r K, 0 < b x) :
    IsCompact (tsupport b) ∧ ∀ᵐ x ∂mollifiedMixtureMeasure μ η b τ, x ∈ tsupport b := by
  have hρ : tsupport (mollifiedDensity μ η) ⊆ tsupport b :=
    (tsupport_mollifiedDensity_subset_cthickening hμ hηr).trans
      (fun x hx ↦ subset_tsupport b (hbpos x hx).ne')
  have hs : tsupport (mollifiedMixtureDensity μ η b τ) ⊆ tsupport b := by
    apply closure_minimal _ (isClosed_tsupport b)
    intro x hx
    by_contra hxout
    have hρzero := image_eq_zero_of_notMem_tsupport (fun hx' ↦ hxout (hρ hx'))
    have hbzero := image_eq_zero_of_notMem_tsupport hxout
    exact hx (by rw [mollifiedMixtureDensity, hρzero, hbzero, mul_zero, add_zero, zero_div])
  exact ⟨hbc, (ae_mem_tsupport_withDensity
    (contDiff_mollifiedMixtureDensity (μ := μ) (τ := τ) hη hηc hb).continuous).mono
      (fun _ hx ↦ hs hx)⟩

/-- The complement of the original share is integrable under the mixture law
and has exact mean `τ / (1 + τ)`. -/
theorem integral_mollifiedMixtureMeasure_penalty [IsFiniteMeasure μ]
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hη₀ : ∀ x, 0 ≤ η x)
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) (hb₀ : ∀ x, 0 ≤ b x)
    (hbm : (∫ x, b x) = 1) (hτ : 0 ≤ τ) :
    Integrable (fun x ↦ 1 - normalizedMollifiedWeighted μ η b τ (fun _ ↦ (1 : ℝ)) x)
      (mollifiedMixtureMeasure μ η b τ) ∧
    (∫ x, 1 - normalizedMollifiedWeighted μ η b τ (fun _ ↦ (1 : ℝ)) x
      ∂mollifiedMixtureMeasure μ η b τ) = τ / (1 + τ) := by
  have hh := contDiff_mollifiedMixtureDensity (μ := μ) (τ := τ) hη hηc hb
  have hm := ENNReal.continuous_ofReal.measurable.comp hh.continuous.measurable
  have hfin : ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)),
      (ENNReal.ofReal ∘ mollifiedMixtureDensity μ η b τ) x < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hw : (fun x ↦ ((ENNReal.ofReal ∘ mollifiedMixtureDensity μ η b τ) x).toReal •
        (1 - normalizedMollifiedWeighted μ η b τ (fun _ ↦ (1 : ℝ)) x)) =
      fun x ↦ (1 - mollifiedDensity μ η x / (mollifiedDensity μ η x + τ * b x)) *
        (mollifiedDensity μ η x + τ * b x) / (1 + τ) := by
    funext x
    rw [Function.comp_apply, ENNReal.toReal_ofReal (mollifiedMixtureDensity_nonneg hη₀ hb₀ hτ x),
      smul_eq_mul, normalizedMollifiedWeighted_one_apply, mollifiedMixtureDensity,
      div_mul_eq_mul_div₀, mul_comm (mollifiedDensity μ η x + τ * b x)]
  obtain ⟨hi, heq⟩ := integral_path_dilution_complement
    (mollifiedDensity_nonneg (μ := μ) hη₀) hb₀ hτ
    (hb.continuous.integrable_of_hasCompactSupport hbc) hbm
  constructor
  · rw [mollifiedMixtureMeasure, integrable_withDensity_iff_integrable_smul' hm hfin, hw]
    exact hi
  · rw [mollifiedMixtureMeasure, integral_withDensity_eq_integral_toReal_smul hm hfin, hw]
    exact heq

/-- An ambient divergence identity for bounded measurable data yields smooth
normalized fields and weak stationarity under the mixture law for every smooth
ambient test. -/
theorem smooth_stationary_mollifiedMixtureMeasure [IsFiniteMeasure μ]
    {Z : (Fin n → ℝ) → (Fin n → ℝ)} {q : (Fin n → ℝ) → ℝ} {MZ Mq : ℝ}
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηr : support η ⊆ ball 0 r) (hη₀ : ∀ x, 0 ≤ η x)
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) (hb₀ : ∀ x, 0 ≤ b x)
    (hbpos : ∀ x ∈ cthickening r K, 0 < b x) (hτ : 0 < τ) (hK : IsCompact K)
    (hZ : Measurable Z) (hq : Measurable q)
    (hZb : ∀ᵐ y ∂μ, ‖Z y‖ ≤ MZ) (hqb : ∀ᵐ y ∂μ, ‖q y‖ ≤ Mq)
    (hweak : ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ y, fderiv ℝ f y (Z y) + q y * f y ∂μ) = 0) :
    ContDiff ℝ ∞ (normalizedMollifiedWeighted μ η b τ Z) ∧
    ContDiff ℝ ∞ (normalizedMollifiedWeighted μ η b τ q) ∧
    ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ f →
      (∫ x, fderiv ℝ f x (normalizedMollifiedWeighted μ η b τ Z x) +
        normalizedMollifiedWeighted μ η b τ q x * f x ∂mollifiedMixtureMeasure μ η b τ) = 0 := by
  have hZi := (integrable_const MZ).mono' hZ.aestronglyMeasurable hZb
  have hqi := (integrable_const Mq).mono' hq.aestronglyMeasurable hqb
  have hZs := contDiff_normalizedMollifiedWeighted hμ hη hηc hηr hη₀ hb hbpos hτ hZi
  have hqs := contDiff_normalizedMollifiedWeighted hμ hη hηc hηr hη₀ hb hbpos hτ hqi
  refine ⟨hZs, hqs, fun f hf ↦ ?_⟩
  exact integral_stationary_withDensity_of_coordinateDivergence
    (contDiff_mollifiedMixtureDensity hη hηc hb)
    (hasCompactSupport_mollifiedMixtureDensity hK hμ hηr hbc)
    (mollifiedMixtureDensity_nonneg hη₀ hb₀ hτ.le) hZs hqs
    (coordinateDivergence_normalizedMollifiedWeighted hμ hη hηc hηr hη₀ hbpos hτ
      hZi hqi hweak) f hf

end NLW
