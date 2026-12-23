module

public import NLW.Scalar.FieldWeight
public import NLW.Scalar.ThresholdSchedule
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Weighted Fourier source norms

The source norm (2.27) adds the high-frequency third-order term to the full-frequency inverse-order
term. The comparison in Section 9.4 uses saturation of the active thresholds on the high-frequency
region.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace NLW

/-- The exponent of the weight with every available level included. -/
@[expose] noncomputable def sourceFullExponent (levels : ℝ → Finset ℕ)
    (Δ : ℕ → ℝ → ℝ) (F₀ : ℝ → ℝ) (a : ℝ) : ℝ :=
  F₀ a + ∑ i ∈ levels a, Δ i a

/-- The scheduled plus weight evaluated at spatial Fourier frequency. -/
@[expose] noncomputable def sourcePlusWeight (levels : ℝ → Finset ℕ)
    (K : ℕ → ℝ) (Δ : ℕ → ℝ → ℝ) (F₀ H : ℝ → ℝ) (C : ℝ) (z : ℝ × Space) : ℝ :=
  thresholdWeightPlus (levels z.1) K (fun i ↦ Δ i z.1) (F₀ z.1) C (H z.1)
    (japaneseBracket z.2)

/-- The high-frequency region, including its threshold. -/
@[expose] noncomputable def sourceHighSet (H : ℝ → ℝ) : Set (ℝ × Space) :=
  {z | ((H z.1) ^ 2)⁻¹ ≤ japaneseBracket z.2}

/-- The source time weight given by the fourth root of the logarithm of the inverse scale. -/
@[expose] noncomputable def sourceTimeWeight (H : ℝ → ℝ) (a : ℝ) : ℝ :=
  Real.log (H a)⁻¹ ^ (1 / 4 : ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The full-frequency weighted profile in the definition of X₀. -/
@[expose] noncomputable def sourceX0Profile (H : ℝ → ℝ) (W : ℝ × Space → ℝ)
    (F : ℝ × Space → E) (z : ℝ × Space) : E :=
  sourceTimeWeight H z.1 • (W z * (japaneseBracket z.2)⁻¹) • F z

/-- The low-frequency projection of the weighted X₀ profile. -/
@[expose] noncomputable def sourceLowProfile (H : ℝ → ℝ) (W : ℝ × Space → ℝ)
    (F : ℝ × Space → E) : ℝ × Space → E :=
  (sourceHighSet H)ᶜ.indicator (sourceX0Profile H W F)

/-- The high-frequency weighted profile in the second term of X. -/
@[expose] noncomputable def sourceHighProfile (H f : ℝ → ℝ)
    (F : ℝ × Space → E) : ℝ × Space → E :=
  (sourceHighSet H).indicator (fun z ↦
    sourceTimeWeight H z.1 • (Real.exp (f z.1) * (H z.1 ^ 20 * japaneseBracket z.2 ^ 3)) • F z)

/-- The comparison profile with the time, plus, and fourth-order weights. -/
@[expose] noncomputable def sourceD4Profile (H : ℝ → ℝ) (W : ℝ × Space → ℝ)
    (F : ℝ × Space → E) (z : ℝ × Space) : E :=
  sourceTimeWeight H z.1 • (W z * d4 (H z.1) (japaneseBracket z.2)) • F z

/-- The full-frequency source seminorm X₀ on its weighted L² domain. -/
@[expose] noncomputable def sourceX0 (μ : Measure (ℝ × Space))
    (H : ℝ → ℝ) (W : ℝ × Space → ℝ) (F : ℝ × Space → E) : ℝ :=
  lpNorm (sourceX0Profile H W F) 2 μ

/-- The low-frequency part of X₀ on its weighted L² domain. -/
@[expose] noncomputable def sourceXLow (μ : Measure (ℝ × Space))
    (H : ℝ → ℝ) (W : ℝ × Space → ℝ) (F : ℝ × Space → E) : ℝ :=
  lpNorm (sourceLowProfile H W F) 2 μ

/-- The high-frequency source seminorm on its weighted L² domain. -/
@[expose] noncomputable def sourceXHigh (μ : Measure (ℝ × Space))
    (H f : ℝ → ℝ) (F : ℝ × Space → E) : ℝ :=
  lpNorm (sourceHighProfile H f F) 2 μ

/-- The source norm (2.27), using the supplied time-frequency measure. -/
@[expose] noncomputable def sourceX (μ : Measure (ℝ × Space))
    (H f : ℝ → ℝ) (W : ℝ × Space → ℝ) (F : ℝ × Space → E) : ℝ :=
  sourceX0 μ H W F + sourceXHigh μ H f F

/-- When every available scaled threshold is reached, the plus weight equals
the exponential of the full exponent, including at equality. -/
theorem thresholdWeightPlus_eq_exp_of_all_le {levels : Finset ℕ} {K Δ : ℕ → ℝ}
    {F₀ C H lam : ℝ} (h : ∀ i ∈ levels, C⁻¹ * K i ≤ H * lam) :
    thresholdWeightPlus levels K Δ F₀ C H lam =
      Real.exp (F₀ + ∑ i ∈ levels, Δ i) := by
  have hlevels : thresholdLevels levels K C⁻¹ (H * lam) = levels := by
    ext i
    exact mem_thresholdLevels.trans ⟨And.left, fun hi ↦ ⟨hi, h i hi⟩⟩
  rw [thresholdWeightPlus, thresholdWeight, hlevels]

/-- The upper bound (9.6) on an active threshold implies that its plus threshold is reached by the
start of the high-frequency region. -/
theorem source_threshold_le_inv_of_le_log_rpow {C H K : ℝ}
    (hC : 1 ≤ C) (hH : 0 < H) (hH₁ : H ≤ 1)
    (hK : K ≤ Real.log H⁻¹ ^ (1 / 16 : ℝ)) : C⁻¹ * K ≤ H⁻¹ := by
  have hInv : 1 ≤ H⁻¹ := (one_le_inv₀ hH).2 hH₁
  have hLog : 0 ≤ Real.log H⁻¹ := Real.log_nonneg hInv
  have hPow : Real.log H⁻¹ ^ (1 / 16 : ℝ) ≤ H⁻¹ := calc
    _ ≤ (H⁻¹ : ℝ) ^ (1 / 16 : ℝ) :=
      Real.rpow_le_rpow hLog (Real.log_le_self (inv_nonneg.mpr hH.le)) (by norm_num)
    _ ≤ (H⁻¹ : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hInv (by norm_num)
    _ = _ := Real.rpow_one _
  calc
    C⁻¹ * K ≤ C⁻¹ * H⁻¹ :=
      mul_le_mul_of_nonneg_left (hK.trans hPow) (inv_nonneg.mpr (zero_le_one.trans hC))
    _ ≤ H⁻¹ := mul_le_of_le_one_left (inv_nonneg.mpr hH.le)
      ((inv_le_one₀ (zero_lt_one.trans_le hC)).2 hC)

private theorem measurable_sourceFrequency :
    Measurable (fun z : ℝ × Space ↦ japaneseBracket z.2) :=
  (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd

/-- The high-frequency cutoff is measurable for a measurable scale. -/
theorem measurableSet_sourceHighSet {H : ℝ → ℝ} (hH : Measurable H) :
    MeasurableSet (sourceHighSet H) :=
  measurableSet_le ((hH.comp measurable_fst).pow_const 2).inv measurable_sourceFrequency

private theorem measurable_sourceTimeWeight {H : ℝ → ℝ} (hH : Measurable H) :
    Measurable (fun z : ℝ × Space ↦ sourceTimeWeight H z.1) :=
  (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 4 : ℝ))).measurable.comp
    (Real.measurable_log.comp (hH.comp measurable_fst).inv)

/-- The full exponent is measurable when the increments extended by zero are measurable. -/
theorem measurable_sourceFullExponent (levels : ℝ → Finset ℕ)
    {Δ : ℕ → ℝ → ℝ} {F₀ : ℝ → ℝ}
    (hΔ : ∀ i, Measurable (fun a ↦ if i ∈ levels a then Δ i a else 0))
    (hF₀ : Measurable F₀) : Measurable (sourceFullExponent levels Δ F₀) := by
  have he : Measurable (fun a ↦ thresholdWeight (levels a) (fun _ ↦ 0)
      (fun i ↦ Δ i a) (F₀ a) 0 0 0) :=
    measurable_thresholdWeight_of_finite_levels levels (fun _ ↦ 0) 0 hΔ hF₀
      measurable_const measurable_const
  have hEq (a : ℝ) : thresholdLevels (levels a) (fun _ ↦ 0) 0 (0 * 0) = levels a := by
    ext i
    simp only [mem_thresholdLevels, mul_zero, le_refl, and_true]
  simp only [thresholdWeight, hEq] at he
  unfold sourceFullExponent
  simpa only [Function.comp_def, Real.log_exp] using
    Real.measurable_log.comp he

/-- The complementary low-frequency projection preserves weighted L² membership. -/
theorem memLp_sourceLowProfile {μ : Measure (ℝ × Space)} {H : ℝ → ℝ}
    {W : ℝ × Space → ℝ} {F : ℝ × Space → E} (hH : Measurable H)
    (hF : MemLp (sourceX0Profile H W F) 2 μ) :
    MemLp (sourceLowProfile H W F) 2 μ :=
  MemLp.indicator (measurableSet_sourceHighSet hH).compl.nullMeasurableSet hF

private theorem norm_smul_smul_mono {a b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (v : E) :
    ‖a • b • v‖ ≤ ‖a • c • v‖ := by
  simp only [norm_smul, Real.norm_of_nonneg hb, Real.norm_of_nonneg (hb.trans hbc)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbc (norm_nonneg v))
    (norm_nonneg a)

/-- The fourth-order comparison multiplier dominates the X₀ multiplier pointwise. -/
theorem norm_sourceX0Profile_le (levels : ℝ → Finset ℕ) (K : ℕ → ℝ)
    (Δ : ℕ → ℝ → ℝ) (F₀ H : ℝ → ℝ) (C : ℝ) (F : ℝ × Space → E) (z : ℝ × Space) :
    ‖sourceX0Profile H (sourcePlusWeight levels K Δ F₀ H C) F z‖ ≤
      ‖sourceD4Profile H (sourcePlusWeight levels K Δ F₀ H C) F z‖ := by
  have hW : 0 ≤ sourcePlusWeight levels K Δ F₀ H C z := (Real.exp_pos _).le
  have hfreq := japaneseBracket_pos z.2
  have hD : 1 ≤ d4 (H z.1) (japaneseBracket z.2) :=
    le_add_of_nonneg_right (Even.pow_nonneg (show Even (4 : ℕ) from ⟨2, rfl⟩) _)
  apply norm_smul_smul_mono (mul_nonneg hW (inv_nonneg.mpr hfreq.le))
  exact mul_le_mul_of_nonneg_left
    (((inv_le_one₀ hfreq).2 (one_le_japaneseBracket z.2)).trans hD) hW

/-- The fourth-order comparison multiplier dominates the high-frequency source
multiplier pointwise when the active thresholds have been reached at the cutoff. -/
theorem norm_sourceHighProfile_le (levels : ℝ → Finset ℕ) (K : ℕ → ℝ)
    (Δ : ℕ → ℝ → ℝ) (F₀ H : ℝ → ℝ) (C : ℝ) (F : ℝ × Space → E)
    (z : ℝ × Space) (hH : 0 < H z.1) (hH₁ : H z.1 ≤ 1)
    (hK : ∀ i ∈ levels z.1, C⁻¹ * K i ≤ (H z.1)⁻¹) :
    ‖sourceHighProfile H (sourceFullExponent levels Δ F₀) F z‖ ≤
      ‖sourceD4Profile H (sourcePlusWeight levels K Δ F₀ H C) F z‖ := by
  by_cases hz : z ∈ sourceHighSet H
  · rw [sourceHighProfile, Set.indicator_of_mem hz]
    have hInv : (H z.1)⁻¹ ≤ H z.1 * japaneseBracket z.2 := calc
      _ = H z.1 * ((H z.1) ^ 2)⁻¹ := by
        rw [← inv_pow, pow_two, ← mul_assoc, mul_inv_cancel₀ hH.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hz hH.le
    have hW : sourcePlusWeight levels K Δ F₀ H C z =
        Real.exp (sourceFullExponent levels Δ F₀ z.1) :=
      thresholdWeightPlus_eq_exp_of_all_le fun i hi ↦ (hK i hi).trans hInv
    unfold sourceD4Profile
    rw [hW]
    have hfreq := one_le_japaneseBracket z.2
    have hCube : 0 ≤ H z.1 ^ 20 * japaneseBracket z.2 ^ 3 :=
      mul_nonneg (pow_nonneg hH.le _) (pow_nonneg (zero_le_one.trans hfreq) _)
    exact norm_smul_smul_mono (mul_nonneg (Real.exp_pos _).le hCube)
      (mul_le_mul_of_nonneg_left (scaled_cube_le_d4 hH hH₁ hfreq) (Real.exp_pos _).le) _
  · rw [sourceHighProfile, Set.indicator_of_notMem hz, norm_zero]
    exact norm_nonneg _

omit [NormedSpace ℝ E] in
private theorem lpNorm_le_of_ae_norm_le {μ : Measure (ℝ × Space)}
    {u v : ℝ × Space → E} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (h : ∀ᵐ z ∂μ, ‖u z‖ ≤ ‖v z‖) : lpNorm u 2 μ ≤ lpNorm v 2 μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hv.eLpNorm_ne_top
    (eLpNorm_mono_ae hu.aestronglyMeasurable h)

/-- The weighted L² comparison profile belongs to the source space (2.27) and controls its norm with
constant two. The scaled threshold condition is required almost everywhere for the chosen
time-frequency measure. -/
theorem sourceX_le_two_of_memLp_d4
    {μ : Measure (ℝ × Space)} {H F₀ : ℝ → ℝ} {F : ℝ × Space → E}
    (levels : ℝ → Finset ℕ) (K : ℕ → ℝ) (Δ : ℕ → ℝ → ℝ) (C : ℝ)
    (hH : Measurable H) (hF₀ : Measurable F₀)
    (hΔ : ∀ i, Measurable (fun a ↦ if i ∈ levels a then Δ i a else 0))
    (hF : AEStronglyMeasurable F μ)
    (hscale : ∀ᵐ z ∂μ, 0 < H z.1 ∧ H z.1 ≤ 1)
    (hthreshold : ∀ᵐ z ∂μ, ∀ i ∈ levels z.1, C⁻¹ * K i ≤ (H z.1)⁻¹)
    (hD : MemLp (sourceD4Profile H (sourcePlusWeight levels K Δ F₀ H C) F) 2 μ) :
    let W := sourcePlusWeight levels K Δ F₀ H C
    let f := sourceFullExponent levels Δ F₀
    MemLp (sourceX0Profile H W F) 2 μ ∧ MemLp (sourceHighProfile H f F) 2 μ ∧
      sourceX μ H f W F ≤ 2 * lpNorm (sourceD4Profile H W F) 2 μ := by
  let W := sourcePlusWeight levels K Δ F₀ H C
  let f := sourceFullExponent levels Δ F₀
  change MemLp (sourceX0Profile H W F) 2 μ ∧ MemLp (sourceHighProfile H f F) 2 μ ∧ _
  have hW : Measurable W :=
    measurable_thresholdWeightPlus_schedule_of_finite_levels levels K C hΔ hF₀ hH
  have hf : Measurable f := measurable_sourceFullExponent levels hΔ hF₀
  have hT := measurable_sourceTimeWeight hH
  have hfreq := measurable_sourceFrequency
  have h0_meas : AEStronglyMeasurable (sourceX0Profile H W F) μ :=
    hT.aestronglyMeasurable.smul ((hW.mul hfreq.inv).aestronglyMeasurable.smul hF)
  have hHigh_meas : AEStronglyMeasurable (sourceHighProfile H f F) μ := by
    have hcoef := (Real.continuous_exp.measurable.comp (hf.comp measurable_fst)).mul
      (((hH.comp measurable_fst).pow_const 20).mul (hfreq.pow_const 3))
    exact (hT.aestronglyMeasurable.smul (hcoef.aestronglyMeasurable.smul hF)).indicator
      (measurableSet_sourceHighSet hH)
  have h0 := ae_of_all μ (norm_sourceX0Profile_le levels K Δ F₀ H C F)
  have hHigh : ∀ᵐ z ∂μ, ‖sourceHighProfile H f F z‖ ≤ ‖sourceD4Profile H W F z‖ := by
    filter_upwards [hscale, hthreshold] with z hz hK
    exact norm_sourceHighProfile_le levels K Δ F₀ H C F z hz.1 hz.2 hK
  have h0_mem := hD.of_le h0_meas h0
  have hHigh_mem := hD.of_le hHigh_meas hHigh
  refine ⟨h0_mem, hHigh_mem, ?_⟩
  unfold sourceX sourceX0 sourceXHigh
  rw [two_mul]
  exact add_le_add (lpNorm_le_of_ae_norm_le h0_mem hD h0)
    (lpNorm_le_of_ae_norm_le hHigh_mem hD hHigh)

end NLW
