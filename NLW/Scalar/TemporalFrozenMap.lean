module

public import NLW.Scalar.TemporalFreeze
public import NLW.Scalar.TemporalShell
public import NLW.Scalar.WeightedJointOutput
import NLW.Angular.CommutatorLimit
import NLW.Scalar.ThresholdMonotone
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum

/-! # Frozen time weights on order-minus-two Fourier shells

The time parameter in the multiplier is fixed. The threshold weight retains its frequency
dependence, and the shell projection recovers the unweighted Fourier coordinates.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "ST" => ℝ × Space

variable {A : ℕ → ℝ}
  (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
  (t K : ℕ → ℝ) (γ h δ s a₀ : ℝ)

/-- The smooth schedule weight at a fixed node, evaluated at the spatial frequency bracket. -/
@[expose] noncomputable def temporalFrozenWeight (ξ : Space) : ℝ :=
  smoothScheduleWeight hB t K γ h δ s a₀ (japaneseBracket ξ)

/-- Freezing at any node gives a Borel measurable frequency symbol. -/
theorem measurable_temporalFrozenWeight : Measurable (temporalFrozenWeight hB t K γ h δ s a₀) :=
  (measurable_thresholdWeight _ _ _ _ _ _).comp
    lipschitzWith_japaneseBracket.continuous.measurable

private theorem temporalFrozenWeight_pos (ξ : Space) :
    0 < temporalFrozenWeight hB t K γ h δ s a₀ ξ := by
  unfold temporalFrozenWeight smoothScheduleWeight thresholdWeight
  exact Real.exp_pos _

/-- A finite bound at any node, obtained by retaining the positive parts of all active increments. -/
theorem norm_temporalFrozenWeight_le_active (ξ : Space) :
    ‖temporalFrozenWeight hB t K γ h δ s a₀ ξ‖ ≤
      Real.exp (γ * a₀ + ∑ i ∈ sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB a₀,
        max (smoothStageIncrement A t δ i a₀) 0) := by
  rw [Real.norm_of_nonneg (temporalFrozenWeight_pos hB t K γ h δ s a₀ ξ).le]
  unfold temporalFrozenWeight smoothScheduleWeight thresholdWeight
  apply Real.exp_le_exp.mpr
  apply add_le_add_right
  calc
    _ ≤ ∑ i ∈ thresholdLevels (sourceActiveLevels _ hB a₀) K s
        (sourceScheduleScale h δ a₀ * japaneseBracket ξ), max (smoothStageIncrement A t δ i a₀) 0 :=
      Finset.sum_le_sum fun _ _ ↦ le_max_left _ _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hi ↦ (mem_thresholdLevels.mp hi).1) (fun _ _ _ ↦ le_max_right _ _)

/-- For an admissible smooth schedule at a nonnegative node, the full exponential bounds the weight. -/
theorem norm_temporalFrozenWeight_le_full (ht : ∀ i, 0 < t i)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (ha₀ : 0 ≤ a₀) (ξ : Space) :
    ‖temporalFrozenWeight hB t K γ h δ s a₀ ξ‖ ≤
      Real.exp (smoothLevelLimit γ (δ / 32) A t a₀) := by
  rw [Real.norm_of_nonneg (temporalFrozenWeight_pos hB t K γ h δ s a₀ ξ).le]
  exact (smoothScheduleWeight_mem_Icc hB (K := K) (h := h) (s := s)
    (freq := japaneseBracket ξ) ht hγ hδ ha₀).2

/-- The frequency symbol of the frozen weight composed with order-two shell recovery. -/
@[expose] noncomputable def temporalFrozenShellSymbol (k : ℕ) (ξ : Space) : ℝ :=
  temporalFrozenWeight hB t K γ h δ s a₀ ξ * temporalShellSymbol k 2 ξ

/-- The symbol of the composed map is Borel measurable, including at the shell boundaries. -/
theorem measurable_temporalFrozenShellSymbol (k : ℕ) :
    Measurable (temporalFrozenShellSymbol hB t K γ h δ s a₀ k) :=
  (measurable_temporalFrozenWeight hB t K γ h δ s a₀).mul (measurable_temporalShellSymbol k 2)

private theorem norm_temporalFrozenShellSymbol_le_of_weight_le (k : ℕ) (ξ : Space) {C : ℝ}
    (hC : ‖temporalFrozenWeight hB t K γ h δ s a₀ ξ‖ ≤ C) :
    ‖temporalFrozenShellSymbol hB t K γ h δ s a₀ k ξ‖ ≤ C * ((2 : ℝ) ^ (k + 1)) ^ (2 : ℕ) := by
  rw [temporalFrozenShellSymbol, norm_mul]
  apply mul_le_mul hC _ (norm_nonneg _) ((norm_nonneg _).trans hC)
  by_cases hξ : ξ ∈ temporalShell k
  · rw [temporalShellSymbol, indicator_of_mem hξ,
      Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos ξ).le _)]
    exact pow_le_pow_left₀ (japaneseBracket_pos ξ).le hξ.2.le _
  · rw [temporalShellSymbol, indicator_of_notMem hξ, norm_zero]
    exact sq_nonneg _

/-- The composed symbol is bounded on the entire frequency space at any fixed node. -/
theorem exists_bound_temporalFrozenShellSymbol (k : ℕ) :
    ∃ C : ℝ, ∀ ξ, ‖temporalFrozenShellSymbol hB t K γ h δ s a₀ k ξ‖ ≤ C :=
  ⟨_, fun ξ ↦ norm_temporalFrozenShellSymbol_le_of_weight_le hB t K γ h δ s a₀ k ξ
    (norm_temporalFrozenWeight_le_active hB t K γ h δ s a₀ ξ)⟩

/-- For an admissible schedule at a nonnegative node, the full exponential times the squared
upper shell radius bounds the composed symbol. -/
theorem norm_temporalFrozenShellSymbol_le (ht : ∀ i, 0 < t i)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (ha₀ : 0 ≤ a₀) (k : ℕ) (ξ : Space) :
    ‖temporalFrozenShellSymbol hB t K γ h δ s a₀ k ξ‖ ≤
      Real.exp (smoothLevelLimit γ (δ / 32) A t a₀) * ((2 : ℝ) ^ (k + 1)) ^ (2 : ℕ) :=
  norm_temporalFrozenShellSymbol_le_of_weight_le hB t K γ h δ s a₀ k ξ
    (norm_temporalFrozenWeight_le_full hB t K γ h δ s a₀ ht hγ hδ ha₀ ξ)

private noncomputable def temporalFrozenWeightMap : L² →L[ℂ] L² :=
  mulCoefficientL2CLM (fun ξ ↦ (temporalFrozenWeight hB t K γ h δ s a₀ ξ : ℂ))
    (Complex.continuous_ofReal.measurable.comp (measurable_temporalFrozenWeight hB t K γ h δ s a₀))
    (fun ξ ↦ by
      rw [Complex.norm_real]
      exact norm_temporalFrozenWeight_le_active hB t K γ h δ s a₀ ξ)

private theorem temporalFrozenWeightMap_ae (u : L²) :
    temporalFrozenWeightMap hB t K γ h δ s a₀ u =ᵐ[volume]
      fun ξ ↦ temporalFrozenWeight hB t K γ h δ s a₀ ξ • u ξ := by
  unfold temporalFrozenWeightMap mulCoefficientL2CLM
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, Complex.real_smul]
  exact coeFn_mulCoefficientL2 _ _ _ u

/-- A time-independent bounded real linear map from order-minus-two Fourier coordinates to
unweighted spatial L², with the output frozen weight on shell `k`. -/
noncomputable def temporalFrozenShellMap (k : ℕ) : L² →L[ℝ] L² :=
  ((temporalFrozenWeightMap hB t K γ h δ s a₀).comp (temporalShellProjection k 2)).restrictScalars ℝ

/-- The frozen map acts on order-minus-two coordinates by its composed symbol almost everywhere. -/
theorem temporalFrozenShellMap_ae (k : ℕ) (u : L²) :
    temporalFrozenShellMap hB t K γ h δ s a₀ k u =ᵐ[volume]
      fun ξ ↦ temporalFrozenShellSymbol hB t K γ h δ s a₀ k ξ • u ξ := by
  filter_upwards [temporalFrozenWeightMap_ae hB t K γ h δ s a₀ (temporalShellProjection k 2 u),
    temporalShellProjection_ae k 2 u] with ξ hw hs
  change temporalFrozenWeightMap hB t K γ h δ s a₀ (temporalShellProjection k 2 u) ξ = _
  rw [hw, hs, smul_smul, temporalFrozenShellSymbol]

/-- The frozen shell operator norm is bounded by the full exponential times the order-two
shell recovery bound. -/
theorem norm_temporalFrozenShellMap_le (ht : ∀ i, 0 < t i)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (ha₀ : 0 ≤ a₀) (k : ℕ) :
    ‖temporalFrozenShellMap hB t K γ h δ s a₀ k‖ ≤
      Real.exp (smoothLevelLimit γ (δ / 32) A t a₀) * ((2 : ℝ) ^ (k + 1)) ^ (2 : ℕ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [temporalFrozenShellMap_ae hB t K γ h δ s a₀ k u] with ξ hξ
  rw [hξ, norm_smul]
  exact mul_le_mul_of_nonneg_right
    (norm_temporalFrozenShellSymbol_le hB t K γ h δ s a₀ ht hγ hδ ha₀ k ξ) (norm_nonneg _)

/-- For an unweighted Fourier representative of the order-minus-two input, the output is
its pointwise frozen weighting on the shell, extended by zero. -/
theorem temporalFrozenShellMap_ae_indicator {k : ℕ} {u : L²} {F : Space → ℂ}
    (hu : u =ᵐ[volume] fun ξ ↦ (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • F ξ) :
    temporalFrozenShellMap hB t K γ h δ s a₀ k u =ᵐ[volume]
      (temporalShell k).indicator (fun ξ ↦ temporalFrozenWeight hB t K γ h δ s a₀ ξ • F ξ) := by
  filter_upwards [temporalFrozenWeightMap_ae hB t K γ h δ s a₀ (temporalShellProjection k 2 u),
    temporalShellProjection_ae_indicator hu] with ξ hw hs
  change temporalFrozenWeightMap hB t K γ h δ s a₀ (temporalShellProjection k 2 u) ξ = _
  rw [hw, hs]
  by_cases hξ : ξ ∈ temporalShell k
  · rw [indicator_of_mem hξ, indicator_of_mem hξ]
  · rw [indicator_of_notMem hξ, indicator_of_notMem hξ, smul_zero]

/-- Tonelli identifies the time integral of the squared frozen-map norm on `J` with the
spacetime squared mass on the cell rectangle, for any representatives of the input. -/
theorem lintegral_sq_temporalFrozenShellMap_eq_rect {k : ℕ} {J : Set ℝ}
    {u : ℝ → L²} {F : ST → ℂ}
    (hF : AEMeasurable F ((volume.prod volume).restrict (J ×ˢ temporalShell k)))
    (hu : ∀ᵐ a ∂volume.restrict J,
      u a =ᵐ[volume] fun ξ ↦ (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • F (a, ξ)) :
    (∫⁻ a in J, ‖temporalFrozenShellMap hB t K γ h δ s a₀ k (u a)‖ₑ ^ (2 : ℕ)) =
      ∫⁻ z in J ×ˢ temporalShell k,
        ‖temporalFrozenWeight hB t K γ h δ s a₀ z.2 • F z‖ₑ ^ (2 : ℕ) ∂volume.prod volume := by
  have hw : Measurable (fun z : ST ↦ temporalFrozenWeight hB t K γ h δ s a₀ z.2) :=
    (measurable_temporalFrozenWeight hB t K γ h δ s a₀).comp measurable_snd
  have hm : AEMeasurable (fun z : ST ↦
      ‖temporalFrozenWeight hB t K γ h δ s a₀ z.2 • F z‖ₑ ^ (2 : ℕ))
      ((volume.prod volume).restrict (J ×ˢ temporalShell k)) :=
    (hw.aemeasurable.smul hF).eNorm.pow_const (2 : ℕ)
  rw [← Measure.prod_restrict] at hm ⊢
  rw [lintegral_prod _ hm]
  apply lintegral_congr_ae
  filter_upwards [hu] with a ha
  let v := temporalFrozenShellMap hB t K γ h δ s a₀ k (u a)
  have hsq : ‖v‖ₑ ^ (2 : ℕ) = ∫⁻ ξ, ‖v ξ‖ₑ ^ (2 : ℕ) := by
    rw [Lp.eNorm_def]
    simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_ofNat] using
      eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) (Lp.aestronglyMeasurable v)
  change ‖v‖ₑ ^ (2 : ℕ) = _
  rw [hsq, ← lintegral_indicator (measurableSet_temporalShell k)]
  apply lintegral_congr_ae
  filter_upwards [temporalFrozenShellMap_ae_indicator hB t K γ h δ s a₀ (k := k) ha] with ξ hξ
  change v ξ = _ at hξ
  rw [hξ]
  by_cases hξ' : ξ ∈ temporalShell k
  · rw [indicator_of_mem hξ', indicator_of_mem hξ']
  · simp only [indicator_of_notMem hξ', eNorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]

/-- Joint order-minus-two L² data on a time cell yield the rectangle identity directly, using
the spatial slices of the weighted Fourier profile as the input curve. -/
theorem lintegral_sq_temporalFrozenShellMap_jointSpatialSlice_eq_rect {k : ℕ} {J : Set ℝ}
    {F : ST → ℂ}
    (hF : MemLp (fun z ↦ (japaneseBracket z.2 ^ (2 : ℕ))⁻¹ • F z) 2
      ((volume.restrict J).prod volume)) :
    (∫⁻ a in J, ‖temporalFrozenShellMap hB t K γ h δ s a₀ k
      (jointSpatialSlice (fun z ↦ (japaneseBracket z.2 ^ (2 : ℕ))⁻¹ • F z) a)‖ₑ ^ (2 : ℕ)) =
      ∫⁻ z in J ×ˢ temporalShell k,
        ‖temporalFrozenWeight hB t K γ h δ s a₀ z.2 • F z‖ₑ ^ (2 : ℕ) ∂volume.prod volume := by
  apply lintegral_sq_temporalFrozenShellMap_eq_rect
  · have hbr : Measurable (fun z : ST ↦ japaneseBracket z.2 ^ (2 : ℕ)) :=
      (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).pow_const _
    have hm : AEMeasurable F ((volume.restrict J).prod volume) := by
      refine (hbr.aemeasurable.smul hF.aemeasurable).congr (Eventually.of_forall fun z ↦ ?_)
      change (japaneseBracket z.2 ^ (2 : ℕ)) • ((japaneseBracket z.2 ^ (2 : ℕ))⁻¹ • F z) = F z
      rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero _ (japaneseBracket_pos z.2).ne'), one_smul]
    rw [← Measure.prod_restrict]
    exact hm.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  · have hi := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
    filter_upwards [hF.aestronglyMeasurable.prodMk_left,
      (integrable_prod_iff hi.aestronglyMeasurable).mp hi |>.1] with a ha hia
    exact jointSpatialSlice_ae ((memLp_two_iff_integrable_sq_norm ha).mpr hia)

end NLW
