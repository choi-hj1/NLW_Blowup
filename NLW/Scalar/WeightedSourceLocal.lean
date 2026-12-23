module

public import NLW.Scalar.SmoothSchedule
public import NLW.Scalar.EncodedResidual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! # Local integrability of the weighted Fourier coordinates in Section 9.2 -/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace NLW

/-- The scheduled minus weight evaluated at spatial Fourier frequency. -/
@[expose] noncomputable def sourceMinusWeight (levels : ℝ → Finset ℕ)
    (K : ℕ → ℝ) (Δ : ℕ → ℝ → ℝ) (F₀ H : ℝ → ℝ) (C : ℝ) (z : ℝ × Space) : ℝ :=
  thresholdWeightMinus (levels z.1) K (fun i ↦ Δ i z.1) (F₀ z.1) C (H z.1)
    (japaneseBracket z.2)

/-- Decode a source by dividing by the full-frequency X₀ multiplier. -/
@[expose] noncomputable def sourceX0Decode (H : ℝ → ℝ) (W : ℝ × Space → ℝ)
    (u : ℝ × Space → ℂ) (z : ℝ × Space) : ℂ :=
  (sourceTimeWeight H z.1 * (W z * (japaneseBracket z.2)⁻¹))⁻¹ • u z

/-- The Fourier profile defining the spatial H⁻¹ norm in the paper. -/
@[expose] noncomputable def sourceHnegOneProfile (F : ℝ × Space → ℂ)
    (z : ℝ × Space) : ℂ :=
  (japaneseBracket z.2)⁻¹ • F z

/-- Applying the X₀ profile to the decoded source recovers its coordinate
where the time and plus weights are positive. -/
theorem sourceX0Profile_sourceX0Decode {H : ℝ → ℝ} {W : ℝ × Space → ℝ}
    (u : ℝ × Space → ℂ) (z : ℝ × Space)
    (hT : 0 < sourceTimeWeight H z.1) (hW : 0 < W z) :
    sourceX0Profile H W (sourceX0Decode H W u) z = u z := by
  have hpos := mul_pos hT (mul_pos hW (inv_pos.mpr (japaneseBracket_pos z.2)))
  rw [sourceX0Profile, sourceX0Decode, ← mul_smul, ← mul_smul,
    mul_inv_cancel₀ hpos.ne', one_smul]

private theorem memLp_inv_weight {μ : Measure (ℝ × Space)} {w : ℝ × Space → ℝ}
    {u : ℝ × Space → ℂ} (hw : Measurable w) (hle : ∀ᵐ z ∂μ, 1 ≤ w z)
    (hu : MemLp u 2 μ) :
    MemLp (fun z ↦ (w z)⁻¹ • u z) 2 μ ∧
      lpNorm (fun z ↦ (w z)⁻¹ • u z) 2 μ ≤ lpNorm u 2 μ := by
  have hm := hw.inv.aestronglyMeasurable.smul hu.aestronglyMeasurable
  have hnorm : ∀ᵐ z ∂μ, ‖(w z)⁻¹ • u z‖ ≤ ‖u z‖ := by
    filter_upwards [hle] with z hz
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hz))]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hz) (norm_nonneg (u z))
  refine ⟨hu.of_le hm hnorm, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hu.eLpNorm_ne_top (eLpNorm_mono_ae hm hnorm)

private theorem ae_memLp_slice_and_memLp_lpNorm {ν : Measure ℝ} [SFinite ν]
    {P : ℝ × Space → ℂ} (hP : MemLp P 2 (ν.prod volume)) :
    (∀ᵐ a ∂ν, MemLp (fun ξ ↦ P (a, ξ)) 2 volume) ∧
      MemLp (fun a ↦ lpNorm (fun ξ ↦ P (a, ξ)) 2 volume) 2 ν ∧
      lpNorm (fun a ↦ lpNorm (fun ξ ↦ P (a, ξ)) 2 volume) 2 ν =
        lpNorm P 2 (ν.prod volume) := by
  have hI := (memLp_two_iff_integrable_sq_norm hP.aestronglyMeasurable).mp hP
  have hF := (integrable_prod_iff hI.aestronglyMeasurable).mp hI
  have hs : ∀ᵐ a ∂ν, MemLp (fun ξ ↦ P (a, ξ)) 2 volume := by
    filter_upwards [hP.aestronglyMeasurable.prodMk_left, hF.1] with a hm hi
    exact (memLp_two_iff_integrable_sq_norm hm).mpr hi
  have heq : (fun a ↦ (lpNorm (fun ξ ↦ P (a, ξ)) 2 volume) ^ (2 : ℕ)) =ᵐ[ν]
      (fun a ↦ ∫ ξ, ‖P (a, ξ)‖ ^ (2 : ℕ)) := by
    filter_upwards [hs] with a ha
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp)
      ha.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [← Real.rpow_mul_natCast (integral_nonneg fun _ ↦ sq_nonneg _)]
    norm_num
  have hJ : Integrable (fun a ↦ ∫ ξ, ‖P (a, ξ)‖ ^ (2 : ℕ)) ν := by
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hF.2
  have hm : AEStronglyMeasurable (fun a ↦ lpNorm (fun ξ ↦ P (a, ξ)) 2 volume) ν := by
    apply (Real.continuous_sqrt.comp_aestronglyMeasurable hJ.aestronglyMeasurable).congr
    filter_upwards [heq] with a ha
    rw [← ha, Real.sqrt_sq lpNorm_nonneg]
  refine ⟨hs, (memLp_two_iff_integrable_sq_norm hm).mpr ?_, ?_⟩
  · simpa only [Real.norm_of_nonneg lpNorm_nonneg] using hJ.congr heq.symm
  · rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hm,
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hP.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_of_nonneg lpNorm_nonneg]
    rw [integral_congr_ae heq, ← integral_prod _ hI]

variable {A t K : ℕ → ℝ} {h δ γ C a₀ : ℝ}

local notation "B" => (fun i ↦ A i - Real.sqrt (A i))
local notation "H" => sourceScheduleScale h δ
local notation "W₊[" hB "]" =>
  sourcePlusWeight (sourceActiveLevels B hB) K (smoothStageIncrement A t δ) (fun a ↦ γ * a) H C
local notation "W₋[" hB "]" =>
  sourceMinusWeight (sourceActiveLevels B hB) K (smoothStageIncrement A t δ) (fun a ↦ γ * a) H C

private theorem smooth_thresholdWeight_bounds
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
    (hB : Tendsto B atTop atTop) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (s H₀ freq : ℝ) :
    let W := thresholdWeight (sourceActiveLevels B hB a) K
      (fun i ↦ smoothStageIncrement A t δ i a) (γ * a) s H₀ freq
    1 ≤ W ∧ W ≤ Real.exp (γ * b + (sourceActiveLevels B hB b).card * ((δ / 32) * b)) := by
  dsimp only
  rw [thresholdWeight]
  have hsub : thresholdLevels (sourceActiveLevels B hB a) K s (H₀ * freq) ⊆
      sourceActiveLevels B hB b := by
    intro i hi
    exact mem_sourceActiveLevels.mpr ((mem_sourceActiveLevels.mp (mem_thresholdLevels.mp hi).1).trans hb)
  have hinc (i : ℕ) := smoothStageIncrement_nonneg_le (ht i) (hA i) hδ ha
  constructor
  · exact Real.one_le_exp (add_nonneg (mul_nonneg hγ ha) (Finset.sum_nonneg fun i _ ↦ (hinc i).1))
  · apply Real.exp_le_exp.mpr
    apply add_le_add (mul_le_mul_of_nonneg_left hb hγ)
    calc
      _ ≤ ∑ i ∈ sourceActiveLevels B hB b, smoothStageIncrement A t δ i a :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ ↦ (hinc i).1)
      _ ≤ ∑ _i ∈ sourceActiveLevels B hB b, (δ / 32) * b :=
        Finset.sum_le_sum fun i _ ↦ (hinc i).2.trans
          (mul_le_mul_of_nonneg_left hb (div_nonneg hδ (by norm_num)))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- On a bounded nonnegative interval both smooth weights lie between one
and a common explicit finite bound, uniformly in spatial frequency. -/
theorem smooth_source_weights_bounds_on_interval
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hB : Tendsto B atTop atTop)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) {b : ℝ} {z : ℝ × Space}
    (ha : 0 ≤ z.1) (hb : z.1 ≤ b) :
    let D := Real.exp (γ * b + (sourceActiveLevels B hB b).card * ((δ / 32) * b))
    (1 ≤ W₊[hB] z ∧ W₊[hB] z ≤ D) ∧ (1 ≤ W₋[hB] z ∧ W₋[hB] z ≤ D) :=
  ⟨smooth_thresholdWeight_bounds ht hA hB hγ hδ ha hb C⁻¹ (H z.1) (japaneseBracket z.2),
    smooth_thresholdWeight_bounds ht hA hB hγ hδ ha hb C (H z.1) (japaneseBracket z.2)⟩

private theorem ae_time_mem_sourceTail (a₀ : ℝ) :
    ∀ᵐ z ∂sourceTailMeasure a₀, z.1 ∈ Ioi a₀ :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)

private theorem sourceTail_prod_restrict_Ioc_le (a₀ b : ℝ) :
    (volume.restrict (Ioc a₀ b)).prod (volume : Measure Space) ≤ sourceTailMeasure a₀ := by
  rw [sourceTailMeasure, Measure.restrict_prod_eq_prod_univ, Measure.restrict_prod_eq_prod_univ]
  have hsub : Ioc a₀ b ⊆ Ioi a₀ := fun _ ha ↦ ha.1
  exact Measure.restrict_mono (Set.prod_mono hsub Subset.rfl) le_rfl

/-- An X₀ coordinate decodes to a source whose H⁻¹ Fourier profile has
joint L² norm at most the coordinate norm on the entire nonnegative tail. -/
theorem memLp_sourceHnegOneProfile_sourceX0Decode
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hB : Tendsto B atTop atTop)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (ha₀ : 0 ≤ a₀)
    (hL : ∀ a > a₀, 1 ≤ Real.log (H a)⁻¹)
    (u : Lp ℂ 2 (sourceTailMeasure a₀)) :
    let P := sourceHnegOneProfile (sourceX0Decode H W₊[hB] u)
    MemLp P 2 (sourceTailMeasure a₀) ∧ lpNorm P 2 (sourceTailMeasure a₀) ≤ ‖u‖ := by
  let w := fun z : ℝ × Space ↦ sourceTimeWeight H z.1 * W₊[hB] z
  have hw : Measurable w := by
    have hH : Measurable H := (show Continuous H by unfold sourceScheduleScale; fun_prop).measurable
    exact ((Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 4 : ℝ))).measurable.comp
      (Real.measurable_log.comp (hH.comp measurable_fst).inv)).mul
      (measurable_pos_smooth_schedule_thresholdWeight ht hB K γ h δ C⁻¹).1
  have hle : ∀ᵐ z ∂sourceTailMeasure a₀, 1 ≤ w z := by
    filter_upwards [ae_time_mem_sourceTail a₀] with z hz
    have hW := (smooth_source_weights_bounds_on_interval (K := K) (h := h) (C := C)
      ht hA hB hγ hδ (ha₀.trans hz.le) (le_refl z.1)).1.1
    have htW : 1 ≤ sourceTimeWeight H z.1 := by
      rw [sourceTimeWeight]
      exact Real.one_le_rpow (hL _ hz) (by norm_num)
    exact one_le_mul_of_one_le_of_one_le htW hW
  have heq : sourceHnegOneProfile (sourceX0Decode H W₊[hB] u) =ᵐ[sourceTailMeasure a₀]
      (fun z ↦ (w z)⁻¹ • u z) := by
    refine ae_of_all _ fun z ↦ ?_
    rw [sourceHnegOneProfile, sourceX0Decode, ← mul_smul, ← mul_assoc]
    change ((japaneseBracket z.2)⁻¹ * (w z * (japaneseBracket z.2)⁻¹)⁻¹) • u z =
      (w z)⁻¹ • u z
    rw [mul_inv, mul_left_comm, mul_inv_cancel₀ (inv_ne_zero (japaneseBracket_pos z.2).ne'),
      mul_one]
  obtain ⟨hm, hn⟩ := memLp_inv_weight hw hle (Lp.memLp u)
  refine ⟨hm.ae_eq heq.symm, ?_⟩
  rw [← toReal_eLpNorm, eLpNorm_congr_ae heq, toReal_eLpNorm, Lp.norm_def, toReal_eLpNorm]
  exact hn

/-- The spatial H⁻¹ norm of the decoded source is square integrable on
each finite interval starting at the tail endpoint. Almost every slice
has finite H⁻¹ norm. -/
theorem memLp_sourceX0Decode_slice_norm_on_interval
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hB : Tendsto B atTop atTop)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (ha₀ : 0 ≤ a₀)
    (hL : ∀ a > a₀, 1 ≤ Real.log (H a)⁻¹)
    (u : Lp ℂ 2 (sourceTailMeasure a₀)) (b : ℝ) :
    let P := sourceHnegOneProfile (sourceX0Decode H W₊[hB] u)
    (∀ᵐ a ∂volume.restrict (Ioc a₀ b), MemLp (fun ξ ↦ P (a, ξ)) 2 volume) ∧
      MemLp (fun a ↦ lpNorm (fun ξ ↦ P (a, ξ)) 2 volume) 2 (volume.restrict (Ioc a₀ b)) ∧
      lpNorm (fun a ↦ lpNorm (fun ξ ↦ P (a, ξ)) 2 volume) 2 (volume.restrict (Ioc a₀ b)) ≤ ‖u‖ := by
  have hμ := sourceTail_prod_restrict_Ioc_le a₀ b
  obtain ⟨hP, hnorm⟩ := memLp_sourceHnegOneProfile_sourceX0Decode (K := K) (C := C)
    ht hA hB hγ hδ ha₀ hL u
  obtain ⟨hs, hm, he⟩ := ae_memLp_slice_and_memLp_lpNorm (hP.mono_measure hμ)
  refine ⟨hs, hm, he.le.trans (le_trans ?_ hnorm)⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hP.eLpNorm_ne_top (eLpNorm_mono_measure _ hμ)

/-- Dividing by the smooth minus weight gives a field in joint L² on
the tail and every finite truncation, bounded by the coordinate norm. -/
theorem memLp_sourceMinusWeight_decode
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hB : Tendsto B atTop atTop)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (ha₀ : 0 ≤ a₀)
    (v : Lp ℂ 2 (sourceTailMeasure a₀)) :
    let V := fun z ↦ (W₋[hB] z)⁻¹ • v z
    MemLp V 2 (sourceTailMeasure a₀) ∧ lpNorm V 2 (sourceTailMeasure a₀) ≤ ‖v‖ ∧
      ∀ b : ℝ, MemLp V 2 ((volume.restrict (Ioc a₀ b)).prod volume) ∧
        lpNorm V 2 ((volume.restrict (Ioc a₀ b)).prod volume) ≤ ‖v‖ := by
  have hw : Measurable W₋[hB] :=
    (measurable_pos_smooth_schedule_thresholdWeight ht hB K γ h δ C).1
  have hle : ∀ᵐ z ∂sourceTailMeasure a₀, 1 ≤ W₋[hB] z := by
    filter_upwards [ae_time_mem_sourceTail a₀] with z hz
    exact (smooth_source_weights_bounds_on_interval (K := K) (h := h) (C := C)
      ht hA hB hγ hδ (ha₀.trans hz.le) (le_refl z.1)).2.1
  obtain ⟨hm, hn⟩ := memLp_inv_weight hw hle (Lp.memLp v)
  have hnorm : lpNorm (v : ℝ × Space → ℂ) 2 (sourceTailMeasure a₀) = ‖v‖ := by
    rw [Lp.norm_def, toReal_eLpNorm]
  refine ⟨hm, hn.trans_eq hnorm, fun b ↦ ⟨hm.mono_measure (sourceTail_prod_restrict_Ioc_le a₀ b), ?_⟩⟩
  apply le_trans _ (hn.trans_eq hnorm)
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hm.eLpNorm_ne_top
    (eLpNorm_mono_measure _ (sourceTail_prod_restrict_Ioc_le a₀ b))

end NLW
