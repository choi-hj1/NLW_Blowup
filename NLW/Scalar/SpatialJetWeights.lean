module

public import NLW.Scalar.ShiftWeight
public import NLW.Scalar.FieldIntegrability
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import Mathlib.MeasureTheory.Integral.Prod

/-! # Weighted Fourier moments from local Sobolev bounds

In three spatial dimensions, the reciprocal of the order-three Sobolev weight is square integrable.
Spatial Cauchy–Schwarz gives the Fourier moments used in Section 9.4.
-/

public section

namespace NLW

open Filter Function MeasureTheory Set

/-- At each natural order the Japanese-bracket power is the Fourier weight in
Mathlib's characterization of the spatial Sobolev space. -/
theorem japaneseBracket_pow_eq_sobolev_rpow (ξ : Space) (n : ℕ) :
    japaneseBracket ξ ^ n = (1 + ‖ξ‖ ^ 2) ^ ((n : ℝ) / 2) := by
  rw [Real.rpow_div_two_eq_sqrt _ (by positivity), Real.rpow_natCast, japaneseBracket]

/-- Spatial Sobolev order `m + 3` controls the absolute Fourier moment of order `m`. -/
theorem integrable_fourier_moment_of_memLp {f : Space → ℂ} (hf : Measurable f)
    (m : ℕ) (h : MemLp (fun ξ ↦ japaneseBracket ξ ^ (m + 3) • f ξ) 2 volume) :
    Integrable (fun ξ ↦ (1 + ‖ξ‖) ^ m * ‖f ξ‖) ∧
      (∫ ξ, (1 + ‖ξ‖) ^ m * ‖f ξ‖) ≤
        (2 ^ m * fourierSobolevConstant) *
          lpNorm (fun ξ ↦ japaneseBracket ξ ^ (m + 3) • f ξ) 2 volume := by
  let g (ξ : Space) := japaneseBracket ξ ^ (m + 3) • f ξ
  let v (ξ : Space) := japaneseBracket ξ ^ m • f ξ
  have hrep : h.toLp g =ᵐ[volume] fun ξ ↦ fourierSobolevWeight ξ • v ξ := by
    refine (h.coeFn_toLp).trans (ae_of_all _ fun ξ ↦ ?_)
    simp only [v, smul_smul, pow_add, fourierSobolevWeight, japaneseBracket]
    rw [mul_comm (Real.sqrt (1 + ‖ξ‖ ^ 2) ^ m)]
  obtain ⟨hv, hbound⟩ := integrable_fourier_of_ae_weighted hrep
  have hnonneg (ξ : Space) : 0 ≤ (1 + ‖ξ‖) ^ m * ‖f ξ‖ := by positivity
  have hle (ξ : Space) : (1 + ‖ξ‖) ^ m * ‖f ξ‖ ≤ 2 ^ m * ‖v ξ‖ := by
    have hbase : 1 + ‖ξ‖ ≤ 2 * japaneseBracket ξ := by
      rw [two_mul]
      exact add_le_add (one_le_japaneseBracket ξ) (norm_le_japaneseBracket ξ)
    calc
      _ ≤ (2 * japaneseBracket ξ) ^ m * ‖f ξ‖ :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hbase m) (norm_nonneg _)
      _ = _ := by
        dsimp only [v]
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos ξ).le _),
          mul_pow, mul_assoc]
  have hdom : Integrable (fun ξ ↦ (2 : ℝ) ^ m * ‖v ξ‖) := hv.norm.const_mul _
  have hmoment : Integrable (fun ξ ↦ (1 + ‖ξ‖) ^ m * ‖f ξ‖) :=
    hdom.mono' (((measurable_const.add continuous_norm.measurable).pow_const m).mul
      hf.norm).aestronglyMeasurable (ae_of_all _ fun ξ ↦
        (Real.norm_of_nonneg (hnonneg ξ)).trans_le (hle ξ))
  refine ⟨hmoment, ?_⟩
  calc
    _ ≤ ∫ ξ, (2 : ℝ) ^ m * ‖v ξ‖ := integral_mono hmoment hdom hle
    _ = (2 : ℝ) ^ m * ∫ ξ, ‖v ξ‖ := integral_const_mul _ _
    _ ≤ (2 : ℝ) ^ m * (fourierSobolevConstant * ‖h.toLp g‖) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by
      rw [← mul_assoc, Lp.norm_toLp, toReal_eLpNorm]

/-- For a jointly measurable profile, the spatial absolute moments are integrable
almost everywhere and their spatial L¹ norms belong to time L². -/
theorem memLp_time_fourier_moment_of_memLp {μ : Measure ℝ} [SFinite μ]
    {f : ℝ → Space → ℂ} (hf : Measurable (uncurry f)) (m : ℕ)
    (h : MemLp (fun z : ℝ × Space ↦ japaneseBracket z.2 ^ (m + 3) • f z.1 z.2)
      2 (μ.prod volume)) :
    (∀ᵐ t ∂μ, Integrable (fun ξ ↦ (1 + ‖ξ‖) ^ m * ‖f t ξ‖)) ∧
      MemLp (fun t ↦ ∫ ξ, (1 + ‖ξ‖) ^ m * ‖f t ξ‖) 2 μ := by
  have hj : Measurable (fun z : ℝ × Space ↦ japaneseBracket z.2) := by
    unfold japaneseBracket
    fun_prop
  obtain ⟨hslices, htime, _⟩ :=
    memLp_slice_two_and_lpNorm_eq_of_prod ((hj.pow_const (m + 3)).smul hf) h
  have hmoment (t : ℝ) := integrable_fourier_moment_of_memLp
    (hf.comp (measurable_const.prodMk measurable_id) : Measurable (f t)) m
  have hm : Measurable (fun z : ℝ × Space ↦ (1 + ‖z.2‖) ^ m * ‖f z.1 z.2‖) :=
    ((measurable_const.add measurable_snd.norm).pow_const m).mul hf.norm
  refine ⟨hslices.mono fun t ht ↦ (hmoment t ht).1, ?_⟩
  apply (htime.const_mul (2 ^ m * fourierSobolevConstant)).mono'
    hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  filter_upwards [hslices] with t ht
  rw [Real.norm_of_nonneg (integral_nonneg fun ξ ↦
    mul_nonneg (pow_nonneg (add_nonneg zero_le_one (norm_nonneg ξ)) m) (norm_nonneg _))]
  exact (hmoment t ht).2

/-- On a compact time slab the absolute Fourier moment is integrable for the
product measure, as required by the spatial jet family. -/
theorem integrable_fourier_moment_on_compact {f : ℝ → Space → ℂ} {K : Set ℝ}
    (hf : Measurable (uncurry f)) (hK : IsCompact K) (m : ℕ)
    (h : MemLp (fun z : ℝ × Space ↦ japaneseBracket z.2 ^ (m + 3) • f z.1 z.2)
      2 ((volume.restrict K).prod volume)) :
    Integrable (fun z : ℝ × Space ↦ (1 + ‖z.2‖) ^ m * ‖f z.1 z.2‖)
      ((volume.restrict K).prod volume) := by
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨hs, ht⟩ := memLp_time_fourier_moment_of_memLp hf m h
  have hm : Measurable (fun z : ℝ × Space ↦ (1 + ‖z.2‖) ^ m * ‖f z.1 z.2‖) :=
    ((measurable_const.add measurable_snd.norm).pow_const m).mul hf.norm
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨hs, ?_⟩
  refine (ht.integrable (by norm_num)).congr (ae_of_all _ fun t ↦ integral_congr_ae ?_)
  exact ae_of_all _ fun ξ ↦
    (Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by positivity) m) (norm_nonneg _))).symm

/-- Local time L² bounds at all spatial Sobolev orders give locally integrable
spatial L¹ moment norms and integrable moments at almost every time. -/
theorem locallyIntegrableOn_fourier_moments_of_memLp {f : ℝ → Space → ℂ} {I : Set ℝ}
    (hI : IsLocallyClosed I) (hf : Measurable (uncurry f))
    (h : ∀ (n : ℕ) (K : Set ℝ), K ⊆ I → IsCompact K →
      MemLp (fun z : ℝ × Space ↦ japaneseBracket z.2 ^ n • f z.1 z.2)
        2 ((volume.restrict K).prod volume)) (m : ℕ) :
    (∀ᵐ t ∂volume.restrict I, Integrable (fun ξ ↦ (1 + ‖ξ‖) ^ m * ‖f t ξ‖)) ∧
      LocallyIntegrableOn (fun t ↦ ∫ ξ, (1 + ‖ξ‖) ^ m * ‖f t ξ‖) I volume := by
  constructor
  · have : LocallyCompactSpace I := hI.locallyCompactSpace
    obtain ⟨S, hS, hcover⟩ := SigmaCompactSpace.exists_compact_covering (X := I)
    have hUnion : (⋃ n, (Subtype.val '' S n : Set ℝ)) = I := by
      rw [← image_iUnion, hcover, image_univ, Subtype.range_coe_subtype]
      rfl
    rw [← hUnion, ae_restrict_iUnion_iff]
    intro n
    exact (memLp_time_fourier_moment_of_memLp hf m
      (h (m + 3) _ (Subtype.coe_image_subset _ _) ((hS n).image continuous_subtypeVal))).1
  · apply (locallyIntegrableOn_iff hI).2
    intro K hKI hK
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    exact (memLp_time_fourier_moment_of_memLp hf m (h (m + 3) K hKI hK)).2.integrable
      (by norm_num)

end NLW
