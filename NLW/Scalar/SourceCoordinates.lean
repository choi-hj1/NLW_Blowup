module

public import NLW.Scalar.SourceNorm
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Weighted L² coordinates for the source space

The sum of the two multipliers in (2.27) identifies weighted source representatives up to
almost-everywhere equality with complex L².
-/

public section

open MeasureTheory
open scoped ENNReal

namespace NLW

private noncomputable def sourceX0Weight (H : ℝ → ℝ) (W : ℝ × Space → ℝ)
    (z : ℝ × Space) : ℝ :=
  sourceTimeWeight H z.1 * (W z * (japaneseBracket z.2)⁻¹)

private noncomputable def sourceHighWeight (H f : ℝ → ℝ) : ℝ × Space → ℝ :=
  (sourceHighSet H).indicator (fun z ↦
    sourceTimeWeight H z.1 * (Real.exp (f z.1) * (H z.1 ^ 20 * japaneseBracket z.2 ^ 3)))

/-- The sum of the full-frequency and high-frequency source multipliers. -/
noncomputable def sourceTotalWeight (H f : ℝ → ℝ) (W : ℝ × Space → ℝ)
    (z : ℝ × Space) : ℝ :=
  sourceX0Weight H W z + sourceHighWeight H f z

/-- Multiply a raw source by the total weight to obtain its coordinate function. -/
@[expose] noncomputable def sourceEncode (H f : ℝ → ℝ) (W : ℝ × Space → ℝ)
    (F : ℝ × Space → ℂ) (z : ℝ × Space) : ℂ :=
  sourceTotalWeight H f W z • F z

/-- Recover a raw source by multiplication by the reciprocal total weight. -/
@[expose] noncomputable def sourceDecode (H f : ℝ → ℝ) (W : ℝ × Space → ℝ)
    (U : ℝ × Space → ℂ) (z : ℝ × Space) : ℂ :=
  (sourceTotalWeight H f W z)⁻¹ • U z

variable {μ : Measure (ℝ × Space)} {H f : ℝ → ℝ} {W : ℝ × Space → ℝ}
variable {F U : ℝ × Space → ℂ}

private theorem sourceX0Profile_eq_smul (z : ℝ × Space) :
    sourceX0Profile H W F z = sourceX0Weight H W z • F z := by
  rw [sourceX0Profile, sourceX0Weight, ← mul_smul]

private theorem sourceHighProfile_eq_smul (z : ℝ × Space) :
    sourceHighProfile H f F z = sourceHighWeight H f z • F z := by
  unfold sourceHighProfile sourceHighWeight
  simp only [mul_smul, ← Set.indicator_smul_apply_left]

/-- The total weight written in terms of the two multipliers in the source norm. -/
theorem sourceTotalWeight_apply (z : ℝ × Space) :
    sourceTotalWeight H f W z =
      sourceTimeWeight H z.1 * (W z * (japaneseBracket z.2)⁻¹) +
        (sourceHighSet H).indicator (fun z ↦
          sourceTimeWeight H z.1 *
            (Real.exp (f z.1) * (H z.1 ^ 20 * japaneseBracket z.2 ^ 3))) z := by
  unfold sourceTotalWeight sourceX0Weight sourceHighWeight
  rfl

/-- Encoding adds the two weighted profiles used to define the source norm. -/
theorem sourceEncode_eq_add :
    sourceEncode H f W F = sourceX0Profile H W F + sourceHighProfile H f F := by
  funext z
  rw [Pi.add_apply, sourceX0Profile_eq_smul, sourceHighProfile_eq_smul,
    sourceEncode, sourceTotalWeight, add_smul]

private theorem measurable_sourceCoordFrequency :
    Measurable (fun z : ℝ × Space ↦ japaneseBracket z.2) :=
  (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd

private theorem measurable_sourceCoordTimeWeight (hH : Measurable H) :
    Measurable (fun z : ℝ × Space ↦ sourceTimeWeight H z.1) :=
  (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 4 : ℝ))).measurable.comp
    (Real.measurable_log.comp (hH.comp measurable_fst).inv)

private theorem measurable_sourceX0Weight (hH : Measurable H) (hW : Measurable W) :
    Measurable (sourceX0Weight H W) :=
  (measurable_sourceCoordTimeWeight hH).mul (hW.mul measurable_sourceCoordFrequency.inv)

private theorem measurable_sourceHighWeight (hH : Measurable H) (hf : Measurable f) :
    Measurable (sourceHighWeight H f) :=
  ((measurable_sourceCoordTimeWeight hH).mul
    ((Real.continuous_exp.measurable.comp (hf.comp measurable_fst)).mul
      (((hH.comp measurable_fst).pow_const 20).mul
        (measurable_sourceCoordFrequency.pow_const 3)))).indicator
    (measurableSet_sourceHighSet hH)

/-- The coordinate multiplier is measurable for measurable scale, exponent, and weight. -/
theorem measurable_sourceTotalWeight (hH : Measurable H) (hf : Measurable f)
    (hW : Measurable W) : Measurable (sourceTotalWeight H f W) :=
  (measurable_sourceX0Weight hH hW).add (measurable_sourceHighWeight hH hf)

private theorem sourceWeights_pos_nonneg {z : ℝ × Space}
    (hH : 0 < H z.1) (hH₁ : H z.1 < 1) (hW : 0 < W z) :
    0 < sourceX0Weight H W z ∧ 0 ≤ sourceHighWeight H f z := by
  have ht : 0 < sourceTimeWeight H z.1 :=
    Real.rpow_pos_of_pos (Real.log_pos ((one_lt_inv₀ hH).2 hH₁)) _
  have hFreq := japaneseBracket_pos z.2
  refine ⟨mul_pos ht (mul_pos hW (inv_pos.mpr hFreq)), ?_⟩
  by_cases hz : z ∈ sourceHighSet H
  · rw [sourceHighWeight, Set.indicator_of_mem hz]
    exact mul_nonneg ht.le (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (pow_nonneg hH.le _) (pow_nonneg hFreq.le _)))
  · rw [sourceHighWeight, Set.indicator_of_notMem hz]

/-- The total weight is positive wherever the scale lies in `(0,1)` and the plus weight is positive. -/
theorem sourceTotalWeight_pos {z : ℝ × Space}
    (hH : 0 < H z.1) (hH₁ : H z.1 < 1) (hW : 0 < W z) :
    0 < sourceTotalWeight H f W z := by
  obtain ⟨h0, hh⟩ := sourceWeights_pos_nonneg (f := f) hH hH₁ hW
  exact add_pos_of_pos_of_nonneg h0 hh

/-- Decoding inverts encoding almost everywhere under almost-everywhere positivity. -/
theorem sourceDecode_encode_ae
    (hpos : ∀ᵐ z ∂μ, 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W z) :
    sourceDecode H f W (sourceEncode H f W F) =ᵐ[μ] F := by
  filter_upwards [hpos] with z hz
  rw [sourceDecode, sourceEncode, ← mul_smul,
    inv_mul_cancel₀ (sourceTotalWeight_pos (f := f) hz.1 hz.2.1 hz.2.2).ne', one_smul]

/-- Encoding inverts decoding almost everywhere under almost-everywhere positivity. -/
theorem sourceEncode_decode_ae
    (hpos : ∀ᵐ z ∂μ, 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W z) :
    sourceEncode H f W (sourceDecode H f W U) =ᵐ[μ] U := by
  filter_upwards [hpos] with z hz
  rw [sourceEncode, sourceDecode, ← mul_smul,
    mul_inv_cancel₀ (sourceTotalWeight_pos (f := f) hz.1 hz.2.1 hz.2.2).ne', one_smul]

/-- Decoding gives an almost-everywhere strongly measurable source from an
almost-everywhere strongly measurable coordinate function. -/
theorem aestronglyMeasurable_sourceDecode (hH : Measurable H) (hf : Measurable f)
    (hW : Measurable W) (hU : AEStronglyMeasurable U μ) :
    AEStronglyMeasurable (sourceDecode H f W U) μ :=
  (measurable_sourceTotalWeight hH hf hW).inv.aestronglyMeasurable.smul hU

private theorem sourceProfiles_le_encode
    (hpos : ∀ᵐ z ∂μ, 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W z) :
    ∀ᵐ z ∂μ, ‖sourceX0Profile H W F z‖ ≤ ‖sourceEncode H f W F z‖ ∧
      ‖sourceHighProfile H f F z‖ ≤ ‖sourceEncode H f W F z‖ := by
  filter_upwards [hpos] with z hz
  obtain ⟨h0, hh⟩ := sourceWeights_pos_nonneg (f := f) hz.1 hz.2.1 hz.2.2
  rw [sourceX0Profile_eq_smul, sourceHighProfile_eq_smul, sourceEncode, sourceTotalWeight]
  simp only [norm_smul, Real.norm_of_nonneg h0.le, Real.norm_of_nonneg hh,
    Real.norm_of_nonneg (add_nonneg h0.le hh)]
  exact ⟨mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hh) (norm_nonneg _),
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h0.le) (norm_nonneg _)⟩

/-- Joint square integrability of the source profiles is equivalent to square
integrability of the encoding. The raw source can be an arbitrary function. -/
theorem memLp_sourceEncode_iff (hH : Measurable H) (hf : Measurable f) (hW : Measurable W)
    (hpos : ∀ᵐ z ∂μ, 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W z) :
    MemLp (sourceEncode H f W F) 2 μ ↔
      MemLp (sourceX0Profile H W F) 2 μ ∧ MemLp (sourceHighProfile H f F) 2 μ := by
  constructor
  · intro hU
    have hF : AEStronglyMeasurable F μ :=
      (aestronglyMeasurable_sourceDecode hH hf hW hU.aestronglyMeasurable).congr
        (sourceDecode_encode_ae hpos)
    have h0 : AEStronglyMeasurable (sourceX0Profile H W F) μ :=
      ((measurable_sourceX0Weight hH hW).aestronglyMeasurable.smul hF).congr
        (ae_of_all μ fun z ↦ (sourceX0Profile_eq_smul (F := F) z).symm)
    have hh : AEStronglyMeasurable (sourceHighProfile H f F) μ :=
      ((measurable_sourceHighWeight hH hf).aestronglyMeasurable.smul hF).congr
        (ae_of_all μ fun z ↦ (sourceHighProfile_eq_smul (F := F) z).symm)
    have hle := sourceProfiles_le_encode (f := f) (F := F) hpos
    exact ⟨hU.of_le h0 (hle.mono fun _ hz ↦ hz.1), hU.of_le hh (hle.mono fun _ hz ↦ hz.2)⟩
  · rintro ⟨h0, hh⟩
    rw [sourceEncode_eq_add]
    exact h0.add hh

private theorem source_lpNorm_le_of_ae_norm_le {u v : ℝ × Space → ℂ}
    (hu : AEStronglyMeasurable u μ) (hv : MemLp v 2 μ)
    (h : ∀ᵐ z ∂μ, ‖u z‖ ≤ ‖v z‖) : lpNorm u 2 μ ≤ lpNorm v 2 μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hv.eLpNorm_ne_top (eLpNorm_mono_ae hu h)

/-- The coordinate norm and the source norm on their common domain bound each other
with constants one and two. -/
theorem sourceEncode_norm_bounds
    (hpos : ∀ᵐ z ∂μ, 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W z)
    (h0 : MemLp (sourceX0Profile H W F) 2 μ)
    (hh : MemLp (sourceHighProfile H f F) 2 μ) :
    lpNorm (sourceEncode H f W F) 2 μ ≤ sourceX μ H f W F ∧
      sourceX μ H f W F ≤ 2 * lpNorm (sourceEncode H f W F) 2 μ := by
  have hU : MemLp (sourceEncode H f W F) 2 μ := by
    rw [sourceEncode_eq_add]
    exact h0.add hh
  have hle := sourceProfiles_le_encode (f := f) (F := F) hpos
  unfold sourceX sourceX0 sourceXHigh
  constructor
  · rw [sourceEncode_eq_add]
    exact lpNorm_add_le h0 fact_one_le_two_ennreal.elim
  · rw [two_mul]
    exact add_le_add
      (source_lpNorm_le_of_ae_norm_le h0.aestronglyMeasurable hU (hle.mono fun _ hz ↦ hz.1))
      (source_lpNorm_le_of_ae_norm_le hh.aestronglyMeasurable hU (hle.mono fun _ hz ↦ hz.2))

/-- The norm of the L² class equals the raw encoded function's L² norm. -/
theorem norm_toLp_sourceEncode (h : MemLp (sourceEncode H f W F) 2 μ) :
    ‖h.toLp (sourceEncode H f W F)‖ = lpNorm (sourceEncode H f W F) 2 μ := by
  rw [Lp.norm_def, eLpNorm_congr_ae h.coeFn_toLp, toReal_eLpNorm]

/-- Two sources yield the same coordinate function almost everywhere precisely
when the sources themselves agree almost everywhere. -/
theorem sourceEncode_ae_eq_iff {G : ℝ × Space → ℂ}
    (hpos : ∀ᵐ z ∂μ, 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W z) :
    sourceEncode H f W F =ᵐ[μ] sourceEncode H f W G ↔ F =ᵐ[μ] G := by
  constructor
  · intro h
    have hd : sourceDecode H f W (sourceEncode H f W F) =ᵐ[μ]
        sourceDecode H f W (sourceEncode H f W G) := by
      filter_upwards [h] with z hz
      rw [sourceDecode, sourceDecode, hz]
    exact (sourceDecode_encode_ae hpos).symm.trans (hd.trans (sourceDecode_encode_ae hpos))
  · intro h
    filter_upwards [h] with z hz
    rw [sourceEncode, sourceEncode, hz]

/-- Every complex L² coordinate has a decoded representative in both weighted
source profiles, and its encoding equals the original L² element. -/
theorem sourceDecode_lp_rep (hH : Measurable H) (hf : Measurable f) (hW : Measurable W)
    (hpos : ∀ᵐ z ∂μ, 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W z) (u : Lp ℂ 2 μ) :
    let F := sourceDecode H f W u
    (MemLp (sourceX0Profile H W F) 2 μ ∧ MemLp (sourceHighProfile H f F) 2 μ) ∧
      ∃ h : MemLp (sourceEncode H f W F) 2 μ, h.toLp (sourceEncode H f W F) = u := by
  have he := sourceEncode_decode_ae (f := f) (U := u) hpos
  have hm := MemLp.ae_eq he.symm (Lp.memLp u)
  exact ⟨(memLp_sourceEncode_iff hH hf hW hpos).1 hm, hm,
    Lp.ext (hm.coeFn_toLp.trans he)⟩

end NLW
