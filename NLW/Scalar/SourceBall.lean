module

public import NLW.Scalar.SourceCoordinates

/-! # The source norm on weighted L² coordinates

The norm of the paper's source space is the sum of the two weighted profile norms. Its closed unit
ball is complete in the coordinate metric, which is equivalent to the metric given by the source
norm of differences.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace NLW

/-- The paper's source norm evaluated on a weighted L² coordinate. -/
@[expose] noncomputable def sourceXNorm (μ : Measure (ℝ × Space))
    (H f : ℝ → ℝ) (W : ℝ × Space → ℝ) (u : Lp ℂ 2 μ) : ℝ :=
  sourceX μ H f W (sourceDecode H f W u)

variable {μ : Measure (ℝ × Space)} {H f : ℝ → ℝ} {W : ℝ × Space → ℝ}

/-- The source norm is independent of the choice of almost-everywhere representative. -/
theorem sourceX_congr_ae {F G : ℝ × Space → ℂ} (h : F =ᵐ[μ] G) :
    sourceX μ H f W F = sourceX μ H f W G := by
  have h0 : sourceX0Profile H W F =ᵐ[μ] sourceX0Profile H W G := by
    filter_upwards [h] with z hz
    rw [sourceX0Profile, sourceX0Profile, hz]
  have hh : sourceHighProfile H f F =ᵐ[μ] sourceHighProfile H f G := by
    filter_upwards [h] with z hz
    by_cases hm : z ∈ sourceHighSet H
    · rw [sourceHighProfile, sourceHighProfile, Set.indicator_of_mem hm,
        Set.indicator_of_mem hm, hz]
    · rw [sourceHighProfile, sourceHighProfile, Set.indicator_of_notMem hm,
        Set.indicator_of_notMem hm]
  simp only [sourceX, sourceX0, sourceXHigh, ← toReal_eLpNorm,
    eLpNorm_congr_ae h0, eLpNorm_congr_ae hh]

/-- Coordinate subtraction decodes to subtraction of representatives almost everywhere. -/
theorem sourceDecode_sub_ae (u v : Lp ℂ 2 μ) :
    sourceDecode H f W ⇑(u - v) =ᵐ[μ] sourceDecode H f W u - sourceDecode H f W v := by
  filter_upwards [Lp.coeFn_sub u v] with z hz
  simp only [sourceDecode, Pi.sub_apply, hz, smul_sub]

/-- The source norm of a coordinate difference can be evaluated on the difference
of the decoded sources. -/
theorem sourceXNorm_sub (u v : Lp ℂ 2 μ) :
    sourceXNorm μ H f W (u - v) =
      sourceX μ H f W (sourceDecode H f W u - sourceDecode H f W v) :=
  sourceX_congr_ae (sourceDecode_sub_ae u v)

variable (hH : Measurable H) (hf : Measurable f) (hW : Measurable W)
variable (hpos : ∀ᵐ z ∂μ, 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W z)

include hpos in
/-- The total weight cancels the reciprocal weight almost everywhere when
encoding a difference of decoded representatives. -/
theorem sourceEncode_sub_sourceDecode_ae (u v : Lp ℂ 2 μ) :
    sourceEncode H f W (sourceDecode H f W u - sourceDecode H f W v) =ᵐ[μ]
      ⇑(u - v) := by
  filter_upwards [sourceDecode_sub_ae (H := H) (f := f) (W := W) u v,
    sourceEncode_decode_ae (f := f) (U := ⇑(u - v)) hpos] with z hd he
  simpa only [sourceEncode, hd] using he

include hH hf hW hpos in
/-- The coordinate norm and the paper norm bound one another with constants one and two. -/
theorem sourceXNorm_bounds (u : Lp ℂ 2 μ) :
    ‖u‖ ≤ sourceXNorm μ H f W u ∧ sourceXNorm μ H f W u ≤ 2 * ‖u‖ := by
  obtain ⟨⟨h0, hh⟩, hm, hu⟩ := sourceDecode_lp_rep hH hf hW hpos u
  have hnorm : lpNorm (sourceEncode H f W (sourceDecode H f W u)) 2 μ = ‖u‖ :=
    (norm_toLp_sourceEncode hm).symm.trans (congrArg (fun v : Lp ℂ 2 μ ↦ ‖v‖) hu)
  simpa only [sourceXNorm, hnorm] using sourceEncode_norm_bounds hpos h0 hh

/-- The coordinate source norm is nonnegative. -/
theorem sourceXNorm_nonneg (u : Lp ℂ 2 μ) : 0 ≤ sourceXNorm μ H f W u := by
  exact add_nonneg lpNorm_nonneg lpNorm_nonneg

include hH hf hW hpos in
/-- The coordinate source norm vanishes precisely at zero. -/
theorem sourceXNorm_eq_zero_iff (u : Lp ℂ 2 μ) :
    sourceXNorm μ H f W u = 0 ↔ u = 0 := by
  have hb := sourceXNorm_bounds hH hf hW hpos u
  constructor
  · intro hu
    exact norm_eq_zero.mp (le_antisymm (hu ▸ hb.1) (norm_nonneg u))
  · rintro rfl
    exact le_antisymm (by simpa only [norm_zero, mul_zero] using hb.2) (sourceXNorm_nonneg _)

private theorem sourceX_add_le {F G : ℝ × Space → ℂ}
    (h0 : MemLp (sourceX0Profile H W F) 2 μ)
    (hh : MemLp (sourceHighProfile H f F) 2 μ) :
    sourceX μ H f W (F + G) ≤ sourceX μ H f W F + sourceX μ H f W G := by
  have hAdd0 : sourceX0Profile H W (F + G) =
      sourceX0Profile H W F + sourceX0Profile H W G := by
    funext z
    simp only [sourceX0Profile, Pi.add_apply, smul_add]
  have hAddHigh : sourceHighProfile H f (F + G) =
      sourceHighProfile H f F + sourceHighProfile H f G := by
    funext z
    by_cases hz : z ∈ sourceHighSet H
    · simp only [sourceHighProfile, Set.indicator_of_mem hz, Pi.add_apply, smul_add]
    · simp only [sourceHighProfile, Set.indicator_of_notMem hz, Pi.add_apply, add_zero]
  simp only [sourceX, sourceX0, sourceXHigh, hAdd0, hAddHigh]
  rw [add_add_add_comm]
  exact add_le_add (lpNorm_add_le h0 fact_one_le_two_ennreal.elim)
    (lpNorm_add_le hh fact_one_le_two_ennreal.elim)

include hH hf hW hpos in
/-- The coordinate source norm satisfies the triangle inequality. -/
theorem sourceXNorm_add_le (u v : Lp ℂ 2 μ) :
    sourceXNorm μ H f W (u + v) ≤ sourceXNorm μ H f W u + sourceXNorm μ H f W v := by
  have hd : sourceDecode H f W ⇑(u + v) =ᵐ[μ] sourceDecode H f W u + sourceDecode H f W v := by
    filter_upwards [Lp.coeFn_add u v] with z hz
    simp only [sourceDecode, Pi.add_apply, hz, smul_add]
  obtain ⟨⟨h0, hh⟩, _⟩ := sourceDecode_lp_rep hH hf hW hpos u
  rw [sourceXNorm, sourceX_congr_ae hd]
  exact sourceX_add_le h0 hh

/-- The coordinate source norm is absolutely homogeneous over complex scalars. -/
theorem sourceXNorm_smul (c : ℂ) (u : Lp ℂ 2 μ) :
    sourceXNorm μ H f W (c • u) = ‖c‖ * sourceXNorm μ H f W u := by
  have hd : sourceDecode H f W ⇑(c • u) =ᵐ[μ] c • sourceDecode H f W u := by
    filter_upwards [Lp.coeFn_smul c u] with z hz
    simp only [sourceDecode, hz, Pi.smul_apply, smul_comm _ c]
  have hSmul0 (F : ℝ × Space → ℂ) :
      sourceX0Profile H W (c • F) = c • sourceX0Profile H W F := by
    funext z
    simp only [sourceX0Profile, Pi.smul_apply, smul_comm _ c]
  have hSmulHigh (F : ℝ × Space → ℂ) :
      sourceHighProfile H f (c • F) = c • sourceHighProfile H f F := by
    funext z
    by_cases hz : z ∈ sourceHighSet H
    · simp only [sourceHighProfile, Set.indicator_of_mem hz, Pi.smul_apply, smul_comm _ c]
    · simp only [sourceHighProfile, Set.indicator_of_notMem hz, Pi.smul_apply, smul_zero]
  rw [sourceXNorm, sourceX_congr_ae hd]
  simp only [sourceXNorm, sourceX, sourceX0, sourceXHigh, hSmul0,
    hSmulHigh, lpNorm_const_smul, coe_nnNorm, mul_add]

include hH hf hW hpos in
/-- Source-norm distances are bounded below by the coordinate distance and above
by twice that distance. -/
theorem sourceXNorm_sub_bounds (u v : Lp ℂ 2 μ) :
    dist u v ≤ sourceXNorm μ H f W (u - v) ∧
      sourceXNorm μ H f W (u - v) ≤ 2 * dist u v := by
  simpa only [dist_eq_norm] using sourceXNorm_bounds hH hf hW hpos (u - v)

include hH hf hW hpos in
/-- The reverse triangle inequality in the paper norm. -/
theorem abs_sub_sourceXNorm_le (u v : Lp ℂ 2 μ) :
    |sourceXNorm μ H f W u - sourceXNorm μ H f W v| ≤ sourceXNorm μ H f W (u - v) := by
  have hle (a b : Lp ℂ 2 μ) :
      sourceXNorm μ H f W a - sourceXNorm μ H f W b ≤ sourceXNorm μ H f W (a - b) := by
    apply sub_le_iff_le_add.mpr
    simpa only [sub_add_cancel] using sourceXNorm_add_le hH hf hW hpos (a - b) b
  have hsym : sourceXNorm μ H f W (v - u) = sourceXNorm μ H f W (u - v) := by
    rw [← neg_sub u v, ← neg_one_smul ℂ, sourceXNorm_smul, norm_neg, norm_one, one_mul]
  exact abs_sub_le_iff.mpr ⟨hle u v, hsym ▸ hle v u⟩

include hH hf hW hpos in
/-- The paper norm is 2-Lipschitz in the coordinate metric. -/
theorem lipschitzWith_sourceXNorm : LipschitzWith 2 (sourceXNorm μ H f W) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [Real.dist_eq]
  exact (abs_sub_sourceXNorm_le hH hf hW hpos u v).trans
    (sourceXNorm_sub_bounds hH hf hW hpos u v).2

include hH hf hW hpos in
/-- The closed unit ball of the paper norm is closed in weighted L² coordinates. -/
theorem isClosed_sourceXNorm_unitBall :
    IsClosed {u : Lp ℂ 2 μ | sourceXNorm μ H f W u ≤ 1} :=
  isClosed_le (lipschitzWith_sourceXNorm hH hf hW hpos).continuous continuous_const

include hH hf hW hpos in
/-- The paper's closed unit ball is complete in the inherited coordinate metric. -/
theorem isComplete_sourceXNorm_unitBall :
    IsComplete {u : Lp ℂ 2 μ | sourceXNorm μ H f W u ≤ 1} :=
  (isClosed_sourceXNorm_unitBall hH hf hW hpos).isComplete

include hH hf hW hpos in
/-- The unit ball subtype is a complete space in the inherited coordinate metric. -/
theorem completeSpace_sourceXNorm_unitBall :
    CompleteSpace {u : Lp ℂ 2 μ // sourceXNorm μ H f W u ≤ 1} :=
  (isComplete_sourceXNorm_unitBall hH hf hW hpos).completeSpace_coe

end NLW
