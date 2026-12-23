module

public import NLW.Scalar.SourceCoordinates
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-! # Continuous multilinear operators in weighted source coordinates

Separate real linearity almost everywhere and a product bound in the source
norm give a continuous multilinear operator on the encoded profiles.
-/

public section

open Filter Function MeasureTheory
open scoped BigOperators ENNReal

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {l : ℕ} {μ : Measure (ℝ × Space)} {H f : ℝ → ℝ}
  {W : ℝ × Space → ℝ} {C : ℝ}

section

variable (T : (Fin l → E) → ℝ × Space → ℂ)
  (hH : Measurable H) (hf : Measurable f) (hW : Measurable W)
  (hpos : ∀ᵐ z ∂μ, 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W z)
  (hmem : ∀ u, MemLp (sourceX0Profile H W (T u)) 2 μ ∧
    MemLp (sourceHighProfile H f (T u)) 2 μ)

include hH hf hW hpos hmem in
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem memLp_encodedProfile (u : Fin l → E) :
    MemLp (sourceEncode H f W (T u)) 2 μ :=
  (memLp_sourceEncode_iff hH hf hW hpos).2 (hmem u)

variable
  (hadd : ∀ (u : Fin l → E) (i : Fin l) (x y : E),
    T (update u i (x + y)) =ᵐ[μ] T (update u i x) + T (update u i y))
  (hsmul : ∀ (u : Fin l → E) (i : Fin l) (c : ℝ) (x : E),
    T (update u i (c • x)) =ᵐ[μ] c • T (update u i x))
  (hbound : ∀ u, sourceX μ H f W (T u) ≤ C * ∏ i, ‖u i‖)

private noncomputable def sourceEncodedMultilinear : (Fin l → E) →ₘₗ[ℝ] Lp ℂ 2 μ := by
  let value := fun v ↦ (memLp_encodedProfile T hH hf hW hpos hmem v).toLp
    (sourceEncode H f W (T v))
  refine MultilinearMap.mk' value ?_ ?_
  · intro u i x y
    apply Lp.ext
    filter_upwards [(memLp_encodedProfile T hH hf hW hpos hmem (update u i (x + y))).coeFn_toLp,
      (memLp_encodedProfile T hH hf hW hpos hmem (update u i x)).coeFn_toLp,
      (memLp_encodedProfile T hH hf hW hpos hmem (update u i y)).coeFn_toLp,
      Lp.coeFn_add (value (update u i x)) (value (update u i y)), hadd u i x y]
      with z hxy hx hy hsum hT
    rw [hsum, Pi.add_apply, hx, hy, hxy]
    change sourceTotalWeight H f W z • T (update u i (x + y)) z = _
    rw [hT, Pi.add_apply, smul_add]
    rfl
  · intro u i c x
    change value (update u i (c • x)) = c • value (update u i x)
    apply Lp.ext
    filter_upwards [(memLp_encodedProfile T hH hf hW hpos hmem (update u i (c • x))).coeFn_toLp,
      (memLp_encodedProfile T hH hf hW hpos hmem (update u i x)).coeFn_toLp,
      Lp.coeFn_smul c (value (update u i x)), hsmul u i c x] with z hcx hx hscale hT
    rw [hscale, Pi.smul_apply, hx, hcx]
    change sourceTotalWeight H f W z • T (update u i (c • x)) z = _
    rw [hT, Pi.smul_apply, smul_comm]
    rfl

include hbound in
private theorem norm_sourceEncodedMultilinear_apply_le (u : Fin l → E) :
    ‖sourceEncodedMultilinear T hH hf hW hpos hmem hadd hsmul u‖ ≤
      C * ∏ i, ‖u i‖ := by
  change ‖(memLp_encodedProfile T hH hf hW hpos hmem u).toLp
    (sourceEncode H f W (T u))‖ ≤ _
  rw [norm_toLp_sourceEncode]
  exact (sourceEncode_norm_bounds hpos (hmem u).1 (hmem u).2).1.trans (hbound u)

/-- Encode a separately real-linear family of source profiles as an actual continuous
multilinear map. Linearity of the raw representatives is required almost everywhere
for each choice of inputs. -/
noncomputable def sourceEncodedOperator : ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ E)
    (Lp ℂ 2 μ) :=
  (sourceEncodedMultilinear T hH hf hW hpos hmem hadd hsmul).mkContinuous C
    (norm_sourceEncodedMultilinear_apply_le T hH hf hW hpos hmem hadd hsmul hbound)

/-- Evaluation gives exactly the L² class of the encoded profile. -/
theorem sourceEncodedOperator_apply (u : Fin l → E)
    (hu : MemLp (sourceEncode H f W (T u)) 2 μ) :
    sourceEncodedOperator T hH hf hW hpos hmem hadd hsmul hbound u =
      hu.toLp (sourceEncode H f W (T u)) := by
  unfold sourceEncodedOperator
  rfl

/-- The operator norm is bounded by the same nonnegative constant as the source norm. -/
theorem norm_sourceEncodedOperator_le (hC : 0 ≤ C) :
    ‖sourceEncodedOperator T hH hf hW hpos hmem hadd hsmul hbound‖ ≤ C := by
  unfold sourceEncodedOperator
  exact MultilinearMap.mkContinuous_norm_le _ hC _

/-- The encoded operator recovers the input family's raw profile almost everywhere
after decoding each output. -/
theorem sourceDecode_sourceEncodedOperator_ae (u : Fin l → E) :
    sourceDecode H f W (sourceEncodedOperator T hH hf hW hpos hmem hadd hsmul hbound u)
      =ᵐ[μ] T u := by
  let hu := memLp_encodedProfile T hH hf hW hpos hmem u
  rw [sourceEncodedOperator_apply T hH hf hW hpos hmem hadd hsmul hbound u hu]
  refine EventuallyEq.trans ?_ (sourceDecode_encode_ae (f := f) hpos)
  filter_upwards [hu.coeFn_toLp] with z hz
  rw [sourceDecode, sourceDecode, hz]

/-- A continuous multilinear map equals the encoded operator exactly when its decoded
outputs represent the specified source profiles almost everywhere. -/
theorem eq_sourceEncodedOperator_iff
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ E) (Lp ℂ 2 μ)) :
    A = sourceEncodedOperator T hH hf hW hpos hmem hadd hsmul hbound ↔
      ∀ u, sourceDecode H f W (A u) =ᵐ[μ] T u := by
  constructor
  · rintro rfl u
    exact sourceDecode_sourceEncodedOperator_ae T hH hf hW hpos hmem hadd hsmul hbound u
  · intro h
    apply ContinuousMultilinearMap.ext
    intro u
    apply Lp.ext
    have hdecode := (h u).trans
      (sourceDecode_sourceEncodedOperator_ae T hH hf hW hpos hmem hadd hsmul hbound u).symm
    have hencode := (sourceEncode_ae_eq_iff (f := f) hpos).2 hdecode
    exact (sourceEncode_decode_ae (f := f) hpos).symm.trans (hencode.trans (sourceEncode_decode_ae (f := f) hpos))

end

end NLW
