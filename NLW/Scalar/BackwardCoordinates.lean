module

public import NLW.Scalar.BackwardSlope
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

import all NLW.Scalar.BackwardSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.NormNum

/-! # Weighted L² coordinates for the simultaneous backward estimate

In Section 9.3 a single source is tested at four weighted spatial orders. Their sum multiplier
realizes the common source space in ordinary complex L². The same construction applies to the
solution and its time derivative.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal

namespace NLW

/-- The multiplier for a pair `(j,l)`, at spatial order `j - loss`.
The source and time derivative use loss one, and the solution uses loss zero. -/
@[expose] noncomputable def backwardCoordinateWeight (U : ℤ → ℝ → ℝ)
    (loss : ℤ) (p : ℤ × ℤ) (z : ℝ × Space) : ℝ :=
  U p.2 z.1 * japaneseBracket z.2 ^ (p.1 - loss)

/-- The sum of the four multipliers in the common weighted L² space. -/
@[expose] noncomputable def backwardTotalWeight (U : ℤ → ℝ → ℝ) (loss : ℤ)
    (z : ℝ × Space) : ℝ :=
  ∑ p ∈ backwardWavePairs, backwardCoordinateWeight U loss p z

/-- Multiply the raw function by the sum weight to encode it in ordinary L². -/
@[expose] noncomputable def backwardEncode (U : ℤ → ℝ → ℝ) (loss : ℤ)
    (F : ℝ × Space → ℂ) (z : ℝ × Space) : ℂ :=
  backwardTotalWeight U loss z • F z

/-- Divide an ordinary L² representative by the sum weight. -/
@[expose] noncomputable def backwardDecode (U : ℤ → ℝ → ℝ) (loss : ℤ)
    (u : ℝ × Space → ℂ) (z : ℝ × Space) : ℂ :=
  (backwardTotalWeight U loss z)⁻¹ • u z

variable {μ : Measure (ℝ × Space)} {U : ℤ → ℝ → ℝ} {loss : ℤ}
variable {F : ℝ × Space → ℂ}

/-- Each backward multiplier is measurable when its time weight is measurable. -/
theorem measurable_backwardCoordinateWeight {p : ℤ × ℤ} (hU : Measurable (U p.2)) :
    Measurable (backwardCoordinateWeight U loss p) := by
  have hbracket : Measurable (fun z : ℝ × Space ↦ japaneseBracket z.2) :=
    lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd
  exact (hU.comp measurable_fst).mul (hbracket.pow_const _)

/-- The total multiplier is measurable when all four time weights are measurable. -/
theorem measurable_backwardTotalWeight
    (hU : ∀ p ∈ backwardWavePairs, Measurable (U p.2)) :
    Measurable (backwardTotalWeight U loss) :=
  Finset.measurable_fun_sum _ fun p hp ↦ measurable_backwardCoordinateWeight (hU p hp)

private theorem backwardWavePairs_card : backwardWavePairs.card = 4 := by
  norm_num [backwardWavePairs, Finset.card_insert_of_notMem]

private theorem backwardCoordinateWeight_pos {p : ℤ × ℤ} {z : ℝ × Space}
    (h : 0 < U p.2 z.1) : 0 < backwardCoordinateWeight U loss p z :=
  mul_pos h (zpow_pos (japaneseBracket_pos z.2) _)

private theorem backwardCoordinateWeight_le_total {p : ℤ × ℤ} {z : ℝ × Space}
    (hp : p ∈ backwardWavePairs) (hz : ∀ q ∈ backwardWavePairs, 0 < U q.2 z.1) :
    backwardCoordinateWeight U loss p z ≤ backwardTotalWeight U loss z :=
  Finset.single_le_sum (fun q hq ↦ (backwardCoordinateWeight_pos (hz q hq)).le) hp

/-- The sum multiplier is strictly positive at every point where the four
time weights are positive. -/
theorem backwardTotalWeight_pos {z : ℝ × Space}
    (hz : ∀ p ∈ backwardWavePairs, 0 < U p.2 z.1) :
    0 < backwardTotalWeight U loss z := by
  have hp : ((0, 0) : ℤ × ℤ) ∈ backwardWavePairs := by simp [backwardWavePairs]
  exact (backwardCoordinateWeight_pos (hz _ hp)).trans_le
    (backwardCoordinateWeight_le_total hp hz)

variable (hU : ∀ p ∈ backwardWavePairs, Measurable (U p.2))
variable (hpos : ∀ᵐ z ∂μ, ∀ p ∈ backwardWavePairs, 0 < U p.2 z.1)

private theorem backwardEncode_eq_sum :
    backwardEncode U loss F =
      ∑ p ∈ backwardWavePairs, fun z ↦ backwardCoordinateWeight U loss p z • F z := by
  funext z
  rw [backwardEncode, backwardTotalWeight, Finset.sum_smul, Finset.sum_apply]

include hpos in
/-- Dividing by the total weight inverts the encoding almost everywhere. -/
theorem backwardDecode_encode_ae :
    backwardDecode U loss (backwardEncode U loss F) =ᵐ[μ] F := by
  filter_upwards [hpos] with z hz
  rw [backwardDecode, backwardEncode, ← mul_smul,
    inv_mul_cancel₀ (backwardTotalWeight_pos hz).ne', one_smul]

include hpos in
/-- Encoding the decoded representative recovers the original function almost everywhere. -/
theorem backwardEncode_decode_ae {u : ℝ × Space → ℂ} :
    backwardEncode U loss (backwardDecode U loss u) =ᵐ[μ] u := by
  filter_upwards [hpos] with z hz
  rw [backwardEncode, backwardDecode, ← mul_smul,
    mul_inv_cancel₀ (backwardTotalWeight_pos hz).ne', one_smul]

include hpos in
private theorem ae_norm_backwardCoordinate_le_encode {p : ℤ × ℤ}
    (hp : p ∈ backwardWavePairs) :
    ∀ᵐ z ∂μ, ‖backwardCoordinateWeight U loss p z • F z‖ ≤ ‖backwardEncode U loss F z‖ := by
  filter_upwards [hpos] with z hz
  rw [backwardEncode, norm_smul, norm_smul,
    Real.norm_of_nonneg (backwardCoordinateWeight_pos (hz p hp)).le,
    Real.norm_of_nonneg (backwardTotalWeight_pos hz).le]
  exact mul_le_mul_of_nonneg_right (backwardCoordinateWeight_le_total hp hz) (norm_nonneg _)

include hU hpos in
/-- Encoding is square integrable exactly when every weighted component is
square integrable, for arbitrary raw functions. -/
theorem memLp_backwardEncode_iff :
    MemLp (backwardEncode U loss F) 2 μ ↔
      ∀ p ∈ backwardWavePairs,
        MemLp (fun z ↦ backwardCoordinateWeight U loss p z • F z) 2 μ := by
  constructor
  · intro hF p hp
    have hdecode : AEStronglyMeasurable
        (backwardDecode U loss (backwardEncode U loss F)) μ :=
      (measurable_backwardTotalWeight hU (loss := loss)).inv.aestronglyMeasurable.smul
        hF.aestronglyMeasurable
    have hraw := hdecode.congr (backwardDecode_encode_ae hpos)
    exact hF.of_le ((measurable_backwardCoordinateWeight (hU p hp)).aestronglyMeasurable.smul hraw)
      (ae_norm_backwardCoordinate_le_encode hpos hp)
  · intro hF
    rw [backwardEncode_eq_sum]
    exact memLp_finsetSum' _ hF

include hU hpos in
/-- Each weighted L² norm is bounded by the L² norm for the total weight. -/
theorem lpNorm_backwardCoordinate_le_encode {p : ℤ × ℤ}
    (hp : p ∈ backwardWavePairs) (hF : MemLp (backwardEncode U loss F) 2 μ) :
    lpNorm (fun z ↦ backwardCoordinateWeight U loss p z • F z) 2 μ ≤
      lpNorm (backwardEncode U loss F) 2 μ := by
  have hc := (memLp_backwardEncode_iff hU hpos).1 hF p hp
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hF.eLpNorm_ne_top
    (eLpNorm_mono_ae hc.aestronglyMeasurable (ae_norm_backwardCoordinate_le_encode hpos hp))

include hU hpos in
/-- The norm of the total encoding is at most the sum of the four norms.
The sum is at most four times the norm of the total encoding. -/
theorem backwardEncode_norm_bounds
    (hF : ∀ p ∈ backwardWavePairs,
      MemLp (fun z ↦ backwardCoordinateWeight U loss p z • F z) 2 μ) :
    lpNorm (backwardEncode U loss F) 2 μ ≤
      (∑ p ∈ backwardWavePairs, lpNorm (fun z ↦ backwardCoordinateWeight U loss p z • F z) 2 μ) ∧
    (∑ p ∈ backwardWavePairs, lpNorm (fun z ↦ backwardCoordinateWeight U loss p z • F z) 2 μ) ≤
      4 * lpNorm (backwardEncode U loss F) 2 μ := by
  have he := (memLp_backwardEncode_iff hU hpos).2 hF
  constructor
  · rw [backwardEncode_eq_sum]
    exact lpNorm_sum_le hF fact_one_le_two_ennreal.elim
  · calc
      _ ≤ ∑ _p ∈ backwardWavePairs, lpNorm (backwardEncode U loss F) 2 μ :=
        Finset.sum_le_sum fun _ hp ↦ lpNorm_backwardCoordinate_le_encode hU hpos hp he
      _ = _ := by rw [Finset.sum_const, backwardWavePairs_card, nsmul_eq_mul, Nat.cast_ofNat]

private theorem memLp_boundedWeight {w : ℝ × Space → ℝ} (hw : Measurable w)
    (hb : ∀ᵐ z ∂μ, ‖w z‖ ≤ 1) (u : Lp ℂ 2 μ) :
    MemLp (fun z ↦ w z • u z) 2 μ := by
  apply (Lp.memLp u).of_le (hw.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u))
  filter_upwards [hb] with z hz
  change ‖w z • u z‖ ≤ ‖u z‖
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) hz

private noncomputable def boundedWeightLinearMap {w : ℝ × Space → ℝ} (hw : Measurable w)
    (hb : ∀ᵐ z ∂μ, ‖w z‖ ≤ 1) : Lp ℂ 2 μ →ₗ[ℝ] Lp ℂ 2 μ where
  toFun u := (memLp_boundedWeight hw hb u).toLp (fun z ↦ w z • u z)
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(memLp_boundedWeight hw hb (u + v)).coeFn_toLp,
      (memLp_boundedWeight hw hb u).coeFn_toLp, (memLp_boundedWeight hw hb v).coeFn_toLp,
      Lp.coeFn_add u v, Lp.coeFn_add ((memLp_boundedWeight hw hb u).toLp _)
        ((memLp_boundedWeight hw hb v).toLp _)] with z huv hu hv hadd hsum
    rw [hsum, huv, Pi.add_apply, hadd, Pi.add_apply, hu, hv, smul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(memLp_boundedWeight hw hb (c • u)).coeFn_toLp,
      (memLp_boundedWeight hw hb u).coeFn_toLp, Lp.coeFn_smul c u,
      Lp.coeFn_smul c ((memLp_boundedWeight hw hb u).toLp _)] with z hcu hu hsmul hscaled
    rw [RingHom.id_apply, hscaled, hcu, Pi.smul_apply, hsmul, Pi.smul_apply, hu, smul_comm]

private theorem boundedWeightLinearMap_ae {w : ℝ × Space → ℝ} (hw : Measurable w)
    (hb : ∀ᵐ z ∂μ, ‖w z‖ ≤ 1) (u : Lp ℂ 2 μ) :
    boundedWeightLinearMap hw hb u =ᵐ[μ] fun z ↦ w z • u z :=
  (memLp_boundedWeight hw hb u).coeFn_toLp

private theorem norm_boundedWeightLinearMap_le {w : ℝ × Space → ℝ} (hw : Measurable w)
    (hb : ∀ᵐ z ∂μ, ‖w z‖ ≤ 1) (u : Lp ℂ 2 μ) :
    ‖boundedWeightLinearMap hw hb u‖ ≤ 1 * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [boundedWeightLinearMap_ae hw hb u, hb] with z hz hbound
  rw [hz, norm_smul]
  exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)

include hpos in
private theorem ae_norm_backwardRatio_le_one {p : ℤ × ℤ} (hp : p ∈ backwardWavePairs) :
    ∀ᵐ z ∂μ, ‖backwardCoordinateWeight U loss p z / backwardTotalWeight U loss z‖ ≤ 1 := by
  filter_upwards [hpos] with z hz
  have ht : 0 < backwardTotalWeight U loss z := backwardTotalWeight_pos hz
  rw [Real.norm_of_nonneg (div_nonneg (backwardCoordinateWeight_pos (hz p hp)).le ht.le)]
  exact (div_le_one₀ ht).2 (backwardCoordinateWeight_le_total hp hz)

/-- A coordinate is recovered by multiplying by its share of the total weight.
This gives a real-linear contraction on ordinary complex L². -/
noncomputable def backwardCoordinate
    (hU : ∀ p ∈ backwardWavePairs, Measurable (U p.2))
    (hpos : ∀ᵐ z ∂μ, ∀ p ∈ backwardWavePairs, 0 < U p.2 z.1)
    {loss : ℤ} (p : ↥backwardWavePairs) : Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ :=
  let hw := (measurable_backwardCoordinateWeight (hU p p.property) (loss := loss)).div
    (measurable_backwardTotalWeight hU)
  let hb := ae_norm_backwardRatio_le_one hpos (loss := loss) p.property
  (boundedWeightLinearMap hw hb).mkContinuous 1 (norm_boundedWeightLinearMap_le hw hb)

/-- A coordinate operator acts on a representative by multiplying by the coordinate's
weight divided by the total weight. -/
theorem backwardCoordinate_ae_ratio (p : ↥backwardWavePairs) (u : Lp ℂ 2 μ) :
    backwardCoordinate hU hpos (loss := loss) p u =ᵐ[μ]
      fun z ↦ (backwardCoordinateWeight U loss p z / backwardTotalWeight U loss z) • u z :=
  boundedWeightLinearMap_ae
    ((measurable_backwardCoordinateWeight (hU p p.property)).div (measurable_backwardTotalWeight hU))
    (ae_norm_backwardRatio_le_one hpos p.property) u

/-- Each coordinate operator has operator norm at most one. -/
theorem norm_backwardCoordinate_le_one (p : ↥backwardWavePairs) :
    ‖backwardCoordinate hU hpos (loss := loss) p‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [backwardCoordinate_ae_ratio hU hpos (loss := loss) p u,
    ae_norm_backwardRatio_le_one hpos (loss := loss) p.property] with z hz hbound
  rw [hz, norm_smul]
  exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)

/-- The coordinate is the class of the individually weighted decoded value. -/
theorem backwardCoordinate_ae_decode (p : ↥backwardWavePairs) (u : Lp ℂ 2 μ) :
    backwardCoordinate hU hpos (loss := loss) p u =ᵐ[μ]
      fun z ↦ backwardCoordinateWeight U loss p z • backwardDecode U loss u z := by
  refine (backwardCoordinate_ae_ratio hU hpos (loss := loss) p u).trans (ae_of_all μ fun z ↦ ?_)
  change (backwardCoordinateWeight U loss p z / backwardTotalWeight U loss z) • u z =
    backwardCoordinateWeight U loss p z • ((backwardTotalWeight U loss z)⁻¹ • u z)
  rw [div_eq_mul_inv, mul_smul]

/-- The coordinate norm is precisely the L² norm of the decoded value in that weight. -/
theorem norm_backwardCoordinate_eq_lpNorm (p : ↥backwardWavePairs) (u : Lp ℂ 2 μ) :
    ‖backwardCoordinate hU hpos (loss := loss) p u‖ =
      lpNorm (fun z ↦ backwardCoordinateWeight U loss p z • backwardDecode U loss u z) 2 μ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (backwardCoordinate_ae_decode hU hpos p u), toReal_eLpNorm]

include hU hpos in
/-- Every L² point has a decoded representative in the common weighted space,
whose encoding returns the given point. -/
theorem backwardDecode_lp_rep (u : Lp ℂ 2 μ) :
    (∀ p ∈ backwardWavePairs,
      MemLp (fun z ↦ backwardCoordinateWeight U loss p z • backwardDecode U loss u z) 2 μ) ∧
    ∃ h : MemLp (backwardEncode U loss (backwardDecode U loss u)) 2 μ,
      h.toLp (backwardEncode U loss (backwardDecode U loss u)) = u := by
  have he := backwardEncode_decode_ae hpos (loss := loss) (u := u)
  have hm := MemLp.ae_eq he.symm (Lp.memLp u)
  exact ⟨(memLp_backwardEncode_iff hU hpos).1 hm, hm, Lp.ext (hm.coeFn_toLp.trans he)⟩

/-- Applying a coordinate operator to an encoded source recovers that weighted
source as an almost-everywhere class. -/
theorem backwardCoordinate_toLp_ae (p : ↥backwardWavePairs)
    (hF : MemLp (backwardEncode U loss F) 2 μ) :
    backwardCoordinate hU hpos (loss := loss) p (hF.toLp (backwardEncode U loss F)) =ᵐ[μ]
      fun z ↦ backwardCoordinateWeight U loss p z • F z := by
  refine (backwardCoordinate_ae_decode hU hpos p _).trans ?_
  filter_upwards [hF.coeFn_toLp, backwardDecode_encode_ae hpos (loss := loss) (F := F)]
    with z htoLp hdecode
  change backwardCoordinateWeight U loss p z •
      ((backwardTotalWeight U loss z)⁻¹ • hF.toLp (backwardEncode U loss F) z) =
    backwardCoordinateWeight U loss p z • F z
  rw [htoLp]
  exact congrArg (backwardCoordinateWeight U loss p z • ·) hdecode

/-- The norm of each recovered source coordinate is the corresponding
weighted source norm. -/
theorem norm_backwardCoordinate_toLp (p : ↥backwardWavePairs)
    (hF : MemLp (backwardEncode U loss F) 2 μ) :
    ‖backwardCoordinate hU hpos (loss := loss) p (hF.toLp (backwardEncode U loss F))‖ =
      lpNorm (fun z ↦ backwardCoordinateWeight U loss p z • F z) 2 μ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (backwardCoordinate_toLp_ae hU hpos p hF), toReal_eLpNorm]

/-- The norm of the encoded class is the L² norm of the total weighted function. -/
theorem norm_toLp_backwardEncode (hF : MemLp (backwardEncode U loss F) 2 μ) :
    ‖hF.toLp (backwardEncode U loss F)‖ = lpNorm (backwardEncode U loss F) 2 μ := by
  rw [Lp.norm_toLp, toReal_eLpNorm]

include hpos in
/-- Two raw sources give the same encoding exactly when they agree almost everywhere. -/
theorem backwardEncode_ae_eq_iff {G : ℝ × Space → ℂ} :
    backwardEncode U loss F =ᵐ[μ] backwardEncode U loss G ↔ F =ᵐ[μ] G := by
  constructor
  · intro h
    have hd : backwardDecode U loss (backwardEncode U loss F) =ᵐ[μ]
        backwardDecode U loss (backwardEncode U loss G) := by
      filter_upwards [h] with z hz
      rw [backwardDecode, backwardDecode, hz]
    exact (backwardDecode_encode_ae hpos).symm.trans (hd.trans (backwardDecode_encode_ae hpos))
  · intro h
    filter_upwards [h] with z hz
    rw [backwardEncode, backwardEncode, hz]

/-- The four decoded coordinates add up to the common L² point. -/
theorem sum_backwardCoordinate (u : Lp ℂ 2 μ) :
    (∑ p : ↥backwardWavePairs, backwardCoordinate hU hpos (loss := loss) p u) = u := by
  apply Lp.ext
  have hsum :
      (∑ p : ↥backwardWavePairs, (backwardCoordinate hU hpos (loss := loss) p u : _ → ℂ)) =ᵐ[μ]
        ∑ p : ↥backwardWavePairs, fun z ↦
          backwardCoordinateWeight U loss p z • backwardDecode U loss u z :=
    eventuallyEq_sum fun p _ ↦ backwardCoordinate_ae_decode hU hpos p u
  refine ((Lp.coeFn_finsetSum _ _).trans hsum).trans ?_
  have he := backwardEncode_decode_ae hpos (loss := loss) (u := u)
  filter_upwards [he] with z hz
  rw [Finset.sum_apply, ← Finset.attach_eq_univ,
    Finset.sum_attach backwardWavePairs
      (fun p ↦ backwardCoordinateWeight U loss p z • backwardDecode U loss u z),
    ← Finset.sum_smul]
  exact hz

/-- The sum of the four coordinate norms is equivalent to the common L² norm. -/
theorem norm_backwardCoordinate_sum_bounds (u : Lp ℂ 2 μ) :
    ‖u‖ ≤ (∑ p : ↥backwardWavePairs, ‖backwardCoordinate hU hpos (loss := loss) p u‖) ∧
    (∑ p : ↥backwardWavePairs, ‖backwardCoordinate hU hpos (loss := loss) p u‖) ≤ 4 * ‖u‖ := by
  constructor
  · conv_lhs => rw [← sum_backwardCoordinate hU hpos (loss := loss) u]
    exact norm_sum_le _ _
  · calc
      _ ≤ ∑ _p : ↥backwardWavePairs, ‖u‖ := by
        apply Finset.sum_le_sum
        intro p _
        exact (ContinuousLinearMap.le_opNorm _ u).trans
          (mul_le_of_le_one_left (norm_nonneg _) (norm_backwardCoordinate_le_one hU hpos p))
      _ = _ := by
        rw [← Finset.attach_eq_univ, Finset.sum_const, Finset.card_attach,
          backwardWavePairs_card, nsmul_eq_mul, Nat.cast_ofNat]

/-- The total solution multiplier is one Japanese bracket times the total
source and time derivative multiplier. -/
theorem backwardTotalWeight_zero_eq (z : ℝ × Space) :
    backwardTotalWeight U 0 z = japaneseBracket z.2 * backwardTotalWeight U 1 z := by
  rw [backwardTotalWeight, backwardTotalWeight, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [backwardCoordinateWeight, backwardCoordinateWeight, sub_zero]
  have he := zpow_add_one₀ (japaneseBracket_pos z.2).ne' (p.1 - 1)
  rw [sub_add_cancel] at he
  rw [he, ← mul_assoc, mul_comm _ (japaneseBracket z.2)]

include hU hpos in
/-- The solution at order `j` and a time derivative representative at order
`j - 1` have two total encodings, equivalent to joint membership at all four pairs. -/
theorem memLp_backwardOutput_iff {v dv : ℝ × Space → ℂ} :
    (MemLp (backwardEncode U 0 v) 2 μ ∧ MemLp (backwardEncode U 1 dv) 2 μ) ↔
      ∀ p ∈ backwardWavePairs,
        MemLp (fun z ↦ backwardCoordinateWeight U 0 p z • v z) 2 μ ∧
        MemLp (fun z ↦ backwardCoordinateWeight U 1 p z • dv z) 2 μ := by
  rw [memLp_backwardEncode_iff hU hpos, memLp_backwardEncode_iff hU hpos]
  exact ⟨fun ⟨hv, hdv⟩ p hp ↦ ⟨hv p hp, hdv p hp⟩,
    fun h ↦ ⟨fun p hp ↦ (h p hp).1, fun p hp ↦ (h p hp).2⟩⟩

include hU hpos in
/-- The sum of the two total output norms is equivalent to the sum of all
eight output norms at the four backward pairs. -/
theorem backwardOutput_norm_bounds {v dv : ℝ × Space → ℂ}
    (hv : MemLp (backwardEncode U 0 v) 2 μ) (hdv : MemLp (backwardEncode U 1 dv) 2 μ) :
    lpNorm (backwardEncode U 0 v) 2 μ + lpNorm (backwardEncode U 1 dv) 2 μ ≤
      (∑ p ∈ backwardWavePairs,
        (lpNorm (fun z ↦ backwardCoordinateWeight U 0 p z • v z) 2 μ +
          lpNorm (fun z ↦ backwardCoordinateWeight U 1 p z • dv z) 2 μ)) ∧
    (∑ p ∈ backwardWavePairs,
        (lpNorm (fun z ↦ backwardCoordinateWeight U 0 p z • v z) 2 μ +
          lpNorm (fun z ↦ backwardCoordinateWeight U 1 p z • dv z) 2 μ)) ≤
      4 * (lpNorm (backwardEncode U 0 v) 2 μ + lpNorm (backwardEncode U 1 dv) 2 μ) := by
  have hs := backwardEncode_norm_bounds hU hpos ((memLp_backwardEncode_iff hU hpos).1 hv)
  have hd := backwardEncode_norm_bounds hU hpos ((memLp_backwardEncode_iff hU hpos).1 hdv)
  rw [Finset.sum_add_distrib, mul_add]
  exact ⟨add_le_add hs.1 hd.1, add_le_add hs.2 hd.2⟩

/-- The time weights from the backward energy estimate are measurable. -/
theorem measurable_backwardWaveWeight {h δ γ : ℝ} {A t : ℕ → ℝ}
    (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop) (l : ℤ) :
    Measurable (backwardWaveWeight h δ γ A t l) := by
  have hH : Measurable (sourceScheduleScale h δ) :=
    (show Continuous (sourceScheduleScale h δ) by unfold sourceScheduleScale; fun_prop).measurable
  have htime : Measurable (sourceTimeWeight (sourceScheduleScale h δ)) :=
    (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 4 : ℝ))).measurable.comp
      (Real.measurable_log.comp hH.inv)
  have hf := (Real.continuous_exp.comp
    (contDiff_smoothLevelLimit γ (ν := δ / 32) ht hA).continuous).measurable
  exact (htime.mul hf).mul (hH.pow_const l)

/-- The concrete time weights satisfy almost-everywhere positivity on any
measure carried by the late time region. -/
theorem ae_backwardWaveWeight_pos {h δ γ : ℝ} {A t : ℕ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (ha : ∀ᵐ z ∂μ, Real.log h / δ < z.1) :
    ∀ᵐ z ∂μ, ∀ p ∈ backwardWavePairs, 0 < backwardWaveWeight h δ γ A t p.2 z.1 :=
  ha.mono fun _ hz _ _ ↦ backwardWaveWeight_pos hh hδ hz

end NLW
