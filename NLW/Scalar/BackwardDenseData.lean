module

public import NLW.Scalar.BackwardCoordinates
public import NLW.Scalar.BackwardSumDensity
public import NLW.Scalar.BackwardFourierData

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Smooth data in the common backward wave coordinates

A single smooth compact time–frequency profile represents all four weighted
coordinates. Spatial inverse Fourier transformation gives a smooth physical
representative with compact time support.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal FourierTransform

namespace NLW

variable {h δ γ a : ℝ} {A t : ℕ → ℝ} {loss : ℤ}

/-- The complex submodule encoded by smooth compact time–frequency profiles.
Decoding is understood up to equality almost everywhere on the restricted half-strip. -/
@[expose] noncomputable def backwardDenseData (h δ γ : ℝ) (A t : ℕ → ℝ)
    (a : ℝ) (loss : ℤ) : Submodule ℂ (Lp ℂ 2 (backwardSourceMeasure a)) where
  carrier := {u | ∃ F : ℝ × Space → ℂ,
    u =ᵐ[backwardSourceMeasure a] backwardEncode (backwardWaveWeight h δ γ A t) loss F ∧
    HasCompactSupport F ∧ ContDiff ℝ ∞ F}
  zero_mem' := ⟨0, (Lp.coeFn_zero ℂ 2 (backwardSourceMeasure a)).trans
    (.of_forall fun z ↦ (smul_zero (backwardTotalWeight (backwardWaveWeight h δ γ A t) loss z)).symm),
    HasCompactSupport.zero, contDiff_const⟩
  add_mem' := by
    rintro u v ⟨F, hF, hcF, hsF⟩ ⟨G, hG, hcG, hsG⟩
    refine ⟨F + G, (Lp.coeFn_add u v).trans ?_, hcF.add hcG, hsF.add hsG⟩
    filter_upwards [hF, hG] with z hzF hzG
    simp only [Pi.add_apply, hzF, hzG, backwardEncode, smul_add]
  smul_mem' := by
    rintro c u ⟨F, hF, hcF, hsF⟩
    refine ⟨c • F, (Lp.coeFn_smul c u).trans ?_, hcF.smul_left, hsF.const_smul c⟩
    filter_upwards [hF] with z hz
    simp only [Pi.smul_apply, hz, backwardEncode, smul_comm c]

/-- Membership is witnessed by the encoding of a smooth compact time–frequency profile. -/
theorem mem_backwardDenseData_iff {u : Lp ℂ 2 (backwardSourceMeasure a)} :
    u ∈ backwardDenseData h δ γ A t a loss ↔
      ∃ F : ℝ × Space → ℂ,
        u =ᵐ[backwardSourceMeasure a] backwardEncode (backwardWaveWeight h δ γ A t) loss F ∧
        HasCompactSupport F ∧ ContDiff ℝ ∞ F :=
  Iff.rfl

private theorem ae_late_backwardSourceMeasure (ha : Real.log h / δ < a) :
    ∀ᵐ z ∂backwardSourceMeasure a, Real.log h / δ < z.1 :=
  (ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)).mono
    fun _ hz ↦ ha.trans hz.1

private theorem backwardTotalWeight_eq_bracket_mul (U : ℤ → ℝ → ℝ) (loss : ℤ)
    (z : ℝ × Space) :
    backwardTotalWeight U 1 z =
      backwardTotalWeight U loss z * japaneseBracket z.2 ^ (loss - 1) := by
  rw [backwardTotalWeight, backwardTotalWeight, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  simp only [backwardCoordinateWeight, mul_assoc]
  rw [← zpow_add₀ (japaneseBracket_pos z.2).ne', sub_add_sub_cancel]

private theorem backwardEncode_one_eq (U : ℤ → ℝ → ℝ) (loss : ℤ) (F : ℝ × Space → ℂ) :
    backwardEncode U 1 F =
      backwardEncode U loss (fun z ↦ japaneseBracket z.2 ^ (loss - 1) • F z) := by
  funext z
  simp only [backwardEncode, smul_smul]
  rw [backwardTotalWeight_eq_bracket_mul U loss z]

private theorem contDiff_backwardBracketPow (k : ℤ) :
    ContDiff ℝ ∞ (fun z : ℝ × Space ↦ japaneseBracket z.2 ^ k) := by
  simp_rw [← Real.rpow_intCast]
  exact (contDiff_japaneseBracket.comp contDiff_snd).rpow_const_of_ne
    (fun z ↦ (japaneseBracket_pos z.2).ne')

private theorem mem_backwardDenseData_of_encode_one
    {u : Lp ℂ 2 (backwardSourceMeasure a)} {F : ℝ × Space → ℂ}
    (hF : u =ᵐ[backwardSourceMeasure a] backwardEncode (backwardWaveWeight h δ γ A t) 1 F)
    (hc : HasCompactSupport F) (hs : ContDiff ℝ ∞ F) :
    u ∈ backwardDenseData h δ γ A t a loss := by
  apply mem_backwardDenseData_iff.mpr
  let w : ℝ × Space → ℝ := fun z ↦ japaneseBracket z.2 ^ (loss - 1)
  refine ⟨w • F, ?_, hc.smul_left (f := w), ?_⟩
  · exact hF.trans (backwardEncode_one_eq _ loss F).eventuallyEq
  · change ContDiff ℝ ∞ (fun z ↦ w z • F z)
    exact (contDiff_backwardBracketPow (loss - 1)).smul hs

/-- The encoded submodule is dense on any half-strip after the logarithmic threshold.
An arbitrary integer loss is obtained from the source loss by a smooth bracket multiplier. -/
theorem dense_backwardDenseData
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (ha : Real.log h / δ < a) :
    Dense (backwardDenseData h δ γ A t a loss : Set (Lp ℂ 2 (backwardSourceMeasure a))) := by
  obtain ⟨b, hb, hba⟩ := exists_between ha
  have hd := dense_sum_weighted_backwardSmoothSources (γ := γ) hh hδ ht hA hb hba
  refine hd.mono ?_
  rintro u ⟨F, hF, hc, hs⟩
  exact mem_backwardDenseData_of_encode_one (loss := loss) (F := F) hF hc hs

/-- Each encoded datum in the submodule has a smooth compact representative for its
decoded time–frequency class. -/
theorem exists_smooth_backwardDecode
    (hh : 0 < h) (hδ : 0 < δ) (ha : Real.log h / δ < a)
    {u : Lp ℂ 2 (backwardSourceMeasure a)} (hu : u ∈ backwardDenseData h δ γ A t a loss) :
    ∃ F : ℝ × Space → ℂ,
      backwardDecode (backwardWaveWeight h δ γ A t) loss u =ᵐ[backwardSourceMeasure a] F ∧
      HasCompactSupport F ∧ ContDiff ℝ ∞ F := by
  obtain ⟨F, hF, hc, hs⟩ := mem_backwardDenseData_iff.mp hu
  have hpos := ae_backwardWaveWeight_pos (γ := γ) (A := A) (t := t) hh hδ
    (ae_late_backwardSourceMeasure ha)
  refine ⟨F, ?_, hc, hs⟩
  filter_upwards [hF, backwardDecode_encode_ae hpos (loss := loss) (F := F)] with z hz he
  change (backwardTotalWeight (backwardWaveWeight h δ γ A t) loss z)⁻¹ • u z = F z
  rw [hz]
  exact he

/-- The physical inverse of a decoded core representative is jointly smooth, compactly
supported in time, and has every spatial Sobolev order. Its spatial Fourier transform
recovers the representative pointwise at every time. -/
theorem exists_backwardFourierData_of_mem_backwardDenseData
    (hh : 0 < h) (hδ : 0 < δ) (ha : Real.log h / δ < a)
    {u : Lp ℂ 2 (backwardSourceMeasure a)} (hu : u ∈ backwardDenseData h δ γ A t a loss) :
    ∃ F : ℝ × Space → ℂ,
      backwardDecode (backwardWaveWeight h δ γ A t) loss u =ᵐ[backwardSourceMeasure a] F ∧
      HasCompactSupport F ∧ ContDiff ℝ ∞ F ∧
      ContDiff ℝ ∞ (Function.uncurry (backwardFourierData F)) ∧
      HasCompactSupport (backwardFourierData F) ∧
      (∀ s : ℝ, 𝓕 (backwardFourierData F s) = fun ξ ↦ F (s, ξ)) ∧
      (∀ s r : ℝ, MemLp
        (fun ξ : Space ↦ (1 + ‖ξ‖ ^ 2) ^ (r / 2) • 𝓕 (backwardFourierData F s) ξ) 2 volume) := by
  obtain ⟨F, hF, hc, hs⟩ := exists_smooth_backwardDecode hh hδ ha hu
  exact ⟨F, hF, hc, hs, contDiff_backwardFourierData hs hc,
    hasCompactSupport_backwardFourierData hc, fourier_backwardFourierData hs hc,
    memLp_weighted_fourier_backwardFourierData hs hc⟩

/-- Each error norm in the four-pair space is exactly the norm of the corresponding
coordinate of the encoded difference. -/
theorem norm_backwardCoordinate_sub_eq_lpNorm {μ : Measure (ℝ × Space)} {U : ℤ → ℝ → ℝ}
    (hU : ∀ p ∈ backwardWavePairs, Measurable (U p.2))
    (hpos : ∀ᵐ z ∂μ, ∀ p ∈ backwardWavePairs, 0 < U p.2 z.1)
    {u v : Lp ℂ 2 μ} {F G : ℝ × Space → ℂ}
    (hu : u =ᵐ[μ] backwardEncode U loss F) (hv : v =ᵐ[μ] backwardEncode U loss G)
    (p : ↥backwardWavePairs) :
    ‖backwardCoordinate hU hpos (loss := loss) p (u - v)‖ =
      lpNorm (fun z ↦ backwardCoordinateWeight U loss p z • (F z - G z)) 2 μ := by
  have he : (u - v : Lp ℂ 2 μ) =ᵐ[μ] backwardEncode U loss (F - G) := by
    refine (Lp.coeFn_sub u v).trans ?_
    filter_upwards [hu, hv] with z hzu hzv
    simp only [Pi.sub_apply, hzu, hzv, backwardEncode, smul_sub]
  have hm := MemLp.ae_eq he (Lp.memLp (u - v))
  have heq : hm.toLp (backwardEncode U loss (F - G)) = u - v :=
    Lp.ext (hm.coeFn_toLp.trans he.symm)
  rw [← heq]
  exact norm_backwardCoordinate_toLp hU hpos p hm

/-- A single core datum approximates a given representative in encoded norm and in
each of the four exact weighted norms. Each weighted error is bounded by the same
encoded error, with constant one. -/
theorem exists_backwardDenseData_approx
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (ha : Real.log h / δ < a)
    {u : Lp ℂ 2 (backwardSourceMeasure a)} {F : ℝ × Space → ℂ}
    (hu : u =ᵐ[backwardSourceMeasure a] backwardEncode (backwardWaveWeight h δ γ A t) loss F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ backwardDenseData h δ γ A t a loss, ∃ G : ℝ × Space → ℂ,
      v =ᵐ[backwardSourceMeasure a] backwardEncode (backwardWaveWeight h δ γ A t) loss G ∧
      HasCompactSupport G ∧ ContDiff ℝ ∞ G ∧ ‖u - v‖ < ε ∧
      ∀ p ∈ backwardWavePairs,
        lpNorm (fun z ↦ backwardCoordinateWeight (backwardWaveWeight h δ γ A t) loss p z •
          (F z - G z)) 2 (backwardSourceMeasure a) ≤ ‖u - v‖ := by
  obtain ⟨v, hv, huv⟩ := Metric.mem_closure_iff.mp
    (dense_backwardDenseData (loss := loss) hh hδ ht hA ha u) ε hε
  obtain ⟨G, hG, hc, hs⟩ := mem_backwardDenseData_iff.mp hv
  have hU : ∀ p ∈ backwardWavePairs, Measurable (backwardWaveWeight h δ γ A t p.2) :=
    fun p _ ↦ measurable_backwardWaveWeight ht hA p.2
  have hpos := ae_backwardWaveWeight_pos (γ := γ) (A := A) (t := t) hh hδ
    (ae_late_backwardSourceMeasure ha)
  refine ⟨v, hv, G, hG, hc, hs, (dist_eq_norm u v) ▸ huv, ?_⟩
  intro p hp
  let P := backwardCoordinate hU hpos (loss := loss) ⟨p, hp⟩
  rw [← norm_backwardCoordinate_sub_eq_lpNorm hU hpos hu hG ⟨p, hp⟩]
  exact (ContinuousLinearMap.le_opNorm P (u - v)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_backwardCoordinate_le_one hU hpos ⟨p, hp⟩))

/-- Any source in the intersection of the four weighted spaces has a single compact
smooth Fourier approximation with error less than the prescribed tolerance in all
four norms. The conclusion also records square integrability of the four weighted
differences. -/
theorem exists_smooth_approx_backwardWave
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (ha : Real.log h / δ < a) {F : ℝ × Space → ℂ}
    (hF : ∀ p ∈ backwardWavePairs,
      MemLp (fun z ↦ backwardCoordinateWeight (backwardWaveWeight h δ γ A t) loss p z • F z)
        2 (backwardSourceMeasure a)) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : ℝ × Space → ℂ, HasCompactSupport G ∧ ContDiff ℝ ∞ G ∧
      ∀ p ∈ backwardWavePairs,
        MemLp (fun z ↦ backwardCoordinateWeight (backwardWaveWeight h δ γ A t) loss p z •
          (F z - G z)) 2 (backwardSourceMeasure a) ∧
        lpNorm (fun z ↦ backwardCoordinateWeight (backwardWaveWeight h δ γ A t) loss p z •
          (F z - G z)) 2 (backwardSourceMeasure a) < ε := by
  have hU : ∀ p ∈ backwardWavePairs, Measurable (backwardWaveWeight h δ γ A t p.2) :=
    fun p _ ↦ measurable_backwardWaveWeight ht hA p.2
  have hpos := ae_backwardWaveWeight_pos (γ := γ) (A := A) (t := t) hh hδ
    (ae_late_backwardSourceMeasure ha)
  have he := (memLp_backwardEncode_iff hU hpos).2 hF
  obtain ⟨v, _, G, hG, hc, hs, hv, herr⟩ :=
    exists_backwardDenseData_approx hh hδ ht hA ha he.coeFn_toLp hε
  have hm := (memLp_backwardEncode_iff hU hpos).1 (MemLp.ae_eq hG (Lp.memLp v))
  refine ⟨G, hc, hs, fun p hp ↦ ⟨?_, (herr p hp).trans_lt hv⟩⟩
  simpa only [smul_sub, Pi.sub_def] using (hF p hp).sub (hm p hp)

end NLW
