module

public import NLW.Scalar.BackwardWaveRange
public import NLW.Scalar.JoinReality
public import NLW.Scalar.EncodedResidual

import NLW.Scalar.FieldIntegrability
import NLW.Scalar.NonproductSource
import NLW.Scalar.RegularSourceMoments
import NLW.Scalar.SliceMeasurable
import NLW.Scalar.TerminalCoefficient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Weighted terminal estimates on backward tests

The exponential energy estimate on the spatial slices controls the four
coordinates of the joint Fourier graph on the exact source tail measure.
-/

public section

open Filter FourierTransform MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace

namespace NLW

local notation "timeTail" => (fun a : ℝ ↦ volume.restrict (Ioi a))
local notation "JointLp" => fun a : ℝ ↦ Lp ℂ 2 (sourceTailMeasure a)

/-- The spatial Sobolev norm of a joint Fourier profile at an integer order. -/
@[expose] noncomputable def backwardSobolevSliceNorm (j : ℤ) (F : ℝ × Space → ℂ)
    (a : ℝ) : ℝ :=
  lpNorm (fun ξ ↦ japaneseBracket ξ ^ j • F (a, ξ)) 2 volume

private theorem measurable_bracketProfile {F : ℝ × Space → ℂ} (hF : Measurable F)
    (j : ℤ) : Measurable (fun q : ℝ × Space ↦ japaneseBracket q.2 ^ j • F q) := by
  exact ((lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).pow_const j).smul hF

/-- The spatial Sobolev norm is measurable for a jointly measurable Fourier profile. -/
theorem measurable_backwardSobolevSliceNorm {F : ℝ × Space → ℂ} (hF : Measurable F)
    (j : ℤ) : Measurable (backwardSobolevSliceNorm j F) :=
  measurable_lpNorm_slice (measurable_bracketProfile hF j) 2

private theorem lpNorm_congr_ae_local {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {f g : T → ℝ} (h : f =ᵐ[μ] g) : lpNorm f 2 μ = lpNorm g 2 μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae h]

private theorem backwardSobolevSliceNorm_nonneg (j : ℤ) (F : ℝ × Space → ℂ) (b : ℝ) :
    0 ≤ backwardSobolevSliceNorm j F b :=
  lpNorm_nonneg

private theorem coordinate_slice_norm {U : ℤ → ℝ → ℝ} {p : ℤ × ℤ} {k : ℤ}
    {F : ℝ × Space → ℂ} {b : ℝ} (h : 0 ≤ U p.2 b) :
    lpNorm (fun ξ ↦ backwardCoordinateWeight U k p (b, ξ) • F (b, ξ)) 2 volume =
      U p.2 b * backwardSobolevSliceNorm (p.1 - k) F b := by
  change lpNorm (fun ξ ↦ (U p.2 b * japaneseBracket ξ ^ (p.1 - k)) • F (b, ξ)) 2 volume = _
  simp_rw [mul_smul]
  change lpNorm (U p.2 b • (fun ξ ↦ japaneseBracket ξ ^ (p.1 - k) • F (b, ξ))) 2 volume = _
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg h]
  rfl

/-- A baseline slope that dominates the kernel growth and scale loss at all four orders. -/
noncomputable def backwardTestBaseline (δ : ℝ) (C : ℤ → ℝ) : ℝ :=
  ∑ p ∈ backwardWavePairs, max 0 (C p.1 + 1 + (p.2 : ℝ) * δ)

/-- With the chosen baseline, every time on the positive logarithmic scale
has enough logarithmic slope for the unit-rate Volterra bound. -/
theorem backwardTestBaseline_slope {h δ a : ℝ} {A t : ℕ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (C : ℤ → ℝ) {p : ℤ × ℤ} (hp : p ∈ backwardWavePairs) (ha : Real.log h / δ < a) :
    C p.1 + 1 < deriv (fun b ↦
      Real.log (backwardWaveWeight h δ (backwardTestBaseline δ C) A t p.2 b)) a := by
  have hbase : C p.1 + 1 + (p.2 : ℝ) * δ ≤ backwardTestBaseline δ C :=
    (le_max_right _ _).trans (Finset.single_le_sum (fun q _ ↦
      le_max_left 0 (C q.1 + 1 + (q.2 : ℝ) * δ)) hp)
  have hlevel := le_deriv_smoothLevelLimit_of_transitions_complete
    (γ := backwardTestBaseline δ C) (ν := δ / 32) (div_nonneg hδ.le (by norm_num))
    ht hA (n := 0) (a := a) (by simp)
  simp only [Nat.cast_zero, zero_mul, add_zero] at hlevel
  have hlog : 0 < Real.log (sourceScheduleScale h δ a)⁻¹ := by
    rw [log_inv_sourceScheduleScale hh, Real.log_inv]
    have hm := (div_lt_iff₀ hδ).mp ha
    linarith only [hm]
  rw [(hasDerivAt_log_backwardWaveWeight (γ := backwardTestBaseline δ C)
    (l := p.2) hh ht hA hlog).deriv]
  have hterm := div_pos hδ (mul_pos (by norm_num : (0 : ℝ) < 4) hlog)
  linarith only [hbase, hlevel, hterm]

/-- The actual time weights are positive almost everywhere on the source tail. -/
theorem ae_backwardWaveWeight_pos_sourceTail {h δ γ a : ℝ} {A t : ℕ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (ha : Real.log h / δ ≤ a) :
    ∀ᵐ q ∂sourceTailMeasure a, ∀ p ∈ backwardWavePairs,
      0 < backwardWaveWeight h δ γ A t p.2 q.1 := by
  have hfst : QuasiMeasurePreserving Prod.fst (sourceTailMeasure a) (timeTail a) :=
    Measure.quasiMeasurePreserving_fst
  exact ae_backwardWaveWeight_pos hh hδ
    ((hfst.ae (ae_restrict_mem measurableSet_Ioi)).mono fun _ hb ↦ ha.trans_lt hb)

/-- A pointwise exponential energy bound at one Sobolev order yields the
weighted joint L² estimate for the solution and its time derivative.
The output slices have finite spatial norms almost everywhere. -/
theorem backward_coordinate_memLp_and_norm_le_of_slice_bound
    {a c : ℝ} {U : ℤ → ℝ → ℝ} {p : ℤ × ℤ} {P u du : ℝ × Space → ℂ}
    (hc : 0 ≤ c) (hU : Measurable (U p.2))
    (hpos : ∀ b ∈ Ioi a, 0 < U p.2 b)
    (hd : DifferentiableOn ℝ (fun b ↦ Real.log (U p.2 b)) (Ioi a))
    (hslope : ∀ b ∈ Ioi a, c + 1 ≤ deriv (fun s ↦ Real.log (U p.2 s)) b)
    (hP : Measurable P) (hu : Measurable u) (hdu : Measurable du)
    (hs : ∀ᵐ b ∂timeTail a,
      MemLp (fun ξ ↦ japaneseBracket ξ ^ p.1 • u (b, ξ)) 2 volume ∧
      MemLp (fun ξ ↦ japaneseBracket ξ ^ (p.1 - 1) • du (b, ξ)) 2 volume)
    (hsource : MemLp (fun q ↦ backwardCoordinateWeight U 1 p q • P q) 2
      (sourceTailMeasure a))
    (hback : ∀ᵐ b ∂timeTail a,
      backwardSobolevSliceNorm p.1 u b + backwardSobolevSliceNorm (p.1 - 1) du b ≤
        c * ∫ s in Ioi b, Real.exp (c * (s - b)) * backwardSobolevSliceNorm (p.1 - 1) P s) :
    MemLp (fun q ↦ backwardCoordinateWeight U 0 p q • u q) 2 (sourceTailMeasure a) ∧
      MemLp (fun q ↦ backwardCoordinateWeight U 1 p q • du q) 2 (sourceTailMeasure a) ∧
      lpNorm (fun q ↦ backwardCoordinateWeight U 0 p q • u q) 2 (sourceTailMeasure a) +
        lpNorm (fun q ↦ backwardCoordinateWeight U 1 p q • du q) 2 (sourceTailMeasure a) ≤
        (2 * c) * lpNorm (fun q ↦ backwardCoordinateWeight U 1 p q • P q) 2
          (sourceTailMeasure a) := by
  have hslice (k : ℤ) (F : ℝ × Space → ℂ) :
      (fun b ↦ lpNorm (fun ξ ↦ backwardCoordinateWeight U k p (b, ξ) • F (b, ξ)) 2 volume)
        =ᵐ[timeTail a] fun b ↦ U p.2 b * backwardSobolevSliceNorm (p.1 - k) F b :=
    (ae_restrict_mem measurableSet_Ioi).mono fun b hb ↦ coordinate_slice_norm (hpos b hb).le
  have hm (k : ℤ) {F : ℝ × Space → ℂ} (hF : Measurable F) :
      Measurable (fun q ↦ backwardCoordinateWeight U k p q • F q) :=
    (measurable_backwardCoordinateWeight hU).smul hF
  obtain ⟨_, htime, hsourceNorm⟩ :=
    memLp_slice_two_and_lpNorm_eq_of_prod (hm 1 hP) hsource
  have hweighted := weighted_backward_wave_memLp hc hpos hd hslope
    (measurable_backwardSobolevSliceNorm hu p.1).aestronglyMeasurable
    (measurable_backwardSobolevSliceNorm hdu (p.1 - 1)).aestronglyMeasurable
    (measurable_backwardSobolevSliceNorm hP (p.1 - 1)).aestronglyMeasurable
    (htime.ae_eq (hslice 1 P)) (by
      simpa only [Real.norm_of_nonneg (backwardSobolevSliceNorm_nonneg _ _ _)] using hback)
  have hprod (k : ℤ) {F : ℝ × Space → ℂ} (hF : Measurable F)
      (hspace : ∀ᵐ b ∂timeTail a, MemLp
        (fun ξ ↦ japaneseBracket ξ ^ (p.1 - k) • F (b, ξ)) 2 volume)
      (hT : MemLp (fun b ↦ U p.2 b * backwardSobolevSliceNorm (p.1 - k) F b) 2 (timeTail a)) :
      MemLp (fun q ↦ backwardCoordinateWeight U k p q • F q) 2 (sourceTailMeasure a) ∧
        lpNorm (fun q ↦ backwardCoordinateWeight U k p q • F q) 2 (sourceTailMeasure a) =
          lpNorm (fun b ↦ U p.2 b * backwardSobolevSliceNorm (p.1 - k) F b) 2 (timeTail a) := by
    have hspace' : ∀ᵐ b ∂timeTail a, MemLp
        (fun ξ ↦ backwardCoordinateWeight U k p (b, ξ) • F (b, ξ)) 2 volume := by
      filter_upwards [hspace] with b hb
      have hs := hb.const_smul (U p.2 b)
      change MemLp (fun ξ ↦ U p.2 b • (japaneseBracket ξ ^ (p.1 - k) • F (b, ξ)))
        2 volume at hs
      simpa only [backwardCoordinateWeight, mul_smul] using hs
    obtain ⟨hmem, hn⟩ := memLp_prod_two_and_lpNorm_eq_of_slice
      (hm k hF) hspace' (hT.ae_eq (hslice k F).symm)
    exact ⟨hmem, hn.trans (lpNorm_congr_ae_local (hslice k F))⟩
  obtain ⟨hz, hzn⟩ := hprod 0 hu (by simpa only [sub_zero] using hs.mono fun _ hb ↦ hb.1)
    (by simpa only [sub_zero, smul_eq_mul] using hweighted.1)
  obtain ⟨hv, hvn⟩ := hprod 1 hdu (hs.mono fun _ hb ↦ hb.2) (by simpa only [smul_eq_mul] using hweighted.2.1)
  refine ⟨hz, hv, ?_⟩
  rw [hzn, hvn, sub_zero]
  have hsourceNorm' :
      lpNorm (fun b ↦ U p.2 b * backwardSobolevSliceNorm (p.1 - 1) P b) 2 (timeTail a) =
        lpNorm (fun q ↦ backwardCoordinateWeight U 1 p q • P q) 2 (sourceTailMeasure a) :=
    (lpNorm_congr_ae_local (hslice 1 P)).symm.trans hsourceNorm
  rw [← hsourceNorm']
  simpa only [smul_eq_mul] using hweighted.2.2

section FourPairs

variable {h δ a : ℝ} {A t : ℕ → ℝ} {C : ℤ → ℝ}

local notation "U" => backwardWaveWeight h δ (backwardTestBaseline δ C) A t

/-- The four spatial energy estimates give all four weighted estimates for
the same Fourier solution and time-derivative profiles on the source tail. -/
theorem backward_weighted_test_pair_bounds
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (ha : Real.log h / δ ≤ a) (hC : ∀ p ∈ backwardWavePairs, 0 ≤ C p.1)
    {P u du : ℝ × Space → ℂ} (hP : Measurable P) (hu : Measurable u) (hdu : Measurable du)
    (hs : ∀ p ∈ backwardWavePairs, ∀ᵐ b ∂timeTail a,
      MemLp (fun ξ ↦ japaneseBracket ξ ^ p.1 • u (b, ξ)) 2 volume ∧
      MemLp (fun ξ ↦ japaneseBracket ξ ^ (p.1 - 1) • du (b, ξ)) 2 volume)
    (hsource : MemLp (backwardEncode U 1 P) 2 (sourceTailMeasure a))
    (hback : ∀ p ∈ backwardWavePairs, ∀ b ∈ Ioi a,
      backwardSobolevSliceNorm p.1 u b + backwardSobolevSliceNorm (p.1 - 1) du b ≤
        C p.1 * ∫ s in Ioi b, Real.exp (C p.1 * (s - b)) *
          backwardSobolevSliceNorm (p.1 - 1) P s) :
    ∀ p ∈ backwardWavePairs,
      MemLp (fun q ↦ backwardCoordinateWeight U 0 p q • u q) 2 (sourceTailMeasure a) ∧
      MemLp (fun q ↦ backwardCoordinateWeight U 1 p q • du q) 2 (sourceTailMeasure a) ∧
      lpNorm (fun q ↦ backwardCoordinateWeight U 0 p q • u q) 2 (sourceTailMeasure a) +
        lpNorm (fun q ↦ backwardCoordinateWeight U 1 p q • du q) 2 (sourceTailMeasure a) ≤
        (2 * C p.1) * lpNorm (fun q ↦ backwardCoordinateWeight U 1 p q • P q) 2
          (sourceTailMeasure a) := by
  have hm (p : ℤ × ℤ) (_ : p ∈ backwardWavePairs) : Measurable (U p.2) :=
    measurable_backwardWaveWeight ht hA _
  have hpos := ae_backwardWaveWeight_pos_sourceTail (γ := backwardTestBaseline δ C)
    (A := A) (t := t) hh hδ ha
  intro p hp
  have hsub : Ioi a ⊆ Ioi (Real.log h / δ) := Ioi_subset_Ioi ha
  exact backward_coordinate_memLp_and_norm_le_of_slice_bound (hC p hp) (hm p hp)
    (fun _ hb ↦ backwardWaveWeight_pos hh hδ (hsub hb))
    (((contDiffOn_log_backwardWaveWeight hh hδ ht hA).differentiableOn (by simp)).mono hsub)
    (fun _ hb ↦ (backwardTestBaseline_slope hh hδ ht hA C hp (hsub hb)).le)
    hP hu hdu (hs p hp) ((memLp_backwardEncode_iff hm hpos).mp hsource p hp)
    ((ae_restrict_mem measurableSet_Ioi).mono fun b hb ↦ hback p hp b hb)

private noncomputable def encodeTestLinear {X : Type*} [AddCommGroup X] [Module ℝ X]
    (F : X →ₗ[ℝ] (ℝ × Space → ℂ)) (k : ℤ)
    (hf : ∀ x, MemLp (backwardEncode U k (F x)) 2 (sourceTailMeasure a)) :
    X →ₗ[ℝ] JointLp a where
  toFun x := (hf x).toLp (backwardEncode U k (F x))
  map_add' x y := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    exact Eventually.of_forall fun q ↦ by
      simp only [map_add, backwardEncode, Pi.add_apply, smul_add]
  map_smul' r x := by
    rw [← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    exact Eventually.of_forall fun q ↦ by
      simp only [map_smul, RingHom.id_apply, backwardEncode, Pi.smul_apply, smul_comm
        (backwardTotalWeight U k q) r]

private theorem norm_backwardCoordinate_of_ae_encode {V : ℤ → ℝ → ℝ} {k : ℤ}
    (hV : ∀ p ∈ backwardWavePairs, Measurable (V p.2))
    (hpos : ∀ᵐ q ∂sourceTailMeasure a, ∀ p ∈ backwardWavePairs, 0 < V p.2 q.1)
    (p : ↥backwardWavePairs) {F : ℝ × Space → ℂ} {w : JointLp a}
    (hw : w =ᵐ[sourceTailMeasure a] backwardEncode V k F) :
    ‖backwardCoordinate hV hpos (loss := k) p w‖ =
      lpNorm (fun q ↦ backwardCoordinateWeight V k p q • F q) 2 (sourceTailMeasure a) := by
  have hm := (Lp.memLp w).ae_eq hw
  have he : hm.toLp (backwardEncode V k F) = w := Lp.ext (hm.coeFn_toLp.trans hw.symm)
  rw [← he, norm_backwardCoordinate_toLp]

/-- The pointwise unweighted estimates construct the two linear output maps
on the test space and give exactly the four coordinate estimates used for
joint completion. The maps represent the same raw profiles at every pair. -/
theorem exists_backward_weighted_test_maps
    {X : Type*} [AddCommGroup X] [Module ℝ X]
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (ha : Real.log h / δ ≤ a) (hC : ∀ p ∈ backwardWavePairs, 0 ≤ C p.1)
    (L : X →ₗ[ℝ] JointLp a) (P : X → ℝ × Space → ℂ)
    (u du : X →ₗ[ℝ] (ℝ × Space → ℂ))
    (hL : ∀ x, L x =ᵐ[sourceTailMeasure a] backwardEncode U 1 (P x))
    (hM : ∀ x, Measurable (P x) ∧ Measurable (u x) ∧ Measurable (du x))
    (hs : ∀ x, ∀ p ∈ backwardWavePairs, ∀ᵐ b ∂timeTail a,
      MemLp (fun ξ ↦ japaneseBracket ξ ^ p.1 • u x (b, ξ)) 2 volume ∧
      MemLp (fun ξ ↦ japaneseBracket ξ ^ (p.1 - 1) • du x (b, ξ)) 2 volume)
    (hback : ∀ x, ∀ p ∈ backwardWavePairs, ∀ b ∈ Ioi a,
      backwardSobolevSliceNorm p.1 (u x) b + backwardSobolevSliceNorm (p.1 - 1) (du x) b ≤
        C p.1 * ∫ s in Ioi b, Real.exp (C p.1 * (s - b)) *
          backwardSobolevSliceNorm (p.1 - 1) (P x) s) :
    let hU := fun (p : ℤ × ℤ) (_ : p ∈ backwardWavePairs) ↦
      measurable_backwardWaveWeight (h := h) (δ := δ) (γ := backwardTestBaseline δ C) ht hA p.2
    let hpos := ae_backwardWaveWeight_pos_sourceTail (γ := backwardTestBaseline δ C)
      (A := A) (t := t) hh hδ ha
    ∃ z dz : X →ₗ[ℝ] JointLp a,
      (∀ x, z x =ᵐ[sourceTailMeasure a] backwardEncode U 0 (u x)) ∧
      (∀ x, dz x =ᵐ[sourceTailMeasure a] backwardEncode U 1 (du x)) ∧
      ∀ (p : ↥backwardWavePairs) (x : X),
        ‖backwardCoordinate hU hpos (loss := 0) p (z x)‖ +
          ‖backwardCoordinate hU hpos (loss := 1) p (dz x)‖ ≤
          (2 * C p.val.1) * ‖backwardCoordinate hU hpos (loss := 1) p (L x)‖ := by
  intro hU hpos
  have hpair (x : X) := backward_weighted_test_pair_bounds hh hδ ht hA ha hC
    (hM x).1 (hM x).2.1 (hM x).2.2 (hs x) ((Lp.memLp (L x)).ae_eq (hL x)) (hback x)
  have hout (x : X) := (memLp_backwardOutput_iff hU hpos).2
    (fun p hp ↦ ⟨(hpair x p hp).1, (hpair x p hp).2.1⟩)
  let z := encodeTestLinear u 0 (fun x ↦ (hout x).1)
  let dz := encodeTestLinear du 1 (fun x ↦ (hout x).2)
  have hz (x : X) : z x =ᵐ[sourceTailMeasure a] backwardEncode U 0 (u x) :=
    (hout x).1.coeFn_toLp
  have hd (x : X) : dz x =ᵐ[sourceTailMeasure a] backwardEncode U 1 (du x) :=
    (hout x).2.coeFn_toLp
  refine ⟨z, dz, hz, hd, fun p x ↦ ?_⟩
  rw [norm_backwardCoordinate_of_ae_encode hU hpos p (hz x),
    norm_backwardCoordinate_of_ae_encode hU hpos p (hd x),
    norm_backwardCoordinate_of_ae_encode hU hpos p (hL x)]
  exact (hpair x p p.property).2.2

/-- Weak adjoint uniqueness and the unweighted slice estimates give the closed
backward graph. Reflection of the three raw profiles gives reflection of both
outputs of the same completed operator. -/
theorem existsUnique_backward_joint_commuting_of_unweighted_test_bound
    {X : Type*} [AddCommGroup X] [Module ℝ X]
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (ha : Real.log h / δ ≤ a) (hC : ∀ p ∈ backwardWavePairs, 0 ≤ C p.1)
    (L : X →ₗ[ℝ] JointLp a) (P : X → ℝ × Space → ℂ)
    (u du : X →ₗ[ℝ] (ℝ × Space → ℂ))
    (hL : ∀ x, L x =ᵐ[sourceTailMeasure a] backwardEncode U 1 (P x))
    (hM : ∀ x, Measurable (P x) ∧ Measurable (u x) ∧ Measurable (du x))
    (hs : ∀ x, ∀ p ∈ backwardWavePairs, ∀ᵐ b ∂timeTail a,
      MemLp (fun ξ ↦ japaneseBracket ξ ^ p.1 • u x (b, ξ)) 2 volume ∧
      MemLp (fun ξ ↦ japaneseBracket ξ ^ (p.1 - 1) • du x (b, ξ)) 2 volume)
    (hback : ∀ x, ∀ p ∈ backwardWavePairs, ∀ b ∈ Ioi a,
      backwardSobolevSliceNorm p.1 (u x) b + backwardSobolevSliceNorm (p.1 - 1) (du x) b ≤
        C p.1 * ∫ s in Ioi b, Real.exp (C p.1 * (s - b)) *
          backwardSobolevSliceNorm (p.1 - 1) (P x) s)
    (τ : X → X)
    (hP : ∀ x, ∀ᵐ q ∂sourceTailMeasure a, P (τ x) q = conj (P x (q.1, -q.2)))
    (hu : ∀ x, ∀ᵐ q ∂sourceTailMeasure a, u (τ x) q = conj (u x (q.1, -q.2)))
    (hdu : ∀ x, ∀ᵐ q ∂sourceTailMeasure a, du (τ x) q = conj (du x (q.1, -q.2)))
    (hadj : ∀ w : JointLp a, (∀ x : X, (⟪L x, w⟫_ℂ).re = 0) → w = 0) :
    let hU := fun (p : ℤ × ℤ) (_ : p ∈ backwardWavePairs) ↦
      measurable_backwardWaveWeight (h := h) (δ := δ) (γ := backwardTestBaseline δ C) ht hA p.2
    let hpos := ae_backwardWaveWeight_pos_sourceTail (γ := backwardTestBaseline δ C)
      (A := A) (t := t) hh hδ ha
    ∃ z dz : X →ₗ[ℝ] JointLp a,
      (∀ x, z x =ᵐ[sourceTailMeasure a] backwardEncode U 0 (u x)) ∧
      (∀ x, dz x =ᵐ[sourceTailMeasure a] backwardEncode U 1 (du x)) ∧
      ∃! G : JointLp a →L[ℝ] (JointLp a × JointLp a),
        (∀ x, G (L x) = (z x, dz x)) ∧
        (∀ (p : ↥backwardWavePairs) (y : JointLp a),
          ‖backwardCoordinate hU hpos (loss := 0) p (G y).1‖ +
            ‖backwardCoordinate hU hpos (loss := 1) p (G y).2‖ ≤
            (2 * C p.val.1) * ‖backwardCoordinate hU hpos (loss := 1) p y‖) ∧
        closure (Set.range (fun x ↦ (L x, (z x, dz x)))) = (fun y ↦ G y).graph ∧
        ‖G‖ ≤ ∑ p : ↥backwardWavePairs, 2 * C p.val.1 ∧
        ∀ y, G (jointConjReflection (timeTail a) y) =
          (jointConjReflection (timeTail a) (G y).1, jointConjReflection (timeTail a) (G y).2) := by
  intro hU hpos
  obtain ⟨z, dz, hz, hdz, hbound⟩ :=
    exists_backward_weighted_test_maps hh hδ ht hA ha hC L P u du hL hM hs hback
  exact ⟨z, dz, hz, hdz, existsUnique_backward_joint_commuting_of_weak_adjoint hU hpos
    L z dz τ (fun p ↦ 2 * C p.val.1) P u du hL hz hdz hP hu hdu
    (fun p ↦ mul_nonneg two_pos.le (hC p p.property)) hbound hadj⟩

/-- The backward graph and the source space use the same time-tail measure. -/
theorem backwardSourceMeasure_eq_sourceTailMeasure (a : ℝ) :
    backwardSourceMeasure a = sourceTailMeasure a := by
  rw [backwardSourceMeasure, sourceTailMeasure, Measure.volume_eq_prod,
    Measure.restrict_prod_eq_prod_univ]

private theorem compact_time_slice {F : ℝ × Space → ℂ} (hF : HasCompactSupport F) (s : ℝ) :
    HasCompactSupport (fun y ↦ F (s, y)) := by
  have hk := hF.image continuous_snd
  apply hk.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hk.isClosed
  intro x hx
  exact ⟨(s, x), subset_tsupport F hx, rfl⟩

private theorem compact_fourier_nat_memLp {f : Space → ℂ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (n : ℕ) :
    MemLp (fun ξ ↦ japaneseBracket ξ ^ n • 𝓕 f ξ) 2 volume := by
  obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨N, hN⟩ := (hfc.iteratedFDeriv n).exists_bound_of_continuous
    (hf.continuous_iteratedFDeriv (by simp))
  exact (memLp_two_japaneseBracket_pow_fourier_of_tsupport_subset (K := tsupport f)
    (M₀ := max 0 M) (Mj := max 0 N) n hf hfc subset_rfl
    (le_max_left 0 M) (le_max_left 0 N) (fun x ↦ (hM x).trans (le_max_right _ _))
    (fun x ↦ (hN x).trans (le_max_right _ _))).1

private theorem compact_fourier_int_memLp {f : Space → ℂ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (j : ℤ) :
    MemLp (fun ξ ↦ japaneseBracket ξ ^ j • 𝓕 f ξ) 2 volume := by
  have hmeas : Measurable (𝓕 f) :=
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (hf.continuous.integrable_of_hasCompactSupport hfc)).measurable
  have hj : Measurable (fun ξ : Space ↦ japaneseBracket ξ ^ j) :=
    lipschitzWith_japaneseBracket.continuous.measurable.pow_const j
  refine (compact_fourier_nat_memLp hf hfc j.toNat).of_le (hj.smul hmeas).aestronglyMeasurable
    (.of_forall fun ξ ↦ ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (zpow_nonneg (japaneseBracket_pos ξ).le _),
    Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos ξ).le _), ← zpow_natCast]
  exact mul_le_mul_of_nonneg_right
    (zpow_le_zpow_right₀ (one_le_japaneseBracket _) (by omega)) (norm_nonneg _)

private theorem compact_fourier_slice_memLp {F : ℝ × Space → ℂ}
    (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) (s : ℝ) (j : ℤ) :
    MemLp (fun ξ ↦ japaneseBracket ξ ^ j • 𝓕 (fun y ↦ F (s, y)) ξ) 2 volume :=
  compact_fourier_int_memLp (hF.comp (contDiff_const.prodMk contDiff_id))
    (compact_time_slice hFc s) j

private theorem measurable_test_fourier {f : ℝ × Space → ℂ} (hf : Measurable f) :
    Measurable (fun q : ℝ × Space ↦ 𝓕 (fun y ↦ f (q.1, y)) q.2) :=
  measurable_fourier_spatial_slices (u := fun s y ↦ f (s, y)) hf

/-- For an actual compact smooth wave test, the three raw profiles are the
spatial Fourier transforms of the wave, the field, and its time derivative.
Compactness and smoothness supply the input memberships and measurability. -/
theorem backward_wave_test_weighted_pair_bounds
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (ha : Real.log h / δ < a) (hC : ∀ p ∈ backwardWavePairs, 0 ≤ C p.1)
    {B : ℝ × Space → Space} {c : ℝ × Space → ℝ} {d : Fin 3 → Fin 3 → ℝ × Space → ℝ}
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (v : backwardWaveTestSpace) :
    let P := fun q : ℝ × Space ↦ 𝓕 (fun y ↦ backwardTestWave B c d v.val (q.1, y)) q.2
    let u := fun q : ℝ × Space ↦ 𝓕 (fun y ↦ v.val (q.1, y)) q.2
    let du := fun q : ℝ × Space ↦ 𝓕 (fun y ↦ fderiv ℝ v.val (q.1, y) (1, 0)) q.2
    (∀ p ∈ backwardWavePairs, ∀ b ∈ Ioi a,
      backwardSobolevSliceNorm p.1 u b + backwardSobolevSliceNorm (p.1 - 1) du b ≤
        C p.1 * ∫ s in Ioi b, Real.exp (C p.1 * (s - b)) *
          backwardSobolevSliceNorm (p.1 - 1) P s) →
    ∀ p ∈ backwardWavePairs,
      MemLp (fun q ↦ backwardCoordinateWeight U 0 p q • u q) 2 (sourceTailMeasure a) ∧
      MemLp (fun q ↦ backwardCoordinateWeight U 1 p q • du q) 2 (sourceTailMeasure a) ∧
      lpNorm (fun q ↦ backwardCoordinateWeight U 0 p q • u q) 2 (sourceTailMeasure a) +
        lpNorm (fun q ↦ backwardCoordinateWeight U 1 p q • du q) 2 (sourceTailMeasure a) ≤
        (2 * C p.1) * lpNorm (fun q ↦ backwardCoordinateWeight U 1 p q • P q) 2
          (sourceTailMeasure a) := by
  intro P u du hback
  have hv : ContDiff ℝ ∞ v.val ∧ HasCompactSupport v.val := v.property
  have hvd : ContDiff ℝ ∞ (fun q ↦ fderiv ℝ v.val q (1, 0)) :=
    (hv.1.fderiv_right (by simp)).clm_apply contDiff_const
  have hvdc := hv.2.fderiv_apply ℝ (1, 0)
  have hw := contDiff_backwardTestWave hB hc hd hv.1
  have hsource : MemLp (backwardEncode U 1 P) 2 (sourceTailMeasure a) := by
    rw [← backwardSourceMeasure_eq_sourceTailMeasure]
    have hmem := memLp_encoded_backwardWaveTestOperator (γ := backwardTestBaseline δ C)
      hB hc hd hh hδ ht hA ha v.val hv.1 hv.2
    refine hmem.ae_eq (.of_forall fun q ↦ ?_)
    rw [backwardEncode, backwardEncode, SchwartzMap.fourier_coe]
    congr 1
    exact congrArg (fun f : Space → ℂ ↦ 𝓕 f q.2)
      (funext (backwardWaveTestOperator_apply hB hc hd hv.1 hv.2 q.1))
  exact backward_weighted_test_pair_bounds hh hδ ht hA ha.le hC
    (measurable_test_fourier hw.continuous.measurable)
    (measurable_test_fourier hv.1.continuous.measurable)
    (measurable_test_fourier hvd.continuous.measurable)
    (fun p _ ↦ .of_forall fun b ↦ ⟨compact_fourier_slice_memLp hv.1 hv.2 b p.1,
      compact_fourier_slice_memLp hvd hvdc b (p.1 - 1)⟩)
    hsource hback

end FourPairs

end NLW
