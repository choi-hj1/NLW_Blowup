module

public import NLW.Acoustic.VanishCloseBandSumApprox
public import NLW.Acoustic.VanishCloseBandSumFace
public import NLW.Acoustic.VanishCloseHighFaceHigh

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseHighFaceHigh
import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Identities on the face of infinite magnitude and the approximation property

Section 8.9, proof of (8.14): a signed identity of the limit measures on the face `k = ∞` between
continuous functions gives smooth matrix tests which are close to the readout of the two functions
on the face, vanish at finite magnitudes up to a given bound, and have small pairings.

* `GraphJoinFailureSequence.approx_of_face_law`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- A smooth function of the magnitude slot which is zero for magnitudes at most `N` and one at infinity. -/
private def faceCutoff (N : ℕ) (x : WeylTestAmbient) : ℝ :=
  Real.smoothTransition ((x.2.2.2.1 - N / (1 + N)) * (1 + N))

private theorem contDiff_faceCutoff (N : ℕ) : ContDiff ℝ ∞ (faceCutoff N) :=
  Real.smoothTransition.contDiff.comp ((contDiff_snd.snd.snd.fst.sub contDiff_const).mul contDiff_const)

private theorem faceCutoff_mem (N : ℕ) (x : WeylTestAmbient) : faceCutoff N x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem faceCutoff_one (N : ℕ) {x : WeylTestAmbient} (hx : x.2.2.2.1 = 1) : faceCutoff N x = 1 := by
  refine Real.smoothTransition.one_of_one_le (le_of_eq ?_)
  have h : (0 : ℝ) < 1 + N := by positivity
  rw [hx]
  field_simp
  ring

private theorem faceCutoff_zero (N : ℕ) {x : WeylTestAmbient} (hx : x.2.2.2.1 ≤ N / (1 + N)) :
    faceCutoff N x = 0 :=
  Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hx])
    (by positivity))

/-- The integrals with the cutoffs tend to the integral over the face. -/
private theorem tendsto_faceCutoff_integral {outer : ℝ} {μ : Measure (Carrier outer)} [IsFiniteMeasure μ]
    {q : WeylTestAmbient → ℝ} (hq : Continuous q) :
    Tendsto (fun N ↦ ∫ x : Carrier outer, faceCutoff N x * q x ∂μ) atTop
      (𝓝 (∫ x in graphJoinInfiniteFrequencyFace outer, q x ∂μ)) := by
  obtain ⟨C, hC⟩ := (isCompact_weylPolynomialTestSet (outer + 1)
    (isCompact_closedBall (0 : Space) 1)).exists_bound_of_continuousOn hq.continuousOn
  rw [← integral_indicator measurableSet_infiniteFace]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C) (fun N ↦
    (((contDiff_faceCutoff N).continuous.mul hq).comp continuous_subtypeVal).aestronglyMeasurable)
      (integrable_const C) (fun N ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
  · rw [norm_mul, Real.norm_of_nonneg (faceCutoff_mem N x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (faceCutoff_mem N x).2).trans (hC x x.property)
  · by_cases h : x ∈ graphJoinInfiniteFrequencyFace outer
    · rw [indicator_of_mem h]
      refine tendsto_const_nhds.congr fun N ↦ ?_
      rw [faceCutoff_one N h, one_mul]
    · rw [indicator_of_notMem h]
      have h₁ : x.val.2.2.2.1 < 1 := lt_of_le_of_ne x.property.2.2.2.1.2 h
      have hd : 0 < 1 - x.val.2.2.2.1 := sub_pos.mpr h₁
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
        (x.val.2.2.2.1 / (1 - x.val.2.2.2.1))] with N hN
      rw [div_le_iff₀ hd] at hN
      rw [faceCutoff_zero N ((le_div_iff₀ (by positivity)).mpr (by linarith only [hN])), zero_mul]

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- Section 8.9, proof of (8.14): functions which are continuous on the unit carrier and satisfy the
signed identity on the face `k = ∞` have readout matrices with the approximation property. -/
theorem approx_of_face_law {r s : WeylTestAmbient → ℝ}
    (hr : ContinuousOn r (highUnitCarrier (outer + 1)))
    (hs : ContinuousOn s (highUnitCarrier (outer + 1)))
    (hlaw : ((∫ x in graphJoinInfiniteFrequencyFace outer, r x ∂S.μPlus) +
        ∫ x in graphJoinInfiniteFrequencyFace outer, r x ∂S.μMinus) +
      ((∫ x in graphJoinInfiniteFrequencyFace outer, s x ∂S.μPlus) -
        ∫ x in graphJoinInfiniteFrequencyFace outer, s x ∂S.μMinus) = 0) :
    S.VanishCloseInfiniteApprox fun x ↦ graphJoinCurrentReadoutMatrix (r x) (s x) := by
  have := S.isFiniteMeasure_plus
  have := S.isFiniteMeasure_minus
  have hK := isCompact_highUnitCarrier (outer + 1)
  obtain ⟨Cr, hCr⟩ := hK.exists_bound_of_continuousOn hr
  obtain ⟨Cs, hCs⟩ := hK.exists_bound_of_continuousOn hs
  let C₀ := max (max Cr Cs) 0 + 1
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨2 * C₀, fun η hη T ↦ ?_⟩
  let m₀ := S.μPlus.real univ + S.μMinus.real univ
  have hm₀ : 0 ≤ m₀ := add_nonneg measureReal_nonneg measureReal_nonneg
  let ε := min 1 (η / (8 * (m₀ + 1)))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hεη : ε * (8 * (m₀ + 1)) ≤ η := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hεm := mul_nonneg hε.le hm₀
  obtain ⟨q, hq, -, hqr⟩ := exists_contDiff_norm_sub_le_of_continuousOn hK hr hε
  obtain ⟨p, hp, -, hps⟩ := exists_contDiff_norm_sub_le_of_continuousOn hK hs hε
  have hmem (x : Carrier outer) (hx : ‖x.val.2.2.1‖ = 1) : x.val ∈ highUnitCarrier (outer + 1) :=
    ⟨x.property.1, x.property.2.1, mem_sphere_zero_iff_norm.mpr hx, x.property.2.2.2⟩
  -- the identity for the smooth functions, up to a small error
  obtain ⟨hdP, hdM⟩ := ae_add_measure_iff.mp S.vanishClose_ae_unit_direction
  have hclose {v w : WeylTestAmbient → ℝ} (hv : ContDiff ℝ ∞ v)
      (hw : ContinuousOn w (highUnitCarrier (outer + 1)))
      (h : ∀ x ∈ highUnitCarrier (outer + 1), ‖v x - w x‖ ≤ ε) {μ : Measure (Carrier outer)}
      [IsFiniteMeasure μ] (hd : ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1) :
      |(∫ x in graphJoinInfiniteFrequencyFace outer, v x ∂μ) -
        ∫ x in graphJoinInfiniteFrequencyFace outer, w x ∂μ| ≤ ε * μ.real univ := by
    have hd' : ∀ᵐ x ∂μ.restrict (graphJoinInfiniteFrequencyFace outer), ‖x.val.2.2.1‖ = 1 :=
      ae_restrict_of_ae hd
    refine (abs_integral_sub_le_of_carrier hd' hv.continuous hw
      (hd'.mono fun x hx ↦ h _ (hmem x hx))).2.trans (mul_le_mul_of_nonneg_left ?_ hε.le)
    rw [measureReal_restrict_apply_univ]
    exact measureReal_mono (subset_univ _)
  obtain ⟨a₁, b₁⟩ := abs_le.mp (hclose hq hr hqr hdP)
  obtain ⟨a₂, b₂⟩ := abs_le.mp (hclose hq hr hqr hdM)
  obtain ⟨a₃, b₃⟩ := abs_le.mp (hclose hp hs hps hdP)
  obtain ⟨a₄, b₄⟩ := abs_le.mp (hclose hp hs hps hdM)
  have hface : |((∫ x in graphJoinInfiniteFrequencyFace outer, q x ∂S.μPlus) +
        ∫ x in graphJoinInfiniteFrequencyFace outer, q x ∂S.μMinus) +
      ((∫ x in graphJoinInfiniteFrequencyFace outer, p x ∂S.μPlus) -
        ∫ x in graphJoinInfiniteFrequencyFace outer, p x ∂S.μMinus)| < η := by
    have hm : ε * m₀ = ε * S.μPlus.real univ + ε * S.μMinus.real univ := mul_add _ _ _
    rw [abs_lt]
    constructor <;> linarith only [a₁, b₁, a₂, b₂, a₃, b₃, a₄, b₄, hlaw, hεη, hm, hε, hεm]
  have hlim := (((tendsto_faceCutoff_integral (μ := S.μPlus) hq.continuous).add
    (tendsto_faceCutoff_integral (μ := S.μMinus) hq.continuous)).add
      ((tendsto_faceCutoff_integral (μ := S.μPlus) hp.continuous).sub
        (tendsto_faceCutoff_integral (μ := S.μMinus) hp.continuous))).abs
  obtain ⟨N, hN, hNT⟩ := ((hlim.eventually (gt_mem_nhds hface)).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop T)).exists
  let q' (x : WeylTestAmbient) : ℝ := faceCutoff N x * q x
  let p' (x : WeylTestAmbient) : ℝ := faceCutoff N x * p x
  have hq' : ContDiff ℝ ∞ q' := (contDiff_faceCutoff N).mul hq
  have hp' : ContDiff ℝ ∞ p' := (contDiff_faceCutoff N).mul hp
  have hzero (i j : Fin 2) : graphJoinCurrentReadoutMatrix 0 0 i j = 0 := by
    rw [readout_entry]
    simp
  have hsize {v w : WeylTestAmbient → ℝ} {C : ℝ} (hC : C ≤ max (max Cr Cs) 0)
      (hw : ∀ x ∈ highUnitCarrier (outer + 1), ‖w x‖ ≤ C)
      (h : ∀ x ∈ highUnitCarrier (outer + 1), ‖v x - w x‖ ≤ ε) (x) (hx : x ∈ highUnitCarrier (outer + 1)) :
      |faceCutoff N x * v x - 0| ≤ C₀ := by
    have h₁ : ‖v x‖ ≤ C₀ := by
      have h₂ := norm_add_le (v x - w x) (w x)
      rw [sub_add_cancel] at h₂
      have h₃ : ε ≤ 1 := min_le_left _ _
      simp only [C₀]
      linarith only [h₂, h₃, hw x hx, h x hx, hC]
    rw [sub_zero, abs_mul, abs_of_nonneg (faceCutoff_mem N x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (faceCutoff_mem N x).2).trans h₁
  refine ⟨fun x ↦ graphJoinCurrentReadoutMatrix (q' x) (p' x), fun i j ↦ ?_, fun x hx hf i j ↦ ?_,
    fun x hx hf i j ↦ ⟨?_, fun hT ↦ ?_⟩, ?_⟩
  · simp only [readout_entry]
    exact ((Complex.ofRealCLM.contDiff.comp (hq'.div_const 2)).mul contDiff_const).add
      ((Complex.ofRealCLM.contDiff.comp hp').mul contDiff_const)
  · have h₁ : q' x = q x := by simp only [q', faceCutoff_one N hf, one_mul]
    have h₂ : p' x = p x := by simp only [p', faceCutoff_one N hf, one_mul]
    change ‖graphJoinCurrentReadoutMatrix (q' x) (p' x) i j -
      graphJoinCurrentReadoutMatrix (r x) (s x) i j‖ ≤ η
    rw [h₁, h₂]
    refine (readout_close (hqr _ (hmem x hx)) (hps _ (hmem x hx)) i j).trans ?_
    linarith only [hεη, hεm, hε]
  · have h := readout_close
      (hsize ((le_max_left Cr Cs).trans (le_max_left _ _)) hCr hqr _ (hmem x hx))
      (hsize ((le_max_right Cr Cs).trans (le_max_left _ _)) hCs hps _ (hmem x hx)) i j
    rwa [hzero, sub_zero] at h
  · have hu : 0 < 1 - x.val.2.2.2.1 := sub_pos.mpr hf.2
    have h₁ : x.val.2.2.2.1 / (1 - x.val.2.2.2.1) ≤ N := hT.trans hNT
    rw [div_le_iff₀ hu] at h₁
    have h₂ := faceCutoff_zero N (x := x.val) ((le_div_iff₀ (by positivity)).mpr (by linarith only [h₁]))
    simp only [q', p', h₂, zero_mul]
    exact hzero i j
  · have hint (μ : Measure (Carrier outer)) [IsFiniteMeasure μ] :
        Integrable (fun x : Carrier outer ↦ q' x) μ :=
      (hq'.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h := S.tendsto_readout_pairing hq' hp'
    rw [integral_add_measure (hint S.μPlus) (hint S.μMinus)] at h
    exact (h.abs.eventually (gt_mem_nhds hN)).mono fun _ h ↦ h.le

end GraphJoinFailureSequence
end NLW
