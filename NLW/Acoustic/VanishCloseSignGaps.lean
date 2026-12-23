module

public import NLW.Acoustic.VanishCloseSignedSlices
public import NLW.Acoustic.PlateauPhysicalLogBalances
import all NLW.Scalar.WeylPolynomialTests

/-! # Gap windows on the logarithmic face

Step 1 of the proof of Proposition 8.1 and Corollary 7.2.

`VanishCloseSignedSlices` slices the finite logarithmic face by the fixed exhaustion
`logFaceMagnitudeCutoff` and asks for class (i) path data on every box `[lo, hi]` with arbitrary
controls. Both requests go beyond the paper:

* class (i) of Proposition 7.1 allows arbitrary controls only when the normalized magnitude stays
  below the numerical threshold `M`; above it the control is a fixed sign on separate copies (and
  near the cone the magnitude is bounded by Lemma 7.3); the exhaustion slices have unbounded ratio
  `hi / lo`;
* a weak law weighted by a cutoff whose transition is not in a region where the measures vanish
  carries the flux through the transition; in step 1 of the proof of Proposition 8.1 the transitions
  lie inside the instability bands `|k - n_j| < 4 w_j` (`n_j` is `k_j` in the paper), where the
  covariance argument gives zero mass.

This module restates the finite face as in the paper. The windows are `[n_j, n_{j+1}]` with
transitions in the bands about `n_j` and `n_{j+1}`; by (2.20) their magnitude ratio is bounded, so
class (i) data are needed only for boxes with `hi ≤ M * lo`. The window below `n_0`, which reaches
zero magnitude, is left to the assumed ray tubes (`GraphJoinRayTube`), which do not require separate
sign copies or the class (ii) control bounds.

* `vanishCloseTransport_mul_cutoff`: the transport of a test multiplied by a
  magnitude cutoff, at points where the cutoff is flat.
* `vanishCloseSignedLaw_withDensity_of_window`: the windowed signed law of the
  unweighted measures and zero mass on the transitions give the full signed
  law of the cutoff-weighted measures.
* `vanishCloseFiniteMeasure_comp_eq_withDensity`: the cutoff-weighted finite
  measure is the unweighted one with a density in the magnitude slot.
* `vanishClose_lowOrBand_of_mem_faceSet_diff`: outside the plateaus of the
  gap windows, face points are on the band face where `φ ≠ 1` or at
  magnitude below `n_0`.
* `GraphJoinPlateauBasicFaceLawInputs.toActualOfSignGap`,
  `GraphJoinPlateauFaceLawVanishingInputs.toActualOfSignGap`: conversion of the gap-window face data
  to the actual face data. These are helpers: no limit-measure endpoint is stated here. A use of
  them has to keep the paper's parameter order, with the threshold `M` numerical and chosen before
  `ε`, then `ε` small, the exponent `p` the rounded odd one, then `δ`.

The signed laws are normalized with a unit current: the control increment is paired with `p - m`
against `p + m`, so `|p - m| ≤ p + m`. The paper's control bound `C₀` is not built in; it would
require rescaling the current.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology NNReal ENNReal

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "CT" => ScalarCoordinates 3
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

section Cutoff

theorem contDiff_vanishClose_physicalLogCutoff (a b c d : ℝ) :
    ContDiff ℝ ∞ (physicalLogCutoff a b c d) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

theorem vanishClose_physicalLogCutoff_nonneg (a b c d t : ℝ) :
    0 ≤ physicalLogCutoff a b c d t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem vanishClose_physicalLogCutoff_le_one (a b c d t : ℝ) :
    physicalLogCutoff a b c d t ≤ 1 := by
  unfold physicalLogCutoff
  simpa only [one_mul] using
    mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one

theorem vanishClose_physicalLogCutoff_eq_zero {a b c d t : ℝ} (hab : a < b) (hcd : c < d)
    (ht : t ∉ Ioo a d) : physicalLogCutoff a b c d t = 0 := by
  unfold physicalLogCutoff
  rcases le_or_gt t a with h | h
  · rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr hab.le)), zero_mul]
  · have h' : d ≤ t := le_of_not_gt fun h' ↦ ht ⟨h, h'⟩
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') (sub_nonneg.mpr hcd.le)), mul_zero]

theorem vanishClose_physicalLogCutoff_eq_one {a b c d t : ℝ} (hab : a < b) (hcd : c < d)
    (ht : t ∈ Icc b c) : physicalLogCutoff a b c d t = 1 := by
  have hl : 1 ≤ (t - a) / (b - a) := by
    rw [le_div_iff₀ (sub_pos.mpr hab), one_mul]
    exact sub_le_sub_right ht.1 a
  have hr : 1 ≤ (d - t) / (d - c) := by
    rw [le_div_iff₀ (sub_pos.mpr hcd), one_mul]
    exact sub_le_sub_left ht.2 d
  simp only [physicalLogCutoff, Real.smoothTransition.one_of_one_le hl,
    Real.smoothTransition.one_of_one_le hr, mul_one]

/-- The physical cutoff of the `j`-th gap window: one on `[n_j, n_{j+1}]`, with
transitions in `[n_j - w_j, n_j]` and `[n_{j+1}, n_{j+1} + w_{j+1}]`. -/
@[expose] def vanishCloseGapCutoff (n w : ℕ → ℝ) (j : ℕ) (t : ℝ) : ℝ≥0 :=
  Real.toNNReal (physicalLogCutoff (n j - w j) (n j) (n (j + 1)) (n (j + 1) + w (j + 1)) t)

/-- The `j`-th gap window on the compactified magnitude `u = k / (1 + k)`. -/
@[expose] def vanishCloseGapWindow (n w : ℕ → ℝ) (j : ℕ) (u : ℝ) : ℝ≥0 :=
  vanishCloseGapCutoff n w j (u / (1 - u))

theorem coe_vanishCloseGapCutoff (n w : ℕ → ℝ) (j : ℕ) :
    (fun t ↦ (vanishCloseGapCutoff n w j t : ℝ)) =
      physicalLogCutoff (n j - w j) (n j) (n (j + 1)) (n (j + 1) + w (j + 1)) := by
  funext t
  exact Real.coe_toNNReal _ (vanishClose_physicalLogCutoff_nonneg _ _ _ _ _)

theorem contDiff_vanishCloseGapCutoff (n w : ℕ → ℝ) (j : ℕ) :
    ContDiff ℝ ∞ fun t ↦ (vanishCloseGapCutoff n w j t : ℝ) := by
  rw [coe_vanishCloseGapCutoff]
  exact contDiff_vanishClose_physicalLogCutoff _ _ _ _

theorem continuous_vanishCloseGapCutoff (n w : ℕ → ℝ) (j : ℕ) :
    Continuous (vanishCloseGapCutoff n w j) :=
  continuous_real_toNNReal.comp (contDiff_vanishClose_physicalLogCutoff _ _ _ _).continuous

theorem measurable_vanishCloseGapWindow (n w : ℕ → ℝ) (j : ℕ) :
    Measurable (vanishCloseGapWindow n w j) :=
  (continuous_vanishCloseGapCutoff n w j).measurable.comp
    (measurable_id.div (measurable_const.sub measurable_id))

theorem vanishCloseGapWindow_le_one (n w : ℕ → ℝ) (j : ℕ) (u : ℝ) :
    vanishCloseGapWindow n w j u ≤ 1 := by
  apply NNReal.coe_le_coe.mp
  change (Real.toNNReal _ : ℝ) ≤ 1
  rw [Real.coe_toNNReal _ (vanishClose_physicalLogCutoff_nonneg _ _ _ _ _)]
  exact vanishClose_physicalLogCutoff_le_one _ _ _ _ _

theorem vanishCloseGapCutoff_eq_one {n w : ℕ → ℝ} (hw : ∀ j, 0 < w j) {j : ℕ} {t : ℝ}
    (ht : t ∈ Icc (n j) (n (j + 1))) : vanishCloseGapCutoff n w j t = 1 := by
  rw [vanishCloseGapCutoff, vanishClose_physicalLogCutoff_eq_one (by linarith [hw j])
    (by linarith [hw (j + 1)]) ht, Real.toNNReal_one]

theorem mem_Icc_of_vanishCloseGapCutoff_ne_zero {n w : ℕ → ℝ} (hw : ∀ j, 0 < w j) {j : ℕ}
    {t : ℝ} (ht : vanishCloseGapCutoff n w j t ≠ 0) :
    t ∈ Icc (n j - w j) (n (j + 1) + w (j + 1)) := by
  by_contra h
  apply ht
  rw [vanishCloseGapCutoff, vanishClose_physicalLogCutoff_eq_zero (by linarith [hw j])
    (by linarith [hw (j + 1)]) fun h' ↦ h (Ioo_subset_Icc_self h'), Real.toNNReal_zero]

/-- The derivative of the `j`-th window cutoff vanishes outside the bands of
radius `2 w` about `n_j` and `n_{j+1}`. -/
theorem deriv_vanishCloseGapCutoff_eq_zero {n w : ℕ → ℝ} (hw : ∀ j, 0 < w j) {j : ℕ} {t : ℝ}
    (h₀ : 2 * w j ≤ |t - n j|) (h₁ : 2 * w (j + 1) ≤ |t - n (j + 1)|) :
    deriv (fun t ↦ (vanishCloseGapCutoff n w j t : ℝ)) t = 0 := by
  rw [coe_vanishCloseGapCutoff]
  refine deriv_physicalLogCutoff_eq_zero_of_not_mem (by linarith [hw j])
    (by linarith [hw (j + 1)]) ?_
  rintro (h | h)
  · have : |t - n j| ≤ w j := abs_le.mpr ⟨by linarith [h.1], by linarith [h.2, hw j]⟩
    linarith [hw j]
  · have : |t - n (j + 1)| ≤ w (j + 1) :=
      abs_le.mpr ⟨by linarith [h.1, hw (j + 1)], by linarith [h.2]⟩
    linarith [hw (j + 1)]

end Cutoff

section Law

/-- (8.13): the signed weak law for every smooth test whose magnitude support is a compact subset of
`(0, ∞)`. -/
@[expose] def vanishCloseWindowSignedLaw (A : Ray → ℝ →ᵃ[ℝ] (Ray × ℝ)) (ν νP νM : Measure Ray) :
    Prop :=
  ∀ a d : ℝ, 0 < a → ∀ f : Ray → ℝ, ContDiff ℝ ∞ f → (∀ x, x 10 ∉ Icc a d → f x = 0) →
    (∫ x, vanishCloseTransport A f x 0 ∂ν) +
      ((∫ x, (vanishCloseTransport A f x 1 - vanishCloseTransport A f x 0) ∂νP) -
        (∫ x, (vanishCloseTransport A f x 1 - vanishCloseTransport A f x 0) ∂νM)) = 0

/-- The transport of a test multiplied by a cutoff in the magnitude slot, at a
point where the cutoff is flat. -/
theorem vanishCloseTransport_mul_cutoff (A : Ray → ℝ →ᵃ[ℝ] (Ray × ℝ)) {f : Ray → ℝ}
    (hf : ContDiff ℝ ∞ f) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {x : Ray}
    (hx : deriv χ (x 10) = 0) (w : ℝ) :
    vanishCloseTransport A (fun y ↦ χ (y 10) * f y) x w =
      χ (x 10) * vanishCloseTransport A f x w := by
  have h₁ : HasFDerivAt (fun y : Ray ↦ y 10)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 11 ↦ ℝ) 10) x :=
    hasFDerivAt_apply 10 x
  have h₂ := ((hχ.differentiable (by simp)) (x 10)).hasDerivAt.comp_hasFDerivAt x h₁
  rw [hx, zero_smul] at h₂
  have hm := h₂.mul ((hf.differentiable (by simp)) x).hasFDerivAt
  simp only [vanishCloseTransport]
  rw [show (fun y : Ray ↦ χ (y 10) * f y) = (χ ∘ fun y : Ray ↦ y 10) * f from rfl,
    hm.fderiv]
  simp only [Function.comp_apply, smul_zero, add_zero]
  rw [show (χ (x 10) • fderiv ℝ f x) (A x w).1 = χ (x 10) * fderiv ℝ f x (A x w).1 from rfl]
  ring

/-- Step 1 of the proof of Proposition 8.1: the windowed signed law of unweighted measures and zero
mass where the cutoff is not flat give the signed law of the cutoff-weighted measures, with no
boundary term. -/
theorem vanishCloseSignedLaw_withDensity_of_window {A : Ray → ℝ →ᵃ[ℝ] (Ray × ℝ)}
    {ν νP νM : Measure Ray} {χ : ℝ → ℝ≥0} (hχ : ContDiff ℝ ∞ fun t ↦ (χ t : ℝ))
    {a d : ℝ} (ha : 0 < a) (hsupp : ∀ t, t ∉ Icc a d → χ t = 0)
    (hν : ∀ᵐ x ∂ν, deriv (fun t ↦ (χ t : ℝ)) (x 10) = 0)
    (hP : ∀ᵐ x ∂νP, deriv (fun t ↦ (χ t : ℝ)) (x 10) = 0)
    (hM : ∀ᵐ x ∂νM, deriv (fun t ↦ (χ t : ℝ)) (x 10) = 0)
    (hlaw : vanishCloseWindowSignedLaw A ν νP νM) :
    vanishCloseSignedLaw A (ν.withDensity fun x ↦ (χ (x 10) : ℝ≥0∞))
      (νP.withDensity fun x ↦ (χ (x 10) : ℝ≥0∞))
      (νM.withDensity fun x ↦ (χ (x 10) : ℝ≥0∞)) := by
  intro f hf
  have hχc : Continuous χ := by
    have he : χ = Real.toNNReal ∘ fun t ↦ (χ t : ℝ) := by
      funext t
      simp only [Function.comp_apply, Real.toNNReal_coe]
    rw [he]
    exact continuous_real_toNNReal.comp hχ.continuous
  have hχm : Measurable fun x : Ray ↦ χ (x 10) :=
    hχc.measurable.comp (measurable_pi_apply 10)
  let F : Ray → ℝ := fun y ↦ (χ (y 10) : ℝ) * f y
  have hF : ContDiff ℝ ∞ F := (hχ.comp (contDiff_apply ℝ (fun _ : Fin 11 ↦ ℝ) 10)).mul hf
  have hF₀ (x : Ray) (hx : x 10 ∉ Icc a d) : F x = 0 := by
    simp only [F, hsupp _ hx, NNReal.coe_zero, zero_mul]
  have h := hlaw a d ha F hF hF₀
  have hT (x : Ray) (hx : deriv (fun t ↦ (χ t : ℝ)) (x 10) = 0) (w : ℝ) :
      vanishCloseTransport A F x w = (χ (x 10) : ℝ) * vanishCloseTransport A f x w :=
    vanishCloseTransport_mul_cutoff A hf hχ hx w
  have hw (μ : Measure Ray) (g : Ray → ℝ) :
      ∫ x, g x ∂μ.withDensity (fun x ↦ (χ (x 10) : ℝ≥0∞)) = ∫ x, (χ (x 10) : ℝ) * g x ∂μ := by
    rw [integral_withDensity_eq_integral_smul hχm]
    simp only [NNReal.smul_def, smul_eq_mul]
  rw [hw, hw, hw]
  have e₀ : ∫ x, vanishCloseTransport A F x 0 ∂ν =
      ∫ x, (χ (x 10) : ℝ) * vanishCloseTransport A f x 0 ∂ν :=
    integral_congr_ae (hν.mono fun x hx ↦ hT x hx 0)
  have eP : ∫ x, (vanishCloseTransport A F x 1 - vanishCloseTransport A F x 0) ∂νP =
      ∫ x, (χ (x 10) : ℝ) * (vanishCloseTransport A f x 1 - vanishCloseTransport A f x 0) ∂νP :=
    integral_congr_ae (hP.mono fun x hx ↦ by simp only [hT x hx, mul_sub])
  have eM : ∫ x, (vanishCloseTransport A F x 1 - vanishCloseTransport A F x 0) ∂νM =
      ∫ x, (χ (x 10) : ℝ) * (vanishCloseTransport A f x 1 - vanishCloseTransport A f x 0) ∂νM :=
    integral_congr_ae (hM.mono fun x hx ↦ by simp only [hT x hx, mul_sub])
  rw [← e₀, ← eP, ← eM]
  exact h

end Law

section Measures

/-- The cutoff-weighted finite measure is the unweighted one with a density in
the magnitude slot. -/
theorem vanishCloseFiniteMeasure_comp_eq_withDensity {outer : ℝ} (μ : Measure (Carrier outer))
    {χ : ℝ → ℝ≥0} (hχ : Measurable χ) :
    vanishCloseFiniteMeasure outer μ (fun u ↦ χ (u / (1 - u))) =
      (vanishCloseFiniteMeasure outer μ fun _ ↦ 1).withDensity fun y ↦ (χ (y 10) : ℝ≥0∞) := by
  have hg : Measurable fun x : Carrier outer ↦
      graphJoinRayCoordinates graphJoinCompactMagnitude x.val :=
    (measurable_graphJoinRayCoordinates measurable_graphJoinCompactMagnitude).comp
      measurable_subtypeVal
  have hχy : Measurable fun y : Ray ↦ (χ (y 10) : ℝ≥0∞) :=
    (hχ.comp (measurable_pi_apply 10)).coe_nnreal_ennreal
  ext S hS
  simp only [logFaceRescaledMeasure, ENNReal.coe_one]
  rw [show (fun _ : Carrier outer ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one,
    Measure.map_apply hg hS, withDensity_apply _ (hg hS), withDensity_apply _ hS,
    Measure.restrict_map hg hS, lintegral_map hχy hg]
  rfl

/-- Zero mass in a band of the finite face passes to the unweighted finite
measure in ray coordinates. -/
theorem vanishClose_ae_gap_finiteMeasure {outer : ℝ} {μ : Measure (Carrier outer)} {n w : ℝ}
    (h : ∀ᵐ x ∂μ, x ∈ graphJoinFiniteLogFace outer →
      2 * w ≤ |graphJoinCompactMagnitude x.val - n|) :
    ∀ᵐ y ∂vanishCloseFiniteMeasure outer μ (fun _ ↦ 1), 2 * w ≤ |y 10 - n| :=
  vanishClose_ae_mem_rescaled (K := {y : Ray | 2 * w ≤ |y 10 - n|})
    measurableSet_graphJoinFiniteLogFace
    ((measurable_graphJoinRayCoordinates measurable_graphJoinCompactMagnitude).comp
      measurable_subtypeVal) measurable_const
    (isClosed_le continuous_const ((continuous_apply 10).sub continuous_const).abs)
    (h.mono fun _ hx hs _ ↦ hx hs)

end Measures

section Faces

/-- Outside the plateaus of the gap windows, a face point lies on the band face
where `φ ≠ 1`, or on the finite face below the first window. -/
theorem vanishClose_lowOrBand_of_mem_faceSet_diff {outer : ℝ} {φ : ℝ → ℝ≥0} {n w : ℕ → ℝ}
    (hw : ∀ j, 0 < w j) (hn : ∀ t, ∃ j, t < n j) {x : Carrier outer}
    (hx : x ∈ graphJoinFaceSet outer \ graphJoinLogExcludedSet outer φ (vanishCloseGapWindow n w)) :
    (x.val.2.2.2.1 = 1 ∧ φ x.val.2.2.2.2 ≠ 1) ∨
      (x.val.2.2.2.2 = 0 ∧ graphJoinCompactMagnitude x.val < n 0) := by
  have hmem : x.val ∈ weylPhaseTorus ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
      (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) := x.property
  have hu := hmem.2.2.2.1
  obtain ⟨hface, hnot⟩ := hx
  by_cases h1 : x.val.2.2.2.1 = 1
  · exact Or.inl ⟨h1, fun hφ ↦ hnot (Or.inl ⟨hφ, h1⟩)⟩
  · have hl : x.val.2.2.2.2 = 0 := hface.resolve_right h1
    refine Or.inr ⟨hl, lt_of_not_ge fun hk ↦ ?_⟩
    have hex : ∃ J, graphJoinCompactMagnitude x.val < n J := hn _
    have hJ0 : Nat.find hex ≠ 0 := fun h ↦ by
      have hs := Nat.find_spec hex
      rw [h] at hs
      exact hs.not_ge hk
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hJ0
    have hlow : n j ≤ graphJoinCompactMagnitude x.val :=
      le_of_not_gt (Nat.find_min hex (by omega))
    have hhigh : graphJoinCompactMagnitude x.val < n (j + 1) := by
      have hs := Nat.find_spec hex
      rwa [hj] at hs
    exact hnot (Or.inr (mem_iUnion.mpr ⟨j, vanishCloseGapCutoff_eq_one hw ⟨hlow, hhigh.le⟩,
      hl, lt_of_le_of_ne hu.2 h1⟩))

/-- Step 1 of the proof of Proposition 8.1 and Corollary 7.2: face data with the finite face cut
into the gap windows `[n_j, n_{j+1}]` of the paper. The transitions lie in the bands `|k - n_j| < 2
w_j`, where the face measure vanishes; the windows have magnitude ratio at most `M`, so class (i)
path data are needed only for boxes with `hi ≤ M * lo` (arbitrary controls).

The tube hypothesis `tubes` is exactly this: every point of the face set outside the excluded set
which lies either on the band face with `φ ≠ 1`, or on the zero-scale sheet with magnitude below
`n_0`, has a relative neighbourhood `D` there carrying a `GraphJoinRayTube outer p m D`. Such a tube
has ray coordinates and a control for each sign, but the two coordinate maps may coincide: neither
separate sign copies nor the class (ii) control bounds of Proposition 7.1 are required. -/
structure GraphJoinPlateauSignGapFaceData (outer δ c : ℝ) (p m : Measure (Carrier outer)) where
  symbols : GraphJoinPlateauLimitSymbols (outer + 1)
  φ : ℝ → ℝ≥0
  measurable_band : Measurable φ
  band_le_one : ∀ t, φ t ≤ 1
  band_law : vanishCloseSignedLaw (symbols.field δ c) (vanishCloseBandMeasure outer (p + m) φ)
    (vanishCloseBandMeasure outer p φ) (vanishCloseBandMeasure outer m φ)
  /-- The class (i) threshold of Proposition 7.1. -/
  M : ℝ
  one_le_threshold : 1 ≤ M
  /-- Centers of the instability bands. -/
  n : ℕ → ℝ
  /-- Widths of the instability bands. -/
  w : ℕ → ℝ
  width_pos : ∀ j, 0 < w j
  width_lt_center : ∀ j, w j < n j
  monotone_center : Monotone n
  unbounded_center : ∀ t, ∃ j, t < n j
  window_ratio : ∀ j, n (j + 1) + w (j + 1) ≤ M * (n j - w j)
  gap : ∀ j, ∀ᵐ x ∂(p + m), x ∈ graphJoinFiniteLogFace outer →
    2 * w j ≤ |graphJoinCompactMagnitude x.val - n j|
  finite_law : vanishCloseWindowSignedLaw (symbols.field δ c)
    (vanishCloseFiniteMeasure outer (p + m) fun _ ↦ 1)
    (vanishCloseFiniteMeasure outer p fun _ ↦ 1) (vanishCloseFiniteMeasure outer m fun _ ↦ 1)
  paths : ∀ lo hi, 0 < lo → lo ≤ hi → hi ≤ M * lo → vanishCloseBoxGeometry symbols δ lo hi
  tubes : ∀ x ∈ graphJoinFaceSet outer \ graphJoinLogExcludedSet outer φ (vanishCloseGapWindow n w),
    (x.val.2.2.2.1 = 1 ∧ φ x.val.2.2.2.2 ≠ 1) ∨
      (x.val.2.2.2.2 = 0 ∧ graphJoinCompactMagnitude x.val < n 0) →
    ∃ D ∈ 𝓝[graphJoinFaceSet outer \ graphJoinLogExcludedSet outer φ (vanishCloseGapWindow n w)] x,
      Nonempty (GraphJoinRayTube outer p m D)

/-- The signed law of the actual field on the `j`-th gap window. -/
theorem GraphJoinPlateauSignGapFaceData.window_law {outer δ c : ℝ}
    {p m : Measure (Carrier outer)} (D : GraphJoinPlateauSignGapFaceData outer δ c p m) (j : ℕ) :
    vanishCloseSignedLaw (D.symbols.field δ c)
      (vanishCloseFiniteMeasure outer (p + m) (vanishCloseGapWindow D.n D.w j))
      (vanishCloseFiniteMeasure outer p (vanishCloseGapWindow D.n D.w j))
      (vanishCloseFiniteMeasure outer m (vanishCloseGapWindow D.n D.w j)) := by
  have hχ := (continuous_vanishCloseGapCutoff D.n D.w j).measurable
  have e (μ : Measure (Carrier outer)) :
      vanishCloseFiniteMeasure outer μ (vanishCloseGapWindow D.n D.w j) =
        (vanishCloseFiniteMeasure outer μ fun _ ↦ 1).withDensity
          fun y ↦ (vanishCloseGapCutoff D.n D.w j (y 10) : ℝ≥0∞) :=
    vanishCloseFiniteMeasure_comp_eq_withDensity μ hχ
  have hd {μ : Measure (Carrier outer)}
      (h₀ : ∀ᵐ x ∂μ, x ∈ graphJoinFiniteLogFace outer →
        2 * D.w j ≤ |graphJoinCompactMagnitude x.val - D.n j|)
      (h₁ : ∀ᵐ x ∂μ, x ∈ graphJoinFiniteLogFace outer →
        2 * D.w (j + 1) ≤ |graphJoinCompactMagnitude x.val - D.n (j + 1)|) :
      ∀ᵐ y ∂vanishCloseFiniteMeasure outer μ (fun _ ↦ 1),
        deriv (fun t ↦ (vanishCloseGapCutoff D.n D.w j t : ℝ)) (y 10) = 0 :=
    ((vanishClose_ae_gap_finiteMeasure h₀).and (vanishClose_ae_gap_finiteMeasure h₁)).mono
      fun _ hy ↦ deriv_vanishCloseGapCutoff_eq_zero D.width_pos hy.1 hy.2
  rw [e, e, e]
  exact vanishCloseSignedLaw_withDensity_of_window (contDiff_vanishCloseGapCutoff D.n D.w j)
    (sub_pos.mpr (D.width_lt_center j))
    (fun t ht ↦ by_contra fun h ↦ ht (mem_Icc_of_vanishCloseGapCutoff_ne_zero D.width_pos h))
    (hd (D.gap j) (D.gap (j + 1)))
    (hd (ae_add_measure_iff.mp (D.gap j)).1 (ae_add_measure_iff.mp (D.gap (j + 1))).1)
    (hd (ae_add_measure_iff.mp (D.gap j)).2 (ae_add_measure_iff.mp (D.gap (j + 1))).2)
    D.finite_law

/-- Gap-window face data for finite sign measures carried by unit directions
give the actual face data of `VanishCloseActualField`. -/
theorem GraphJoinPlateauSignGapFaceData.nonempty_actual {outer δ c : ℝ}
    {p m : Measure (Carrier outer)} [IsFiniteMeasure p] [IsFiniteMeasure m]
    (hdir : ∀ᵐ x ∂(p + m), ‖x.val.2.2.1‖ = 1) (D : GraphJoinPlateauSignGapFaceData outer δ c p m) :
    Nonempty (GraphJoinPlateauActualFaceData outer δ c p m) := by
  have hband := D.symbols.nonempty_actualSliceLaw zero_lt_one (lo := 1) (hi := 1)
    measurableSet_graphJoinInfiniteFrequencyFace
    ((measurable_graphJoinRayCoordinates measurable_const).comp measurable_subtypeVal)
    (D.measurable_band.comp measurable_carrier_l) (fun x ↦ D.band_le_one _)
    (hdir.mono fun x hx _ _ ↦ graphJoinRayCoordinates_mem_vanishCloseRayBox hx
      ⟨le_rfl, le_rfl⟩) D.band_law
    ((D.paths 1 1 zero_lt_one le_rfl (by linarith only [D.one_le_threshold])).toPathLaw
      c zero_lt_one)
  have hfin (j : ℕ) : Nonempty (GraphJoinPlateauActualSliceLaw
      (vanishCloseFiniteMeasure outer (p + m) (vanishCloseGapWindow D.n D.w j)) δ c) := by
    have ha : 0 < D.n j - D.w j := sub_pos.mpr (D.width_lt_center j)
    have had : D.n j - D.w j ≤ D.n (j + 1) + D.w (j + 1) := by
      linarith only [D.monotone_center (Nat.le_succ j), D.width_pos j, D.width_pos (j + 1)]
    exact D.symbols.nonempty_actualSliceLaw ha measurableSet_graphJoinFiniteLogFace
      ((measurable_graphJoinRayCoordinates measurable_graphJoinCompactMagnitude).comp
        measurable_subtypeVal)
      ((measurable_vanishCloseGapWindow D.n D.w j).comp measurable_carrier_u)
      (fun x ↦ vanishCloseGapWindow_le_one _ _ _ _)
      (hdir.mono fun x hx _ hψ ↦ graphJoinRayCoordinates_mem_vanishCloseRayBox hx
        (mem_Icc_of_vanishCloseGapCutoff_ne_zero D.width_pos hψ))
      (D.window_law j) ((D.paths _ _ ha had (D.window_ratio j)).toPathLaw c ha)
  obtain ⟨Lb⟩ := hband
  exact ⟨{ φ := D.φ
           ψ := vanishCloseGapWindow D.n D.w
           measurable_band := D.measurable_band
           measurable_finite := measurable_vanishCloseGapWindow D.n D.w
           band_le_one := D.band_le_one
           finite_le_one := vanishCloseGapWindow_le_one D.n D.w
           band := Lb
           finite := fun j ↦ Classical.choice (hfin j)
           tubes := fun x hx ↦ D.tubes x hx
             (vanishClose_lowOrBand_of_mem_faceSet_diff D.width_pos D.unbounded_center hx) }⟩

/-- The face law of this module: gap-window face data for finite sign measures
carried by unit directions. -/
@[expose] def GraphJoinPlateauSignGapFace (o d c : ℝ) (p m : Measure (Carrier o)) : Prop :=
  IsFiniteMeasure p → IsFiniteMeasure m → (∀ᵐ x ∂(p + m), ‖x.val.2.2.1‖ = 1) →
    Nonempty (GraphJoinPlateauSignGapFaceData o d c p m)

end Faces

section Endpoint

/-- The basic face-law inputs for `GraphJoinPlateauSignGapFace` give those for
the actual face data: the extracted signs have unit direction. -/
theorem GraphJoinPlateauBasicFaceLawInputs.toActualOfSignGap
    {outer δ c : ℝ} {ho : 0 < outer} {h : ℕ → ℝ} {v : ℕ → CT → ℂ}
    {D : ℕ → Fin 3 → CT → ℝ} {rate : Angles} {L₁ L₂ : ℝ}
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    (hI : GraphJoinPlateauBasicFaceLawInputs GraphJoinPlateauSignGapFace (δ := δ) (c := c) ho h v
      D rate L₁ L₂ Bcomp) :
    GraphJoinPlateauBasicFaceLawInputs
      (fun o d c p m ↦ Nonempty (GraphJoinPlateauActualFaceData o d c p m))
      (δ := δ) (c := c) ho h v D rate L₁ L₂ Bcomp := by
  intro σ μ p m hσ hμ hp hm hsplit hd hpair
  have hdirj (j : Fin 4) : ∀ᵐ x ∂μ j, ‖x.val.2.2.1‖ = 1 := by
    let instVanishCloseSignGapsFinite : IsFiniteMeasure (μ j) := hμ j
    exact ae_norm_direction_eq_one_of_evaluatedWeyl_limit (μ j)
      vanishClose_one_sub_sourceCutoff_zero (fun {_} hQ ↦ hpair j hQ)
  have hdir : ∀ᵐ x ∂(p + m), ‖x.val.2.2.1‖ = 1 := by
    rw [hsplit]
    exact Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨hdirj 0, hdirj 1⟩) _
  obtain ⟨E⟩ := hI σ μ p m hσ hμ hp hm hsplit hd hpair hp hm hdir
  exact E.nonempty_actual hdir

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- Face-law inputs for `GraphJoinPlateauSignGapFace` give those for the actual
face data. -/
theorem GraphJoinPlateauFaceLawVanishingInputs.toActualOfSignGap
    {p : ℕ} {rate : Angles} {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave}
    {L₁ L₂ δ : ℝ} {r : ℝ} {hr : 1 < r} {R ε : ℝ} {base : Slow → ℝ} {η : ℝ}
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    (I : GraphJoinPlateauFaceLawVanishingInputs GraphJoinPlateauSignGapFace
      p rate eG eW L₁ L₂ δ hr R ε base η Bcomp) :
    GraphJoinPlateauFaceLawVanishingInputs
      (fun o d c p m ↦ Nonempty (GraphJoinPlateauActualFaceData o d c p m))
      p rate eG eW L₁ L₂ δ hr R ε base η Bcomp where
  trial := fun M P g corr wave t₀ h₀ b μ hData ↦ by
    have hI := I.trial M P g corr wave t₀ h₀ b μ hData
    refine ⟨fun h u hs ht hres hz ↦ (hI.1 h u hs ht hres hz).toActualOfSignGap, fun i S ↦ ?_⟩
    have := S.isFiniteMeasure_plus
    have := S.isFiniteMeasure_minus
    obtain ⟨E⟩ := hI.2 i S S.isFiniteMeasure_plus S.isFiniteMeasure_minus
      S.vanishClose_ae_unit_direction
    exact E.nonempty_actual S.vanishClose_ae_unit_direction

end Endpoint

end NLW
