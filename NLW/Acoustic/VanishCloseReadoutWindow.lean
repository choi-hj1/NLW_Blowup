module

public import NLW.Acoustic.VanishCloseReadoutControl
public import NLW.Acoustic.VanishCloseSymbolsLocal
import all NLW.Scalar.WeylPolynomialTests
import NLW.Scalar.BoundedCurrent

/-! # The two-measure identity on the gap windows

(8.13), for step 1 of the proof of Proposition 8.1.

In (8.13) the spatial Hamilton field acts on the position measure `μ`, which is the limit `S.μ 0`,
and the other terms act on the current. The average of the two diagonal limits is not `S.μ 0` at
finite magnitude, because of the potential term of (8.23). The readout matrix therefore has the free
term in its first diagonal entry only. The magnitude slot is arbitrary here.

* `GraphJoinFailureSequence.vanishClose_positionWindowLaw_of_approx`: the
  windowed two-measure identity from small finite-scale pairings.
* `GraphJoinPlateauLimitSymbols.window_measure_eq_zero`: exclusion on one window
  whose cutoff is flat outside the instability bands.
* `GraphJoinFailureSequence.vanishClose_finite_face_null`: the sign measures give
  no mass to the finite face above the first instability band.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Matrix Topology NNReal ENNReal

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- The readout matrix of (8.13): the coefficient `r` acts on the position measure, the first
diagonal entry, and `s` on the current. -/
@[expose] def vanishClosePositionReadoutMatrix (r s : ℝ) : Mat₂ :=
  (r : ℂ) • Matrix.single 0 0 1 + (s : ℂ) • hillCurrentMatrix

theorem trace_vanishClosePositionReadoutMatrix_mul (r s : ℝ) (W : Mat₂) :
    Matrix.trace (vanishClosePositionReadoutMatrix r s * W) =
      (r : ℂ) * W 0 0 + (s : ℂ) * Matrix.trace (hillCurrentMatrix * W) := by
  rw [vanishClosePositionReadoutMatrix, add_mul, Matrix.trace_add, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  congr 2
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two]

section Window

variable {R : ℝ}

private theorem real_withDensity_magnitude {μ : Measure Ray} {χ : ℝ → ℝ≥0} (hχ : Measurable χ)
    {E : Set Ray} (hE : ∀ x ∉ E, χ (x 10) = 0) {A : Set Ray} (hA : MeasurableSet A) :
    (μ.withDensity fun x ↦ (χ (x 10) : ℝ≥0∞)).real A =
      ∫ x, (χ (x 10) : ℝ) * A.indicator 1 x ∂μ.restrict E := by
  have hχx : Measurable fun x : Ray ↦ χ (x 10) := hχ.comp (measurable_pi_apply 10)
  rw [← integral_indicator_one hA, integral_withDensity_eq_integral_smul hχx,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [hE x hx, NNReal.coe_zero, zero_mul]]
  rfl

/-- Step 1 of the proof of Proposition 8.1 on one window. The cutoff `χ` is supported in `[a, d]`
and flat almost everywhere for the three measures (its transitions lie in the instability bands).
The position measure `ν` and the current `νP - νM` satisfy the windowed two-measure identity, and
the current is dominated by `C₀ ν` on the window. The class (i) estimates on the box give `χ ν = 0`.
-/
theorem GraphJoinPlateauLimitSymbols.window_measure_eq_zero
    (L : GraphJoinPlateauLimitSymbols R) {δ c C₀ a d : ℝ} (ha : 0 < a) (hc : δ < 2 * c)
    (hC₀ : 0 ≤ C₀) {ν νP νM : Measure Ray} [IsFiniteMeasure ν] [IsFiniteMeasure νP]
    [IsFiniteMeasure νM] {χ : ℝ → ℝ≥0} (hχ : ContDiff ℝ ∞ fun t ↦ (χ t : ℝ))
    (hχ₁ : ∀ t, χ t ≤ 1) (hsupp : ∀ t, t ∉ Icc a d → χ t = 0)
    (hν : ∀ᵐ x ∂ν, (x 10 ∈ Icc a d → x ∈ vanishCloseRayBox R a d) ∧
      deriv (fun t ↦ (χ t : ℝ)) (x 10) = 0)
    (hP : ∀ᵐ x ∂νP, (x 10 ∈ Icc a d → x ∈ vanishCloseRayBox R a d) ∧
      deriv (fun t ↦ (χ t : ℝ)) (x 10) = 0)
    (hM : ∀ᵐ x ∂νM, (x 10 ∈ Icc a d → x ∈ vanishCloseRayBox R a d) ∧
      deriv (fun t ↦ (χ t : ℝ)) (x 10) = 0)
    (hdom : ∀ A, MeasurableSet A → A ⊆ {x | x 10 ∈ Icc a d} →
      |νP.real A - νM.real A| ≤ C₀ * ν.real A)
    (hlaw : vanishCloseWindowSignedLaw (L.field δ c) ν νP νM)
    (hpath : vanishCloseControlledBoxGeometry L δ C₀ a d) :
    (ν.withDensity fun x ↦ (χ (x 10) : ℝ≥0∞)) = 0 := by
  have hχm : Measurable χ := by
    have he : χ = Real.toNNReal ∘ fun t ↦ (χ t : ℝ) := by
      funext t
      simp only [Function.comp_apply, Real.toNNReal_coe]
    rw [he]
    exact (continuous_real_toNNReal.comp hχ.continuous).measurable
  have hχx : Measurable fun x : Ray ↦ χ (x 10) := hχm.comp (measurable_pi_apply 10)
  let E : Set Ray := {x | x 10 ∈ Icc a d}
  have hE : MeasurableSet E := measurableSet_Icc.preimage (measurable_pi_apply 10)
  have hEχ (x : Ray) (hx : x ∉ E) : χ (x 10) = 0 := hsupp _ hx
  have hfin (μ : Measure Ray) [IsFiniteMeasure μ] :
      IsFiniteMeasure (μ.withDensity fun x ↦ (χ (x 10) : ℝ≥0∞)) := by
    refine isFiniteMeasure_of_le μ ?_
    calc μ.withDensity (fun x ↦ (χ (x 10) : ℝ≥0∞)) ≤ μ.withDensity 1 :=
          withDensity_mono (.of_forall fun x ↦ ENNReal.coe_le_one_iff.mpr (hχ₁ _))
      _ = μ := withDensity_one
  have := hfin ν
  have := hfin νP
  have := hfin νM
  have hbox {μ : Measure Ray} (h : ∀ᵐ x ∂μ, (x 10 ∈ Icc a d → x ∈ vanishCloseRayBox R a d) ∧
      deriv (fun t ↦ (χ t : ℝ)) (x 10) = 0) :
      ∀ᵐ x ∂μ.withDensity fun x ↦ (χ (x 10) : ℝ≥0∞), x ∈ vanishCloseRayBox R a d := by
    rw [ae_withDensity_iff hχx.coe_nnreal_ennreal]
    exact h.mono fun x hx hne ↦ hx.1 (by_contra fun hn ↦ ENNReal.coe_ne_zero.mp hne (hsupp _ hn))
  obtain ⟨u, hu, hub, hcur⟩ := exists_bounded_current_density (ν.restrict E) (νP.restrict E)
    (νM.restrict E) hC₀ fun B hB ↦ by
      simp only [measureReal_restrict_apply hB]
      exact hdom _ (hB.inter hE) inter_subset_right
  refine L.box_measure_eq_zero_of_signedLaw ha hc hC₀ (hbox hν) (hbox hP) (hbox hM)
    (fun A hA ↦ ?_) (vanishCloseSignedLaw_withDensity_of_window hχ ha hsupp
      (hν.mono fun _ h ↦ h.2) (hP.mono fun _ h ↦ h.2) (hM.mono fun _ h ↦ h.2) hlaw) hpath
  let g (x : Ray) : ℝ := (χ (x 10) : ℝ) * A.indicator 1 x
  have hg₀ (x : Ray) : 0 ≤ g x :=
    mul_nonneg (χ _).coe_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  have hg₁ (x : Ray) : ‖g x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hg₀ x)]
    exact (mul_le_of_le_one_left (indicator_nonneg (fun _ _ ↦ zero_le_one) x)
      (NNReal.coe_le_coe.mpr (hχ₁ _))).trans (indicator_le_self' (fun _ _ ↦ zero_le_one) x)
  have hgm : Measurable g := hχx.coe_nnreal_real.mul (measurable_one.indicator hA)
  have hgi (μ : Measure Ray) [IsFiniteMeasure μ] : Integrable g μ :=
    Integrable.of_bound hgm.aestronglyMeasurable 1 (.of_forall hg₁)
  rw [real_withDensity_magnitude hχm hEχ hA, real_withDensity_magnitude hχm hEχ hA,
    real_withDensity_magnitude hχm hEχ hA, hcur g (hgi _) (hgi _) (hgi _), ← integral_const_mul,
    ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hgi _).const_mul C₀) (.of_forall fun x ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (hg₀ x)]
  exact mul_le_mul_of_nonneg_right (hub x) (hg₀ x)

end Window

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g)

/-- The unweighted finite face in ray coordinates with magnitude slot `κ`. -/
local notation "Face" κ:max μ:max => logFaceRescaledMeasure μ (graphJoinFiniteLogFace outer)
  (fun x : Carrier outer ↦ graphJoinRayCoordinates κ x.val) (fun _ ↦ 1)

/-- Lemma 8.10 and (8.13): the polarized trace of the position readout matrix is the integral of `f`
against the position measure `S.μ 0` plus the integral of `q` against the current. -/
theorem trace_position_eq_signed_readouts {κ : WeylTestAmbient → ℝ} (hκ : Measurable κ)
    {f q : Ray → ℝ} (hf : ∀ j, Integrable f (Face κ (S.μ j)))
    (hq : ∀ j, Integrable q (Face κ (S.μ j)))
    (hq' : Integrable q (Face κ (S.μPlus + S.μMinus))) :
    (∑ j, ∫ y, Matrix.trace (vanishClosePositionReadoutMatrix (f y) (q y) *
      weylPolarizationMatrix (Pi.single j 1)) ∂(Face κ (S.μ j))).re =
      (∫ y, f y ∂(Face κ (S.μ 0))) +
        ((∫ y, q y ∂(Face κ S.μPlus)) - ∫ y, q y ∂(Face κ S.μMinus)) := by
  have he : Measurable fun x : Carrier outer ↦ graphJoinRayCoordinates κ x.val :=
    (measurable_graphJoinRayCoordinates hκ).comp measurable_subtypeVal
  have := S.isFiniteMeasure_plus
  have := S.isFiniteMeasure_minus
  have : IsFiniteMeasure (Face κ (S.μPlus + S.μMinus)) :=
    isFiniteMeasure_logFaceRescaledMeasure _ _ (fun _ ↦ le_rfl)
  have h₀ := S.rescaled_trace_eq_signed_readouts (graphJoinFiniteLogFace outer) he (fun _ ↦ 1)
    (f := fun _ ↦ 0) (integrable_const (0 : ℝ)) hq'
  have hcur (s : ℝ) (W : Mat₂) : Matrix.trace (graphJoinCurrentReadoutMatrix 0 s * W) =
      (s : ℂ) * Matrix.trace (hillCurrentMatrix * W) := by
    rw [graphJoinCurrentReadoutMatrix, zero_div, Complex.ofReal_zero, zero_smul, zero_add,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  simp only [hcur, integral_zero, zero_add] at h₀
  have hW (j : Fin 4) : weylPolarizationMatrix (Pi.single j 1) 0 0 =
      (((Pi.single j (1 : ℝ) : Fin 4 → ℝ) 0 : ℝ) : ℂ) := by
    simp [weylPolarizationMatrix]
  have hsplit (j : Fin 4) : (∫ y, Matrix.trace (vanishClosePositionReadoutMatrix (f y) (q y) *
      weylPolarizationMatrix (Pi.single j 1)) ∂(Face κ (S.μ j))) =
      ((∫ y, f y ∂(Face κ (S.μ j)) : ℝ) : ℂ) * (((Pi.single j (1 : ℝ) : Fin 4 → ℝ) 0 : ℝ) : ℂ) +
        ∫ y, (q y : ℂ) * Matrix.trace (hillCurrentMatrix *
          weylPolarizationMatrix (Pi.single j 1)) ∂(Face κ (S.μ j)) := by
    simp only [trace_vanishClosePositionReadoutMatrix_mul, hW]
    rw [integral_add ((hf j).ofReal.mul_const _) ((hq j).ofReal.mul_const _),
      integral_mul_const, integral_complex_ofReal]
  rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib, Complex.add_re, h₀]
  congr 1
  simp [Fin.sum_univ_succ, Pi.single_apply]

/-- Unit-direction points of the finite face with magnitude in a window lie in
the corresponding box, for every magnitude slot. -/
theorem vanishClose_ae_window_mem_box_slot {κ : WeylTestAmbient → ℝ} (hκ : Measurable κ)
    {μ : Measure (Carrier outer)} (hdir : ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1) (a d : ℝ) :
    ∀ᵐ y ∂(Face κ μ), y 10 ∈ Icc a d → y ∈ vanishCloseRayBox (outer + 1) a d := by
  have hg : Measurable fun x : Carrier outer ↦ graphJoinRayCoordinates κ x.val :=
    (measurable_graphJoinRayCoordinates hκ).comp measurable_subtypeVal
  have hP : MeasurableSet {y : Ray | y 10 ∈ Icc a d → y ∈ vanishCloseRayBox (outer + 1) a d} :=
    (measurableSet_Icc.preimage (measurable_pi_apply 10)).compl.union
      (isCompact_vanishCloseRayBox _ _ _).isClosed.measurableSet |>.congr (by
        ext y
        simp only [mem_union, mem_compl_iff, mem_preimage, mem_ofPred_eq]
        tauto)
  refine (ae_map_iff hg.aemeasurable hP).mpr ?_
  rw [ae_withDensity_iff (by fun_prop), ae_restrict_iff' measurableSet_graphJoinFiniteLogFace]
  exact hdir.mono fun x hx _ _ hk ↦ graphJoinRayCoordinates_mem_vanishCloseRayBox hx hk

/-- Unit-direction points of the finite face over the closed ball of the tests with
magnitude in a window lie in the box of that ball. -/
theorem vanishClose_ae_window_mem_ball_box_slot {κ : WeylTestAmbient → ℝ} (hκ : Measurable κ)
    {μ : Measure (Carrier outer)} (hdir : ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1)
    (hball : ∀ᵐ x ∂μ, ‖x.val.2.1‖ ≤ outer) (a d : ℝ) :
    ∀ᵐ y ∂(Face κ μ), y 10 ∈ Icc a d → y ∈ vanishCloseRayBox outer a d := by
  have hg : Measurable fun x : Carrier outer ↦ graphJoinRayCoordinates κ x.val :=
    (measurable_graphJoinRayCoordinates hκ).comp measurable_subtypeVal
  have hP : MeasurableSet {y : Ray | y 10 ∈ Icc a d → y ∈ vanishCloseRayBox outer a d} :=
    (measurableSet_Icc.preimage (measurable_pi_apply 10)).compl.union
      (isCompact_vanishCloseRayBox _ _ _).isClosed.measurableSet |>.congr (by
        ext y
        simp only [mem_union, mem_compl_iff, mem_preimage, mem_ofPred_eq]
        tauto)
  refine (ae_map_iff hg.aemeasurable hP).mpr ?_
  rw [ae_withDensity_iff (by fun_prop), ae_restrict_iff' measurableSet_graphJoinFiniteLogFace]
  exact (hdir.and hball).mono fun x hx _ _ hk ↦
    graphJoinRayCoordinates_mem_vanishCloseRayBox_of_norm_le hx.1 hx.2 hk

/-- (8.13): the windowed two-measure identity of the actual field, with the position measure `S.μ 0`
in the free term. For every windowed ray test and every `η > 0` it suffices to have one smooth
symbol which is entrywise within `η` of the readout at the unit-direction points of the finite face,
at most `η` on the infinite-frequency face, and with finite-scale pairings eventually at most `η`.
-/
theorem vanishClose_positionWindowLaw_of_approx (L : GraphJoinPlateauLimitSymbols (outer + 1))
    {δ' c' : ℝ} {κ : WeylTestAmbient → ℝ} (hκ : Measurable κ)
    (happ : ∀ a d : ℝ, 0 < a → ∀ f : Ray → ℝ, ContDiff ℝ ∞ f →
      (∀ x, x 10 ∉ Icc a d → f x = 0) → ∀ η > (0 : ℝ), ∃ Q : WeylTestAmbient → Mat₂,
        (∀ i j, ContDiff ℝ ∞ fun x ↦ Q x i j) ∧
        (∀ x : Carrier outer, ‖x.val.2.2.1‖ = 1 → x ∈ graphJoinFiniteLogFace outer → ∀ i j,
          ‖Q x.val i j - vanishClosePositionReadoutMatrix
            (vanishCloseTransport (L.field δ' c') f (graphJoinRayCoordinates κ x.val) 0)
            (vanishCloseTransport (L.field δ' c') f (graphJoinRayCoordinates κ x.val) 1 -
              vanishCloseTransport (L.field δ' c') f (graphJoinRayCoordinates κ x.val) 0) i j‖
                ≤ η) ∧
        (∀ x : Carrier outer, ‖x.val.2.2.1‖ = 1 → x.val.2.2.2.1 = 1 → ∀ i j,
          ‖Q x.val i j‖ ≤ η) ∧
        ∀ᶠ m in atTop, |(S.vanishClosePairing Q m).re| ≤ η) :
    vanishCloseWindowSignedLaw (L.field δ' c') (Face κ (S.μ 0)) (Face κ S.μPlus)
      (Face κ S.μMinus) := by
  intro a d ha f hf hf₀
  have hfin := S.isFiniteMeasure
  have := S.isFiniteMeasure_plus
  have := S.isFiniteMeasure_minus
  have hi {μ : Measure (Carrier outer)} [IsFiniteMeasure μ] (hdir : ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1)
      (w : ℝ) : Integrable (fun y ↦ vanishCloseTransport (L.field δ' c') f y w) (Face κ μ) := by
    have : IsFiniteMeasure (Face κ μ) :=
      isFiniteMeasure_logFaceRescaledMeasure _ _ (fun _ ↦ le_rfl)
    exact L.integrable_transport_window (vanishClose_ae_window_mem_box_slot hκ hdir a d) hf hf₀ w
  have hj (j : Fin 4) (w : ℝ) := hi (S.vanishClose_ae_unit_direction_limit j) w
  have hs (w : ℝ) := hi S.vanishClose_ae_unit_direction w
  refine (S.trace_position_eq_signed_readouts hκ (fun j ↦ hj j 0)
    (fun j ↦ (hj j 1).sub (hj j 0)) ((hs 1).sub (hs 0))).symm.trans ?_
  obtain ⟨C, hC, htr⟩ := exists_norm_trace_sub_trace_le
  refine S.vanishClose_window_readout_eq_zero hκ (M := fun y ↦ vanishClosePositionReadoutMatrix
    (vanishCloseTransport (L.field δ' c') f y 0) (vanishCloseTransport (L.field δ' c') f y 1 -
      vanishCloseTransport (L.field δ' c') f y 0)) (fun j ↦ ?_) fun η hη ↦ ?_
  · simp only [trace_vanishClosePositionReadoutMatrix_mul]
    exact (((hj j 0).ofReal.mul_const _).add
      (((hj j 1).sub (hj j 0)).ofReal.mul_const _)).aestronglyMeasurable
  · obtain ⟨Q, hQ, hQf, hQi, hQm⟩ := happ a d ha f hf hf₀ _ (lt_min hη (div_pos hη hC))
    have hle : C * min η (η / C) ≤ η :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans (mul_div_cancel₀ _ hC.ne').le
    refine ⟨Q, hQ, fun j x hx hxf ↦ (htr _ _ j (hQf x hx hxf)).trans hle, fun j x hx hu ↦ ?_,
      hQm.mono fun m hm ↦ hm.trans (min_le_left _ _)⟩
    have h := htr (Q x.val) 0 j (η := min η (η / C)) fun i k ↦ by
      rw [Matrix.zero_apply, sub_zero]
      exact hQi x hx hu i k
    rw [zero_mul, Matrix.trace_zero, sub_zero] at h
    exact h.trans hle

/-- Step 1 of the proof of Proposition 8.1 above the first instability band. The two-measure
identity, the vanishing in the bands `|κ - n_j| < 2 w_j`, the domination of the current by `C₀ S.μ
0` above the threshold `k₀` (`k_- = 1/8` in the paper; Lemma 8.10), the absolute continuity of the
velocity measure `S.μ 1` (8.23), and the class (i) estimates for controls bounded by `C₀` on boxes
of ratio at most `M` over the closed ball of the tests (which carries the limits,
`GraphJoinFailureSequence.ae_norm_le_of_metric_bounds`) show that the sign measures vanish on the
finite face where `n_0 ≤ κ`. -/
theorem vanishClose_finite_face_null (L : GraphJoinPlateauLimitSymbols (outer + 1))
    {δ' c' C₀ M k₀ : ℝ} (hc : δ' < 2 * c') (hC₀ : 0 ≤ C₀) {κ : WeylTestAmbient → ℝ}
    (hκ : Measurable κ) (hball : ∀ᵐ x ∂(S.μPlus + S.μMinus), ‖x.val.2.1‖ ≤ outer)
    {n w : ℕ → ℝ} (hw : ∀ j, 0 < w j) (hwn : ∀ j, w j < n j)
    (hmono : Monotone n) (hunb : ∀ t, ∃ j, t < n j)
    (hratio : ∀ j, n (j + 1) + w (j + 1) ≤ M * (n j - w j)) (hk : ∀ j, k₀ ≤ n j - w j)
    (hgap : ∀ j, ∀ᵐ x ∂(S.μPlus + S.μMinus), x ∈ graphJoinFiniteLogFace outer →
      2 * w j ≤ |κ x.val - n j|)
    (hdom : ∀ A : Set (Carrier outer), MeasurableSet A →
      A ⊆ {x | x ∈ graphJoinFiniteLogFace outer ∧ k₀ ≤ κ x.val} →
        |S.μPlus.real A - S.μMinus.real A| ≤ C₀ * (S.μ 0).real A)
    (hvel : ∀ A : Set (Carrier outer), MeasurableSet A →
      A ⊆ {x | x ∈ graphJoinFiniteLogFace outer ∧ n 0 ≤ κ x.val} → S.μ 0 A = 0 → S.μ 1 A = 0)
    (hlaw : vanishCloseWindowSignedLaw (L.field δ' c') (Face κ (S.μ 0)) (Face κ S.μPlus)
      (Face κ S.μMinus))
    (hpath : ∀ lo hi, 0 < lo → lo ≤ hi → hi ≤ M * lo →
      vanishCloseControlledBoxGeometry (L.mono (le_add_of_nonneg_right zero_le_one) :
        GraphJoinPlateauLimitSymbols outer) δ' C₀ lo hi) :
    (S.μPlus + S.μMinus) {x | x ∈ graphJoinFiniteLogFace outer ∧ n 0 ≤ κ x.val} = 0 := by
  have hfin := S.isFiniteMeasure
  have := S.isFiniteMeasure_plus
  have := S.isFiniteMeasure_minus
  let e (x : Carrier outer) := graphJoinRayCoordinates κ x.val
  have hκ' : Measurable fun x : Carrier outer ↦ κ x.val := hκ.comp measurable_subtypeVal
  have he : Measurable e := (measurable_graphJoinRayCoordinates hκ).comp measurable_subtypeVal
  have hs := measurableSet_graphJoinFiniteLogFace (outer := outer)
  have hone (μ : Measure (Carrier outer)) :
      (Face κ μ) = Measure.map e (μ.restrict (graphJoinFiniteLogFace outer)) := by
    change Measure.map _ ((μ.restrict _).withDensity fun _ ↦ ((1 : ℝ≥0) : ℝ≥0∞)) = _
    rw [ENNReal.coe_one, withDensity_const, one_smul]
  have hF (μ : Measure (Carrier outer)) [IsFiniteMeasure μ] : IsFiniteMeasure (Face κ μ) :=
    isFiniteMeasure_logFaceRescaledMeasure _ _ (fun _ ↦ le_rfl)
  have := hF (S.μ 0)
  have := hF S.μPlus
  have := hF S.μMinus
  have hreal (μ : Measure (Carrier outer)) {B : Set Ray} (hB : MeasurableSet B) :
      (Face κ μ).real B = μ.real (e ⁻¹' B ∩ graphJoinFiniteLogFace outer) := by
    rw [hone, measureReal_def, measureReal_def, Measure.map_apply he hB,
      Measure.restrict_apply (he hB)]
  have hsum {q : (Carrier outer) → Prop} (h : ∀ᵐ x ∂(S.μPlus + S.μMinus), q x) :
      ∀ᵐ x ∂S.μ 0, q x := by
    rw [S.plus_add_minus] at h
    exact (ae_add_measure_iff.mp
      ((Measure.ae_smul_measure_iff (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)).mp h)).1
  let L' : GraphJoinPlateauLimitSymbols outer := L.mono (le_add_of_nonneg_right zero_le_one)
  have hflat {μ : Measure (Carrier outer)} (hdir : ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1)
      (hb : ∀ᵐ x ∂μ, ‖x.val.2.1‖ ≤ outer)
      (hg : ∀ j, ∀ᵐ x ∂μ, x ∈ graphJoinFiniteLogFace outer → 2 * w j ≤ |κ x.val - n j|) (j : ℕ) :
      ∀ᵐ y ∂(Face κ μ), (y 10 ∈ Icc (n j - w j) (n (j + 1) + w (j + 1)) →
        y ∈ vanishCloseRayBox outer (n j - w j) (n (j + 1) + w (j + 1))) ∧
          deriv (fun t ↦ (vanishCloseGapCutoff n w j t : ℝ)) (y 10) = 0 := by
    have hc (i : ℕ) : ∀ᵐ y ∂(Face κ μ), y ∈ {y : Ray | 2 * w i ≤ |y 10 - n i|} :=
      vanishClose_ae_mem_rescaled hs he measurable_const
        (isClosed_le continuous_const ((continuous_apply 10).sub continuous_const).abs)
        ((hg i).mono fun _ hx hxs _ ↦ hx hxs)
    filter_upwards [vanishClose_ae_window_mem_ball_box_slot hκ hdir hb (n j - w j)
      (n (j + 1) + w (j + 1)), hc j, hc (j + 1)] with y h₁ h₂ h₃
    exact ⟨h₁, deriv_vanishCloseGapCutoff_eq_zero hw h₂ h₃⟩
  have hgP := fun j ↦ (ae_add_measure_iff.mp (hgap j)).1
  have hgM := fun j ↦ (ae_add_measure_iff.mp (hgap j)).2
  have hdir := ae_add_measure_iff.mp S.vanishClose_ae_unit_direction
  have hballs := ae_add_measure_iff.mp hball
  have hwin (j : ℕ) : S.μ 0 {x | x ∈ graphJoinFiniteLogFace outer ∧
      κ x.val ∈ Icc (n j) (n (j + 1))} = 0 := by
    have ha : 0 < n j - w j := sub_pos.mpr (hwn j)
    have hlohi : n j - w j ≤ n (j + 1) + w (j + 1) := by
      linarith only [hmono (Nat.le_succ j), hw j, hw (j + 1)]
    have hz := L'.window_measure_eq_zero (ν := Face κ (S.μ 0)) (νP := Face κ S.μPlus)
      (νM := Face κ S.μMinus) ha hc hC₀ (contDiff_vanishCloseGapCutoff n w j)
      (fun t ↦ NNReal.coe_le_coe.mp ((congrFun (coe_vanishCloseGapCutoff n w j) t).trans_le
        (vanishClose_physicalLogCutoff_le_one _ _ _ _ _)))
      (fun t ht ↦ by_contra fun h ↦ ht (mem_Icc_of_vanishCloseGapCutoff_ne_zero hw h))
      (hflat (S.vanishClose_ae_unit_direction_limit 0) (hsum hball) (fun j ↦ hsum (hgap j)) j)
      (hflat hdir.1 hballs.1 hgP j) (hflat hdir.2 hballs.2 hgM j) ?_ hlaw (hpath _ _ ha hlohi (hratio j))
    · have hB : MeasurableSet {y : Ray | y 10 ∈ Icc (n j) (n (j + 1))} :=
        measurableSet_Icc.preimage (measurable_pi_apply 10)
      have h₁ : (Face κ (S.μ 0)) {y : Ray | y 10 ∈ Icc (n j) (n (j + 1))} = 0 := by
        have h := congrArg (fun μ : Measure Ray ↦ μ {y | y 10 ∈ Icc (n j) (n (j + 1))}) hz
        change _ = (0 : ℝ≥0∞) at h
        rw [withDensity_apply _ hB, setLIntegral_congr_fun hB (g := fun _ ↦ 1) fun y hy ↦ by
          simp only [vanishCloseGapCutoff_eq_one hw hy, ENNReal.coe_one], setLIntegral_one] at h
        exact h
      rw [hone, Measure.map_apply he hB, Measure.restrict_apply (he hB)] at h₁
      refine measure_mono_null (fun x hx ↦ ?_) h₁
      exact ⟨hx.2, hx.1⟩
    · intro B hB hBs
      rw [hreal _ hB, hreal _ hB, hreal _ hB]
      exact hdom _ ((he hB).inter hs) fun x hx ↦ ⟨hx.2, (hk j).trans (hBs hx.1).1⟩
  let T : Set (Carrier outer) := {x | x ∈ graphJoinFiniteLogFace outer ∧ n 0 ≤ κ x.val}
  have hT : MeasurableSet T := hs.inter (measurableSet_le measurable_const hκ')
  have hT₀ : S.μ 0 T = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null hwin)
    have hex : ∃ J, κ x.val < n J := hunb _
    have hJ0 : Nat.find hex ≠ 0 := fun h ↦ by
      have h' := Nat.find_spec hex
      rw [h] at h'
      exact h'.not_ge hx.2
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hJ0
    have hhigh : κ x.val < n (j + 1) := by
      have h' := Nat.find_spec hex
      rwa [hj] at h'
    exact mem_iUnion.mpr ⟨j, hx.1, le_of_not_gt (Nat.find_min hex (by omega)), hhigh.le⟩
  have hT₁ : S.μ 1 T = 0 := hvel T hT subset_rfl hT₀
  change (S.μPlus + S.μMinus) T = 0
  have hz : ∀ᵐ x ∂(S.μ 0 + S.μ 1), x ∉ T :=
    ae_add_measure_iff.mpr ⟨measure_eq_zero_iff_ae_notMem.mp hT₀, measure_eq_zero_iff_ae_notMem.mp hT₁⟩
  rw [S.plus_add_minus]
  exact measure_eq_zero_iff_ae_notMem.mpr (Measure.ae_smul_measure hz _)

end GraphJoinFailureSequence

end NLW
