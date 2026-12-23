module

public import NLW.Acoustic.GraphJoinAdjointRebase
public import NLW.Scalar.LevelStartBounds
public import NLW.Scalar.LevelPhysicalTests

import all NLW.Scalar.LevelPhysicalTests
import all NLW.Acoustic.GraphAdjointSlabEnergy
import all NLW.Acoustic.GraphComplexAdjoint
import all NLW.Scalar.AdjointLowSpacetime
import all NLW.Scalar.AdjointCoercivity
import NLW.Scalar.AdjointVariableCoercivity
import NLW.Scalar.LowDividedTime
import Mathlib.Tactic.Linarith

/-! # Localized graph coercivity under time translation

The physical compact tests can be split into real components and transported
between a late tail and a rebased profile clock. Coefficient comparison is
made on an open neighborhood of each test support.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "ST" => ℝ × Space
local notation "Θ[" T "]" => (Fin 2 → AddCircle T)
local notation "H" => carrierScale
local notation "N₂" => scalarL2Norm

private theorem rebase_scale_smooth (h δ : ℝ) : ContDiff ℝ ∞ (H h δ) :=
  contDiff_const.mul (contDiff_const.mul contDiff_id).exp

/-- A shifted scalar residual vanishes outside the closed support of the test. -/
theorem scalar_shifted_residual_eq_zero_off_tsupport
    {B : Fin 3 → CT → ℝ} {g : Fin 3 → Fin 3 → CT → ℝ} {V : CT → ℝ}
    (c : ℝ) {w : CT → ℂ} {x : CT} (hx : x ∉ tsupport w) :
    scalarShiftedOperator B g V c w x = 0 := by
  have hz : w =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [(scalarShiftedOperator_congr_nhds c (fun _ ↦ Filter.EventuallyEq.rfl)
    (fun _ _ ↦ Filter.EventuallyEq.rfl) Filter.EventuallyEq.rfl hz).eq_of_nhds]
  have hT : scalarTransport B (0 : CT → ℂ) = 0 := by
    funext y
    simp [scalarTransport, scalarSkewDirection]
  have hM : scalarDivergenceOperator g (0 : CT → ℂ) = 0 := by
    have hflux (i : Fin 3) :
        (∑ j, g i j • (fun y ↦ fderiv ℝ (0 : CT → ℂ) y (scalarSpatialDirection j))) = 0 := by
      ext y
      simp
    funext y
    simp only [scalarDivergenceOperator, hflux]
    simp
  simp [scalarShiftedOperator, hT, hM]

/-- The profile residual translates with the scale and torus angle of the new
origin. This identity concerns the time-dependent profiles. -/
theorem AdjointProfiles.operator_adjointTimeRebase {T : ℝ} (F : AdjointProfiles 3 T)
    (δ : ℝ) (Ω : Fin 2 → ℝ) (ε h s : ℝ) (θ : Θ[T]) (c : ℝ) (w : CT → ℂ) :
    F.operator δ Ω ε (H h δ s) (adjointAngle Ω ε θ s) c (w ∘ adjointTimeRebase s) =
      F.operator δ Ω ε h θ c w ∘ adjointTimeRebase s := by
  have ha (t : ℝ) : adjointAngle Ω ε θ (t + s) =
      adjointAngle Ω ε (adjointAngle Ω ε θ s) t := by
    unfold adjointAngle
    rw [adjoint_torus_angle_rebase T Ω ε s t, add_assoc]
  unfold AdjointProfiles.operator
  rw [← scalarShiftedOperator_adjointTimeRebase]
  congr 1
  · funext i x
    simp only [AdjointProfiles.B, comp_apply, adjointTimeRebase_apply,
      carrierScale_adjointTimeRebase, ha]
    rfl
  · funext i j x
    simp only [AdjointProfiles.b, comp_apply, adjointTimeRebase_apply,
      carrierScale_adjointTimeRebase, ha]
    rfl
  · funext x
    simp only [AdjointProfiles.V₀, AdjointProfiles.W₀, comp_apply, adjointTimeRebase_apply,
      carrierScale_adjointTimeRebase, ha]
    rfl

/-- In the interior spatial plateau, matching the original graph jets and the
rebased profile coefficients gives equality of the entire translated residual.
The equality is valid on the support and both residuals vanish outside it. -/
theorem RegularGraphTrial.joinAdjoint_eq_rebased_profile_on_test
    {T h δ t₀ η r ε : ℝ} (graph : RegularGraphTrial h δ t₀)
    (hη : 0 < η) (hr : 0 < r) (hrR : r < graph.r)
    (p : ℕ) (F : AdjointProfiles 3 T) (Ω : Fin 2 → ℝ) (θ : Θ[T]) (c s : ℝ)
    {w : CT → ℂ}
    (hw : tsupport w ⊆ graphTrialProductChart.symm ⁻¹'
      (Ioi (t₀ + 2 * η) ×ˢ ball (0 : Space) r))
    (hB : ∀ i, EqOn (F.B δ Ω ε h θ i) (graphTrialDrift graph.ψ i ∘ graphTrialProductChart.symm)
      (graphTrialProductChart.symm ⁻¹' (Ioi (t₀ + 2 * η) ×ˢ ball (0 : Space) r)))
    (hg : ∀ i j, EqOn (F.b δ Ω ε h θ i j)
      (graphTrialSpatialMatrix graph.ψ i j ∘ graphTrialProductChart.symm)
      (graphTrialProductChart.symm ⁻¹' (Ioi (t₀ + 2 * η) ×ˢ ball (0 : Space) r)))
    (hV : EqOn (fun x ↦ (H h δ x.1)⁻¹ ^ 2 * F.V₀ δ h x.1 + F.W₀ δ Ω ε h θ x)
      (fun x ↦ (p : ℝ) * graph.P (1 / (δ * H h δ x.1)) ^ (p - 1) / H h δ x.1 ^ 2 +
        graphTrialPotential p graph.ψ graph.V (H h δ)
          (fun a ↦ graph.P (1 / (δ * H h δ a))) (graphTrialProductChart.symm x))
      (graphTrialProductChart.symm ⁻¹' (Ioi (t₀ + 2 * η) ×ˢ ball (0 : Space) r))) :
    F.operator δ Ω ε (H h δ s) (adjointAngle Ω ε θ s) c (w ∘ adjointTimeRebase s) =
      graph.joinAdjoint η hr hrR p c w ∘ adjointTimeRebase s := by
  rw [F.operator_adjointTimeRebase]
  have he := (scalar_adjoint_images_eq_of_eqOn_tsupport
    ((isOpen_Ioi.prod isOpen_ball).preimage graphTrialProductChart.symm.continuous)
    hw c hB hg hV).2
  have hj := graph.joinAdjoint_adjoint_rebase hη hr hrR p c s w hw
  rw [AdjointProfiles.operator, he, ← hj, ← scalarShiftedOperator_adjointTimeRebase]
  congr 1
  funext x
  simp only [comp_apply, adjointTimeRebase_apply, carrierScale_adjointTimeRebase]
  rfl

/-- Compactness allows an anchor strictly between the requested tail start and
the test support while preserving any strict upper scale bound on the support. -/
theorem exists_graph_test_rebase_anchor {w : CT → ℂ} {a h δ q : ℝ}
    (hw : HasCompactSupport w) (hne : (tsupport w).Nonempty)
    (ha : ∀ x ∈ tsupport w, a < x.1) (hq : ∀ x ∈ tsupport w, H h δ x.1 < q) :
    ∃ s, a < s ∧ (∀ x ∈ tsupport w, s < x.1) ∧ H h δ s < q := by
  obtain ⟨x, hx, hmin⟩ := hw.exists_isMinOn hne continuous_fst.continuousOn
  have hm : IsOpen (Ioi a ∩ H h δ ⁻¹' Iio q) :=
    isOpen_Ioi.inter (isOpen_Iio.preimage (rebase_scale_smooth h δ).continuous)
  have hx' : x.1 ∈ Ioi a ∩ H h δ ⁻¹' Iio q := ⟨ha x hx, hq x hx⟩
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hm x.1 hx'
  let s := x.1 - d / 2
  have hs : s ∈ ball x.1 d := by
    rw [mem_ball, Real.dist_eq, show s - x.1 = -(d / 2) by dsimp [s]; ring,
      abs_neg, abs_of_pos (half_pos hd)]
    exact half_lt_self hd
  exact ⟨s, (hball hs).1, fun y hy ↦ (sub_lt_self _ (half_pos hd)).trans_le (hmin hy),
    (hball hs).2⟩


private def realComponent (w : CT → ℂ) : CT → ℂ := fun x ↦ (w x).re
private def imagComponent (w : CT → ℂ) : CT → ℂ := fun x ↦ (w x).im

private theorem component_split (w : CT → ℂ) :
    w = realComponent w + Complex.I • imagComponent w := by
  funext x
  exact (Complex.re_add_im (w x)).symm.trans (by simp [realComponent, imagComponent, mul_comm])

private theorem component_tests {w : CT → ℂ} (hs : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    (ContDiff ℝ ∞ (realComponent w) ∧ HasCompactSupport (realComponent w)) ∧
    (ContDiff ℝ ∞ (imagComponent w) ∧ HasCompactSupport (imagComponent w)) :=
  ⟨⟨Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp hs),
      (hc.comp_left Complex.reCLM.map_zero).comp_left Complex.ofRealCLM.map_zero⟩,
    ⟨Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp hs),
      (hc.comp_left Complex.imCLM.map_zero).comp_left Complex.ofRealCLM.map_zero⟩⟩

private theorem fourier_add_i {u v : CT → ℂ} (hu : Continuous u) (huc : HasCompactSupport u)
    (hv : Continuous v) (hvc : HasCompactSupport v) :
    scalarSpatialFourier (u + Complex.I • v) =
      scalarSpatialFourier u + Complex.I • scalarSpatialFourier v := by
  rw [spatial_fourier_add hu huc (hv.const_smul _) hvc.smul_left]
  congr 1
  funext z
  simp only [scalarSpatialFourier, Real.fourier_eq', comp_apply, Pi.smul_apply,
    smul_comm _ Complex.I, integral_smul]

private theorem time_deriv_add_i {u v : CT → ℂ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    scalarTimeDeriv (u + Complex.I • v) = scalarTimeDeriv u + Complex.I • scalarTimeDeriv v := by
  funext x
  let I : ℂ →L[ℝ] ℂ := (Complex.I : ℂ) • ContinuousLinearMap.id ℝ ℂ
  have hi : Complex.I • v = I ∘ v := rfl
  change fderiv ℝ (u + Complex.I • v) x (1, 0) = _
  rw [hi, fderiv_add (hu.differentiable (by simp) x)
    ((I.contDiff.comp hv).differentiable (by simp) x),
    I.fderiv_comp_left (hv.differentiable (by simp) x)]
  rfl

private theorem l2_add_i_le {X : Type*} [MeasureSpace X] {u v : X → ℂ}
    (hu : MemLp u 2) (hv : MemLp v 2) :
    N₂ (u + Complex.I • v) ≤ N₂ u + N₂ v := by
  have hI := hv.const_smul Complex.I
  have he : N₂ (Complex.I • v) = N₂ v := by
    unfold scalarL2Norm
    simp only [Pi.smul_apply, norm_smul, Complex.norm_I, one_mul]
  rw [← he]
  exact l2_add_le hu hI

private theorem time_deriv_test {u : CT → ℂ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) :
    ContDiff ℝ ∞ (scalarTimeDeriv u) ∧ HasCompactSupport (scalarTimeDeriv u) :=
  ⟨(hu.fderiv_right (by simp)).clm_apply contDiff_const, huc.fderiv_apply ℝ (1, 0)⟩

private theorem basic_norm_add_i_le {h δ : ℝ} (hh : 0 < h) {u v : CT → ℂ}
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) :
    adjointBracketNorm (u + Complex.I • v) +
      adjointTruncatedTimeNorm (H h δ) (u + Complex.I • v) ≤
      (adjointBracketNorm u + adjointTruncatedTimeNorm (H h δ) u) +
        (adjointBracketNorm v + adjointTruncatedTimeNorm (H h δ) v) := by
  let m : ST → ℝ := fun z ↦ min 1 (H h δ z.1 * scalarBracketFrequency z.2)
  have hm : Continuous m :=
    continuous_const.min (((rebase_scale_smooth h δ).continuous.comp continuous_fst).mul
      (by unfold scalarBracketFrequency; fun_prop))
  have hmLp {f : CT → ℂ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
      MemLp (fun z ↦ m z • scalarSpatialFourier f z) 2 volume :=
    (bounded_smul hm.measurable (memLp_scalarSpatialFourier_test hf hfc) zero_le_one
      (fun z ↦ by
        change |min 1 (H h δ z.1 * scalarBracketFrequency z.2)| ≤ 1
        have hnon : 0 ≤ H h δ z.1 * scalarBracketFrequency z.2 :=
          mul_nonneg (show 0 ≤ H h δ z.1 from mul_nonneg hh.le (Real.exp_pos _).le)
            (show 0 ≤ scalarBracketFrequency z.2 from Real.sqrt_nonneg _)
        rw [abs_of_nonneg (le_min zero_le_one hnon)]
        exact min_le_left _ _)).1
  obtain ⟨hu', huc'⟩ := time_deriv_test hu huc
  obtain ⟨hv', hvc'⟩ := time_deriv_test hv hvc
  have hb := l2_add_i_le (scalarBracketFrequency_plancherel hu huc).1
    (scalarBracketFrequency_plancherel hv hvc).1
  have ht := l2_add_i_le (hmLp hu' huc') (hmLp hv' hvc')
  unfold adjointBracketNorm adjointTruncatedTimeNorm
  rw [time_deriv_add_i hu hv, fourier_add_i hu.continuous huc hv.continuous hvc,
    fourier_add_i hu'.continuous huc' hv'.continuous hvc']
  simp only [Pi.add_apply, Pi.smul_apply, smul_add, smul_comm (_ : ℝ) Complex.I]
  dsimp only [m] at ht
  exact (add_le_add hb ht).trans_eq (add_add_add_comm _ _ _ _)

private theorem large_norm_add_i_le (h δ : ℝ) {u v : CT → ℂ}
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v)
    (hh : 0 < h) :
    adjointLargeNorm (H h δ) (u + Complex.I • v) ≤
      adjointLargeNorm (H h δ) u + adjointLargeNorm (H h δ) v := by
  have hb := l2_add_i_le (scalarBracketFrequency_plancherel hu huc).1
    (scalarBracketFrequency_plancherel hv hvc).1
  obtain ⟨hu', huc'⟩ := time_deriv_test hu huc
  obtain ⟨hv', hvc'⟩ := time_deriv_test hv hvc
  have ht := l2_add_i_le (hu'.continuous.memLp_of_hasCompactSupport huc')
    (hv'.continuous.memLp_of_hasCompactSupport hvc')
  have hi : Continuous (fun x : CT ↦ (H h δ x.1)⁻¹) :=
    ((rebase_scale_smooth h δ).continuous.comp continuous_fst).inv₀
      (fun x ↦ (mul_pos hh (Real.exp_pos _)).ne')
  have hU : MemLp (fun x ↦ (H h δ x.1)⁻¹ • u x) 2 volume :=
    (hi.smul hu.continuous).memLp_of_hasCompactSupport huc.smul_left
  have hV : MemLp (fun x ↦ (H h δ x.1)⁻¹ • v x) 2 volume :=
    (hi.smul hv.continuous).memLp_of_hasCompactSupport hvc.smul_left
  have hi' := l2_add_i_le hU hV
  unfold adjointLargeNorm adjointBracketNorm adjointInverseScaleNorm
  rw [time_deriv_add_i hu hv, fourier_add_i hu.continuous huc hv.continuous hvc]
  simp only [Pi.add_apply, Pi.smul_apply, smul_add, smul_comm (_ : ℝ) Complex.I]
  change N₂ (fun z ↦ scalarBracketFrequency z.2 • scalarSpatialFourier u z +
      Complex.I • scalarBracketFrequency z.2 • scalarSpatialFourier v z) ≤ _ at hb
  change N₂ (fun x : CT ↦ (H h δ x.1)⁻¹ • u x +
      Complex.I • (H h δ x.1)⁻¹ • v x) ≤ _ at hi'
  linarith only [hb, ht, hi']



private theorem low_component_bounds {h δ : ℝ} (hh : 0 < h) {w : CT → ℂ}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    adjointLowNorm (H h δ) (realComponent w) ≤ adjointLowNorm (H h δ) w ∧
    adjointLowNorm (H h δ) (imagComponent w) ≤ adjointLowNorm (H h δ) w := by
  let u := realComponent w
  let v := imagComponent w
  let m : ST → ℝ := fun z ↦
    if H h δ z.1 * scalarBracketFrequency z.2 ≤ 2 then (H h δ z.1)⁻¹ else 0
  let U : ST → ℂ := fun z ↦ m z • scalarSpatialFourier u z
  let V : ST → ℂ := fun z ↦ m z • scalarSpatialFourier v z
  let W : ST → ℂ := fun z ↦ m z • scalarSpatialFourier w z
  let e := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg Space)
  let J : ST → ℂ := fun z ↦ star (W (e z))
  obtain ⟨⟨hu, huc⟩, ⟨hv, hvc⟩⟩ := component_tests hw hc
  have hs : W = U + Complex.I • V := by
    have hf := fourier_add_i hu.continuous huc hv.continuous hvc
    rw [← component_split w] at hf
    funext z
    simp only [W, U, V, hf, Pi.add_apply, Pi.smul_apply, smul_add,
      smul_comm (_ : ℝ) Complex.I, u, v]
  have hreal {f : CT → ℂ} (hf : ∀ x, star (f x) = f x) (z : ST) :
      star (scalarSpatialFourier f (e z)) = scalarSpatialFourier f z := by
    change star (𝓕 (f ∘ scalarSliceMap z.1) (-z.2)) = 𝓕 (f ∘ scalarSliceMap z.1) z.2
    rw [Complex.star_def, ← low_fourier_conjugate_symbol]
    have heq : (fun y ↦ (starRingEnd ℂ) ((f ∘ scalarSliceMap z.1) y)) =
        f ∘ scalarSliceMap z.1 := funext fun y ↦ hf (scalarSliceMap z.1 y)
    rw [heq]
  have hm (z : ST) : m (e z) = m z := by
    change (if H h δ z.1 * scalarBracketFrequency (-z.2) ≤ 2 then (H h δ z.1)⁻¹ else 0) = _
    simp only [m, scalarBracketFrequency, norm_neg]
    rfl
  have hj : J = U - Complex.I • V := by
    funext z
    have hu' := hreal (f := u) (fun x ↦ Complex.conj_ofReal _) z
    have hv' := hreal (f := v) (fun x ↦ Complex.conj_ofReal _) z
    have hI : star Complex.I = -Complex.I := Complex.conj_I
    simp only [J, hs, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, star_add, star_smul,
      hI, neg_smul, U, V, hm, hu', hv', sub_eq_add_neg, star_trivial]
  have he : MeasurePreserving e (volume : Measure ST) volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id _).prod (Measure.measurePreserving_neg _)
  have hW : MemLp W 2 volume :=
    memLp_adjointLowMultiplier (rebase_scale_smooth h δ)
      (fun a ↦ mul_pos hh (Real.exp_pos _)) hw hc
  have hWe := hW.comp_measurePreserving he
  have hJ : MemLp J 2 volume :=
    hWe.congr_norm (continuous_star.comp_aestronglyMeasurable hWe.aestronglyMeasurable)
      (.of_forall fun z ↦ (norm_star (W (e z))).symm)
  have hJn : N₂ J = N₂ W := by
    unfold scalarL2Norm
    simp only [J, norm_star]
    rw [← he.integral_comp e.measurableEmbedding (fun z ↦ ‖W z‖ ^ 2)]
  have hplus : (2 : ℝ) • U = W + J := by rw [hs, hj]; module
  have hminus : (2 : ℝ) • (Complex.I • V) = W - J := by rw [hs, hj]; module
  have hU := l2_add_le hW hJ
  have hV := l2_add_le hW hJ.neg
  rw [← hplus, l2_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hJn] at hU
  change N₂ (W - J) ≤ N₂ W + N₂ (-J) at hV
  have hneg : N₂ (-J) = N₂ J := by simp only [scalarL2Norm, Pi.neg_apply, norm_neg]
  have hI : N₂ (Complex.I • V) = N₂ V := by
    simp only [scalarL2Norm, Pi.smul_apply, norm_smul, Complex.norm_I, one_mul]
  rw [← hminus, l2_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hI, hneg, hJn] at hV
  exact ⟨by change N₂ U ≤ N₂ W; linarith only [hU],
    by change N₂ V ≤ N₂ W; linarith only [hV]⟩


private def componentPhysicalTest {D : Set ST} (L : ℂ →L[ℝ] ℝ) {w : CT → ℂ}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (hs : tsupport w ⊆ levelPhysicalCoordinates ⁻¹' D) : weightedLevelCompactTests D := by
  let e := levelPhysicalCoordinates.symm
  refine ⟨L ∘ w ∘ e, L.contDiff.comp (hw.comp e.contDiff),
    (hc.comp_homeomorph e.toHomeomorph).comp_left L.map_zero, ?_⟩
  have hpre : tsupport (L ∘ w ∘ e) ⊆ e ⁻¹' tsupport w := by
    apply closure_minimal _ ((isClosed_tsupport w).preimage e.continuous)
    intro z hz
    apply subset_tsupport w
    intro hz'
    exact hz (L.map_zero ▸ congrArg L hz')
  intro z hz
  simpa only [mem_preimage, e, levelPhysicalCoordinates.apply_symm_apply] using
    hs (hpre hz)

private theorem physical_component_residual
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {Q : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (L : ℂ →L[ℝ] ℝ) (c : ℝ) {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) :
    let e := levelPhysicalCoordinates
    let A : ℝ → (CT → ℂ) → CT → ℂ := scalarShiftedOperator (fun i ↦ B i ∘ e) (fun i j ↦ g i j ∘ e) (Q ∘ e)
    levelCoordinateTest (physicalLevelOperator B g Q c (L ∘ w ∘ e.symm)) =
      (fun x ↦ (L (A c w x) : ℂ)) := by
  intro e A
  have he : (L ∘ w ∘ e.symm) ∘ e = L ∘ w := by
    funext x
    simp only [comp_apply, e, levelPhysicalCoordinates.symm_apply_apply]
  funext x
  have hmap := map_shifted_operator (U := (univ : Set CT)) isOpen_univ L
    (fun i ↦ ((hB i).comp e.contDiff).contDiffOn)
    (fun i j ↦ ((hg i j).comp e.contDiff).contDiffOn)
    (Q ∘ e) c hw.contDiffOn (mem_univ x)
  change ((scalarShiftedOperator (fun i ↦ B i ∘ e) (fun i j ↦ g i j ∘ e)
    (Q ∘ e) c ((L ∘ w ∘ e.symm) ∘ e) (e.symm (e x)) : ℝ) : ℂ) = _
  rw [he, e.symm_apply_apply]
  exact congrArg ((↑) : ℝ → ℂ) hmap.symm

private theorem l2_component_le {f : CT → ℂ} (hf : MemLp f 2)
    (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖) :
    N₂ (fun x ↦ (L (f x) : ℂ)) ≤ N₂ f := by
  let g : CT → ℂ := fun x ↦ (L (f x) : ℂ)
  have hm : AEStronglyMeasurable g volume :=
    Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
      (L.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
  rw [l2_eq_lpNorm hm, l2_eq_lpNorm hf.aestronglyMeasurable,
    ← lpNorm_norm hf.aestronglyMeasurable]
  apply lpNorm_mono_real hf.norm
  intro x
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hL _

/-- A real physical basic estimate on a compact test domain gives the complex
Cartesian basic estimate on the same test domain, with constant at most twice
the real constant. -/
theorem graph_basic_coercivity_complex_of_real
    {D : Set ST} {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {Q : ST → ℝ}
    {h δ c C : ℝ} (hh : 0 < h) (hC : 0 ≤ C) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hQ : Continuous Q)
    (hreal : ∀ u : weightedLevelCompactTests D,
      adjointBracketNorm (levelCoordinateTest u) +
        adjointTruncatedTimeNorm (H h δ) (levelCoordinateTest u) ≤
      C * N₂ (levelCoordinateTest (physicalLevelOperator B g Q c u)))
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (hs : tsupport w ⊆ levelPhysicalCoordinates ⁻¹' D) :
    adjointBracketNorm w + adjointTruncatedTimeNorm (H h δ) w ≤
      (2 * C) * N₂ (scalarShiftedOperator (fun i ↦ B i ∘ levelPhysicalCoordinates)
        (fun i j ↦ g i j ∘ levelPhysicalCoordinates) (Q ∘ levelPhysicalCoordinates) c w) := by
  let e := levelPhysicalCoordinates
  let A : ℝ → (CT → ℂ) → CT → ℂ := scalarShiftedOperator (fun i ↦ B i ∘ e) (fun i j ↦ g i j ∘ e) (Q ∘ e)
  have hA : MemLp (A c w) 2 volume := by
    unfold A
    rw [← scalarTimeShiftedOperator_const]
    exact memLp_scalarTimeShiftedOperator (fun i ↦ (hB i).comp e.contDiff)
      (fun i j ↦ (hg i j).comp e.contDiff) (hQ.comp e.continuous) contDiff_const hw hc
  have hcomp (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖) :
      adjointBracketNorm (fun x ↦ (L (w x) : ℂ)) +
        adjointTruncatedTimeNorm (H h δ) (fun x ↦ (L (w x) : ℂ)) ≤ C * N₂ (A c w) := by
    have htest := hreal (componentPhysicalTest L hw hc hs)
    change _ ≤ C * N₂ (levelCoordinateTest
      (physicalLevelOperator B g Q c (L ∘ w ∘ e.symm))) at htest
    have hval : levelCoordinateTest (L ∘ w ∘ e.symm) = fun x ↦ (L (w x) : ℂ) := by
      funext x
      simp only [levelCoordinateTest, comp_apply, e, levelPhysicalCoordinates.symm_apply_apply]
    change adjointBracketNorm (levelCoordinateTest (L ∘ w ∘ e.symm)) +
      adjointTruncatedTimeNorm (H h δ) (levelCoordinateTest (L ∘ w ∘ e.symm)) ≤ _ at htest
    rw [hval, physical_component_residual hB hg L c hw] at htest
    exact htest.trans (mul_le_mul_of_nonneg_left (l2_component_le hA L hL) hC)
  obtain ⟨⟨hu, huc⟩, ⟨hv, hvc⟩⟩ := component_tests hw hc
  have hb := basic_norm_add_i_le (δ := δ) hh hu huc hv hvc
  rw [← component_split w] at hb
  exact hb.trans ((add_le_add (hcomp Complex.reCLM Complex.abs_re_le_norm)
    (hcomp Complex.imCLM Complex.abs_im_le_norm)).trans_eq (by ring))

/-- The real large-shift estimate extends to complex compact tests with the
same shift and the same closed low cutoff. The constant grows by at most two. -/
theorem graph_large_coercivity_complex_of_real
    {D : Set ST} {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {Q : ST → ℝ}
    {h δ c C : ℝ} (hh : 0 < h) (hC : 0 ≤ C) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hQ : Continuous Q)
    (hreal : ∀ u : weightedLevelCompactTests D, adjointLargeNorm (H h δ) (levelCoordinateTest u) ≤
      C * (N₂ (levelCoordinateTest (physicalLevelOperator B g Q c u)) +
        adjointLowNorm (H h δ) (levelCoordinateTest u)))
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (hs : tsupport w ⊆ levelPhysicalCoordinates ⁻¹' D) :
    adjointLargeNorm (H h δ) w ≤
      (2 * C) * (N₂ (scalarShiftedOperator (fun i ↦ B i ∘ levelPhysicalCoordinates)
        (fun i j ↦ g i j ∘ levelPhysicalCoordinates) (Q ∘ levelPhysicalCoordinates) c w) +
        adjointLowNorm (H h δ) w) := by
  let e := levelPhysicalCoordinates
  let A : ℝ → (CT → ℂ) → CT → ℂ := scalarShiftedOperator (fun i ↦ B i ∘ e) (fun i j ↦ g i j ∘ e) (Q ∘ e)
  have hA : MemLp (A c w) 2 volume := by
    unfold A
    rw [← scalarTimeShiftedOperator_const]
    exact memLp_scalarTimeShiftedOperator (fun i ↦ (hB i).comp e.contDiff)
      (fun i j ↦ (hg i j).comp e.contDiff) (hQ.comp e.continuous) contDiff_const hw hc
  have hcomp (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖)
      (hlow : adjointLowNorm (H h δ) (fun x ↦ (L (w x) : ℂ)) ≤ adjointLowNorm (H h δ) w) :
      adjointLargeNorm (H h δ) (fun x ↦ (L (w x) : ℂ)) ≤
        C * (N₂ (A c w) + adjointLowNorm (H h δ) w) := by
    have htest := hreal (componentPhysicalTest L hw hc hs)
    change adjointLargeNorm (H h δ) (levelCoordinateTest (L ∘ w ∘ e.symm)) ≤
      C * (N₂ (levelCoordinateTest (physicalLevelOperator B g Q c (L ∘ w ∘ e.symm))) +
        adjointLowNorm (H h δ) (levelCoordinateTest (L ∘ w ∘ e.symm))) at htest
    have hval : levelCoordinateTest (L ∘ w ∘ e.symm) = fun x ↦ (L (w x) : ℂ) := by
      funext x
      simp only [levelCoordinateTest, comp_apply, e, levelPhysicalCoordinates.symm_apply_apply]
    rw [physical_component_residual hB hg L c hw, hval] at htest
    exact htest.trans (mul_le_mul_of_nonneg_left (add_le_add (l2_component_le hA L hL) hlow) hC)
  obtain ⟨⟨hu, huc⟩, ⟨hv, hvc⟩⟩ := component_tests hw hc
  obtain ⟨hlo, hli⟩ := low_component_bounds hh hw hc
  have hl := large_norm_add_i_le h δ hu huc hv hvc hh
  rw [← component_split w] at hl
  exact hl.trans ((add_le_add (hcomp Complex.reCLM Complex.abs_re_le_norm hlo)
    (hcomp Complex.imCLM Complex.abs_im_le_norm hli)).trans_eq (by ring))


/-- The physical frozen coefficients agree with the evaluated profiles on the
open region containing the tests. The scalar expression then agrees with the
translated original residual as a function on all spacetime. -/
theorem AdjointProfiles.rebased_physical_residual_eq {T : ℝ} (F : AdjointProfiles 3 T)
    {δ ε h s c : ℝ} {Ω : Fin 2 → ℝ} {θ : Θ[T]} {D : Set ST} (hD : IsOpen D)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {Q : ST → ℝ}
    (hB : ∀ i, EqOn (B i ∘ levelPhysicalCoordinates)
      (F.B δ Ω ε (H h δ s) (adjointAngle Ω ε θ s) i) (levelPhysicalCoordinates ⁻¹' D))
    (hg : ∀ i j, EqOn (g i j ∘ levelPhysicalCoordinates)
      (F.b δ Ω ε (H h δ s) (adjointAngle Ω ε θ s) i j) (levelPhysicalCoordinates ⁻¹' D))
    (hQ : EqOn (Q ∘ levelPhysicalCoordinates)
      (fun x ↦ (H (H h δ s) δ x.1)⁻¹ ^ 2 * F.V₀ δ (H h δ s) x.1 +
        F.W₀ δ Ω ε (H h δ s) (adjointAngle Ω ε θ s) x) (levelPhysicalCoordinates ⁻¹' D))
    {w : CT → ℂ} (hw : tsupport (w ∘ adjointTimeRebase s) ⊆ levelPhysicalCoordinates ⁻¹' D) :
    scalarShiftedOperator (fun i ↦ B i ∘ levelPhysicalCoordinates)
      (fun i j ↦ g i j ∘ levelPhysicalCoordinates) (Q ∘ levelPhysicalCoordinates)
      c (w ∘ adjointTimeRebase s) =
        F.operator δ Ω ε h θ c w ∘ adjointTimeRebase s := by
  rw [← F.operator_adjointTimeRebase, AdjointProfiles.operator]
  exact (scalar_adjoint_images_eq_of_eqOn_tsupport
    (hD.preimage levelPhysicalCoordinates.continuous) hw c hB hg hQ).2

/-- Moving the test to a physical late tail preserves the required spatial
region. The elapsed-time origin is the anchor immediately before the test. -/
private theorem translated_test_support {a s : ℝ} {S : Set Space} {w : CT → ℂ}
    (ht : ∀ x ∈ tsupport w, s < x.1)
    (hx : ∀ x ∈ tsupport w, (levelPhysicalCoordinates x).2 ∈ S) :
    tsupport (w ∘ adjointTimeRebase (s - a)) ⊆ levelPhysicalCoordinates ⁻¹' (Ioi a ×ˢ S) := by
  intro x h
  rw [tsupport_comp_eq_preimage] at h
  refine ⟨?_, hx (adjointTimeRebase (s - a) x) h⟩
  have hh := ht _ h
  change s < x.1 + (s - a) at hh
  have he : (levelPhysicalCoordinates x).1 = x.1 := rfl
  rw [mem_Ioi, he]
  change a < x.1
  linarith only [hh]

private theorem scale_initial_lt_of_anchor {h δ a s q : ℝ}
    (hs : H h δ s < H q δ a) : H h δ (s - a) < q := by
  have he : H h δ s = H (H h δ (s - a)) δ a := by
    have he' := carrierScale_adjointTimeRebase h δ (s - a) a
    rw [show a + (s - a) = s by ring] at he'
    exact he'
  rw [he] at hs
  exact lt_of_mul_lt_mul_right hs (Real.exp_pos _).le


/-- The full physical potential used in real compact graph tests. The rapid
oscillator is evaluated at the current time, and the graph remainder has the
fixed physical time extension. -/
@[expose] def RegularGraphTrial.joinPhysicalPotential {h δ t₀ η r : ℝ}
    (graph : RegularGraphTrial h δ t₀) (hr : 0 < r) (hrR : r < graph.r) (p : ℕ) : ST → ℝ :=
  fun z ↦ (p : ℝ) * graph.P (1 / (δ * H h δ z.1)) ^ (p - 1) / H h δ z.1 ^ 2 +
    graphGlobalPotential t₀ η hr hrR p graph.ψ graph.V (H h δ)
      (fun a ↦ graph.P (1 / (δ * H h δ a))) z

private theorem join_physical_coefficients_smooth {h δ t₀ η r : ℝ}
    (graph : RegularGraphTrial h δ t₀) (hη : 0 < η) (hr : 0 < r) (hrR : r < graph.r)
    (p : ℕ) (hh : 0 < h) (hδ : 0 < δ) (hP : ContDiff ℝ ∞ graph.P) :
    (∀ i, ContDiff ℝ ∞ (fun z ↦ graphGlobalDrift t₀ η hr hrR graph.ψ z i)) ∧
    (∀ i j, ContDiff ℝ ∞ (graphGlobalMatrix t₀ η hr hrR graph.ψ i j)) ∧
    Continuous (graph.joinPhysicalPotential (η := η) hr hrR p) := by
  have hrad (z : ST) (hz : z ∈ Ioi t₀ ×ˢ ball (0 : Space) graph.r) :
      0 < physicalGraphRadicand graph.ψ z :=
    (pow_pos graph.gap_pos 2).trans_le
      (sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le (graph.spacelike_gap z hz))
  obtain ⟨hB, hg⟩ := contDiff_graph_global_metric hη hr hrR graph.phase_smooth
    (fun _ hz ↦ graph.slope_pos hz) hrad
  have hH := rebase_scale_smooth h δ
  have hne (a : ℝ) : H h δ a ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
  have hp := hP.comp ((contDiff_const (c := (1 : ℝ))).div (contDiff_const.mul hH)
    (fun a ↦ mul_ne_zero hδ.ne' (hne a)))
  have hW := contDiff_graph_global_potential hη hr hrR p graph.phase_smooth graph.trial_smooth
    hH.contDiffOn hp.contDiffOn (fun a _ ↦ hne a) (fun _ hz ↦ graph.slope_pos hz) hrad
  refine ⟨fun i ↦ (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp hB, hg, ?_⟩
  unfold RegularGraphTrial.joinPhysicalPotential
  exact ((continuous_const.mul ((hp.continuous.comp continuous_fst).pow _)).div
    ((hH.continuous.comp continuous_fst).pow 2) (fun z ↦ pow_ne_zero 2 (hne z.1))).add
      hW.continuous

/-- The Cartesian spatial set corresponding to the physical open test ball. -/
@[expose] def graphJoinTestBall (r : ℝ) : Set (Fin 3 → ℝ) :=
  {x | (levelPhysicalCoordinates (0, x)).2 ∈ ball (0 : Space) r}

section Family

variable {T δ ε t₀ η r : ℝ} (F : AdjointProfiles 3 T) (Ω : Fin 2 → ℝ)
  (G : ∀ h : ℝ, 0 < h → Θ[T] → RegularGraphTrial h δ t₀)
  (hr : 0 < r) (hrG : ∀ h hh θ, r < (G h hh θ).r) (p : ℕ)

variable
  (hB : ∀ h (hh : 0 < h), ∀ θ i, EqOn ((fun i z ↦ graphGlobalDrift t₀ η hr (hrG h hh θ) (G h hh θ).ψ z i) i ∘ levelPhysicalCoordinates)
    (F.B δ Ω ε h θ i) (levelPhysicalCoordinates ⁻¹' (Ioi (t₀ + 2 * η) ×ˢ ball (0 : Space) r)))
  (hg : ∀ h (hh : 0 < h), ∀ θ i j, EqOn ((graphGlobalMatrix t₀ η hr (hrG h hh θ) (G h hh θ).ψ) i j ∘ levelPhysicalCoordinates)
    (F.b δ Ω ε h θ i j) (levelPhysicalCoordinates ⁻¹' (Ioi (t₀ + 2 * η) ×ˢ ball (0 : Space) r)))
  (hQ : ∀ h (hh : 0 < h), ∀ θ, EqOn (((G h hh θ).joinPhysicalPotential (η := η) hr (hrG h hh θ) p) ∘ levelPhysicalCoordinates)
    (fun x ↦ (H h δ x.1)⁻¹ ^ 2 * F.V₀ δ h x.1 + F.W₀ δ Ω ε h θ x)
    (levelPhysicalCoordinates ⁻¹' (Ioi (t₀ + 2 * η) ×ˢ ball (0 : Space) r)))

include hB hg hQ

private theorem graph_test_translate_to_frozen_tail {h s : ℝ} (hh : 0 < h) (θ : Θ[T])
    {w : CT → ℂ} (hw : IsAdjointTest (graphJoinTestBall r) w)
    (hs : ∀ x ∈ tsupport w, s < x.1) (c : ℝ) :
    let a := max 0 (t₀ + 2 * η)
    let d := s - a
    let h' := H h δ d
    let θ' := adjointAngle Ω ε θ d
    let w' := w ∘ adjointTimeRebase d
    ∃ hh' : 0 < h', IsAdjointTest (graphJoinTestBall r) w' ∧
      tsupport w' ⊆ levelPhysicalCoordinates ⁻¹' (Ioi (t₀ + 2 * η) ×ˢ ball (0 : Space) r) ∧
      (G h' hh' θ').joinAdjoint η hr (hrG h' hh' θ') p c w' =
        F.operator δ Ω ε h θ c w ∘ adjointTimeRebase d := by
  intro a d h' θ' w'
  have hh' : 0 < h' := mul_pos hh (Real.exp_pos _)
  have hs' (x : CT) (hx : x ∈ tsupport w) : d < x.1 :=
    (sub_le_self s (le_max_left 0 _)).trans_lt (hs x hx)
  have htest := (adjoint_test_rebase (h := h) (δ := δ) hw hs').1
  have hsupport : tsupport w' ⊆ levelPhysicalCoordinates ⁻¹' (Ioi (t₀ + 2 * η) ×ˢ ball (0 : Space) r) := by
    refine (translated_test_support (a := a) (S := ball (0 : Space) r) hs (fun x hx ↦ ?_)).trans ?_
    · exact (hw.2.2 x hx).2
    · exact preimage_mono (prod_mono (Ioi_subset_Ioi (le_max_right _ _)) Subset.rfl)
  refine ⟨hh', htest, hsupport, ?_⟩
  exact F.rebased_physical_residual_eq (isOpen_Ioi.prod isOpen_ball)
    (hB h' hh' θ') (hg h' hh' θ') (hQ h' hh' θ') hsupport

/-- The real compact graph basic estimate transfers to arbitrary compact
profile tests whose support scale lies below the real estimate's threshold
evaluated at the beginning of the physical late tail. -/
theorem AdjointProfiles.basic_graph_coercivity_rebased (hη : 0 < η) (hδ : 0 < δ)
    (hP : ∀ h hh θ, ContDiff ℝ ∞ (G h hh θ).P) {q C c : ℝ} (hq : 0 < q) (hC : 0 ≤ C)
    (hreal : ∀ h (hh : 0 < h), h < q → ∀ θ (u : weightedLevelCompactTests (Ioi (t₀ + 2 * η) ×ˢ ball (0 : Space) r)),
      adjointBracketNorm (levelCoordinateTest u) +
        adjointTruncatedTimeNorm (H h δ) (levelCoordinateTest u) ≤
        C * N₂ (levelCoordinateTest (physicalLevelOperator (fun i z ↦ graphGlobalDrift t₀ η hr (hrG h hh θ) (G h hh θ).ψ z i) (graphGlobalMatrix t₀ η hr (hrG h hh θ) (G h hh θ).ψ) ((G h hh θ).joinPhysicalPotential (η := η) hr (hrG h hh θ) p) c u)))
    {h : ℝ} (hh : 0 < h) (θ : Θ[T]) {w : CT → ℂ}
    (hw : IsAdjointTest (graphJoinTestBall r) w)
    (hsmall : ∀ x ∈ tsupport w, H h δ x.1 < H q δ (max 0 (t₀ + 2 * η))) :
    adjointBracketNorm w + adjointTruncatedTimeNorm (H h δ) w ≤
      (2 * C) * N₂ (F.operator δ Ω ε h θ c w) := by
  have hex : ∃ s, (∀ x ∈ tsupport w, s < x.1) ∧ H h δ s < H q δ (max 0 (t₀ + 2 * η)) := by
    by_cases hn : (tsupport w).Nonempty
    · obtain ⟨s, _, hs, hsmall'⟩ :=
        exists_graph_test_rebase_anchor hw.2.1 hn (fun x hx ↦ (hw.2.2 x hx).1) hsmall
      exact ⟨s, hs, hsmall'⟩
    · let a := max 0 (t₀ + 2 * η)
      let s := a + Real.log (h / q) / δ + 1
      have he : -δ * s < -δ * a - Real.log (h / q) := by
        dsimp only [s]
        have hd : δ * (Real.log (h / q) / δ) = Real.log (h / q) := by
          field_simp
        linarith only [hδ, hd]
      have hs := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr he) hh
      rw [Real.exp_sub, Real.exp_log (div_pos hh hq)] at hs
      have heq : h * (Real.exp (-δ * a) / (h / q)) = q * Real.exp (-δ * a) := by
        field_simp [hh.ne', hq.ne']
      exact ⟨s, fun x hx ↦ (hn ⟨x, hx⟩).elim, hs.trans_eq heq⟩
  obtain ⟨s, hs, hsq⟩ := hex
  let a := max 0 (t₀ + 2 * η)
  let d := s - a
  let h' := H h δ d
  let θ' := adjointAngle Ω ε θ d
  let w' := w ∘ adjointTimeRebase d
  obtain ⟨hh', hw', hsupport, hres⟩ :=
    graph_test_translate_to_frozen_tail F Ω G hr hrG p hB hg hQ hh θ hw hs c
  obtain ⟨hBs, hgs, hQs⟩ :=
    join_physical_coefficients_smooth (G h' hh' θ') hη hr (hrG h' hh' θ') p hh' hδ (hP _ hh' _)
  have hco := graph_basic_coercivity_complex_of_real hh' hC hBs hgs hQs
    (hreal h' hh' (scale_initial_lt_of_anchor hsq) θ') hw'.1 hw'.2.1 hsupport
  change adjointBracketNorm w' + adjointTruncatedTimeNorm (H h' δ) w' ≤
    (2 * C) * N₂ ((G h' hh' θ').joinAdjoint η hr (hrG h' hh' θ') p c w') at hco
  obtain ⟨hb, ht⟩ := graph_join_basic_norms_rebase h δ d w
  change adjointTruncatedTimeNorm (H h' δ) w' = adjointTruncatedTimeNorm (H h δ) w at ht
  rw [hb, ht, hres, l2_rebase] at hco
  exact hco

/-- The real large-shift compact graph estimate transfers to the whole
profile family with the same pointwise scale cutoff. The shift set can be a
different compact interval at each application. -/
theorem AdjointProfiles.large_graph_coercivity_rebased (hη : 0 < η) (hδ : 0 < δ)
    (hP : ∀ h hh θ, ContDiff ℝ ∞ (G h hh θ).P) {q C : ℝ} (hC : 0 ≤ C)
    (I : Set ℝ)
    (hreal : ∀ h (hh : 0 < h), ∀ θ c, c ∈ I →
      ∀ u : weightedLevelCompactTests ((Ioi (t₀ + 2 * η) ×ˢ ball (0 : Space) r) ∩ {z : ST | H h δ z.1 < q}),
        adjointLargeNorm (H h δ) (levelCoordinateTest u) ≤
        C * (N₂ (levelCoordinateTest (physicalLevelOperator (fun i z ↦ graphGlobalDrift t₀ η hr (hrG h hh θ) (G h hh θ).ψ z i) (graphGlobalMatrix t₀ η hr (hrG h hh θ) (G h hh θ).ψ) ((G h hh θ).joinPhysicalPotential (η := η) hr (hrG h hh θ) p) c u)) +
          adjointLowNorm (H h δ) (levelCoordinateTest u)))
    {h : ℝ} (hh : 0 < h) (θ : Θ[T]) {c : ℝ} (hc : c ∈ I) {w : CT → ℂ}
    (hw : IsAdjointTest (graphJoinTestBall r) w)
    (hsmall : ∀ x ∈ tsupport w, H h δ x.1 < q) :
    adjointLargeNorm (H h δ) w ≤
      (2 * C) * (N₂ (F.operator δ Ω ε h θ c w) + adjointLowNorm (H h δ) w) := by
  have hex : ∃ s, ∀ x ∈ tsupport w, s < x.1 := by
    by_cases hn : (tsupport w).Nonempty
    · obtain ⟨s, _, hs, _⟩ :=
        exists_graph_test_rebase_anchor hw.2.1 hn (fun x hx ↦ (hw.2.2 x hx).1) hsmall
      exact ⟨s, hs⟩
    · exact ⟨0, fun x hx ↦ (hn ⟨x, hx⟩).elim⟩
  obtain ⟨s, hs⟩ := hex
  let a := max 0 (t₀ + 2 * η)
  let d := s - a
  let h' := H h δ d
  let θ' := adjointAngle Ω ε θ d
  let w' := w ∘ adjointTimeRebase d
  obtain ⟨hh', hw', hsupport, hres⟩ :=
    graph_test_translate_to_frozen_tail F Ω G hr hrG p hB hg hQ hh θ hw hs c
  obtain ⟨hBs, hgs, hQs⟩ :=
    join_physical_coefficients_smooth (G h' hh' θ') hη hr (hrG h' hh' θ') p hh' hδ (hP _ hh' _)
  have hsupp : tsupport w' ⊆ levelPhysicalCoordinates ⁻¹' ((Ioi (t₀ + 2 * η) ×ˢ ball (0 : Space) r) ∩ {z : ST | H h' δ z.1 < q}) := by
    intro x hx
    refine ⟨hsupport hx, ?_⟩
    rw [tsupport_comp_eq_preimage] at hx
    have ht := hsmall (adjointTimeRebase d x) hx
    change H h δ (x.1 + d) < q at ht
    change H h' δ x.1 < q
    exact (carrierScale_adjointTimeRebase h δ d x.1) ▸ ht
  have hco := graph_large_coercivity_complex_of_real hh' hC hBs hgs hQs
    (hreal h' hh' θ' c hc) hw'.1 hw'.2.1 hsupp
  have hs' (x : CT) (hx : x ∈ tsupport w) : d < x.1 :=
    (sub_le_self s (le_max_left 0 _)).trans_lt (hs x hx)
  obtain ⟨_, hlarge, hlow, _⟩ := adjoint_test_rebase (h := h) (δ := δ) hw hs'
  change adjointLargeNorm (H h' δ) w' ≤
    (2 * C) * (N₂ ((G h' hh' θ').joinAdjoint η hr (hrG h' hh' θ') p c w') +
      adjointLowNorm (H h' δ) w') at hco
  rw [hlarge, hlow, hres, l2_rebase] at hco
  exact hco

end Family


/-- When the elapsed-time anchor is embedded at physical time `a`, the
initial parameter of the physical family is evaluated at `s - a`. Its scale
at the embedded anchor is exactly the original scale at `s`. -/
theorem graph_join_embedded_anchor_clock {T : ℝ} (h δ s a t ε : ℝ)
    (Ω : Fin 2 → ℝ) (θ : Θ[T]) :
    H (H h δ (s - a)) δ (t + a) = H (H h δ s) δ t ∧
      adjointAngle Ω ε (adjointAngle Ω ε θ (s - a)) (t + a) =
        adjointAngle Ω ε (adjointAngle Ω ε θ s) t := by
  have ht : t + a + (s - a) = t + s := by ring
  have h₁ := carrierScale_adjointTimeRebase h δ (s - a) (t + a)
  rw [ht] at h₁
  have ha (b v : ℝ) : adjointAngle Ω ε θ (v + b) =
      adjointAngle Ω ε (adjointAngle Ω ε θ b) v := by
    unfold adjointAngle
    rw [adjoint_torus_angle_rebase T Ω ε b v, add_assoc]
  exact ⟨h₁.symm.trans (carrierScale_adjointTimeRebase h δ s t),
    (ha (s - a) (t + a)).symm.trans ((congrArg (adjointAngle Ω ε θ) ht).trans (ha s t))⟩

/-- A spacetime Fourier weight keeps its spatial frequency and instantaneous
scale under rebasing, and its explicit time argument is translated in the
same way as the test. -/
theorem graph_join_weighted_fourier_adjointTimeRebase
    (W : ℝ → ℝ → Space → ℝ) (h δ s : ℝ) (w : CT → ℂ) :
    (fun z : ST ↦ W (z.1 + s) (H (H h δ s) δ z.1) z.2 •
      scalarSpatialFourier (w ∘ adjointTimeRebase s) z) =
      (fun z : ST ↦ W z.1 (H h δ z.1) z.2 • scalarSpatialFourier w z) ∘ adjointTimeRebase s := by
  funext z
  rw [show scalarSpatialFourier (w ∘ adjointTimeRebase s) =
    scalarSpatialFourier w ∘ adjointTimeRebase s from adjointSpatialFourier_adjointTimeRebase s w]
  simp only [comp_apply, adjointTimeRebase_apply, carrierScale_adjointTimeRebase]
  rfl

/-- The initial basic threshold evaluated at the beginning of the physical
late tail suffices for every positive-time profile test. -/
theorem graph_join_scale_lt_late_threshold {h q δ a t : ℝ}
    (hh : 0 < h) (hδ : 0 ≤ δ) (ht : 0 ≤ t) (hq : h < H q δ a) :
    H h δ t < H q δ a := by
  have he : Real.exp (-δ * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [mul_nonneg hδ ht, neg_mul δ t])
  exact (mul_le_of_le_one_right hh.le he).trans_lt hq

end NLW
