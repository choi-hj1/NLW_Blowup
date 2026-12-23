module

public import NLW.Angular.OutgoingSlowComparison
public import NLW.Angular.ProjectionArea
public import NLW.Angular.RoundDiskSobolev
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import NLW.Angular.ChartDilation
import NLW.Angular.KernelVariation
import NLW.Angular.MixedLaplacian
import NLW.Angular.LowTransfer
import NLW.Angular.InverseWords
import NLW.Angular.SourceTime
import NLW.Cauchy.CompactIntegral
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Energy on shrinking northern round caps -/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Matrix Topology

namespace NLW

/-- The northern round cap with projected radius `r`, for `0 < r < 1`. -/
@[expose] noncomputable def northRoundCap (r : ℝ) : Set UnitSphere :=
  {y | √(1 - r ^ 2) < (y : Space) 2}

private theorem measurableSet_northRoundCap (r : ℝ) :
    MeasurableSet (northRoundCap r) :=
  measurableSet_lt measurable_const
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable.comp
      measurable_subtypeVal)

private theorem northRoundCap_subset (r : ℝ) : northRoundCap r ⊆ northHemisphere :=
  fun _ hy ↦ (Real.sqrt_nonneg _).trans_lt hy

private theorem chart_mem_cap_iff {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    {z : ℝ × ℝ} (hz : z ∈ northProjectionDisk) :
    northProjectionChart z ∈ northRoundCap r ↔ z ∈ frameChartDisk r := by
  change √(1 - r ^ 2) < (northProjectionChart z : Space) 2 ↔ _
  rw [coe_northProjectionChart hz]
  change √(1 - r ^ 2) < √(1 - z.1 ^ 2 - z.2 ^ 2) ↔ ‖(!₂[z.1, z.2] : EuclideanSpace ℝ (Fin 2))‖ < r
  rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    Real.sq_sqrt (by nlinarith only [hr, hr₁, mul_pos hr (sub_pos.mpr hr₁)]),
    Real.sq_sqrt (by change z.1 ^ 2 + z.2 ^ 2 < 1 at hz; linarith only [hz]),
    ← sq_lt_sq₀ (norm_nonneg _) hr.le, frameChart_pair_norm_sq]
  constructor <;> intro h <;> linarith only [h]

private theorem frameChartDisk_subset_northProjectionDisk {r : ℝ}
    (hr₁ : r ≤ 1) :
    frameChartDisk r ⊆ northProjectionDisk := by
  intro z hz
  have h : ‖(!₂[z.1, z.2] : EuclideanSpace ℝ (Fin 2))‖ < 1 := hz.trans_le hr₁
  have hs := (sq_lt_sq₀ (norm_nonneg _) (zero_le_one' ℝ)).2 h
  rw [frameChart_pair_norm_sq, one_pow] at hs
  exact hs

/-- Projecting a northern cap and dilating its projected disk to radius one
gives the fixed-disk formula for spherical probability integrals. -/
theorem integral_northRoundCap_eq_fixed_disk {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    {f : UnitSphere → ℝ} (hf : Measurable f) :
    (∫ y in northRoundCap r, f y ∂sphereProb) =
      ∫ z in frameChartDisk 1, r ^ 2 *
        (1 / (4 * Real.pi * northProjectionHeight (r • z))) *
          f (northProjectionChart (r • z)) := by
  let μ := (volume : Measure (ℝ × ℝ)).restrict northProjectionDisk
  let d := northProjectionDensity
  let ν := μ.withDensity (fun z ↦ (d z : ℝ≥0∞))
  have hm := measurableSet_northRoundCap r
  have hdisk : northProjectionChart ⁻¹' northRoundCap r ∩ northProjectionDisk =
      frameChartDisk r := by
    ext z
    constructor
    · rintro ⟨hz, hz'⟩
      exact (chart_mem_cap_iff hr hr₁ hz').mp hz
    · intro hz
      have hz' := frameChartDisk_subset_northProjectionDisk hr₁.le hz
      exact ⟨(chart_mem_cap_iff hr hr₁ hz').mpr hz, hz'⟩
  calc
    _ = ∫ y, (northRoundCap r).indicator f y ∂Measure.map northProjectionChart ν := by
      rw [map_northProjectionChart_withDensity, integral_indicator hm,
        Measure.restrict_restrict_of_subset (northRoundCap_subset r)]
    _ = ∫ z in frameChartDisk r, (d z : ℝ) * f (northProjectionChart z) := by
      rw [integral_map measurable_northProjectionChart.aemeasurable
        (hf.indicator hm).aestronglyMeasurable]
      rw [integral_withDensity_eq_integral_smul measurable_northProjectionDensity]
      have heq : (fun z ↦ (d z : ℝ) *
          (northRoundCap r).indicator f (northProjectionChart z)) =
          (northProjectionChart ⁻¹' northRoundCap r).indicator
            (fun z ↦ (d z : ℝ) * f (northProjectionChart z)) := by
        funext z
        by_cases hz : northProjectionChart z ∈ northRoundCap r
        · rw [indicator_of_mem hz, indicator_of_mem (show z ∈
            northProjectionChart ⁻¹' northRoundCap r from hz)]
        · rw [indicator_of_notMem hz, mul_zero, indicator_of_notMem (show z ∉
            northProjectionChart ⁻¹' northRoundCap r from hz)]
      change (∫ z, (d z : ℝ) * (northRoundCap r).indicator f (northProjectionChart z) ∂μ) = _
      dsimp only [μ]
      rw [heq, integral_indicator (measurable_northProjectionChart hm),
        Measure.restrict_restrict (measurable_northProjectionChart hm), hdisk]
    _ = _ := by
      have hdf : Measurable (fun z ↦ (d z : ℝ) * f (northProjectionChart z)) :=
        measurable_northProjectionDensity.coe_nnreal_real.mul (hf.comp measurable_northProjectionChart)
      rw [← map_smul_volume_frameChartDisk hr, integral_map
        (measurable_const_smul r).aemeasurable hdf.aestronglyMeasurable,
        integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg r)]
      change r ^ 2 * (∫ z in frameChartDisk 1,
        (northProjectionDensity (r • z) : ℝ) * f (northProjectionChart (r • z))) = _
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun _ ↦ by simp only [coe_northProjectionDensity, mul_assoc]

private def closedProjectionDisk : Set (ℝ × ℝ) :=
  {z | z.1 ^ 2 + z.2 ^ 2 ≤ 1}

private theorem isClosed_closedProjectionDisk : IsClosed closedProjectionDisk :=
  isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

private theorem isCompact_closedProjectionDisk : IsCompact closedProjectionDisk := by
  apply (isCompact_closedBall (0 : ℝ × ℝ) 1).of_isClosed_subset
    isClosed_closedProjectionDisk
  intro z hz
  change z.1 ^ 2 + z.2 ^ 2 ≤ 1 at hz
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  constructor
  · rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow]
    linarith only [hz, sq_nonneg z.2]
  · rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow]
    linarith only [hz, sq_nonneg z.1]

private theorem frameChartDisk_one_subset_closedProjectionDisk :
    frameChartDisk 1 ⊆ closedProjectionDisk := by
  intro z hz
  have h := frameChartDisk_subset_northProjectionDisk le_rfl hz
  change z.1 ^ 2 + z.2 ^ 2 < 1 at h
  exact h.le

private theorem smul_mem_northProjectionDisk {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    {z : ℝ × ℝ} (hz : z ∈ closedProjectionDisk) :
    r • z ∈ northProjectionDisk := by
  change (r * z.1) ^ 2 + (r * z.2) ^ 2 < 1
  rw [mul_pow, mul_pow, ← mul_add]
  exact (mul_le_mul_of_nonneg_left hz (sq_nonneg r)).trans_lt
    (by rw [mul_one]; simpa only [one_pow] using (sq_lt_sq₀ hr.le zero_le_one).2 hr₁)

private noncomputable def capPullback (r : ℝ → ℝ) (e : ℝ → Space → ℝ)
    (p : ℝ × (ℝ × ℝ)) : ℝ :=
  let z := r p.1 • p.2
  let h := northProjectionHeight z
  r p.1 ^ 2 * (1 / (4 * Real.pi * h)) * e p.1 !₂[z.1, z.2, h]

private theorem contDiffOn_capPullback {r : ℝ → ℝ} {e : ℝ → Space → ℝ}
    (hr : ContDiff ℝ 1 r) (he : ContDiff ℝ 1 (uncurry e)) :
    ContDiffOn ℝ 1 (capPullback r e) {p | r p.1 • p.2 ∈ northProjectionDisk} := by
  let Z : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p ↦ r p.1 • p.2
  have hZ : ContDiff ℝ 1 Z := (hr.comp contDiff_fst).smul contDiff_snd
  intro p hp
  have hh : ContDiffAt ℝ 1 (fun q ↦ northProjectionHeight (Z q)) p := by
    have hrad : ContDiff ℝ 1 (fun q ↦ 1 - (Z q).1 ^ 2 - (Z q).2 ^ 2) :=
      (contDiff_const.sub (hZ.fst.pow 2)).sub (hZ.snd.pow 2)
    exact hrad.contDiffAt.sqrt (by
      change (Z p).1 ^ 2 + (Z p).2 ^ 2 < 1 at hp
      linarith only [hp])
  have hhpos : 0 < northProjectionHeight (Z p) := northProjectionHeight_pos hp
  have hgraph : ContDiffAt ℝ 1
      (fun q ↦ (!₂[(Z q).1, (Z q).2, northProjectionHeight (Z q)] : Space)) p := by
    apply (contDiffAt_piLp 2).2
    intro i
    fin_cases i
    · exact hZ.fst.contDiffAt
    · exact hZ.snd.contDiffAt
    · exact hh
  exact (((hr.comp contDiff_fst).contDiffAt.pow 2).mul
    (contDiffAt_const.div (contDiffAt_const.mul hh)
      (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hhpos.ne')) |>.mul
    (he.contDiffAt.comp p (contDiffAt_fst.prodMk hgraph))).contDiffWithinAt

/-- A continuously differentiable density integrated over a moving northern
round cap is differentiable in time. The cap radius here is measured in the
projection plane. -/
theorem differentiable_northRoundCap_integral {r : ℝ → ℝ} {e : ℝ → Space → ℝ}
    (hr : ContDiff ℝ 1 r) (hrange : ∀ t, r t ∈ Ioo (0 : ℝ) 1)
    (he : ContDiff ℝ 1 (uncurry e)) :
    Differentiable ℝ (fun t ↦ ∫ y in northRoundCap (r t), e t y ∂sphereProb) := by
  let K := closedProjectionDisk
  let μ := (volume : Measure (ℝ × ℝ)).restrict (frameChartDisk 1)
  let ν : Measure K := Measure.comap Subtype.val μ
  let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_closedProjectionDisk
  have hK := isClosed_closedProjectionDisk.measurableSet
  have hν : ν.map Subtype.val = μ := by
    dsimp only [ν, μ]
    rw [map_comap_subtypeVal hK, Measure.restrict_restrict hK,
      inter_eq_right.mpr frameChartDisk_one_subset_closedProjectionDisk]
  have : IsFiniteMeasure μ := by
    apply (isFiniteMeasure_restrict).2
    exact ne_top_of_le_ne_top isCompact_closedProjectionDisk.measure_lt_top.ne
      (measure_mono frameChartDisk_one_subset_closedProjectionDisk)
  let : IsFiniteMeasure ν := inferInstance
  let U : Set (ℝ × (ℝ × ℝ)) := {p | r p.1 • p.2 ∈ northProjectionDisk}
  let k : ℝ × K → ℝ × (ℝ × ℝ) := fun p ↦ (p.1, p.2)
  have hk : Continuous k := continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have hmem (p : ℝ × K) : k p ∈ U :=
    smul_mem_northProjectionDisk (hrange p.1).1 (hrange p.1).2 p.2.property
  have hU : IsOpen U := by
    have hZ : Continuous (fun p : ℝ × (ℝ × ℝ) ↦ r p.1 • p.2) :=
      (hr.continuous.comp continuous_fst).smul continuous_snd
    exact (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2))
      (continuous_const (y := (1 : ℝ)))).preimage hZ
  have hF : ContDiffOn ℝ 1 (capPullback r e) U := contDiffOn_capPullback hr he
  let F : ℝ → K → ℝ := fun t z ↦ capPullback r e (t, z)
  let F' : ℝ → K → ℝ := fun t z ↦ fderiv ℝ (capPullback r e) (t, z) (1, 0)
  have hc : Continuous (uncurry F) := hF.continuousOn.comp_continuous hk hmem
  have hc' : Continuous (uncurry F') :=
    ((hF.continuousOn_fderiv_of_isOpen hU le_rfl).comp_continuous hk hmem).clm_apply
      continuous_const
  have hp (t : ℝ) (z : K) : HasDerivAt (F · z) (F' t z) t := by
    have h := (hF.contDiffAt (hU.mem_nhds (hmem (t, z)))).differentiableAt one_ne_zero
    exact h.hasFDerivAt.comp_hasDerivAt_of_eq t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (z : ℝ × ℝ))) rfl
  intro t
  have hd := hasDerivAt_compact_integral (μ := ν) hc hc' hp t
  have hEq (s : ℝ) : (∫ z : K, F s z ∂ν) =
      ∫ y in northRoundCap (r s), e s y ∂sphereProb := by
    have hmap := ((MeasurableEmbedding.subtypeVal hK).integral_map
      (μ := ν) (fun z ↦ capPullback r e (s, z))).symm
    rw [hν] at hmap
    change (∫ z : K, F s z ∂ν) = _ at hmap
    have hf : Measurable (fun y : UnitSphere ↦ e s y) :=
      ((he.continuous.uncurry_left s).comp continuous_subtypeVal).measurable
    rw [hmap, integral_northRoundCap_eq_fixed_disk (hrange s).1 (hrange s).2 hf]
    change (∫ z in frameChartDisk 1, capPullback r e (s, z)) = _
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_frameChartDisk 1)] with z hz
    simp only [capPullback, coe_northProjectionChart
      (smul_mem_northProjectionDisk (hrange s).1 (hrange s).2
        (frameChartDisk_one_subset_closedProjectionDisk hz))]
  simpa only [hEq] using hd.differentiableAt

/-- The three rotation planes, ordered so the first two increase the
north-pole coordinate in their positive coordinate directions. -/
@[expose] def northRotationPlane : Fin 3 → Fin 3 × Fin 3 :=
  ![(0, 2), (1, 2), (0, 1)]

/-- A smooth northern cap cutoff that vanishes at and outside the boundary. -/
@[expose] noncomputable def northCapCutoff (k h : ℝ) (z : Space) : ℝ :=
  Real.smoothTransition (k * (z 2 - h))

private theorem contDiff_northCapCutoff (k h : ℝ) :
    ContDiff ℝ ∞ (northCapCutoff k h) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.sub contDiff_const))

private theorem deriv_height_northCapCutoff (k h : ℝ) (z : Space) :
    deriv (fun b ↦ northCapCutoff k b z) h =
      -(k * deriv Real.smoothTransition (k * (z 2 - h))) := by
  have hd := (Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
  rw [show (fun b ↦ northCapCutoff k b z) =
    Real.smoothTransition ∘ (fun b ↦ k * (z 2 - b)) from rfl]
  rw [(hd _).hasDerivAt.comp h
    (((hasDerivAt_id' h).const_sub (z 2)).const_mul k) |>.deriv]
  ring

private theorem scaledAngularWord_northCapCutoff (J k h : ℝ) (i : Fin 3) (z : Space) :
    scaledAngularWord J [northRotationPlane i] (northCapCutoff k h) z =
      k * deriv Real.smoothTransition (k * (z 2 - h)) *
        (J⁻¹ * (!₂[z 0, z 1, 0] : Space) i) := by
  have hd := (Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
  have hg : HasFDerivAt (fun x : Space ↦ k * (x 2 - h))
      (k • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) z :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt).sub_const h).const_smul k
  have hf : fderiv ℝ (northCapCutoff k h) z =
      (fderiv ℝ Real.smoothTransition (k * (z 2 - h))).comp
        (k • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) :=
    ((hd _).hasFDerivAt.comp z hg).fderiv
  rw [show scaledAngularWord J [northRotationPlane i] (northCapCutoff k h) z =
    J⁻¹ * angularDerivative (northRotationPlane i).1 (northRotationPlane i).2
      (northCapCutoff k h) z from rfl]
  unfold angularDerivative
  rw [hf, ← toSpanSingleton_deriv]
  fin_cases i <;>
    simp [northRotationPlane, EuclideanSpace.basisFun_apply, PiLp.proj_apply, ContinuousLinearMap.toSpanSingleton_apply] <;> ring

/-- For an interior cutoff the time motion and the three rotation terms
together give a nonpositive contribution. The height speed is the projected
radius times the geodesic reach speed divided by the physical sphere radius. -/
theorem northCapCutoff_flux_nonpos {ε C t A J r k W : ℝ}
    (hε : 0 ≤ ε) (hC : 2 ≤ C) (ht : 0 < t) (hA : t / 2 ≤ A)
    (hJ : 0 < J) (hr : 0 < r) (hr₁ : r < 1) (hk : 0 ≤ k)
    (y : UnitSphere) (P : Space) :
    (outgoingReachSpeed C ε t * r / J) *
        deriv (fun b ↦ northCapCutoff k b y) (√(1 - r ^ 2)) *
        (A * W ^ 2 + ‖P‖ ^ 2) -
      ∑ i : Fin 3, scaledAngularWord J [northRotationPlane i]
        (northCapCutoff k (√(1 - r ^ 2))) y * W * P i ≤ 0 := by
  let h := √(1 - r ^ 2)
  let z : Space := y
  let B : ℝ := k * deriv Real.smoothTransition (k * (z 2 - h))
  let n : Space := r⁻¹ • !₂[z 0, z 1, 0]
  change (outgoingReachSpeed C ε t * r / J) *
      deriv (fun b ↦ northCapCutoff k b z) h * (A * W ^ 2 + ‖P‖ ^ 2) -
        ∑ i : Fin 3, scaledAngularWord J [northRotationPlane i]
          (northCapCutoff k h) z * W * P i ≤ 0
  rw [deriv_height_northCapCutoff]
  simp_rw [scaledAngularWord_northCapCutoff]
  change outgoingReachSpeed C ε t * r / J * (-B) * (A * W ^ 2 + ‖P‖ ^ 2) -
    ∑ i : Fin 3, B * (J⁻¹ * (!₂[z 0, z 1, 0] : Space) i) * W * P i ≤ 0
  by_cases hy : h < z 2
  · have hnorm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
    have hsum : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 1 := by
      have hn : ‖z‖ ^ 2 = 1 ^ 2 := congrArg (· ^ 2) hnorm
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, one_pow] at hn
      simpa only [Real.norm_eq_abs, sq_abs, add_assoc] using hn
    have hhsq : h ^ 2 = 1 - r ^ 2 := by
      exact Real.sq_sqrt (by nlinarith only [hr, hr₁, mul_pos hr (sub_pos.mpr hr₁)])
    have hsq := (sq_lt_sq₀ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hy.le)).2 hy
    change h ^ 2 < z 2 ^ 2 at hsq
    have hnrm : ‖(!₂[z 0, z 1, 0] : Space)‖ ≤ r := by
      apply (sq_le_sq₀ (norm_nonneg _) hr.le).1
      simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        using (show z 0 ^ 2 + z 1 ^ 2 ≤ r ^ 2 by linarith only [hsum, hhsq, hsq])
    have hn : ‖n‖ ≤ 1 := by
      rw [show n = r⁻¹ • (!₂[z 0, z 1, 0] : Space) from rfl, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le)]
      exact (mul_le_mul_of_nonneg_left hnrm (inv_nonneg.mpr hr.le)).trans_eq
        (inv_mul_cancel₀ hr.ne')
    have hB : 0 ≤ B := mul_nonneg hk Real.smoothTransition.monotone.deriv_nonneg
    have hf := outgoing_slow_reach_boundary_flux_nonpos (W := W) (P := P) hε hC ht hA hn
    have hEq : (∑ i : Fin 3, B * (J⁻¹ * (!₂[z 0, z 1, 0] : Space) i) * W * P i) =
        B * (r / J) * (W * inner ℝ n P) := by
      rw [PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [n, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply]
      field_simp [hJ.ne', hr.ne']
    rw [hEq, show outgoingReachSpeed C ε t * r / J * (-B) * (A * W ^ 2 + ‖P‖ ^ 2) -
        B * (r / J) * (W * inner ℝ n P) =
      B * (r / J) * (-outgoingReachSpeed C ε t * (A * W ^ 2 + ‖P‖ ^ 2) -
        W * inner ℝ n P) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hB (div_nonneg hr.le hJ.le)) hf
  · have hzero : deriv Real.smoothTransition (k * (z 2 - h)) = 0 := by
      have hx : k * (z 2 - h) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr (le_of_not_gt hy))
      have hconst : Real.smoothTransition =ᶠ[𝓝[≤] (k * (z 2 - h))] fun _ ↦ 0 := by
        filter_upwards [self_mem_nhdsWithin] with x hx'
        exact Real.smoothTransition.zero_of_nonpos (hx'.trans hx)
      have hd := ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
        (k * (z 2 - h))).hasDerivAt
      rw [← hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic _)]
      rw [Filter.EventuallyEq.derivWithin_eq hconst
        (Real.smoothTransition.zero_of_nonpos hx)]
      exact congrFun (derivWithin_zero (𝕜 := ℝ) (F := ℝ) _) _
    simp [B, hzero]

/-- Smooth height cutoffs converge in integrals to the open cap. The cutoffs
already vanish on the boundary, so the limit needs no boundary-null lemma. -/
theorem tendsto_integral_northCapCutoff {r : ℝ} {f : UnitSphere → ℝ}
    (hf : Integrable f sphereProb) :
    Tendsto (fun n : ℕ ↦ ∫ y : UnitSphere,
        northCapCutoff (n : ℝ) (√(1 - r ^ 2)) y * f y ∂sphereProb)
      atTop (𝓝 (∫ y in northRoundCap r, f y ∂sphereProb)) := by
  rw [← integral_indicator (measurableSet_northRoundCap r)]
  apply tendsto_integral_of_dominated_convergence (fun y ↦ ‖f y‖)
  · intro n
    exact ((contDiff_northCapCutoff (n : ℝ) _).continuous.comp
      continuous_subtypeVal).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · exact hf.norm
  · intro n
    exact Eventually.of_forall fun y ↦ by
      rw [norm_mul, Real.norm_eq_abs, northCapCutoff,
        abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (norm_nonneg _)).trans_eq
        (one_mul _)
  · exact Eventually.of_forall fun y ↦ by
      by_cases hy : y ∈ northRoundCap r
      · rw [indicator_of_mem hy]
        change √(1 - r ^ 2) < (y : Space) 2 at hy
        obtain ⟨n, hn⟩ := exists_nat_ge (1 / ((y : Space) 2 - √(1 - r ^ 2)))
        have he : (fun n : ℕ ↦ northCapCutoff (n : ℝ) (√(1 - r ^ 2)) y * f y)
            =ᶠ[atTop] fun _ ↦ f y := by
          filter_upwards [eventually_ge_atTop n] with m hm
          rw [northCapCutoff, Real.smoothTransition.one_of_one_le, one_mul]
          exact (div_le_iff₀ (sub_pos.mpr hy)).1 (hn.trans (Nat.cast_le.mpr hm))
        exact tendsto_const_nhds.congr' he.symm
      · rw [indicator_of_notMem hy]
        have hh : (y : Space) 2 - √(1 - r ^ 2) ≤ 0 :=
          sub_nonpos.mpr (le_of_not_gt (show ¬ √(1 - r ^ 2) < (y : Space) 2 from hy))
        have he : (fun n : ℕ ↦ northCapCutoff (n : ℝ) (√(1 - r ^ 2)) y * f y) =
            fun _ ↦ 0 := by
          funext n
          rw [northCapCutoff, Real.smoothTransition.zero_of_nonpos
            (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hh), zero_mul]
        rw [he]
        exact tendsto_const_nhds

private theorem integrable_sphere_of_continuous {f : UnitSphere → ℝ} (hf : Continuous f) :
    Integrable f sphereProb := by
  let : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- After integration by parts, both symmetric interior couplings and the
time derivative of the localization have nonpositive total contribution. -/
theorem integral_northCapCutoff_flux_nonpos {ε C t J r k : ℝ}
    (hε : 0 ≤ ε) (hC : 2 ≤ C) (ht : 0 < t)
    (hJ : 0 < J) (hr : 0 < r) (hr₁ : r < 1) (hk : 0 ≤ k)
    {A W : Space → ℝ} {P : Fin 3 → Space → ℝ}
    (hA : Continuous A) (hW : ContDiff ℝ ∞ W) (hP : ∀ i, ContDiff ℝ ∞ (P i))
    (hpos : ∀ y : UnitSphere, t / 2 ≤ A y) :
    let h := √(1 - r ^ 2)
    let χ := northCapCutoff k h
    (∫ y : UnitSphere, (outgoingReachSpeed C ε t * r / J) *
        deriv (fun b ↦ northCapCutoff k b y) h *
        (A y * W y ^ 2 + ∑ i, P i y ^ 2) ∂sphereProb) +
      ∑ i : Fin 3, ((∫ y : UnitSphere, χ y * W y *
          scaledAngularWord J [northRotationPlane i] (P i) y ∂sphereProb) +
        (∫ y : UnitSphere, χ y * scaledAngularWord J [northRotationPlane i] W y *
          P i y ∂sphereProb)) ≤ 0 := by
  dsimp only
  let h := √(1 - r ^ 2)
  let χ := northCapCutoff k h
  let T : UnitSphere → ℝ := fun y ↦ (outgoingReachSpeed C ε t * r / J) *
    deriv (fun b ↦ northCapCutoff k b y) h * (A y * W y ^ 2 + ∑ i, P i y ^ 2)
  let G : Fin 3 → UnitSphere → ℝ := fun i y ↦
    scaledAngularWord J [northRotationPlane i] χ y * W y * P i y
  change (∫ y, T y ∂sphereProb) +
    ∑ i : Fin 3, ((∫ y : UnitSphere, χ y * W y *
          scaledAngularWord J [northRotationPlane i] (P i) y ∂sphereProb) +
        (∫ y : UnitSphere, χ y * scaledAngularWord J [northRotationPlane i] W y *
          P i y ∂sphereProb)) ≤ 0
  have hχ := contDiff_northCapCutoff k h
  have hG (i : Fin 3) : Integrable (G i) sphereProb := by
    exact integrable_sphere_of_continuous
      ((((contDiff_scaledAngularWord J [_] hχ).continuous.mul hW.continuous).mul
        (hP i).continuous).comp continuous_subtypeVal)
  have hT : Integrable T sphereProb := by
    have hd : Continuous (fun y : Space ↦ deriv (fun b ↦ northCapCutoff k b y) h) := by
      simp_rw [deriv_height_northCapCutoff]
      exact (continuous_const.mul (((Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv
        (by simp)).comp (continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.sub continuous_const)))).neg
    have he : Continuous (fun y : Space ↦ A y * W y ^ 2 + ∑ i, P i y ^ 2) :=
      (hA.mul (hW.continuous.pow 2)).add (continuous_finsetSum _ fun i _ ↦
        (hP i).continuous.pow 2)
    exact integrable_sphere_of_continuous
      (((continuous_const.mul hd).mul he).comp continuous_subtypeVal)
  simp_rw [show ∀ i : Fin 3,
      ((∫ y : UnitSphere, χ y * W y *
            scaledAngularWord J [northRotationPlane i] (P i) y ∂sphereProb) +
        (∫ y : UnitSphere, χ y * scaledAngularWord J [northRotationPlane i] W y *
            P i y ∂sphereProb)) = -(∫ y, G i y ∂sphereProb) from fun i ↦
      outgoing_slow_weighted_rotation_flux J (northRotationPlane i).1
        (northRotationPlane i).2 hχ hW (hP i)]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ ↦ hG i),
    ← sub_eq_add_neg, ← integral_sub hT (integrable_finsetSum _ fun i _ ↦ hG i)]
  apply integral_nonpos
  intro y
  have hh := northCapCutoff_flux_nonpos hε hC ht (hpos y) hJ hr hr₁ hk y
    (W := W y) (WithLp.toLp 2 (fun i ↦ P i y))
  change T y - (∑ i, G i y) ≤ (0 : ℝ)
  simpa only [T, G, h, χ, EuclideanSpace.real_norm_sq_eq,
    Real.norm_eq_abs, sq_abs] using hh

/-- The divided rotation indexed by `northRotationPlane`. -/
@[expose] noncomputable def northRoundDeriv (J : ℝ) (i : Fin 3) (F : Space → ℝ) :
    Space → ℝ :=
  scaledAngularWord J [northRotationPlane i] F

private theorem single_scaled_rotation_neg (J : ℝ) (i j : Fin 3) (F : Space → ℝ) :
    scaledAngularWord J [(j, i)] F = fun z ↦ -scaledAngularWord J [(i, j)] F z := by
  funext z
  simp only [scaledAngularWord, angularDerivative]
  rw [show z j • EuclideanSpace.basisFun (Fin 3) ℝ i -
        z i • EuclideanSpace.basisFun (Fin 3) ℝ j =
      -(z i • EuclideanSpace.basisFun (Fin 3) ℝ j -
        z j • EuclideanSpace.basisFun (Fin 3) ℝ i) by abel, map_neg, mul_neg]

private theorem double_scaled_rotation_swap (J : ℝ) (i j : Fin 3) {F : Space → ℝ}
    (hF : ContDiff ℝ ∞ F) :
    scaledAngularWord J [(j, i), (j, i)] F = scaledAngularWord J [(i, j), (i, j)] F := by
  change scaledAngularWord J [(j, i)] (scaledAngularWord J [(j, i)] F) =
    scaledAngularWord J [(i, j)] (scaledAngularWord J [(i, j)] F)
  rw [single_scaled_rotation_neg J i j F, single_scaled_rotation_neg J i j]
  have h := scaledAngularWord_const_mul J (-1) [(i,j)] (contDiff_scaledAngularWord J [(i, j)] hF)
  simp only [neg_one_mul] at h
  simp only [h, neg_neg]

/-- The normalized round Laplacian is the sum of squares of the three divided rotations. -/
theorem inv_sq_mul_sphericalLaplaceAt_eq_northRoundDeriv {J : ℝ} (hJ : 0 < J)
    {F : Space → ℝ} (hF : ContDiff ℝ ∞ F) (y : UnitSphere) :
    (J ^ 2)⁻¹ * sphericalLaplaceAt F y =
      ∑ i : Fin 3, northRoundDeriv J i (northRoundDeriv J i F) y := by
  have h := inv_sq_mul_scaledAngularWord_sphericalLaplaceAt hJ hF [] y
  change (J ^ 2)⁻¹ * sphericalLaplaceAt F y =
    (1 / 2) * ∑ ij : Fin 3 × Fin 3, scaledAngularWord J [ij, ij] F y at h
  have hdiag (i : Fin 3) : scaledAngularWord J [(i,i), (i,i)] F y = 0 := by
    simp only [scaledAngularWord, angularDerivative, sub_self, map_zero, mul_zero]
  rw [h, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, hdiag, northRoundDeriv, northRotationPlane]
  change (1 / 2) * ((0 + scaledAngularWord J [(0,1), (0,1)] F y +
      scaledAngularWord J [(0,2), (0,2)] F y) +
    (scaledAngularWord J [(1,0), (1,0)] F y + 0 + scaledAngularWord J [(1,2), (1,2)] F y) +
    (scaledAngularWord J [(2,0), (2,0)] F y + scaledAngularWord J [(2,1), (2,1)] F y + 0)) = _
  rw [double_scaled_rotation_swap J 0 1 hF, double_scaled_rotation_swap J 0 2 hF,
    double_scaled_rotation_swap J 1 2 hF]
  change _ = scaledAngularWord J [(0,2), (0,2)] F y + scaledAngularWord J [(1,2), (1,2)] F y +
    scaledAngularWord J [(0,1), (0,1)] F y
  ring

/-- Recover the commuted velocity time derivative from the slow equation.
A word of length `m - 1` on the left uses at most `m` derivatives of the
three divided gradients on the right. -/
theorem outgoing_slow_commuted_velocity_time {w g : ℝ → Space → ℝ} {A Q f : Space → ℝ}
    (hw : ContDiff ℝ ∞ (uncurry w)) (hg : ContDiff ℝ ∞ (uncurry g))
    (hA : ContDiff ℝ ∞ A) (hQ : ContDiff ℝ ∞ Q) (hf : ContDiff ℝ ∞ f)
    {J : ℝ} (hJ : 0 < J) (t : ℝ) (v : List (Fin 3 × Fin 3)) (y : UnitSphere)
    (hpos : A y ≠ 0)
    (heq : ∀ z : UnitSphere,
      A z * deriv (fun s ↦ w s z) t + ((J ^ 2)⁻¹ / 2) * sphericalLaplaceAt (g t) z =
        f z + Q z * w t z)
    (hgEq : ∀ z : UnitSphere, deriv (fun s ↦ g s z) t = -(w t z) / 2) :
    deriv (fun s ↦ scaledAngularWord J v (w s) y) t =
      (scaledAngularWord J v f y + scaledAngularWord J v (fun z ↦ Q z * w t z) y -
        (scaledAngularWord J v (fun z ↦ A z * deriv (fun s ↦ w s z) t) y -
          A y * deriv (fun s ↦ scaledAngularWord J v (w s) y) t) -
        (1 / 2) * ∑ i : Fin 3, northRoundDeriv J i
          (northRoundDeriv J i (scaledAngularWord J v (g t))) y) / A y := by
  have hh := (outgoing_slow_commuted_equation hw hg hA hQ hf J t v heq hgEq y).1
  have hg₀ : ContDiff ℝ ∞ (g t) := hg.comp (contDiff_const.prodMk contDiff_id)
  have hl := inv_sq_mul_sphericalLaplaceAt_eq_northRoundDeriv hJ
    (contDiff_scaledAngularWord J v hg₀) y
  apply (eq_div_iff hpos).2
  linarith only [hh, hl]

/-- The actual commuted energy on the radius-`J` sphere, summed over the
specified rotation words. The factor `4πJ²` converts probability to area. -/
@[expose] noncomputable def outgoingSlowRoundEnergy (J : ℝ)
    (words : Finset (List (Fin 3 × Fin 3))) (r : ℝ → ℝ)
    (A w g : ℝ → Space → ℝ) (t : ℝ) : ℝ :=
  (4 * Real.pi * J ^ 2) * ∫ y in northRoundCap (r t),
    ∑ v ∈ words, (A t y * scaledAngularWord J v (w t) y ^ 2 +
      ∑ i : Fin 3, northRoundDeriv J i (scaledAngularWord J v (g t)) y ^ 2) ∂sphereProb

/-- The actual commuted energy on a moving cap is differentiable. -/
theorem differentiable_outgoingSlowRoundEnergy {J : ℝ}
    (words : Finset (List (Fin 3 × Fin 3))) {r : ℝ → ℝ} {A w g : ℝ → Space → ℝ}
    (hr : ContDiff ℝ 1 r) (hrange : ∀ t, r t ∈ Ioo (0 : ℝ) 1)
    (hA : ContDiff ℝ 1 (uncurry A))
    (hw : ContDiff ℝ ∞ (uncurry w)) (hg : ContDiff ℝ ∞ (uncurry g)) :
    Differentiable ℝ (outgoingSlowRoundEnergy J words r A w g) := by
  let e : ℝ → Space → ℝ := fun t z ↦ ∑ v ∈ words,
    (A t z * scaledAngularWord J v (w t) z ^ 2 +
      ∑ i : Fin 3, northRoundDeriv J i (scaledAngularWord J v (g t)) z ^ 2)
  have he : ContDiff ℝ 1 (uncurry e) := by
    apply ContDiff.sum
    intro v hv
    have hW := (contDiff_uncurry_scaledAngularWord J v hw).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    have hP (i : Fin 3) : ContDiff ℝ 1
        (uncurry fun t ↦ northRoundDeriv J i (scaledAngularWord J v (g t))) :=
      (contDiff_uncurry_scaledAngularWord J [northRotationPlane i]
        (contDiff_uncurry_scaledAngularWord J v hg)).of_le (by simp)
    exact (hA.mul (hW.pow 2)).add (ContDiff.sum fun i _ ↦ (hP i).pow 2)
  exact (differentiable_const (c := 4 * Real.pi * J ^ 2)).mul
    (differentiable_northRoundCap_integral hr hrange he)

/-- The leading derivative of the time weight cancels in the normalized
kinetic energy coefficient. This quantitative version uses separate bounds
on the slope and on the departure of the coefficient from time. -/
theorem abs_deriv_outgoingSlowA_div_le {ε c₀ t v M L : ℝ} {R : ℝ → ℝ}
    (ht : 0 < t) (hRn : R t ≠ 0) (hR : HasDerivAt R v t)
    (hv : |v / R t ^ 2| ≤ M / t)
    (hA : |outgoingSlowA ε c₀ t (R t) - t| ≤ L) :
    |deriv (fun s ↦ outgoingSlowA ε c₀ s (R s) / s) t| ≤ (M + L) / t ^ 2 := by
  rw [outgoing_slow_normalized_coefficient ht.ne' hRn hR, abs_div, abs_of_pos ht]
  calc
    _ ≤ (|v / R t ^ 2| + |outgoingSlowA ε c₀ t (R t) - t| / t) / t := by
      apply div_le_div_of_nonneg_right _ ht.le
      have hh := abs_sub (-(v / R t ^ 2)) ((outgoingSlowA ε c₀ t (R t) - t) / t)
      rwa [abs_neg, abs_div (outgoingSlowA ε c₀ t (R t) - t), abs_of_pos ht] at hh
    _ ≤ (M / t + L / t) / t :=
      div_le_div_of_nonneg_right (add_le_add hv (div_le_div_of_nonneg_right hA ht.le)) ht.le
    _ = _ := by rw [← add_div, div_div, pow_two]

/-- Cauchy--Schwarz for the forcing work in one kinetic-energy component
of a cap integral. The mass bound converts the velocity norm to the
square root of energy divided by time. -/
theorem abs_integral_force_work_le {μ : Measure UnitSphere} {A W F : UnitSphere → ℝ}
    {t : ℝ} (ht : 0 < t)
    (hA : ∀ᵐ y ∂μ, t / 2 ≤ A y)
    (hW : Integrable W μ) (hW₂ : Integrable (fun y ↦ W y ^ 2) μ)
    (hF : Integrable F μ) (hF₂ : Integrable (fun y ↦ F y ^ 2) μ)
    (hAW : Integrable (fun y ↦ A y * W y ^ 2) μ) :
    |∫ y, W y * F y ∂μ| ≤
      √(2 * ((∫ y, A y * W y ^ 2 ∂μ) / t)) * √(∫ y, F y ^ 2 ∂μ) := by
  have hWL : MemLp (fun y ↦ |W y|) 2 μ :=
    (memLp_two_iff_integrable_sq hW.abs.aestronglyMeasurable).2
      (by simpa only [sq_abs] using hW₂)
  have hFL : MemLp (fun y ↦ |F y|) 2 μ :=
    (memLp_two_iff_integrable_sq hF.abs.aestronglyMeasurable).2
      (by simpa only [sq_abs] using hF₂)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := fun y ↦ |W y|) (g := fun y ↦ |F y|)
    (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (by simpa only [ENNReal.ofReal_ofNat] using hWL)
    (by simpa only [ENNReal.ofReal_ofNat] using hFL)
  have hC : (∫ y, |W y| * |F y| ∂μ) ≤ √(∫ y, W y ^ 2 ∂μ) * √(∫ y, F y ^ 2 ∂μ) := by
    have htwo (z : ℝ) : z ^ (2 : ℝ) = z ^ (2 : ℕ) := Real.rpow_natCast z 2
    simpa only [← Real.sqrt_eq_rpow, htwo, sq_abs] using h
  have hkin : (t / 2) * (∫ y, W y ^ 2 ∂μ) ≤ ∫ y, A y * W y ^ 2 ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono_ae (hW₂.const_mul _) hAW
      (hA.mono fun _ hy ↦ mul_le_mul_of_nonneg_right hy (sq_nonneg _))
  have hw : (∫ y, W y ^ 2 ∂μ) ≤ 2 * ((∫ y, A y * W y ^ 2 ∂μ) / t) := by
    rw [show 2 * ((∫ y, A y * W y ^ 2 ∂μ) / t) =
      (2 * ∫ y, A y * W y ^ 2 ∂μ) / t by ring]
    apply (le_div_iff₀ ht).2
    linarith only [hkin]
  calc
    _ ≤ ∫ y, |W y| * |F y| ∂μ := by
      simpa only [Real.norm_eq_abs, abs_mul] using
        (norm_integral_le_integral_norm (μ := μ) (fun y ↦ W y * F y))
    _ ≤ _ := hC.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hw) (Real.sqrt_nonneg _))

/-- A cutoff energy inequality passes to the open-cap integrals after
integration in time. The two limiting integrals use dominated convergence
with the same open cap, including for the signed bulk density. -/
theorem sub_le_integral_northRoundCap_of_cutoff_deriv {a b : ℝ} (hab : a ≤ b)
    {r : ℝ → ℝ} {e bulk : ℝ → Space → ℝ} (hr : Continuous r)
    (he : Continuous (uncurry e)) (hb : Continuous (uncurry bulk))
    (hcut : ∀ n : ℕ, ∀ t ∈ Ioo a b,
      let E := fun s ↦ ∫ y : UnitSphere,
        northCapCutoff (n : ℝ) (√(1 - r s ^ 2)) y * e s y ∂sphereProb
      HasDerivAt E (deriv E t) t ∧ deriv E t ≤
        ∫ y : UnitSphere, northCapCutoff (n : ℝ) (√(1 - r t ^ 2)) y * bulk t y ∂sphereProb) :
    (∫ y in northRoundCap (r b), e b y ∂sphereProb) -
        (∫ y in northRoundCap (r a), e a y ∂sphereProb) ≤
      ∫ t in a..b, ∫ y in northRoundCap (r t), bulk t y ∂sphereProb := by
  let : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  let χ : ℕ → ℝ → UnitSphere → ℝ :=
    fun n t y ↦ northCapCutoff (n : ℝ) (√(1 - r t ^ 2)) y
  let E : ℕ → ℝ → ℝ := fun n t ↦ ∫ y, χ n t y * e t y ∂sphereProb
  let B : ℕ → ℝ → ℝ := fun n t ↦ ∫ y, χ n t y * bulk t y ∂sphereProb
  let B₀ : ℝ → ℝ := fun t ↦ ∫ y in northRoundCap (r t), bulk t y ∂sphereProb
  let l := (volume : Measure ℝ).restrict (Ioc a b)
  have hχ (n : ℕ) : Continuous (uncurry (χ n)) := by
    have hh : Continuous (fun s ↦ √(1 - r s ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub (hr.pow 2))
    exact Real.smoothTransition.continuous.comp (continuous_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        (continuous_subtypeVal.comp continuous_snd)).sub (hh.comp continuous_fst)))
  have hc {f : ℝ → Space → ℝ} (hf : Continuous (uncurry f)) :
      Continuous (uncurry (fun t (y : UnitSphere) ↦ f t y)) :=
    hf.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hE (n : ℕ) : Continuous (E n) := continuous_compact_integral
    ((hχ n).mul (hc he))
  have hB (n : ℕ) : Continuous (B n) := continuous_compact_integral
    ((hχ n).mul (hc hb))
  have hineq (n : ℕ) : E n b - E n a ≤ ∫ t in a..b, B n t :=
    intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab (hE n).continuousOn
      (fun t ht ↦ (hcut n t ht).1.hasDerivWithinAt)
      ((hB n).continuousOn.integrableOn_compact isCompact_Icc)
      (fun t ht ↦ (hcut n t ht).2)
  have hlimB (t : ℝ) : Tendsto (fun n ↦ B n t) atTop (𝓝 (B₀ t)) :=
    tendsto_integral_northCapCutoff
      (integrable_sphere_of_continuous ((hc hb).uncurry_left t))
  have hBint : Tendsto (fun n ↦ ∫ t in a..b, B n t) atTop (𝓝 (∫ t in a..b, B₀ t)) := by
    have hk : IsCompact (Icc a b ×ˢ (univ : Set UnitSphere)) :=
      isCompact_Icc.prod isCompact_univ
    obtain ⟨M, hM⟩ := hk.bddAbove_image ((hc hb).norm.continuousOn)
    have hp (t : ℝ) (ht : t ∈ Icc a b) (y : UnitSphere) : ‖bulk t y‖ ≤ M :=
      hM ⟨(t, y), ⟨ht, mem_univ y⟩, rfl⟩
    simp only [intervalIntegral.integral_of_le hab]
    apply tendsto_integral_of_dominated_convergence (μ := l) (fun _ ↦ M)
      (fun n ↦ (hB n).aestronglyMeasurable) (integrable_const _)
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      calc
        ‖B n t‖ ≤ ∫ y, ‖χ n t y * bulk t y‖ ∂sphereProb :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ _ : UnitSphere, M ∂sphereProb := by
          apply integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _)
          exact Eventually.of_forall fun y ↦ by
            change ‖χ n t y * bulk t y‖ ≤ M
            rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg
              (show 0 ≤ χ n t y from Real.smoothTransition.nonneg _)]
            exact (mul_le_of_le_one_left (norm_nonneg _)
              (show χ n t y ≤ 1 from Real.smoothTransition.le_one _)).trans
                (hp t ⟨ht.1.le, ht.2⟩ y)
        _ = M := by rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    · exact Eventually.of_forall hlimB
  have hlimE (t : ℝ) : Tendsto (fun n ↦ E n t) atTop
      (𝓝 (∫ y in northRoundCap (r t), e t y ∂sphereProb)) :=
    tendsto_integral_northCapCutoff
      (integrable_sphere_of_continuous ((hc he).uncurry_left t))
  exact le_of_tendsto_of_tendsto ((hlimE b).sub (hlimE a)) hBint
    (Eventually.of_forall hineq)

private theorem hasDerivAt_time_slice {e : ℝ → Space → ℝ}
    (he : ContDiff ℝ 1 (uncurry e)) (t : ℝ) (z : Space) :
    HasDerivAt (fun s ↦ e s z) (fderiv ℝ (uncurry e) (t, z) (1, 0)) t :=
  (he.differentiable (by simp) (t, z)).hasFDerivAt.comp_hasDerivAt_of_eq t
    (show HasDerivAt (fun s : ℝ ↦ (s, z)) ((1, 0) : ℝ × Space) t from
      HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t z)) rfl

private theorem hasDerivAt_northCapCutoff_integral {h : ℝ → ℝ} {e : ℝ → Space → ℝ}
    (hh : ContDiff ℝ 1 h) (he : ContDiff ℝ 1 (uncurry e)) (k t : ℝ) :
    HasDerivAt (fun s ↦ ∫ y : UnitSphere, northCapCutoff k (h s) y * e s y ∂sphereProb)
      (∫ y : UnitSphere,
        (deriv h t * deriv (fun b ↦ northCapCutoff k b y) (h t)) * e t y +
          northCapCutoff k (h t) y * fderiv ℝ (uncurry e) (t, y) (1, 0) ∂sphereProb) t := by
  let : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  let χ : ℝ → UnitSphere → ℝ := fun s y ↦ northCapCutoff k (h s) y
  let χ' : ℝ → UnitSphere → ℝ :=
    fun s y ↦ deriv h s * deriv (fun b ↦ northCapCutoff k b y) (h s)
  let g : ℝ × UnitSphere → ℝ × Space := fun p ↦ (p.1, p.2)
  have hg : Continuous g := continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have harg : Continuous (fun p : ℝ × UnitSphere ↦ k * ((p.2 : Space) 2 - h p.1)) :=
    continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
      (continuous_subtypeVal.comp continuous_snd)).sub (hh.continuous.comp continuous_fst))
  have hc : Continuous (uncurry χ) := Real.smoothTransition.continuous.comp harg
  have hc' : Continuous (uncurry χ') := by
    change Continuous (fun p : ℝ × UnitSphere ↦ deriv h p.1 *
      deriv (fun b ↦ northCapCutoff k b p.2) (h p.1))
    simp_rw [deriv_height_northCapCutoff]
    exact (hh.continuous_deriv_one.comp continuous_fst).mul
      ((continuous_const.mul (((Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv
        (by simp)).comp harg)).neg)
  have hχ (s : ℝ) (y : UnitSphere) : HasDerivAt (fun u ↦ χ u y) (χ' s y) s := by
    have harg' : Differentiable ℝ (fun b : ℝ ↦ k * ((y : Space) 2 - b)) :=
      (differentiable_const (c := k)).mul
        ((differentiable_const (c := (y : Space) 2)).sub differentiable_id)
    have hd : HasDerivAt (fun b ↦ northCapCutoff k b y)
        (deriv (fun b ↦ northCapCutoff k b y) (h s)) (h s) :=
      (((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)).comp
        harg').differentiableAt.hasDerivAt
    exact (hd.comp s ((hh.differentiable (by simp) s).hasDerivAt)).congr_deriv (mul_comm _ _)
  let F : ℝ → UnitSphere → ℝ := fun s y ↦ χ s y * e s y
  let F' : ℝ → UnitSphere → ℝ := fun s y ↦
    χ' s y * e s y + χ s y * fderiv ℝ (uncurry e) (s, y) (1, 0)
  have hF : Continuous (uncurry F) := hc.mul (he.continuous.comp hg)
  have hF' : Continuous (uncurry F') := (hc'.mul (he.continuous.comp hg)).add
    (hc.mul (((he.continuous_fderiv (by simp)).comp hg).clm_apply
      (continuous_const (y := ((1, 0) : ℝ × Space)))))
  exact hasDerivAt_compact_integral hF hF'
    (fun s y ↦ (hχ s y).mul (hasDerivAt_time_slice he s y)) t

/-- Integrated energy balance for a scalar velocity and three symmetric
rotation couplings on the outgoing shrinking cap. The volume density
`bulk` is the part of the pointwise balance left after the symmetric
couplings are removed. -/
theorem sub_le_integral_northRoundEnergy_bulk {a b ε C J : ℝ}
    (hab : a ≤ b) (ha : 0 < a) (hε : 0 ≤ ε) (hC : 2 ≤ C) (hJ : 0 < J)
    {r : ℝ → ℝ} (hr : ContDiff ℝ 1 r) (hrange : ∀ t, r t ∈ Ioo (0 : ℝ) 1)
    (hreach : ∀ t ∈ Ioo a b, deriv (fun s ↦ √(1 - r s ^ 2)) t =
      outgoingReachSpeed C ε t * r t / J)
    {A W bulk : ℝ → Space → ℝ} {P : Fin 3 → ℝ → Space → ℝ}
    (hA : ContDiff ℝ 1 (uncurry A)) (hW : ContDiff ℝ ∞ (uncurry W))
    (hP : ∀ i, ContDiff ℝ ∞ (uncurry (P i))) (hbulk : Continuous (uncurry bulk))
    (hpos : ∀ t ∈ Ioo a b, ∀ y : UnitSphere, t / 2 ≤ A t y)
    (hbalance : ∀ t ∈ Ioo a b, ∀ y : UnitSphere,
      deriv (fun s ↦ A s y * W s y ^ 2 + ∑ i, P i s y ^ 2) t =
        bulk t y + ∑ i : Fin 3, (W t y * northRoundDeriv J i (P i t) y +
          northRoundDeriv J i (W t) y * P i t y)) :
    (∫ y in northRoundCap (r b),
        (A b y * W b y ^ 2 + ∑ i, P i b y ^ 2) ∂sphereProb) -
      (∫ y in northRoundCap (r a),
        (A a y * W a y ^ 2 + ∑ i, P i a y ^ 2) ∂sphereProb) ≤
      ∫ t in a..b, ∫ y in northRoundCap (r t), bulk t y ∂sphereProb := by
  let e : ℝ → Space → ℝ := fun s z ↦ A s z * W s z ^ 2 + ∑ i, P i s z ^ 2
  have he : ContDiff ℝ 1 (uncurry e) :=
    (hA.mul ((hW.of_le (by simp)).pow 2)).add
      (ContDiff.sum fun i _ ↦ ((hP i).of_le (by simp)).pow 2)
  let h : ℝ → ℝ := fun s ↦ √(1 - r s ^ 2)
  have hh : ContDiff ℝ 1 h := by
    apply contDiff_iff_contDiffAt.mpr
    intro s
    exact ((contDiff_const.sub (hr.pow 2)).contDiffAt).sqrt
      (sub_ne_zero.mpr (by
        have hs := (sq_lt_sq₀ (hrange s).1.le zero_le_one).2 (hrange s).2
        rw [one_pow] at hs
        exact hs.ne.symm))
  apply sub_le_integral_northRoundCap_of_cutoff_deriv hab hr.continuous he.continuous hbulk
  intro n t ht
  have hd := hasDerivAt_northCapCutoff_integral hh he (n : ℝ) t
  refine ⟨hd.deriv ▸ hd, ?_⟩
  rw [hd.deriv]
  have hslice {f : ℝ → Space → ℝ} (hf : ContDiff ℝ ∞ (uncurry f)) :
      ContDiff ℝ ∞ (f t) := hf.comp (contDiff_const.prodMk contDiff_id)
  have hAt : Continuous (A t) := hA.continuous.uncurry_left t
  have hWt := hslice hW
  have hPt (i : Fin 3) := hslice (hP i)
  let χ := northCapCutoff (n : ℝ) (h t)
  let T : UnitSphere → ℝ := fun y ↦ (outgoingReachSpeed C ε t * r t / J) *
    deriv (fun q ↦ northCapCutoff (n : ℝ) q y) (h t) * e t y
  let G₁ : Fin 3 → UnitSphere → ℝ := fun i y ↦
    χ y * W t y * northRoundDeriv J i (P i t) y
  let G₂ : Fin 3 → UnitSphere → ℝ := fun i y ↦
    χ y * northRoundDeriv J i (W t) y * P i t y
  let B : UnitSphere → ℝ := fun y ↦ χ y * bulk t y
  have hflux := integral_northCapCutoff_flux_nonpos hε hC (ha.trans ht.1) hJ
    (hrange t).1 (hrange t).2 (Nat.cast_nonneg n) hAt hWt hPt (hpos t ht)
  change (∫ y, T y ∂sphereProb) + ∑ i, ((∫ y, G₁ i y ∂sphereProb) +
    (∫ y, G₂ i y ∂sphereProb)) ≤ 0 at hflux
  have hχ := (contDiff_northCapCutoff (n : ℝ) (h t)).continuous
  have hG₁ (i : Fin 3) : Integrable (G₁ i) sphereProb :=
    integrable_sphere_of_continuous (((hχ.mul hWt.continuous).mul
      (contDiff_scaledAngularWord J [northRotationPlane i] (hPt i)).continuous).comp
      continuous_subtypeVal)
  have hG₂ (i : Fin 3) : Integrable (G₂ i) sphereProb :=
    integrable_sphere_of_continuous (((hχ.mul
      (contDiff_scaledAngularWord J [northRotationPlane i] hWt).continuous).mul
      (hPt i).continuous).comp continuous_subtypeVal)
  have hB : Integrable B sphereProb :=
    integrable_sphere_of_continuous ((hχ.mul (hbulk.uncurry_left t)).comp continuous_subtypeVal)
  have hT : Integrable T sphereProb := by
    have hdt : Continuous (fun z : Space ↦ deriv (fun q ↦ northCapCutoff (n : ℝ) q z) (h t)) := by
      simp_rw [deriv_height_northCapCutoff]
      exact (continuous_const.mul (((Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv
        (by simp)).comp (continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.sub continuous_const)))).neg
    exact integrable_sphere_of_continuous
      (((continuous_const.mul hdt).mul (he.continuous.uncurry_left t)).comp continuous_subtypeVal)
  have hEq (y : UnitSphere) :
      deriv h t * deriv (fun q ↦ northCapCutoff (n : ℝ) q y) (h t) * e t y +
        χ y * fderiv ℝ (uncurry e) (t, y) (1, 0) =
      T y + (B y + ∑ i, (G₁ i y + G₂ i y)) := by
    have hdensity := (hasDerivAt_time_slice he t (y : Space)).deriv
    rw [hreach t ht, ← hdensity, hbalance t ht]
    dsimp only [T, B, G₁, G₂]
    simp only [mul_add, Finset.mul_sum, mul_assoc]
  have hG : Integrable (fun y ↦ ∑ i : Fin 3, (G₁ i y + G₂ i y)) sphereProb :=
    integrable_finsetSum _ fun i _ ↦ (hG₁ i).add (hG₂ i)
  have hBG : Integrable (fun y ↦ B y + ∑ i : Fin 3, (G₁ i y + G₂ i y)) sphereProb :=
    hB.add hG
  have hsum : (∫ y, ∑ i : Fin 3, (G₁ i y + G₂ i y) ∂sphereProb) =
      ∑ i : Fin 3, ((∫ y, G₁ i y ∂sphereProb) + ∫ y, G₂ i y ∂sphereProb) := by
    rw [show (∫ y, ∑ i : Fin 3, (G₁ i y + G₂ i y) ∂sphereProb) =
      ∑ i : Fin 3, ∫ y, (G₁ i y + G₂ i y) ∂sphereProb from
        integral_finsetSum _ (fun i _ ↦ (hG₁ i).add (hG₂ i))]
    exact Finset.sum_congr rfl fun i _ ↦ integral_add (hG₁ i) (hG₂ i)
  rw [integral_congr_ae (Eventually.of_forall hEq), integral_add hT hBG, integral_add hB hG, hsum]
  change (∫ y, T y ∂sphereProb) + ((∫ y, B y ∂sphereProb) +
    ∑ i, ((∫ y, G₁ i y ∂sphereProb) + (∫ y, G₂ i y ∂sphereProb))) ≤ ∫ y, B y ∂sphereProb
  linarith only [hflux]

/-- The bulk density for a word in the outgoing slow energy. The two
coefficient products are the reaction and the time-matrix commutator. -/
@[expose] noncomputable def outgoingSlowRoundBulk (J : ℝ) (v : List (Fin 3 × Fin 3))
    (A Q f w : ℝ → Space → ℝ) (t : ℝ) (y : Space) : ℝ :=
  let W := scaledAngularWord J v (w t) y
  deriv (fun s ↦ A s y) t * W ^ 2 +
    2 * W * (scaledAngularWord J v (f t) y +
      scaledAngularWord J v (fun z ↦ Q t z * w t z) y -
      (scaledAngularWord J v (fun z ↦ A t z * deriv (fun s ↦ w s z) t) y -
        A t y * deriv (fun s ↦ scaledAngularWord J v (w s) y) t))

private theorem contDiff_outgoingSlowRoundBulk (J : ℝ) (v : List (Fin 3 × Fin 3))
    {A Q f w : ℝ → Space → ℝ}
    (hA : ContDiff ℝ ∞ (uncurry A)) (hQ : ContDiff ℝ ∞ (uncurry Q))
    (hf : ContDiff ℝ ∞ (uncurry f)) (hw : ContDiff ℝ ∞ (uncurry w)) :
    ContDiff ℝ ∞ (uncurry (outgoingSlowRoundBulk J v A Q f w)) := by
  have hW := contDiff_uncurry_scaledAngularWord J v hw
  have timeSmooth {u : ℝ → Space → ℝ} (hu : ContDiff ℝ ∞ (uncurry u)) :
      ContDiff ℝ ∞ (uncurry (fun t z ↦ deriv (fun s ↦ u s z) t)) := by
    simpa only [iteratedDeriv_one] using contDiff_uncurry_iteratedDeriv_time hu 1
  have hF := contDiff_uncurry_scaledAngularWord J v hf
  have hQW := contDiff_uncurry_scaledAngularWord J v
    (f := fun t z ↦ Q t z * w t z) (hQ.mul hw)
  have hAW := contDiff_uncurry_scaledAngularWord J v
    (f := fun t z ↦ A t z * deriv (fun s ↦ w s z) t) (hA.mul (timeSmooth hw))
  exact ((timeSmooth hA).mul (hW.pow 2)).add ((contDiff_const.mul hW).mul
    ((hF.add hQW).sub (hAW.sub (hA.mul (timeSmooth hW)))))

/-- The open-cap energy increment of one commuted slow wave is bounded by
the time integral of its bulk work. -/
theorem outgoing_slow_round_word_energy_sub_le {a b ε C J : ℝ}
    (hab : a ≤ b) (ha : 0 < a) (hε : 0 ≤ ε) (hC : 2 ≤ C) (hJ : 0 < J)
    {r : ℝ → ℝ} (hr : ContDiff ℝ 1 r) (hrange : ∀ t, r t ∈ Ioo (0 : ℝ) 1)
    (hreach : ∀ t ∈ Ioo a b, deriv (fun s ↦ √(1 - r s ^ 2)) t =
      outgoingReachSpeed C ε t * r t / J)
    {A Q f w g : ℝ → Space → ℝ}
    (hA : ContDiff ℝ ∞ (uncurry A)) (hQ : ContDiff ℝ ∞ (uncurry Q))
    (hf : ContDiff ℝ ∞ (uncurry f)) (hw : ContDiff ℝ ∞ (uncurry w))
    (hg : ContDiff ℝ ∞ (uncurry g))
    (hpos : ∀ t ∈ Ioo a b, ∀ y : UnitSphere, t / 2 ≤ A t y)
    (heq : ∀ t ∈ Ioo a b, ∀ y : UnitSphere,
      A t y * deriv (fun s ↦ w s y) t +
        ((J ^ 2)⁻¹ / 2) * sphericalLaplaceAt (g t) y = f t y + Q t y * w t y)
    (hgEq : ∀ t ∈ Ioo a b, ∀ y : UnitSphere, deriv (fun s ↦ g s y) t = -(w t y) / 2)
    (v : List (Fin 3 × Fin 3)) :
    outgoingSlowRoundEnergy J {v} r A w g b - outgoingSlowRoundEnergy J {v} r A w g a ≤
      (4 * Real.pi * J ^ 2) * ∫ t in a..b,
        ∫ y in northRoundCap (r t), outgoingSlowRoundBulk J v A Q f w t y ∂sphereProb := by
  let W : ℝ → Space → ℝ := fun t ↦ scaledAngularWord J v (w t)
  let P : Fin 3 → ℝ → Space → ℝ := fun i t z ↦ -northRoundDeriv J i
    (scaledAngularWord J v (g t)) z
  let B := outgoingSlowRoundBulk J v A Q f w
  have hW : ContDiff ℝ ∞ (uncurry W) := contDiff_uncurry_scaledAngularWord J v hw
  have hP (i : Fin 3) : ContDiff ℝ ∞ (uncurry (P i)) :=
    (contDiff_uncurry_scaledAngularWord J [northRotationPlane i]
      (contDiff_uncurry_scaledAngularWord J v hg)).neg
  have hB : Continuous (uncurry B) := (contDiff_outgoingSlowRoundBulk J v hA hQ hf hw).continuous
  have hslice (t : ℝ) {f : ℝ → Space → ℝ} (hf : ContDiff ℝ ∞ (uncurry f)) :
      ContDiff ℝ ∞ (f t) := hf.comp (contDiff_const.prodMk contDiff_id)
  have hbal (t : ℝ) (ht : t ∈ Ioo a b) (y : UnitSphere) :
      deriv (fun s ↦ A s y * W s y ^ 2 + ∑ i, P i s y ^ 2) t =
        B t y + ∑ i : Fin 3, (W t y * northRoundDeriv J i (P i t) y +
          northRoundDeriv J i (W t) y * P i t y) := by
    have htime {u : ℝ → Space → ℝ} (hu : ContDiff ℝ ∞ (uncurry u)) :
        HasDerivAt (fun s ↦ u s y) (deriv (fun s ↦ u s y) t) t := by
      have hd := hasDerivAt_time_slice (hu.of_le (by simp)) t (y : Space)
      exact hd.deriv ▸ hd
    have hdP (i : Fin 3) :
        HasDerivAt (fun s ↦ P i s y) (northRoundDeriv J i (W t) y / 2) t := by
      have h := (outgoing_slow_commuted_equation hw hg (hslice t hA) (hslice t hQ)
        (hslice t hf) J t (northRotationPlane i :: v) (heq t ht) (hgEq t ht) y).2
      have hd := (htime (contDiff_uncurry_scaledAngularWord J (northRotationPlane i :: v) hg)).neg
      rw [h, neg_div, neg_neg] at hd
      exact hd
    have hd := ((htime hA).mul ((htime hW).pow 2)).add
      (HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ (hdP i).pow 2)
    change HasDerivAt (fun s ↦ A s y * W s y ^ 2 + ∑ i, P i s y ^ 2) _ t at hd
    rw [hd.deriv]
    have hEq := (outgoing_slow_commuted_equation hw hg (hslice t hA) (hslice t hQ)
        (hslice t hf) J t v (heq t ht) (hgEq t ht) y).1
    have hLap := inv_sq_mul_sphericalLaplaceAt_eq_northRoundDeriv hJ
      (hslice t (contDiff_uncurry_scaledAngularWord J v hg)) y
    have hNeg (i : Fin 3) : northRoundDeriv J i (P i t) y =
        -northRoundDeriv J i (northRoundDeriv J i (scaledAngularWord J v (g t))) y := by
      have hx := scaledAngularWord_const_mul J (-1) [northRotationPlane i]
        (hslice t (contDiff_uncurry_scaledAngularWord J [northRotationPlane i]
          (contDiff_uncurry_scaledAngularWord J v hg)))
      simpa only [neg_one_mul, northRoundDeriv, P] using congrFun hx (y : Space)
    have hsum : (∑ i : Fin 3, W t y * northRoundDeriv J i (P i t) y) =
        -W t y * ((J ^ 2)⁻¹ * sphericalLaplaceAt (scaledAngularWord J v (g t)) y) := by
      rw [← Finset.mul_sum, hLap]
      simp only [hNeg, Finset.sum_neg_distrib, mul_neg, neg_mul]
    simp only [Finset.sum_add_distrib, hsum, outgoingSlowRoundBulk, B, W, Nat.cast_ofNat,
      Pi.pow_apply]
    have hpSum : (∑ i : Fin 3, 2 * P i t y ^ (2 - 1 : ℕ) *
        (northRoundDeriv J i (W t) y / 2)) =
        ∑ i : Fin 3, northRoundDeriv J i (W t) y * P i t y := by
      apply Finset.sum_congr rfl
      intro i _
      norm_num
      ring
    rw [hpSum]
    linear_combination 2 * scaledAngularWord J v (w t) y * hEq
  have h := sub_le_integral_northRoundEnergy_bulk hab ha hε hC hJ hr hrange hreach
    (hA.of_le (by simp)) hW hP hB hpos hbal
  have hmul := mul_le_mul_of_nonneg_left h (show 0 ≤ 4 * Real.pi * J ^ 2 by positivity)
  simpa only [outgoingSlowRoundEnergy, Finset.sum_singleton, mul_sub, W, P, B, neg_sq] using hmul

private theorem deriv_le_of_energy_increments {a b t : ℝ} {E B : ℝ → ℝ}
    (ht : t ∈ Ioo a b) (hE : DifferentiableAt ℝ E t) (hB : Continuous B)
    (h : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x ≤ y → E y - E x ≤ ∫ s in x..y, B s) :
    deriv E t ≤ B t := by
  let I : ℝ → ℝ := fun u ↦ ∫ s in a..u, B s
  have hi : HasDerivAt I (B t) t :=
    intervalIntegral.integral_hasDerivAt_right (hB.intervalIntegrable _ _)
      hB.aestronglyMeasurable.stronglyMeasurableAtFilter hB.continuousAt
  have ha : AntitoneOn (fun u ↦ E u - I u) (Ioo a b) := by
    intro x hx y hy hxy
    have hxy' := h x hx y hy hxy
    have hadd : I x + (∫ s in x..y, B s) = I y :=
      intervalIntegral.integral_add_adjacent_intervals (hB.intervalIntegrable _ _)
        (hB.intervalIntegrable _ _)
    linarith only [hxy', hadd]
  have hd := (hE.hasDerivAt.sub hi).hasDerivWithinAt
    (s := Ioo a b)
  have hnonpos := ha.derivWithin_nonpos (x := t)
  change derivWithin (E - I) (Ioo a b) t ≤ 0 at hnonpos
  rw [hd.derivWithin (isOpen_Ioo.uniqueDiffWithinAt ht)] at hnonpos
  exact sub_nonpos.mp hnonpos

/-- The actual one-word cap energy satisfies the differential bulk inequality
at every interior time. -/
theorem deriv_outgoingSlowRoundEnergy_word_le {a b ε C J t : ℝ}
    (ht : t ∈ Ioo a b) (ha : 0 < a) (hε : 0 ≤ ε) (hC : 2 ≤ C) (hJ : 0 < J)
    {r : ℝ → ℝ} (hr : ContDiff ℝ 1 r) (hrange : ∀ t, r t ∈ Ioo (0 : ℝ) 1)
    (hreach : ∀ s ∈ Ioo a b, deriv (fun u ↦ √(1 - r u ^ 2)) s =
      outgoingReachSpeed C ε s * r s / J)
    {A Q f w g : ℝ → Space → ℝ}
    (hA : ContDiff ℝ ∞ (uncurry A)) (hQ : ContDiff ℝ ∞ (uncurry Q))
    (hf : ContDiff ℝ ∞ (uncurry f)) (hw : ContDiff ℝ ∞ (uncurry w))
    (hg : ContDiff ℝ ∞ (uncurry g))
    (hpos : ∀ s ∈ Ioo a b, ∀ y : UnitSphere, s / 2 ≤ A s y)
    (heq : ∀ s ∈ Ioo a b, ∀ y : UnitSphere,
      A s y * deriv (fun u ↦ w u y) s +
        ((J ^ 2)⁻¹ / 2) * sphericalLaplaceAt (g s) y = f s y + Q s y * w s y)
    (hgEq : ∀ s ∈ Ioo a b, ∀ y : UnitSphere, deriv (fun u ↦ g u y) s = -(w s y) / 2)
    (v : List (Fin 3 × Fin 3)) :
    deriv (outgoingSlowRoundEnergy J {v} r A w g) t ≤ (4 * Real.pi * J ^ 2) *
      ∫ y in northRoundCap (r t), outgoingSlowRoundBulk J v A Q f w t y ∂sphereProb := by
  let B (s : ℝ) := ∫ y in northRoundCap (r s),
    outgoingSlowRoundBulk J v A Q f w s y ∂sphereProb
  have hB : Continuous B := (differentiable_northRoundCap_integral hr hrange
    ((contDiff_outgoingSlowRoundBulk J v hA hQ hf hw).of_le (by simp))).continuous
  apply deriv_le_of_energy_increments ht
    (differentiable_outgoingSlowRoundEnergy {v} hr hrange (hA.of_le (by simp)) hw hg t)
    (continuous_const.mul hB)
  intro x hx y hy hxy
  have hs : Ioo x y ⊆ Ioo a b := Ioo_subset_Ioo hx.1.le hy.2.le
  change _ ≤ ∫ s in x..y, (4 * Real.pi * J ^ 2) * B s
  rw [intervalIntegral.integral_const_mul]
  exact outgoing_slow_round_word_energy_sub_le hxy (ha.trans hx.1) hε hC hJ hr hrange
    (fun s hs' ↦ hreach s (hs hs')) hA hQ hf hw hg (fun s hs' ↦ hpos s (hs hs'))
    (fun s hs' ↦ heq s (hs hs')) (fun s hs' ↦ hgEq s (hs hs')) v

/-- The Leibniz splits of a rotation word having a nonempty coefficient
word. Both component words preserve their order, and multiplicities are
retained. -/
@[expose] def rotationCoefficientSplits {ι : Type*} :
    List ι → List (List ι × List ι)
  | [] => []
  | i :: v => ([i], v) ::
      ((rotationCoefficientSplits v).map (fun p ↦ (i :: p.1, p.2)) ++
       (rotationCoefficientSplits v).map (fun p ↦ (p.1, i :: p.2)))

/-- In every coefficient commutator term the differentiated field uses
strictly fewer rotations than the full word. -/
theorem rotationCoefficientSplits_length {ι : Type*} {v : List ι}
    {p : List ι × List ι} (hp : p ∈ rotationCoefficientSplits v) :
    0 < p.1.length ∧ p.1.length + p.2.length = v.length ∧ p.2.length < v.length := by
  suffices h : 0 < p.1.length ∧ p.1.length + p.2.length = v.length by omega
  induction v generalizing p with
  | nil => simp [rotationCoefficientSplits] at hp
  | cons i v ih =>
    simp only [rotationCoefficientSplits, List.mem_cons, List.mem_append, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · simp [Nat.add_comm]
    · have := ih hq
      simp only [List.length_cons] at *
      omega
    · have := ih hq
      simp only [List.length_cons] at *
      omega

private theorem contDiff_list_sum {ι : Type*} (l : List ι) (F : ι → Space → ℝ)
    (hF : ∀ i, ContDiff ℝ ∞ (F i)) :
    ContDiff ℝ ∞ (fun z ↦ (l.map (fun i ↦ F i z)).sum) := by
  induction l with
  | nil => exact contDiff_const
  | cons i l ih => exact (hF i).add ih

private theorem scaledAngularWord_list_sum {ι : Type*} (J : ℝ) (v : List (Fin 3 × Fin 3))
    (l : List ι) (F : ι → Space → ℝ) (hF : ∀ i, ContDiff ℝ ∞ (F i)) :
    scaledAngularWord J v (fun z ↦ (l.map (fun i ↦ F i z)).sum) =
      fun z ↦ (l.map (fun i ↦ scaledAngularWord J v (F i) z)).sum := by
  induction l with
  | nil => exact scaledAngularWord_zero J v
  | cons i l ih =>
    simpa only [List.map_cons, List.sum_cons, one_mul, ih] using
      (scaledAngularWord_add_const_mul J 1 v (hF i) (contDiff_list_sum l F hF))

private theorem single_scaledAngularWord_mul (J : ℝ) (ij : Fin 3 × Fin 3)
    {A u : Space → ℝ} (hA : ContDiff ℝ ∞ A) (hu : ContDiff ℝ ∞ u) :
    scaledAngularWord J [ij] (fun z ↦ A z * u z) =
      fun z ↦ A z * scaledAngularWord J [ij] u z +
        scaledAngularWord J [ij] A z * u z := by
  funext z
  change J⁻¹ * angularDerivative ij.1 ij.2 (fun z ↦ A z * u z) z = _
  rw [angularDerivative_mul ij.1 ij.2 (hA.differentiable (by simp) z)
    (hu.differentiable (by simp) z)]
  simp only [scaledAngularWord]
  ring

/-- The exact coefficient product expansion after commuting a rotation
word, with the undifferentiated coefficient term removed. -/
theorem scaledAngularWord_mul_sub_eq_coefficient_sum (J : ℝ) (v : List (Fin 3 × Fin 3))
    {A u : Space → ℝ} (hA : ContDiff ℝ ∞ A) (hu : ContDiff ℝ ∞ u) (z : Space) :
    scaledAngularWord J v (fun x ↦ A x * u x) z - A z * scaledAngularWord J v u z =
      ((rotationCoefficientSplits v).map (fun p ↦ scaledAngularWord J p.1 A z *
        scaledAngularWord J p.2 u z)).sum := by
  induction v generalizing z with
  | nil => simp [scaledAngularWord, rotationCoefficientSplits]
  | cons i v ih =>
    let F : (List (Fin 3 × Fin 3) × List (Fin 3 × Fin 3)) → Space → ℝ :=
      fun p x ↦ scaledAngularWord J p.1 A x * scaledAngularWord J p.2 u x
    let l := rotationCoefficientSplits v
    have hF (p : List (Fin 3 × Fin 3) × List (Fin 3 × Fin 3)) : ContDiff ℝ ∞ (F p) :=
      (contDiff_scaledAngularWord J p.1 hA).mul (contDiff_scaledAngularWord J p.2 hu)
    have hprod : scaledAngularWord J v (fun x ↦ A x * u x) =
        fun x ↦ A x * scaledAngularWord J v u x + (l.map (fun p ↦ F p x)).sum :=
      funext fun x ↦ (sub_eq_iff_eq_add.mp (ih x)).trans (add_comm _ _)
    have hsmooth := contDiff_scaledAngularWord J v hu
    have hsum := scaledAngularWord_list_sum J [i] l F hF
    have hsplit (p : List (Fin 3 × Fin 3) × List (Fin 3 × Fin 3)) :
        scaledAngularWord J [i] (F p) z = F (p.1, i :: p.2) z + F (i :: p.1, p.2) z :=
      congrFun (single_scaledAngularWord_mul J i (contDiff_scaledAngularWord J p.1 hA)
        (contDiff_scaledAngularWord J p.2 hu)) z
    change scaledAngularWord J [i] (scaledAngularWord J v (fun x ↦ A x * u x)) z -
      A z * scaledAngularWord J [i] (scaledAngularWord J v u) z = _
    rw [hprod, show scaledAngularWord J [i]
        (fun x ↦ A x * scaledAngularWord J v u x + (l.map (fun p ↦ F p x)).sum) =
      fun x ↦ scaledAngularWord J [i] (fun q ↦ A q * scaledAngularWord J v u q) x +
        scaledAngularWord J [i] (fun q ↦ (l.map (fun p ↦ F p q)).sum) x by
          simpa only [one_mul] using scaledAngularWord_add_const_mul J 1 [i]
            (hA.mul hsmooth) (contDiff_list_sum l F hF),
      hsum, single_scaledAngularWord_mul J i hA hsmooth]
    change _ = ((rotationCoefficientSplits (i :: v)).map (fun p ↦ F p z)).sum
    simp only [hsplit, rotationCoefficientSplits, List.map_cons, List.map_append, List.sum_cons,
      List.sum_append, List.map_map, Function.comp_def]
    rw [List.sum_map_add]
    ring

private theorem abs_list_sum_map_le {ι : Type*} (l : List ι) (F : ι → ℝ) :
    |(l.map F).sum| ≤ (l.map fun i ↦ |F i|).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

/-- A uniform bound on the positive-order coefficient derivatives leaves
only lower-order field derivatives in the commutator estimate. -/
theorem abs_scaledAngularWord_mul_sub_le_coefficient_sum (J : ℝ)
    (v : List (Fin 3 × Fin 3)) {A u : Space → ℝ} (hA : ContDiff ℝ ∞ A)
    (hu : ContDiff ℝ ∞ u) (z : Space) {M : ℝ}
    (hM : ∀ q : List (Fin 3 × Fin 3), 0 < q.length → q.length ≤ v.length →
      |scaledAngularWord J q A z| ≤ M) :
    |scaledAngularWord J v (fun x ↦ A x * u x) z - A z * scaledAngularWord J v u z| ≤
      ((rotationCoefficientSplits v).map (fun p ↦ M * |scaledAngularWord J p.2 u z|)).sum := by
  rw [scaledAngularWord_mul_sub_eq_coefficient_sum J v hA hu z]
  apply (abs_list_sum_map_le _ _).trans
  apply List.sum_le_sum
  intro p hp
  have h := rotationCoefficientSplits_length hp
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hM p.1 h.1 (by omega)) (abs_nonneg _)

/-- Division by the time coefficient recovers a commuted velocity time
derivative with coefficient products at strictly lower time-derivative
word order. -/
theorem outgoing_slow_commuted_velocity_time_eq_coefficient_sum
    {w g : ℝ → Space → ℝ} {A Q f : Space → ℝ}
    (hw : ContDiff ℝ ∞ (uncurry w)) (hg : ContDiff ℝ ∞ (uncurry g))
    (hA : ContDiff ℝ ∞ A) (hQ : ContDiff ℝ ∞ Q) (hf : ContDiff ℝ ∞ f)
    {J : ℝ} (hJ : 0 < J) (t : ℝ) (v : List (Fin 3 × Fin 3)) (y : UnitSphere)
    (hpos : A y ≠ 0)
    (heq : ∀ z : UnitSphere, A z * deriv (fun s ↦ w s z) t +
        ((J ^ 2)⁻¹ / 2) * sphericalLaplaceAt (g t) z = f z + Q z * w t z)
    (hgEq : ∀ z : UnitSphere, deriv (fun s ↦ g s z) t = -(w t z) / 2) :
    deriv (fun s ↦ scaledAngularWord J v (w s) y) t =
      (scaledAngularWord J v f y + scaledAngularWord J v (fun z ↦ Q z * w t z) y -
        ((rotationCoefficientSplits v).map (fun p ↦ scaledAngularWord J p.1 A y *
          deriv (fun s ↦ scaledAngularWord J p.2 (w s) y) t)).sum -
        (1 / 2) * ∑ i : Fin 3, northRoundDeriv J i
          (northRoundDeriv J i (scaledAngularWord J v (g t))) y) / A y := by
  have hwt : ContDiff ℝ ∞ (fun z ↦ deriv (fun s ↦ w s z) t) := by
    simpa only [iteratedDeriv_one, Function.comp_def, uncurry, id_eq] using
      (contDiff_uncurry_iteratedDeriv_time hw 1).comp (contDiff_const.prodMk contDiff_id)
  have h := scaledAngularWord_mul_sub_eq_coefficient_sum J v hA hwt (y : Space)
  simp_rw [← deriv_scaledAngularWord hw] at h
  rw [outgoing_slow_commuted_velocity_time hw hg hA hQ hf hJ t v y hpos heq hgEq, h]

/-- The commuted cap energy is the sum of its single-word energies. -/
theorem outgoingSlowRoundEnergy_eq_sum {J : ℝ}
    (words : Finset (List (Fin 3 × Fin 3))) (r : ℝ → ℝ)
    {A w g : ℝ → Space → ℝ} (t : ℝ) (hA : Continuous (A t))
    (hw : ContDiff ℝ ∞ (w t)) (hg : ContDiff ℝ ∞ (g t)) :
    outgoingSlowRoundEnergy J words r A w g t =
      ∑ v ∈ words, outgoingSlowRoundEnergy J {v} r A w g t := by
  let F (v : List (Fin 3 × Fin 3)) (y : UnitSphere) :=
    A t y * scaledAngularWord J v (w t) y ^ 2 +
      ∑ i : Fin 3, northRoundDeriv J i (scaledAngularWord J v (g t)) y ^ 2
  have hi (v : List (Fin 3 × Fin 3)) : Integrable (F v) (sphereProb.restrict (northRoundCap (r t))) :=
    (integrable_sphere_of_continuous (((hA.mul
      ((contDiff_scaledAngularWord J v hw).continuous.pow 2)).add
        (continuous_finsetSum _ fun i _ ↦ (contDiff_scaledAngularWord J [northRotationPlane i]
          (contDiff_scaledAngularWord J v hg)).continuous.pow 2)).comp
        continuous_subtypeVal)).integrableOn
  simp only [outgoingSlowRoundEnergy, Finset.sum_singleton]
  change (4 * Real.pi * J ^ 2) * (∫ y in northRoundCap (r t), ∑ v ∈ words, F v y ∂sphereProb) =
    ∑ v ∈ words, (4 * Real.pi * J ^ 2) * ∫ y in northRoundCap (r t), F v y ∂sphereProb
  rw [integral_finsetSum _ (fun v _ ↦ hi v), Finset.mul_sum]

/-- Summing the differentiated wave energies retains the bulk upper bound
on the actual shrinking cap, with physical round area. -/
theorem deriv_outgoingSlowRoundEnergy_le_bulk {a b ε C J t : ℝ}
    (ht : t ∈ Ioo a b) (ha : 0 < a) (hε : 0 ≤ ε) (hC : 2 ≤ C) (hJ : 0 < J)
    {r : ℝ → ℝ} (hr : ContDiff ℝ 1 r) (hrange : ∀ t, r t ∈ Ioo (0 : ℝ) 1)
    (hreach : ∀ s ∈ Ioo a b, deriv (fun u ↦ √(1 - r u ^ 2)) s =
      outgoingReachSpeed C ε s * r s / J)
    {A Q f w g : ℝ → Space → ℝ}
    (hA : ContDiff ℝ ∞ (uncurry A)) (hQ : ContDiff ℝ ∞ (uncurry Q))
    (hf : ContDiff ℝ ∞ (uncurry f)) (hw : ContDiff ℝ ∞ (uncurry w))
    (hg : ContDiff ℝ ∞ (uncurry g))
    (hpos : ∀ s ∈ Ioo a b, ∀ y : UnitSphere, s / 2 ≤ A s y)
    (heq : ∀ s ∈ Ioo a b, ∀ y : UnitSphere,
      A s y * deriv (fun u ↦ w u y) s +
        ((J ^ 2)⁻¹ / 2) * sphericalLaplaceAt (g s) y = f s y + Q s y * w s y)
    (hgEq : ∀ s ∈ Ioo a b, ∀ y : UnitSphere, deriv (fun u ↦ g u y) s = -(w s y) / 2)
    (words : Finset (List (Fin 3 × Fin 3))) :
    deriv (outgoingSlowRoundEnergy J words r A w g) t ≤
      ∑ v ∈ words, (4 * Real.pi * J ^ 2) *
        ∫ y in northRoundCap (r t), outgoingSlowRoundBulk J v A Q f w t y ∂sphereProb := by
  have heqE (s : ℝ) := outgoingSlowRoundEnergy_eq_sum (J := J) words r s
    (hA.continuous.uncurry_left s)
    (show ContDiff ℝ ∞ (w s) from hw.comp (contDiff_const.prodMk contDiff_id))
    (show ContDiff ℝ ∞ (g s) from hg.comp (contDiff_const.prodMk contDiff_id))
  have hd v := differentiable_outgoingSlowRoundEnergy (J := J) {v} hr hrange
    (hA.of_le (by simp)) hw hg t
  rw [funext heqE, (HasDerivAt.fun_sum (u := words) fun v _ ↦ (hd v).hasDerivAt).deriv]
  exact Finset.sum_le_sum fun v _ ↦ deriv_outgoingSlowRoundEnergy_word_le ht ha hε hC hJ
    hr hrange hreach hA hQ hf hw hg hpos heq hgEq v

/-- The bulk density after subtracting the time normalization from the
kinetic coefficient and discarding the favorable potential term. -/
@[expose] noncomputable def outgoingSlowRoundNormalizedBulk (ε c₀ J : ℝ)
    (v : List (Fin 3 × Fin 3)) (R Q f w : ℝ → Space → ℝ) (t : ℝ) (y : Space) : ℝ :=
  let A := fun s z ↦ outgoingSlowA ε c₀ s (R s z)
  let W := scaledAngularWord J v (w t) y
  (-(deriv (fun s ↦ R s y) t / R t y ^ 2) - (A t y - t) / t) * W ^ 2 +
    2 * W * (scaledAngularWord J v (f t) y +
      scaledAngularWord J v (fun z ↦ Q t z * w t z) y -
      ((rotationCoefficientSplits v).map (fun p ↦
        scaledAngularWord J p.1 (A t) y *
          deriv (fun s ↦ scaledAngularWord J p.2 (w s) y) t)).sum)

/-- The leading kinetic coefficient cancels in the energy derivative after
subtracting the time weight. The positive potential square also contributes
with a favorable sign. -/
theorem deriv_outgoingSlowRoundEnergy_word_sub_div_le {a b ε C J t c₀ : ℝ}
    (ht : t ∈ Ioo a b) (ha : 0 < a) (hε : 0 ≤ ε) (hC : 2 ≤ C) (hJ : 0 < J)
    {r : ℝ → ℝ} (hr : ContDiff ℝ 1 r) (hrange : ∀ t, r t ∈ Ioo (0 : ℝ) 1)
    (hreach : ∀ s ∈ Ioo a b, deriv (fun u ↦ √(1 - r u ^ 2)) s =
      outgoingReachSpeed C ε s * r s / J)
    {R Q f w g : ℝ → Space → ℝ}
    (hR : ContDiff ℝ ∞ (uncurry R)) (hRn : ∀ p : ℝ × Space, R p.1 p.2 ≠ 0)
    (hQ : ContDiff ℝ ∞ (uncurry Q)) (hf : ContDiff ℝ ∞ (uncurry f))
    (hw : ContDiff ℝ ∞ (uncurry w)) (hg : ContDiff ℝ ∞ (uncurry g))
    (v : List (Fin 3 × Fin 3)) :
    let A := fun s z ↦ outgoingSlowA ε c₀ s (R s z)
    (∀ s ∈ Ioo a b, ∀ y : UnitSphere, s / 2 ≤ A s y) →
    (∀ s ∈ Ioo a b, ∀ y : UnitSphere,
      A s y * deriv (fun u ↦ w u y) s +
        ((J ^ 2)⁻¹ / 2) * sphericalLaplaceAt (g s) y = f s y + Q s y * w s y) →
    (∀ s ∈ Ioo a b, ∀ y : UnitSphere, deriv (fun u ↦ g u y) s = -(w s y) / 2) →
    let E := outgoingSlowRoundEnergy J {v} r A w g
    deriv E t - E t / t ≤ (4 * Real.pi * J ^ 2) *
      ∫ y in northRoundCap (r t), outgoingSlowRoundNormalizedBulk ε c₀ J v R Q f w t y
        ∂sphereProb := by
  dsimp only
  intro hpos heq hgEq
  let A : ℝ → Space → ℝ := fun s z ↦ outgoingSlowA ε c₀ s (R s z)
  have hA : ContDiff ℝ ∞ (uncurry A) := by
    change ContDiff ℝ ∞ (fun p : ℝ × Space ↦
      1 / R p.1 p.2 - 1 + p.1 - ε ^ 2 * c₀)
    exact (((contDiff_const.div hR hRn).sub contDiff_const).add contDiff_fst).sub contDiff_const
  let E := outgoingSlowRoundEnergy J {v} r A w g
  let χ := northRoundCap (r t)
  let W := scaledAngularWord J v (w t)
  let e : UnitSphere → ℝ := fun y ↦ A t y * W y ^ 2 +
    ∑ i : Fin 3, northRoundDeriv J i (scaledAngularWord J v (g t)) y ^ 2
  let B : UnitSphere → ℝ := fun y ↦ outgoingSlowRoundBulk J v A Q f w t y
  let D := 4 * Real.pi * J ^ 2
  have hD : 0 ≤ D := by positivity
  have ht₀ := ha.trans ht.1
  have h := deriv_outgoingSlowRoundEnergy_word_le ht ha hε hC hJ hr hrange hreach
    hA hQ hf hw hg hpos heq hgEq v
  have hEt : E t = D * ∫ y in χ, e y ∂sphereProb := by
    simp only [E, outgoingSlowRoundEnergy, Finset.sum_singleton, D, χ, e, W]
  have hA₀ : ContDiff ℝ ∞ (A t) := hA.comp (contDiff_const.prodMk contDiff_id)
  have hW₀ : ContDiff ℝ ∞ W :=
    contDiff_scaledAngularWord J v (hw.comp (contDiff_const.prodMk contDiff_id))
  have hG₀ : ContDiff ℝ ∞ (scaledAngularWord J v (g t)) :=
    contDiff_scaledAngularWord J v (hg.comp (contDiff_const.prodMk contDiff_id))
  have he : Integrable e sphereProb := integrable_sphere_of_continuous
    (((hA₀.continuous.mul (hW₀.continuous.pow 2)).add (continuous_finsetSum _ fun i _ ↦
      (contDiff_scaledAngularWord J [northRotationPlane i] hG₀).continuous.pow 2)).comp
        continuous_subtypeVal)
  have hB : Integrable B sphereProb := integrable_sphere_of_continuous
    (((contDiff_outgoingSlowRoundBulk J v hA hQ hf hw).continuous.uncurry_left t).comp
      continuous_subtypeVal)
  let K : UnitSphere → ℝ := fun y ↦ outgoingSlowRoundNormalizedBulk ε c₀ J v R Q f w t y
  have hK (y : UnitSphere) : K y = B y - A t y * W y ^ 2 / t := by
    have hR' := hasDerivAt_time_slice (hR.of_le (by simp)) t (y : Space)
    have hv : HasDerivAt (fun s ↦ R s y) (deriv (fun s ↦ R s y) t) t := hR'.deriv ▸ hR'
    have hAd := hasDerivAt_time_slice (hA.of_le (by simp)) t (y : Space)
    have hAd' : HasDerivAt (fun s ↦ A s y) (deriv (fun s ↦ A s y) t) t := hAd.deriv ▸ hAd
    have hder := outgoing_slow_normalized_coefficient (ε := ε) (c₀ := c₀)
      ht₀.ne' (hRn (t, y)) hv
    change deriv (fun s ↦ A s y / s) t =
      (-(deriv (fun s ↦ R s y) t / R t y ^ 2) - (A t y - t) / t) / t at hder
    rw [(hAd'.fun_div (hasDerivAt_id' t) ht₀.ne').deriv] at hder
    have hcoef : deriv (fun s ↦ A s y) t - A t y / t =
        -(deriv (fun s ↦ R s y) t / R t y ^ 2) - (A t y - t) / t := by
      calc
        _ = ((deriv (fun s ↦ A s y) t * t - A t y * 1) / t ^ 2) * t := by
          field_simp [ht₀.ne']
        _ = ((-(deriv (fun s ↦ R s y) t / R t y ^ 2) - (A t y - t) / t) / t) * t :=
          congrArg (· * t) hder
        _ = _ := div_mul_cancel₀ _ ht₀.ne'
    have hwt : ContDiff ℝ ∞ (fun z ↦ deriv (fun s ↦ w s z) t) := by
      simpa only [iteratedDeriv_one, Function.comp_def, uncurry, id_eq] using
        (contDiff_uncurry_iteratedDeriv_time hw 1).comp (contDiff_const.prodMk contDiff_id)
    have hsplit := scaledAngularWord_mul_sub_eq_coefficient_sum J v hA₀ hwt (y : Space)
    simp_rw [← deriv_scaledAngularWord hw] at hsplit
    dsimp only [K, B, outgoingSlowRoundBulk, outgoingSlowRoundNormalizedBulk]
    rw [← hcoef, ← hsplit]
    dsimp only [W]
    ring
  have hiK : Integrable K sphereProb := by
    have hE' : Integrable (fun y : UnitSphere ↦ A t y * W y ^ 2) sphereProb :=
      integrable_sphere_of_continuous ((hA₀.continuous.mul (hW₀.continuous.pow 2)).comp
        continuous_subtypeVal)
    rw [funext hK]
    exact hB.sub (hE'.div_const t)
  change deriv E t - E t / t ≤ D * ∫ y in χ, K y ∂sphereProb
  change deriv E t ≤ D * ∫ y in χ, B y ∂sphereProb at h
  calc
    _ ≤ D * (∫ y in χ, B y ∂sphereProb) - E t / t := sub_le_sub_right h _
    _ = D * ∫ y in χ, (B y - e y / t) ∂sphereProb := by
      rw [hEt, integral_sub hB.integrableOn (he.div_const t).integrableOn,
        integral_div, mul_sub]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hD
      apply integral_mono ((hB.sub (he.div_const t)).integrableOn) hiK.integrableOn
      intro y
      change B y - e y / t ≤ K y
      rw [hK]
      apply sub_le_sub_left
      apply div_le_div_of_nonneg_right _ ht₀.le
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For the sum of commuted energies the kinetic time weight cancels before
the bulk terms are estimated. -/
theorem deriv_outgoingSlowRoundEnergy_sub_div_le {a b ε C J t c₀ : ℝ}
    (ht : t ∈ Ioo a b) (ha : 0 < a) (hε : 0 ≤ ε) (hC : 2 ≤ C) (hJ : 0 < J)
    {r : ℝ → ℝ} (hr : ContDiff ℝ 1 r) (hrange : ∀ t, r t ∈ Ioo (0 : ℝ) 1)
    (hreach : ∀ s ∈ Ioo a b, deriv (fun u ↦ √(1 - r u ^ 2)) s =
      outgoingReachSpeed C ε s * r s / J)
    {R Q f w g : ℝ → Space → ℝ}
    (hR : ContDiff ℝ ∞ (uncurry R)) (hRn : ∀ p : ℝ × Space, R p.1 p.2 ≠ 0)
    (hQ : ContDiff ℝ ∞ (uncurry Q)) (hf : ContDiff ℝ ∞ (uncurry f))
    (hw : ContDiff ℝ ∞ (uncurry w)) (hg : ContDiff ℝ ∞ (uncurry g))
    (words : Finset (List (Fin 3 × Fin 3))) :
    let A := fun s z ↦ outgoingSlowA ε c₀ s (R s z)
    (∀ s ∈ Ioo a b, ∀ y : UnitSphere, s / 2 ≤ A s y) →
    (∀ s ∈ Ioo a b, ∀ y : UnitSphere,
      A s y * deriv (fun u ↦ w u y) s +
        ((J ^ 2)⁻¹ / 2) * sphericalLaplaceAt (g s) y = f s y + Q s y * w s y) →
    (∀ s ∈ Ioo a b, ∀ y : UnitSphere, deriv (fun u ↦ g u y) s = -(w s y) / 2) →
    let E := outgoingSlowRoundEnergy J words r A w g
    deriv E t - E t / t ≤ ∑ v ∈ words, (4 * Real.pi * J ^ 2) *
      ∫ y in northRoundCap (r t), outgoingSlowRoundNormalizedBulk ε c₀ J v R Q f w t y
        ∂sphereProb := by
  dsimp only
  intro hpos heq hgEq
  let A : ℝ → Space → ℝ := fun s z ↦ outgoingSlowA ε c₀ s (R s z)
  have hA : ContDiff ℝ ∞ (uncurry A) := by
    change ContDiff ℝ ∞ (fun p : ℝ × Space ↦
      1 / R p.1 p.2 - 1 + p.1 - ε ^ 2 * c₀)
    exact (((contDiff_const.div hR hRn).sub contDiff_const).add contDiff_fst).sub contDiff_const
  let E := outgoingSlowRoundEnergy J words r A w g
  let Ev := fun v ↦ outgoingSlowRoundEnergy J {v} r A w g
  have hE : E = fun s ↦ ∑ v ∈ words, Ev v s := funext fun s ↦
    outgoingSlowRoundEnergy_eq_sum (J := J) words r s
      (hA.continuous.uncurry_left s)
      (show ContDiff ℝ ∞ (w s) from hw.comp (contDiff_const.prodMk contDiff_id))
      (show ContDiff ℝ ∞ (g s) from hg.comp (contDiff_const.prodMk contDiff_id))
  have hd v : DifferentiableAt ℝ (Ev v) t :=
    differentiable_outgoingSlowRoundEnergy (J := J) {v} hr hrange (hA.of_le (by simp)) hw hg t
  change deriv E t - E t / t ≤ _
  rw [hE, (HasDerivAt.fun_sum (u := words) fun v _ ↦ (hd v).hasDerivAt).deriv,
    Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun v _ ↦ deriv_outgoingSlowRoundEnergy_word_sub_div_le
    ht ha hε hC hJ hr hrange hreach hR hRn hQ hf hw hg v hpos heq hgEq

/-- The cap used in the energy calculation is the same physical round
disk as in the cap Sobolev estimate. -/
theorem northRoundCap_eq_physicalRoundDisk {J θ : ℝ} (hJ : 0 < J)
    (hθ : 0 ≤ θ) (hθ' : θ < Real.pi / 2)
    (p : UnitSphere) (hp : (p : Space) = sphereNorthPole) :
    northRoundCap (Real.sin θ) = physicalRoundDisk p J (J * Real.sin θ) := by
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨(neg_neg_of_pos (half_pos Real.pi_pos)).trans_le hθ, hθ'⟩
  rw [physicalRoundDisk_eq_arcBall hJ hθ hθ' p]
  ext y
  change √(1 - Real.sin θ ^ 2) < (y : Space) 2 ↔ sphericalArc y p < θ
  rw [show 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 by
    linarith only [Real.sin_sq_add_cos_sq θ], Real.sqrt_sq hcos.le]
  have hv : Real.cos (sphericalArc y p) = (y : Space) 2 := by
    rw [cos_sphericalArc, hp]
    simp [sphereNorthPole, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three]
  rw [← hv]
  exact Real.strictAntiOn_cos.lt_iff_gt ⟨hθ, by linarith only [hθ', Real.pi_pos]⟩
    ⟨sphericalArc_nonneg y p, sphericalArc_le_pi y p⟩

/-- The height speed in the cap flux follows from the geodesic reach (4.22) after projecting the
radius by sine. -/
theorem hasDerivAt_outgoing_shrinking_cap_height {C ε R₀ s J radius : ℝ}
    (hε : 0 < ε) (hR : 0 < R₀) (hs : 0 < s)
    (hρ : (radius - outgoingReach C ε R₀ s) / J ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    HasDerivAt (fun t ↦ √(1 - Real.sin ((radius - outgoingReach C ε R₀ t) / J) ^ 2))
      (outgoingReachSpeed C ε s * Real.sin ((radius - outgoingReach C ε R₀ s) / J) / J) s := by
  let ρ : ℝ → ℝ := fun t ↦ (radius - outgoingReach C ε R₀ t) / J
  have hd : HasDerivAt ρ (-outgoingReachSpeed C ε s / J) s :=
    (hasDerivAt_outgoing_shrinking_radius hε hR hs radius).div_const J
  have hc : HasDerivAt (fun t ↦ Real.cos (ρ t))
      (outgoingReachSpeed C ε s * Real.sin (ρ s) / J) s :=
    hd.cos.congr_deriv (by ring)
  change HasDerivAt (fun t ↦ √(1 - Real.sin (ρ t) ^ 2)) _ s
  apply hc.congr_of_eventuallyEq
  have hn : ∀ᶠ t in 𝓝 s, ρ t ∈ Ioo (0 : ℝ) (Real.pi / 2) :=
    hd.continuousAt (isOpen_Ioo.mem_nhds hρ)
  filter_upwards [hn] with t ht
  have hp : 0 < Real.cos (ρ t) :=
    Real.cos_pos_of_mem_Ioo ⟨(neg_neg_of_pos (half_pos Real.pi_pos)).trans ht.1, ht.2⟩
  rw [show 1 - Real.sin (ρ t) ^ 2 = Real.cos (ρ t) ^ 2 by
    linarith only [Real.sin_sq_add_cos_sq (ρ t)], Real.sqrt_sq hp.le]

end NLW
