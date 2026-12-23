module

public import NLW.Radial.JoinedPerturbationAssembly
public import NLW.Radial.HyperbolicWeightedRegularization
public import NLW.Radial.JetBox

import all NLW.Radial.Asymptotic
import NLW.Cauchy.CompactIntegral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Support margins for joined kernel regularization

The shell is extended to the upper overlap collar using the inverse radial
clock. Both averages can use a common width because the shell margins are
positive in the outer coordinate and the ball margin is positive in
hyperbolic distance.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

/-- The smooth compact profile used on squared hyperbolic distance and
on the rotation trace deficit. -/
noncomputable def joinedSquaredDistanceProfile (s : ℝ) : ℝ :=
  Real.smoothTransition (1 - s)

/-- Smoothness of the squared-distance profile is global. -/
theorem contDiff_joinedSquaredDistanceProfile :
    ContDiff ℝ ∞ joinedSquaredDistanceProfile :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

/-- The profile vanishes at and beyond unit squared distance. -/
theorem joinedSquaredDistanceProfile_eq_zero {s : ℝ} (hs : 1 ≤ s) :
    joinedSquaredDistanceProfile s = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs)

/-- The normalized hyperbolic kernel for the chosen profile has mass one
at every spatial center. -/
theorem integral_joinedSquaredDistanceKernel {τ : ℝ} (hτ : 0 < τ) (x : Space) :
    (∫ y, joinedHyperbolicKernel joinedSquaredDistanceProfile τ
      (joinedHyperbolicKernelMass joinedSquaredDistanceProfile τ) x y
      ∂hyperbolicChartVolume) = 1 := by
  have hmass := joinedHyperbolicKernelMass_pos contDiff_joinedSquaredDistanceProfile
    (fun s ↦ Real.smoothTransition.nonneg (1 - s))
    (fun _ hs ↦ joinedSquaredDistanceProfile_eq_zero hs)
    (by simp [joinedSquaredDistanceProfile]) hτ
  exact integral_joinedHyperbolicKernel_eq_one hmass.ne' x

private noncomputable def joinedLineBump (t : ℝ) : ℝ := joinedSquaredDistanceProfile (t ^ 2)

private theorem contDiff_joinedLineBump : ContDiff ℝ ∞ joinedLineBump :=
  contDiff_joinedSquaredDistanceProfile.comp (contDiff_id.pow 2)

private theorem support_joinedLineBump : Function.support joinedLineBump ⊆ Ioo (-1) 1 := by
  intro x hx
  apply abs_lt.mp
  by_contra! h
  apply hx
  exact joinedSquaredDistanceProfile_eq_zero (by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ zero_le_one h 2)

private theorem joinedLineBump_nonneg (t : ℝ) : 0 ≤ joinedLineBump t :=
  Real.smoothTransition.nonneg _

private theorem joinedLineBump_integral_pos : 0 < ∫ t, joinedLineBump t := by
  have hcompact : HasCompactSupport joinedLineBump := by
    exact isCompact_Icc.of_isClosed_subset isClosed_closure
      (closure_minimal (support_joinedLineBump.trans Ioo_subset_Icc_self) isClosed_Icc)
  refine integral_pos_of_integrable_nonneg_ne_zero contDiff_joinedLineBump.continuous
    (contDiff_joinedLineBump.continuous.integrable_of_hasCompactSupport hcompact)
    joinedLineBump_nonneg (x := 0) ?_
  have hz : joinedLineBump 0 = 1 := by
    simp [joinedLineBump, joinedSquaredDistanceProfile, Real.smoothTransition.one]
  rw [hz]
  exact one_ne_zero

/-- A smooth even probability profile for the radial and directional
averaging factors. -/
noncomputable def joinedSmoothAverageProfile : AcousticAverageProfile where
  toFun t := joinedLineBump t / ∫ u, joinedLineBump u
  contDiff := (contDiff_joinedLineBump.of_le (by simp)).div_const _
  support_subset := fun _ ht ↦ support_joinedLineBump (fun h ↦ ht (by dsimp only; rw [h, zero_div]))
  even := fun _ ↦ by simp only [joinedLineBump, neg_sq]
  nonneg := fun t ↦ div_nonneg (joinedLineBump_nonneg t) joinedLineBump_integral_pos.le
  integral_eq_one := by
    rw [integral_div, div_self joinedLineBump_integral_pos.ne']

/-- The averaging profile has derivatives of every order. -/
theorem contDiff_joinedSmoothAverageProfile :
    ContDiff ℝ ∞ joinedSmoothAverageProfile.toFun :=
  contDiff_joinedLineBump.div_const _

private theorem strictAnti_joined_radialKappa {α L : ℝ} (hα : 0 < α) (hL : 0 < L) :
    StrictAnti (radialKappa α L) := by
  intro a b hab
  unfold radialKappa
  exact div_lt_div_of_pos_right
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hab (by norm_num))) (mul_pos hα hL)

/-- Increasing the prescribed scaled coordinate decreases the recovered physical radius. -/
theorem radialXi_lt_of_kappa_lt {α L k₁ k₂ : ℝ} (hα : 0 < α) (hL : 0 < L)
    (h₁ : 0 < k₁) (h₁₂ : k₁ < k₂) : radialXi α L k₂ < radialXi α L k₁ := by
  apply (strictAnti_joined_radialKappa hα hL).lt_iff_gt.mp
  rw [radialKappa_radialXi hα hL h₁, radialKappa_radialXi hα hL (h₁.trans h₁₂)]
  exact h₁₂

/-- The inverse clock lies in the regular annulus when the scaled coordinate
is positive and below the value at the axis. -/
theorem radialXi_pos_of_mul_lt_one {α L κ : ℝ} (hα : 0 < α) (hL : 0 < L)
    (hκ : 0 < κ) (h : α * L * κ < 1) : 0 < radialXi α L κ := by
  have hp := mul_pos (mul_pos hα hL) hκ
  unfold radialXi
  exact div_pos (Real.log_pos ((lt_div_iff₀ hp).2 (by simpa only [one_mul] using h)))
    (by norm_num)

/-- The outer radial chart maps the extended physical annulus onto the closed
shell from the artificial floor through the upper overlap collar. -/
theorem image_joined_shell_extension {ε α L K floor : ℝ} (hε : 0 < ε) (hα : 0 < α)
    (hL : 0 < L) (hK : 1 / 2 ≤ K) (hl : 0 < floor) :
    radialOuterCoordinate ε α L id ''
        Icc (radialXi α L (14 * K / 10)) (radialXi α L floor) =
      Icc ((floor - 1) / ε) ((14 * K / 10 - 1) / ε) := by
  have hu : 0 < 14 * K / 10 := by linarith only [hK]
  have ha := (strictAnti_joined_radialKappa hα hL).antitone
  have hm : StrictMono (fun k : ℝ ↦ (k - 1) / ε) :=
    fun _ _ h ↦ div_lt_div_of_pos_right (sub_lt_sub_right h _) hε
  ext x
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    change (radialKappa α L ξ - 1) / ε ∈ _
    have h₁ := ha hξ.2
    have h₂ := ha hξ.1
    rw [radialKappa_radialXi hα hL hl] at h₁
    rw [radialKappa_radialXi hα hL hu] at h₂
    exact ⟨hm.monotone h₁, hm.monotone h₂⟩
  · intro hx
    let κ := 1 + ε * x
    have he : (κ - 1) / ε = x := by
      dsimp [κ]
      field_simp
      ring
    have h₁ : floor ≤ κ := hm.le_iff_le.mp (he ▸ hx.1)
    have h₂ : κ ≤ 14 * K / 10 := hm.le_iff_le.mp (he ▸ hx.2)
    refine ⟨radialXi α L κ, ⟨?_, ?_⟩, ?_⟩
    · apply (strictAnti_joined_radialKappa hα hL).le_iff_ge.mp
      rwa [radialKappa_radialXi hα hL (hl.trans_le h₁), radialKappa_radialXi hα hL hu]
    · apply (strictAnti_joined_radialKappa hα hL).le_iff_ge.mp
      rwa [radialKappa_radialXi hα hL hl, radialKappa_radialXi hα hL (hl.trans_le h₁)]
    · change (radialKappa α L (radialXi α L κ) - 1) / ε = x
      rwa [radialKappa_radialXi hα hL (hl.trans_le h₁)]

/-- On the extended shell the absolute outer radial Jacobian is bounded
above and below by the scaled endpoint values. -/
theorem abs_deriv_joined_shell_extension_bounds {ε α L K floor ξ : ℝ} (hε : 0 < ε)
    (hα : 0 < α) (hL : 0 < L) (hK : 1 / 2 ≤ K) (hl : 0 < floor)
    (hξ : ξ ∈ Icc (radialXi α L (14 * K / 10)) (radialXi α L floor)) :
    2 * floor / ε ≤ |deriv (radialOuterCoordinate ε α L id) ξ| ∧
      |deriv (radialOuterCoordinate ε α L id) ξ| ≤ 2 * (14 * K / 10) / ε := by
  have ha := (strictAnti_joined_radialKappa hα hL).antitone
  have h₁ := ha hξ.2
  have h₂ := ha hξ.1
  rw [radialKappa_radialXi hα hL hl] at h₁
  rw [radialKappa_radialXi hα hL (by linarith only [hK] : 0 < 14 * K / 10)] at h₂
  rw [(hasDerivAt_annularOuterCoordinate ε α L ξ).deriv, abs_neg,
    abs_of_nonneg (by have := radial_kappa_pos (ξ := ξ) hα hL; positivity)]
  exact ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by norm_num)) hε.le,
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by norm_num)) hε.le⟩

/-- The gap between the seam and the physical partition is positive in
hyperbolic radius. Any smaller distance and shell displacement can use the
same averaging width. -/
theorem exists_joined_kernel_width {ε α L K : ℝ} (hε : 0 < ε) (hα : 0 < α)
    (hL : 0 < L) (hK : 1 / 2 ≤ K) :
    ∃ τ : ℝ, 0 < τ ∧
      τ < radialXi α L K - radialXi α L (11 * K / 10) ∧
      ε * τ < 1 / 8 ∧ ε * τ < K / 10 := by
  have hgap : 0 < radialXi α L K - radialXi α L (11 * K / 10) :=
    sub_pos.mpr (radialXi_lt_of_kappa_lt hα hL (by linarith only [hK]) (by linarith only [hK]))
  let m := min (radialXi α L K - radialXi α L (11 * K / 10))
    (min ((1 / 8) / ε) ((K / 10) / ε))
  have hm : 0 < m := lt_min hgap (lt_min (by positivity)
    (div_pos (by linarith only [hK]) hε))
  have ht : m / 2 < m := by linarith only [hm]
  refine ⟨m / 2, by positivity, ?_, ?_, ?_⟩
  · exact ht.trans_le (min_le_left _ _)
  · rw [mul_comm]
    exact (lt_div_iff₀ hε).mp (ht.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  · rw [mul_comm]
    exact (lt_div_iff₀ hε).mp (ht.trans_le ((min_le_right _ _).trans (min_le_right _ _)))

/-- The complementary cutoff and shell cutoff partition a coefficient and
vanish at the two overlap thresholds. -/
theorem joined_kernel_coefficient_supports {K κ c : ℝ} (hK : 0 < K) :
    joinedShellErrorCutoff K κ * c + (1 - joinedShellErrorCutoff K κ) * c = c ∧
      (13 * K / 10 ≤ κ → joinedShellErrorCutoff K κ * c = 0) ∧
      (κ ≤ 11 * K / 10 → (1 - joinedShellErrorCutoff K κ) * c = 0) := by
  refine ⟨joined_error_partition K κ c, ?_, ?_⟩
  · intro h
    rw [joinedShellErrorCutoff_eq_zero hK h, zero_mul]
  · intro h
    rw [joinedShellErrorCutoff_eq_one hK h, sub_self, zero_mul]

/-- The width keeps a radial convolution of the shell coefficient away from
the floor and from the upper end of the extended chart. -/
theorem joined_shell_kernel_buffer {ε τ K x y floor low : ℝ} (hε : 0 < ε)
    (hleft : ε * τ < low - floor) (hright : ε * τ < K / 10)
    (hy : low ≤ 1 + ε * y) (hy' : 1 + ε * y ≤ 13 * K / 10)
    (hxy : |y - x| ≤ τ) :
    floor < 1 + ε * x ∧ 1 + ε * x < 14 * K / 10 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hxy
  have hl' := mul_le_mul_of_nonneg_left hl hε.le
  have hu' := mul_le_mul_of_nonneg_left hu hε.le
  constructor <;> linarith only [hy, hy', hl', hu', hleft, hright]

/-- The full-line radial kernel is smooth in its output and input
coordinates. -/
theorem contDiff_joinedRadialAverageKernel (k : AcousticAverageProfile)
    (hk : ContDiff ℝ ∞ k.toFun) (τ : ℝ) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ joinedRadialAverageKernel k τ q.1 q.2) :=
  (hk.comp ((contDiff_snd.sub contDiff_fst).div_const τ)).div_const τ

/-- Moving the exterior radial derivative onto the fixed-width kernel
preserves joint smoothness in its output and input coordinates. -/
theorem contDiff_deriv_joinedRadialAverageKernel (k : AcousticAverageProfile)
    (hk : ContDiff ℝ ∞ k.toFun) {τ : ℝ} (hτ : 0 < τ) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ deriv (fun t ↦ joinedRadialAverageKernel k τ t q.2) q.1) := by
  have hd : ContDiff ℝ ∞ (deriv k.toFun) := ContDiff.deriv' (by simpa using hk)
  have he (q : ℝ × ℝ) :
      deriv (fun t ↦ joinedRadialAverageKernel k τ t q.2) q.1 =
        -deriv k.toFun ((q.2 - q.1) / τ) / τ ^ 2 :=
    (hasDerivAt_joinedRadialAverageKernel k hτ q.1 q.2).deriv
  simp_rw [he]
  exact ((hd.comp ((contDiff_snd.sub contDiff_fst).div_const τ)).neg).div_const _

/-- The radial convolution and its exterior radial derivative vanish when
the output is outside the padded shell. -/
theorem joined_radial_kernels_eq_zero_outside_shell {ε τ K x y floor low : ℝ}
    (k : AcousticAverageProfile) (hε : 0 < ε) (hτ : 0 < τ)
    (hleft : ε * τ < low - floor) (hright : ε * τ < K / 10)
    (hy : low ≤ 1 + ε * y) (hy' : 1 + ε * y ≤ 13 * K / 10)
    (hx : 1 + ε * x ≤ floor ∨ 14 * K / 10 ≤ 1 + ε * x) :
    joinedRadialAverageKernel k τ x y = 0 ∧
      deriv (fun t ↦ joinedRadialAverageKernel k τ t y) x = 0 := by
  have hfar : τ < |y - x| := by
    by_contra! h
    obtain ⟨h₁, h₂⟩ := joined_shell_kernel_buffer hε hleft hright hy hy' h
    exact hx.elim h₁.not_ge h₂.not_ge
  have hzero (t : ℝ) (ht : τ < |y - t|) : joinedRadialAverageKernel k τ t y = 0 := by
    have hout : k.toFun ((y - t) / τ) = 0 := by
      by_contra hn
      have hs := k.support_subset hn
      have habs := abs_lt.mpr hs
      rw [abs_div, abs_of_pos hτ, div_lt_iff₀ hτ, one_mul] at habs
      exact ht.not_gt habs
    rw [joinedRadialAverageKernel, hout, zero_div]
  refine ⟨hzero x hfar, ?_⟩
  have hc : Continuous (fun t : ℝ ↦ |y - t|) := (continuous_const.sub continuous_id).abs
  have hn : ∀ᶠ t in nhds x, τ < |y - t| :=
    hc.continuousAt.eventually (lt_mem_nhds hfar)
  exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    (hn.mono fun t ht ↦ hzero t ht)).deriv

/-- The physical partition lies inward of the overlap threshold. Its distance
from every point outside the seam is at least the gap of the two radii. -/
theorem joined_hyperbolic_support_distance {α L K : ℝ} (hα : 0 < α) (hL : 0 < L)
    (hK : 0 < K) {x y : Space}
    (hy : (1 - joinedShellErrorCutoff K (radialKappa α L (hyperbolicChartDist y 0))) ≠ 0) :
    hyperbolicChartDist x 0 - radialXi α L (11 * K / 10) ≤ hyperbolicChartDist x y := by
  have hk : 11 * K / 10 < radialKappa α L (hyperbolicChartDist y 0) := by
    by_contra! h
    exact hy (by rw [joinedShellErrorCutoff_eq_one hK h, sub_self])
  have hr := (strictAnti_joined_radialKappa hα hL).lt_iff_gt.mp
    (show radialKappa α L (radialXi α L (11 * K / 10)) <
        radialKappa α L (hyperbolicChartDist y 0) by
      rwa [radialKappa_radialXi hα hL (by positivity)])
  linarith only [hr, hyperbolicChartDist_triangle x y 0]

/-- The physical average of the partitioned coefficient is zero on the
exterior of the native ball. This proves the pointwise kernel identity used
when extending the physical term by zero. -/
theorem joined_hyperbolic_partition_kernel_eq_zero {α L K τ : ℝ}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hτ : 0 < τ)
    {φ : ℝ → ℝ} (hφ : ∀ s ≥ 1, φ s = 0) (mass : ℝ)
    {x : Space} (hx : radialXi α L (11 * K / 10) + τ ≤ hyperbolicChartDist x 0) (y : Space) :
    joinedHyperbolicKernel φ τ mass x y *
      (1 - joinedShellErrorCutoff K (radialKappa α L (hyperbolicChartDist y 0))) = 0 := by
  let a : Space → ℝ := fun t ↦
    if radialXi α L (11 * K / 10) + τ ≤ hyperbolicChartDist t 0 then 1 else 0
  let b : Space → ℝ := fun t ↦
    1 - joinedShellErrorCutoff K (radialKappa α L (hyperbolicChartDist t 0))
  have hgap : ∀ u ∈ Function.support a, ∀ v ∈ Function.support b,
      τ ≤ hyperbolicChartDist u v := by
    intro u hu v hv
    have hu' : radialXi α L (11 * K / 10) + τ ≤ hyperbolicChartDist u 0 := by
      by_contra! h
      exact hu (ite_eq_right h.not_ge)
    exact (show τ ≤ hyperbolicChartDist u 0 - radialXi α L (11 * K / 10) by
      linarith only [hu']).trans (joined_hyperbolic_support_distance hα hL hK (x := u) hv)
  simpa only [a, b, ite_eq_left hx, one_mul] using
    mul_joinedHyperbolicKernel_mul_eq_zero_of_support_gap hφ hτ mass hgap x y

section PhysicalAverage

variable {p : ℝ} [Fact (0 < p)]

/-- The angular factor of the physical kernel with the radial displacement
integrated out. The coefficient may be merely continuous. -/
noncomputable def joinedPhysicalAngularWeight
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (τ η : ℝ)
    (f : (AddCircle p × AddCircle p) → Space → ℝ) (θ : AddCircle p × AddCircle p)
    (y : Space) : ℝ :=
  ∫ a, f (θ + a) y ∂joinedHyperbolicAngleMeasure p k v w τ η

/-- The angular weight depends continuously on the angle and the spatial
integration point. -/
theorem continuous_joinedPhysicalAngularWeight
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (τ η : ℝ)
    {f : (AddCircle p × AddCircle p) → Space → ℝ} (hf : Continuous (uncurry f)) :
    Continuous (uncurry (joinedPhysicalAngularWeight k v w τ η f)) := by
  let _ := isProbabilityMeasure_joinedHyperbolicAngleMeasure p k v w τ η
  exact continuous_compact_integral
    (hf.comp (((continuous_fst.comp continuous_fst).add continuous_snd).prodMk
      (continuous_snd.comp continuous_fst)))

/-- Restriction to a compact spatial chart gives the actual periodized
physical average with the Cartesian kernel and its angular weight. -/
theorem joinedHyperbolicTorusAverage_eq_compact_chart
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure Y) (chart : C(Y, Space))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (τ mass : ℝ) (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {f : (AddCircle p × AddCircle p) → Space → ℝ} (hf : Continuous (uncurry f))
    (θ : AddCircle p × AddCircle p) (x : Space) :
    joinedHyperbolicTorusAverage (ν.map chart) φ τ mass k v w η f θ x =
      ∫ y, joinedHyperbolicKernel φ τ mass x (chart y) *
        joinedPhysicalAngularWeight k v w τ η f θ (chart y) ∂ν := by
  rw [joinedHyperbolicTorusAverage_eq_integral_periodicKernel _ _ _ _ _ _ _ _ hf]
  have he (y : Space) :
      (∫ d, f (θ + d.2) y ∂acousticPeriodicKernel p k v w τ η) =
        joinedPhysicalAngularWeight k v w τ η f θ y := by
    have hc : Continuous (fun a ↦ f (θ + a) y) :=
      hf.comp ((continuous_const.add continuous_id).prodMk continuous_const)
    unfold joinedPhysicalAngularWeight joinedHyperbolicAngleMeasure
    exact (integral_map measurable_snd.aemeasurable hc.aestronglyMeasurable).symm
  simp_rw [he]
  have hw : Continuous (joinedPhysicalAngularWeight k v w τ η f θ) :=
    (continuous_joinedPhysicalAngularWeight k v w τ η hf).comp
    (continuous_const.prodMk continuous_id)
  have hK : Continuous (fun y ↦ joinedHyperbolicKernel φ τ mass x y) :=
    (hφ.comp ((contDiff_joinedHyperbolicSqDistance.continuous.comp
      (continuous_const.prodMk continuous_id)).div_const _)).div_const _
  exact integral_map chart.continuous.measurable.aemeasurable (hK.mul hw).aestronglyMeasurable

/-- At fixed angle the physical average smooths in regular Cartesian
coordinates on the entire hyperboloid chart, including the axis. -/
theorem contDiff_joinedHyperbolicTorusAverage_spatial
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν] (chart : C(Y, Space))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (τ mass : ℝ)
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {f : (AddCircle p × AddCircle p) → Space → ℝ} (hf : Continuous (uncurry f))
    (θ : AddCircle p × AddCircle p) :
    ContDiff ℝ ∞ (joinedHyperbolicTorusAverage (ν.map chart) φ τ mass k v w η f θ) := by
  let a : C(Y, ℝ) :=
    ⟨fun y ↦ joinedPhysicalAngularWeight k v w τ η f θ (chart y),
      (continuous_joinedPhysicalAngularWeight k v w τ η hf).comp
        (continuous_const.prodMk chart.continuous)⟩
  change ContDiff ℝ ∞ (fun x ↦
    joinedHyperbolicTorusAverage (ν.map chart) φ τ mass k v w η f θ x)
  simp_rw [joinedHyperbolicTorusAverage_eq_compact_chart ν chart hφ.continuous τ mass k v w η hf]
  exact contDiff_joinedExteriorIntegral ν chart a (contDiff_joinedHyperbolicKernel hφ τ mass)

omit [Fact (0 < p)] in
/-- The physical average with the complementary cutoff vanishes exterior
to the seam, so the zero extension there agrees with the actual average. -/
theorem joinedHyperbolicTorusAverage_partition_eq_zero {α L K τ : ℝ}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hτ : 0 < τ)
    (ν : Measure Space) {φ : ℝ → ℝ} (hφ : ∀ s ≥ 1, φ s = 0) (mass : ℝ)
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {f : (AddCircle p × AddCircle p) → Space → ℝ} (hf : Continuous (uncurry f))
    (θ : AddCircle p × AddCircle p) {x : Space}
    (hx : radialXi α L (11 * K / 10) + τ ≤ hyperbolicChartDist x 0) :
    joinedHyperbolicTorusAverage ν φ τ mass k v w η
      (fun a y ↦ (1 - joinedShellErrorCutoff K (radialKappa α L (hyperbolicChartDist y 0))) *
        f a y) θ x = 0 := by
  have hr : Continuous (fun y : Space ↦ hyperbolicChartDist y 0) := by
    have he (y : Space) : hyperbolicChartDist y 0 = Real.arsinh ‖y‖ := by
      simp [hyperbolicChartDist, joinedHyperboloidBoost]
    simp_rw [he]
    exact (Real.contDiff_arsinh (n := ∞)).continuous.comp continuous_norm
  have hc : Continuous (radialKappa α L) := by
    unfold radialKappa
    fun_prop
  have hg : Continuous (uncurry (fun a y ↦
      (1 - joinedShellErrorCutoff K (radialKappa α L (hyperbolicChartDist y 0))) * f a y)) :=
    (continuous_const.sub ((contDiff_joinedShellErrorCutoff K).continuous.comp
      (hc.comp (hr.comp continuous_snd)))).mul hf
  rw [joinedHyperbolicTorusAverage_eq_integral_periodicKernel _ _ _ _ _ _ _ _ hg]
  simp_rw [integral_const_mul, ← mul_assoc,
    joined_hyperbolic_partition_kernel_eq_zero hα hL hK hτ hφ mass hx,
    zero_mul, integral_zero]

end PhysicalAverage

section Translation

variable {A D V Y : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [ProperSpace A] [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Moving a compact translation profile from the input function onto the
kernel smooths jointly in the lifted translation and the output chart.
Only continuity of the input on the integration chart is required. -/
theorem contDiff_joined_translated_kernel_integral
    (μ : Measure A) [Measure.IsAddLeftInvariant μ] [IsLocallyFiniteMeasure μ]
    (ν : Measure Y) [IsFiniteMeasure ν] (chart : C(Y, V))
    {b : A → ℝ} (hb : ContDiff ℝ ∞ b) {R : ℝ}
    (hR : ∀ u, R < ‖u‖ → b u = 0)
    {kernel : D × V → ℝ} (hk : ContDiff ℝ ∞ kernel)
    {f : A × Y → ℝ} (hf : Continuous f) :
    ContDiff ℝ ∞ (fun z : D × A ↦ ∫ u, b u *
      (∫ y, kernel (z.1, chart y) * f (z.2 + u, y) ∂ν) ∂μ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  let S := Metric.closedBall (0 : A) (‖z.2‖ + 1 + R)
  have hS : IsCompact S := isCompact_closedBall _ _
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let μS := Measure.comap (Subtype.val : S → A) μ
  let : IsFiniteMeasure μS := ⟨by
    change (Measure.comap (Subtype.val : S → A) μ) univ < ⊤
    rw [(MeasurableEmbedding.subtypeVal hS.measurableSet).comap_apply,
      image_univ, Subtype.range_coe]
    exact hS.measure_lt_top⟩
  let F := fun (q : D × A) (u : A) (y : Y) ↦
    b (u - q.2) * kernel (q.1, chart y) * f (u, y)
  let c := fun q : S × Y ↦ ((q.1.1, chart q.2), f (q.1.1, q.2))
  have hc : Continuous c := by
    unfold c
    fun_prop
  have hsm : ContDiff ℝ ∞ (fun q : D × A ↦ ∫ v : S × Y, F q v.1 v.2 ∂μS.prod ν) := by
    let G := fun (q : D × A) (v : (A × V) × ℝ) ↦
      b (v.1.1 - q.2) * kernel (q.1, v.1.2) * v.2
    have hG : ContDiff ℝ ∞ (uncurry G) := by
      unfold G uncurry
      exact ((hb.comp ((contDiff_fst.comp (contDiff_fst.comp contDiff_snd)).sub
        (contDiff_snd.comp contDiff_fst))).mul (hk.comp
          ((contDiff_fst.comp contDiff_fst).prodMk
            (contDiff_snd.comp (contDiff_fst.comp contDiff_snd))))).mul
              (contDiff_snd.comp contDiff_snd)
    exact contDiff_compact_integral_image (μ := μS.prod ν) hc hG
  refine hsm.contDiffAt.congr_of_eventuallyEq ?_
  have hn : ∀ᶠ q : D × A in nhds z, ‖q.2‖ < ‖z.2‖ + 1 :=
    (continuous_norm.comp continuous_snd).continuousAt.eventually
      (gt_mem_nhds (lt_add_of_pos_right ‖z.2‖ zero_lt_one))
  filter_upwards [hn] with q hq
  have hF : Continuous (uncurry (F q)) := by
    unfold F uncurry
    fun_prop
  have hi : Integrable (fun v : S × Y ↦ F q v.1 v.2) (μS.prod ν) :=
    (hF.comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hi]
  simp_rw [F, mul_assoc, integral_const_mul]
  rw [show μS = Measure.comap (Subtype.val : S → A) μ from rfl,
    integral_subtype_comap hS.measurableSet (fun u ↦ b (u - q.2) *
      ∫ y, kernel (q.1, chart y) * f (u, y) ∂ν)]
  have he := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := μ) MeasurableSet.univ
    (subset_univ S) (f := fun u ↦ b (u - q.2) *
      ∫ y, kernel (q.1, chart y) * f (u, y) ∂ν) ?_
  · rw [← he, setIntegral_univ]
    have ht := integral_add_left_eq_self (μ := μ) (fun u ↦ b (u - q.2) *
      ∫ y, kernel (q.1, chart y) * f (u, y) ∂ν) q.2
    simpa only [add_sub_cancel_left] using ht
  · intro u hu
    have hu' : ‖z.2‖ + 1 + R < ‖u‖ := by
      simpa only [S, Metric.mem_closedBall, dist_zero_right, not_le] using hu.2
    have ht : ‖u‖ ≤ ‖u - q.2‖ + ‖q.2‖ := by
      simpa only [sub_add_cancel] using norm_add_le (u - q.2) q.2
    rw [hR (u - q.2) (by linarith only [hu', ht, hq]), zero_mul]

end Translation

section PhysicalLift

private theorem joined_acoustic_step_continuous (p : ℝ) (v w : ℝ × ℝ) (τ η : ℝ) :
    Continuous (acousticAverageStep p v w τ η) := by
  have hm := AddCircle.continuous_mk' p
  unfold acousticAverageStep acousticAngleStep
  exact (continuous_const.mul continuous_fst).prodMk
    (((hm.comp (((continuous_const.mul (continuous_fst.comp continuous_snd)).mul continuous_const))).prodMk
      (hm.comp (((continuous_const.mul (continuous_fst.comp continuous_snd)).mul continuous_const)))).add
      ((hm.comp (((continuous_const.mul (continuous_snd.comp continuous_snd)).mul continuous_const))).prodMk
        (hm.comp (((continuous_const.mul (continuous_snd.comp continuous_snd)).mul continuous_const)))))

private theorem joined_acoustic_step_angles_add (p : ℝ) (v w : ℝ × ℝ)
    (τ η : ℝ) (a b : AcousticAverageCoordinates) :
    (acousticAverageStep p v w τ η (a + b)).2 =
      (acousticAverageStep p v w τ η a).2 + (acousticAverageStep p v w τ η b).2 := by
  apply Prod.ext <;>
    simp only [acousticAverageStep, acousticAngleStep, Prod.fst_add, Prod.snd_add,
      ← AddCircle.coe_add] <;> congr 1 <;> ring

private theorem joined_acoustic_step_add (p : ℝ) (v w : ℝ × ℝ)
    (τ η : ℝ) (a b : AcousticAverageCoordinates) :
    acousticAverageStep p v w τ η (a + b) =
      acousticAverageStep p v w τ η a + acousticAverageStep p v w τ η b := by
  exact Prod.ext (by simp only [acousticAverageStep, Prod.fst_add, mul_add])
    (joined_acoustic_step_angles_add p v w τ η a b)

/-- Exterior or interior kernel in the rescaled real translation coordinates.
The parameter measure in these coordinates has no extra radial or angular
scaling factor. -/
@[expose] noncomputable def joinedDirectionalLiftKernel {D V : Type*}
    (k : AcousticAverageProfile) (W : D × V → ℝ)
    (z : (D × AcousticAverageCoordinates) × (V × AcousticAverageCoordinates)) : ℝ :=
  let u := z.2.2 - z.1.2
  k.toFun u.1 * (k.toFun u.2.1 * k.toFun u.2.2) * W (z.1.1, z.2.1)

/-- The translated kernel is smooth in both lifted chart variables. -/
theorem contDiff_joinedDirectionalLiftKernel {D V : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (k : AcousticAverageProfile) (hk : ContDiff ℝ ∞ k.toFun)
    {W : D × V → ℝ} (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (joinedDirectionalLiftKernel k W) := by
  let u := fun z : (D × AcousticAverageCoordinates) × (V × AcousticAverageCoordinates) ↦
    z.2.2 - z.1.2
  have hu : ContDiff ℝ ∞ u := (contDiff_snd.comp contDiff_snd).sub
    (contDiff_snd.comp contDiff_fst)
  exact (((hk.comp (contDiff_fst.comp hu)).mul
    ((hk.comp (contDiff_fst.comp (contDiff_snd.comp hu))).mul
      (hk.comp (contDiff_snd.comp (contDiff_snd.comp hu))))).mul
        (hW.comp ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd))))

/-- The kernel restricted to lifted integration charts is a continuous
kernel of the type used by `JoinedSandwichData`. -/
@[expose] noncomputable def joinedDirectionalChartKernel {Z X D V : Type*}
    [TopologicalSpace Z] [TopologicalSpace X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (j : C(Z, D × AcousticAverageCoordinates)) (i : C(X, V × AcousticAverageCoordinates))
    (k : AcousticAverageProfile) (W : C(D × V, ℝ)) : C(Z × X, ℝ) := by
  let u := fun q : Z × X ↦ (i q.2).2 - (j q.1).2
  have hu : Continuous u := (continuous_snd.comp (i.continuous.comp continuous_snd)).sub
    (continuous_snd.comp (j.continuous.comp continuous_fst))
  have hk := k.contDiff.continuous
  exact ⟨fun q ↦ joinedDirectionalLiftKernel k W (j q.1, i q.2),
    ((hk.comp (continuous_fst.comp hu)).mul
      ((hk.comp (continuous_fst.comp (continuous_snd.comp hu))).mul
        (hk.comp (continuous_snd.comp (continuous_snd.comp hu))))).mul
          (W.continuous.comp ((continuous_fst.comp (j.continuous.comp continuous_fst)).prodMk
            (continuous_fst.comp (i.continuous.comp continuous_snd))))⟩

/-- Evaluating the lifted chart kernel recovers the product profile and the
geometric kernel at the chart points. -/
theorem joinedDirectionalChartKernel_apply {Z X D V : Type*}
    [TopologicalSpace Z] [TopologicalSpace X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (j : C(Z, D × AcousticAverageCoordinates)) (i : C(X, V × AcousticAverageCoordinates))
    (k : AcousticAverageProfile) (W : C(D × V, ℝ)) (q : Z × X) :
    joinedDirectionalChartKernel j i k W q = joinedDirectionalLiftKernel k W (j q.1, i q.2) := rfl

/-- A compact chart kernel combined with the periodized directional
average is smooth in the ambient output and in the lifted directional
coordinates. The field itself need only be continuous. -/
theorem contDiff_joined_directional_kernel_lift {p : ℝ}
    {D V Y : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν] (chart : C(Y, V))
    {W : D × V → ℝ} (hW : ContDiff ℝ ∞ W) {τ η : ℝ}
    (k : AcousticAverageProfile) (hk : ContDiff ℝ ∞ k.toFun) (v w : ℝ × ℝ)
    {f : AcousticCylinder p → Y → ℝ} (hf : Continuous (uncurry f)) :
    ContDiff ℝ ∞ (fun z : D × AcousticAverageCoordinates ↦
      ∫ y, W (z.1, chart y) * acousticDirectionalAverage k v w τ η
        (fun a ↦ f a y) (acousticAverageStep p v w τ η z.2) ∂ν) := by
  let s := Icc (-1 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  let b := fun u : AcousticAverageCoordinates ↦ k.toFun u.1 * (k.toFun u.2.1 * k.toFun u.2.2)
  let F := fun a : AcousticAverageCoordinates × Y ↦
    f (acousticAverageStep p v w τ η a.1) a.2
  have hs : IsCompact s := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hμ : acousticAverageBox = (volume : Measure AcousticAverageCoordinates).restrict s := by
    simp only [acousticAverageBox, s, Measure.prod_restrict, Measure.volume_eq_prod]
  have hb : ContDiff ℝ ∞ b :=
    (hk.comp contDiff_fst).mul ((hk.comp (contDiff_fst.comp contDiff_snd)).mul
      (hk.comp (contDiff_snd.comp contDiff_snd)))
  have hsupp : Function.support b ⊆ s := by
    intro u hu
    have h₁ : k.toFun u.1 ≠ 0 := fun h ↦ hu (by simp only [b, h, zero_mul])
    have h₂ : k.toFun u.2.1 ≠ 0 := fun h ↦ hu (by simp only [b, h, zero_mul, mul_zero])
    have h₃ : k.toFun u.2.2 ≠ 0 := fun h ↦ hu (by simp only [b, h, mul_zero])
    exact ⟨Ioo_subset_Icc_self (k.support_subset h₁),
      Ioo_subset_Icc_self (k.support_subset h₂), Ioo_subset_Icc_self (k.support_subset h₃)⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : AcousticAverageCoordinates)).mp hs.isBounded
  have hb₀ (u : AcousticAverageCoordinates) (hu : R < ‖u‖) : b u = 0 := by
    by_contra h
    have hh := hR (hsupp h)
    exact hu.not_ge (by simpa only [Metric.mem_closedBall, dist_zero_right] using hh)
  have hF : Continuous F :=
    hf.comp (((joined_acoustic_step_continuous p v w τ η).comp continuous_fst).prodMk continuous_snd)
  let _ : (volume : Measure AcousticAverageCoordinates).IsAddLeftInvariant := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
    infer_instance
  have hsm := contDiff_joined_translated_kernel_integral volume ν chart hb hb₀ hW hF
  have he (z : D × AcousticAverageCoordinates) :
      (∫ y, W (z.1, chart y) * acousticDirectionalAverage k v w τ η
          (fun a ↦ f a y) (acousticAverageStep p v w τ η z.2) ∂ν) =
        ∫ u, b u * (∫ y, W (z.1, chart y) * F (z.2 + u, y) ∂ν) := by
    let P := fun (u : AcousticAverageCoordinates) (y : Y) ↦
      b u * (W (z.1, chart y) * F (z.2 + u, y))
    have hp : Continuous (uncurry P) := by
      unfold P uncurry
      exact (hb.continuous.comp continuous_fst).mul
        ((hW.continuous.comp (continuous_const.prodMk (chart.continuous.comp continuous_snd))).mul
          (hF.comp ((continuous_const.add continuous_fst).prodMk continuous_snd)))
    have hi : Integrable (uncurry P) (acousticAverageBox.prod ν) := by
      rw [hμ, ← Measure.restrict_univ (μ := ν), Measure.prod_restrict]
      exact hp.continuousOn.integrableOn_compact (hs.prod isCompact_univ)
    calc
      _ = ∫ y, ∫ u, P u y ∂acousticAverageBox ∂ν := by
        apply integral_congr_ae
        refine Eventually.of_forall fun y ↦ ?_
        unfold acousticDirectionalAverage
        dsimp only
        rw [← integral_const_mul]
        apply integral_congr_ae
        refine Eventually.of_forall fun u ↦ ?_
        simp only [P, b, F, joined_acoustic_step_add]
        ring
      _ = ∫ u, ∫ y, P u y ∂ν ∂acousticAverageBox := (integral_integral_swap hi).symm
      _ = _ := by
        simp_rw [P, integral_const_mul]
        rw [hμ, ← setIntegral_univ (μ := volume)]
        symm
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ s) ?_
        intro u hu
        have hz : b u = 0 := by
          by_contra h
          exact hu.2 (hsupp h)
        rw [hz, zero_mul]
  simpa only [he] using hsm

/-- The actual physical averaging operator smooths jointly in the regular
Cartesian spatial variable and the two lifted directional angles. -/
theorem contDiff_joinedHyperbolicTorusAverage_directional_lift {p : ℝ} [Fact (0 < p)]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν] (chart : C(Y, Space))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (τ mass : ℝ)
    (k : AcousticAverageProfile) (hk : ContDiff ℝ ∞ k.toFun)
    (v w : ℝ × ℝ) (η : ℝ)
    {f : (AddCircle p × AddCircle p) → Space → ℝ} (hf : Continuous (uncurry f)) :
    ContDiff ℝ ∞ (fun z : Space × AcousticAverageCoordinates ↦
      joinedHyperbolicTorusAverage (ν.map chart) φ τ mass k v w η
        f (acousticAverageStep p v w τ η z.2).2 z.1) := by
  have hW := contDiff_joinedHyperbolicKernel hφ τ mass
  have hF : Continuous (uncurry (fun (a : AcousticCylinder p) (y : Y) ↦ f a.2 (chart y))) :=
    hf.comp ((continuous_snd.comp continuous_fst).prodMk (chart.continuous.comp continuous_snd))
  have hs := contDiff_joined_directional_kernel_lift (τ := τ) (η := η) ν chart hW k hk v w hF
  have hEq (z : Space × AcousticAverageCoordinates) :
      joinedHyperbolicTorusAverage (ν.map chart) φ τ mass k v w η
          f (acousticAverageStep p v w τ η z.2).2 z.1 =
        ∫ y, joinedHyperbolicKernel φ τ mass z.1 (chart y) *
          acousticDirectionalAverage k v w τ η (fun a ↦ f a.2 (chart y))
            (acousticAverageStep p v w τ η z.2) ∂ν := by
    rw [joinedHyperbolicTorusAverage_eq_compact_chart ν chart hφ.continuous τ mass k v w η hf]
    apply integral_congr_ae
    refine Eventually.of_forall fun y ↦ congrArg (fun t ↦ joinedHyperbolicKernel φ τ mass z.1 (chart y) * t) ?_
    have hc : Continuous (fun a : AcousticCylinder p ↦ f a.2 (chart y)) :=
      hf.comp (continuous_snd.prodMk continuous_const)
    rw [acoustic_directional_average_eq_integral_periodicKernel k v w τ η hc]
    unfold joinedPhysicalAngularWeight joinedHyperbolicAngleMeasure
    have ha : Continuous (fun a ↦ f ((acousticAverageStep p v w τ η z.2).2 + a) (chart y)) :=
      hf.comp ((continuous_const.add continuous_id).prodMk continuous_const)
    exact integral_map measurable_snd.aemeasurable ha.aestronglyMeasurable
  simp_rw [hEq]
  exact hs

/-- Real coordinates of a cylinder translation in the rescaled averaging
directions. The two angular directions must be independent for this to
invert the translation lift. -/
@[expose] noncomputable def joinedDirectionParameters (v w : ℝ × ℝ) (τ η : ℝ)
    (q : ℝ × (ℝ × ℝ)) : AcousticAverageCoordinates :=
  (q.1 / τ,
    (q.2.1 * w.2 - q.2.2 * w.1) / (τ * (v.1 * w.2 - v.2 * w.1)),
    (v.1 * q.2.2 - v.2 * q.2.1) / (τ * η * (v.1 * w.2 - v.2 * w.1)))

/-- Passage from the usual real lift to the directional coordinates is a
smooth linear change. -/
theorem contDiff_joinedDirectionParameters (v w : ℝ × ℝ) (τ η : ℝ) :
    ContDiff ℝ ∞ (joinedDirectionParameters v w τ η) := by
  unfold joinedDirectionParameters
  let a : ℝ × (ℝ × ℝ) → ℝ := fun z ↦ z.2.1
  let b : ℝ × (ℝ × ℝ) → ℝ := fun z ↦ z.2.2
  have ha : ContDiff ℝ ∞ a := contDiff_fst.comp contDiff_snd
  have hb : ContDiff ℝ ∞ b := contDiff_snd.comp contDiff_snd
  exact (contDiff_fst.div_const _).prodMk
    (((ha.mul contDiff_const).sub (hb.mul contDiff_const)).div_const _ |>.prodMk
      (((contDiff_const.mul hb).sub (contDiff_const.mul ha)).div_const _))

/-- For independent directions and nonzero widths the real directional
parameters give precisely the native radial and torus displacement. -/
theorem acousticAverageStep_joinedDirectionParameters (p : ℝ) (v w : ℝ × ℝ) {τ η : ℝ}
    (hτ : τ ≠ 0) (hη : η ≠ 0) (hdet : v.1 * w.2 - v.2 * w.1 ≠ 0)
    (q : ℝ × (ℝ × ℝ)) :
    acousticAverageStep p v w τ η (joinedDirectionParameters v w τ η q) =
      (q.1, (↑q.2.1, ↑q.2.2)) := by
  apply Prod.ext
  · change τ * (q.1 / τ) = q.1
    field_simp
  · let Δ := v.1 * w.2 - v.2 * w.1
    have hΔ : Δ ≠ 0 := hdet
    apply Prod.ext <;>
      simp only [acousticAverageStep, acousticAngleStep, joinedDirectionParameters,
        Prod.fst_add, Prod.snd_add, ← AddCircle.coe_add] <;>
      congr 1 <;> rw [show v.1 * w.2 - v.2 * w.1 = Δ from rfl] <;>
      field_simp [hτ, hη, hΔ] <;> dsimp only [Δ] <;> ring

/-- The actual physical average is smooth on the ordinary real angular
lift, jointly with the Cartesian chart through the axis. -/
theorem contDiff_joinedHyperbolicTorusAverage_native_lift {p : ℝ} [Fact (0 < p)]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν] (chart : C(Y, Space))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {τ : ℝ} (hτ : τ ≠ 0) (mass : ℝ)
    (k : AcousticAverageProfile) (hk : ContDiff ℝ ∞ k.toFun)
    (v w : ℝ × ℝ) {η : ℝ} (hη : η ≠ 0) (hdet : v.1 * w.2 - v.2 * w.1 ≠ 0)
    {f : (AddCircle p × AddCircle p) → Space → ℝ} (hf : Continuous (uncurry f)) :
    ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × Space ↦
      joinedHyperbolicTorusAverage (ν.map chart) φ τ mass k v w η
        f (↑z.1.1, ↑z.1.2) z.2) := by
  have hs := contDiff_joinedHyperbolicTorusAverage_directional_lift
    ν chart hφ τ mass k hk v w η hf
  have hchange : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × Space ↦
      (z.2, joinedDirectionParameters v w τ η (0, z.1))) :=
    contDiff_snd.prodMk ((contDiff_joinedDirectionParameters v w τ η).comp
      (contDiff_const.prodMk contDiff_fst))
  simpa only [Function.comp_def, acousticAverageStep_joinedDirectionParameters p v w hτ hη hdet]
    using hs.comp hchange

end PhysicalLift

section ShellAverage

variable {G Y : Type*} [Group G] [MeasurableSpace G] [TopologicalSpace Y] [MulAction G Y]

/-- The vanishing of the shell average beyond either radial margin uses
the full directional and rotation average, with no restriction on the
angular shifts. -/
theorem joinedShellRotationAverage_eq_zero_outside_shell {p ε τ K floor low : ℝ}
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    (hε : 0 < ε) (hτ : 0 < τ) (hl : ε * τ < low - floor) (hu : ε * τ < K / 10)
    (haar : Measure G) (density : G → ℝ)
    {f : AcousticCylinder p → Y → ℝ} (hf : Continuous (uncurry f))
    (hs : ∀ z y, (1 + ε * z.1 ∉ Icc low (13 * K / 10)) → f z y = 0)
    (z : AcousticCylinder p) (y : Y)
    (hz : 1 + ε * z.1 ≤ floor ∨ 14 * K / 10 ≤ 1 + ε * z.1) :
    joinedShellRotationAverage k v w τ η haar density f z y = 0 := by
  have hev (g : G) :
      acousticDirectionalAverage k v w τ η (fun t ↦ f t (g • y)) z = 0 := by
    have hc : Continuous (fun t ↦ f t (g • y)) :=
      hf.comp (continuous_id.prodMk continuous_const)
    rw [acoustic_directional_average_eq_radial_angular k v w τ η hc z]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (-1 : ℝ)) (b := 1))]
      with r hr
    have he : |z.1 + τ * r - z.1| ≤ τ := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hτ]
      exact mul_le_of_le_one_right hτ.le (abs_le.mpr hr)
    have hn : 1 + ε * (z.1 + τ * r) ∉ Icc low (13 * K / 10) := by
      intro h
      obtain ⟨h₁, h₂⟩ := joined_shell_kernel_buffer hε hl hu h.1 h.2 he
      exact hz.elim h₁.not_ge h₂.not_ge
    have hp (st : ℝ × ℝ) : f (z.1 + τ * r,
        z.2 + (acousticAngleStep p v (τ * st.1) + acousticAngleStep p w (τ * η * st.2)))
          (g • y) = 0 := hs _ _ hn
    simp only [hp, mul_zero, integral_zero]
  have hform := joinedShellRotationAverage_eq_integral_periodicKernel k v w τ η haar density hf z y
  rw [hform]
  have hz' (g : G) : (∫ d, f (z + d) (g • y) ∂acousticPeriodicKernel p k v w τ η) = 0 :=
    (acoustic_directional_average_eq_integral_periodicKernel k v w τ η
      (hf.comp (continuous_id.prodMk continuous_const)) z).symm.trans (hev g)
  simp only [hz', mul_zero, integral_zero]

/-- For the paper shell partition, the original error vanishes below one quarter. A width with
scaled displacement less than one eighth keeps its average inside the padded collar without
requiring a stronger support hypothesis on the error coefficient. -/
theorem joinedShellRotationAverage_partition_eq_zero {p ε τ K : ℝ}
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    (hε : 0 < ε) (hτ : 0 < τ) (hK : 0 < K)
    (hl : ε * τ < 1 / 8) (hu : ε * τ < K / 10)
    (haar : Measure G) (density : G → ℝ)
    {f : AcousticCylinder p → Y → ℝ} (hf : Continuous (uncurry f))
    (hs : ∀ z y, 1 + ε * z.1 < 1 / 4 → f z y = 0)
    (z : AcousticCylinder p) (y : Y)
    (hz : 1 + ε * z.1 ≤ 1 / 8 ∨ 14 * K / 10 ≤ 1 + ε * z.1) :
    joinedShellRotationAverage k v w τ η haar density
      (fun q u ↦ joinedShellErrorCutoff K (1 + ε * q.1) * f q u) z y = 0 := by
  have hc : Continuous (uncurry (fun (q : AcousticCylinder p) (u : Y) ↦
      joinedShellErrorCutoff K (1 + ε * q.1) * f q u)) :=
    ((contDiff_joinedShellErrorCutoff K).continuous.comp
      (continuous_const.add (continuous_const.mul (continuous_fst.comp continuous_fst)))).mul hf
  apply joinedShellRotationAverage_eq_zero_outside_shell (low := 1 / 4) k v w η
    hε hτ (by linarith only [hl]) hu haar density hc _ z y hz
  intro q u hq
  by_cases hlow : 1 + ε * q.1 < 1 / 4
  · rw [hs q u hlow, mul_zero]
  · have hhigh : 13 * K / 10 ≤ 1 + ε * q.1 := by
      by_contra! h
      exact hq ⟨le_of_not_gt hlow, h.le⟩
    rw [joinedShellErrorCutoff_eq_zero hK hhigh, zero_mul]

/-- The radial leg of the periodized directional average is the full-line
kernel in the input coordinate, with the signed exterior derivative given
by `hasDerivAt_joinedRadialAverageKernel`. -/
theorem acoustic_directional_average_eq_joinedRadialAverageKernel {p τ : ℝ}
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ) (hτ : 0 < τ)
    {f : AcousticCylinder p → ℝ} (hf : Continuous f) (z : AcousticCylinder p) :
    acousticDirectionalAverage k v w τ η f z =
      ∫ y, joinedRadialAverageKernel k τ z.1 y *
        (∫ st : ℝ × ℝ, (k.toFun st.1 * k.toFun st.2) *
          f (y, z.2 + (acousticAngleStep p v (τ * st.1) +
            acousticAngleStep p w (τ * η * st.2)))
          ∂((volume : Measure ℝ).restrict (Icc (-1) 1)).prod
            ((volume : Measure ℝ).restrict (Icc (-1) 1))) := by
  rw [acoustic_directional_average_eq_radial_angular k v w τ η hf z]
  let A := fun y ↦ ∫ st : ℝ × ℝ, (k.toFun st.1 * k.toFun st.2) *
        f (y, z.2 + (acousticAngleStep p v (τ * st.1) +
          acousticAngleStep p w (τ * η * st.2)))
        ∂((volume : Measure ℝ).restrict (Icc (-1) 1)).prod
          ((volume : Measure ℝ).restrict (Icc (-1) 1))
  change (∫ r in Icc (-1) 1, k.toFun r * A (z.1 + τ * r)) =
    ∫ y, joinedRadialAverageKernel k τ z.1 y * A y
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
      (subset_univ (Icc (-1 : ℝ) 1)), setIntegral_univ]
  · let F := fun y ↦ joinedRadialAverageKernel k τ z.1 y * A y
    have he (r : ℝ) : k.toFun r * A (z.1 + τ * r) = τ * F (z.1 + τ * r) := by
      have ht : (z.1 + τ * r - z.1) / τ = r := by field_simp; ring
      simp only [F, joinedRadialAverageKernel, ht]
      field_simp
    simp_rw [he, integral_const_mul]
    rw [Measure.integral_comp_mul_left (fun t ↦ F (z.1 + t)), smul_eq_mul,
      abs_of_pos (inv_pos.mpr hτ), integral_add_left_eq_self]
    exact mul_inv_cancel_left₀ hτ.ne' _
  · intro r hr
    have hz : k.toFun r = 0 := by
      by_contra h
      exact hr.2 (Ioo_subset_Icc_self (k.support_subset h))
    rw [hz, zero_mul]

end ShellAverage

section RotationLift

local notation "Entries" => Fin 3 → Fin 3 → ℝ

/-- The trace density in a rotation lift, with the inverse output rotation
and the input rotation given by their entries. -/
noncomputable def joinedShellRotationLiftKernel (φ : ℝ → ℝ) (τ radius mass : ℝ)
    (q : Entries × Entries) : ℝ :=
  φ ((3 - ∑ i : Fin 3, ∑ j : Fin 3, q.2 i j * q.1 j i) /
    (2 * (1 - Real.cos (τ / radius)))) / mass

/-- The rotation lift kernel extends smoothly to all matrix entries. -/
theorem contDiff_joinedShellRotationLiftKernel {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (τ radius mass : ℝ) : ContDiff ℝ ∞ (joinedShellRotationLiftKernel φ τ radius mass) := by
  unfold joinedShellRotationLiftKernel
  apply (hφ.comp ((contDiff_const.sub ?_).div_const _)).div_const _
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    ((contDiff_apply_apply ℝ i j).comp contDiff_snd).mul
      ((contDiff_apply_apply ℝ j i).comp contDiff_fst)

/-- In rotation coordinates the native shell average is the restriction of
an ambient smooth kernel integral. Haar invariance moves the output
rotation onto the trace kernel, leaving only the field at the input pole. -/
theorem exists_contDiff_joinedShellRotationAverage_lift {p : ℝ}
    {G Y : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableMul G] [TopologicalSpace Y] [MulAction G Y]
    (haar : Measure G) [IsFiniteMeasure haar] [Measure.IsMulRightInvariant haar]
    (rotation : G →* (Matrix (Fin 3) (Fin 3) ℝ)ˣ)
    (hrot : Continuous (fun g : G ↦ fun i j ↦ (rotation g).val i j))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (τ η radius : ℝ)
    (k : AcousticAverageProfile) (hk : ContDiff ℝ ∞ k.toFun) (v w : ℝ × ℝ)
    {f : AcousticCylinder p → Y → ℝ} (hf : Continuous (uncurry f))
    (pole : Y) (hpole : Continuous fun g : G ↦ g • pole) :
    ∃ F : Entries × AcousticAverageCoordinates → ℝ, ContDiff ℝ ∞ F ∧
      ∀ a q, F ((fun i j ↦ (rotation (a⁻¹)).val i j), q) =
        joinedShellRotationAverage k v w τ η haar
          (joinedRotationDensity haar rotation φ τ radius) f
          (acousticAverageStep p v w τ η q) (a • pole) := by
  let chart : C(G, Entries) := ⟨fun g i j ↦ (rotation g).val i j, hrot⟩
  let mass := ∫ g, joinedRotationBump rotation φ τ radius g ∂haar
  let W := joinedShellRotationLiftKernel φ τ radius mass
  let F := fun z : Entries × AcousticAverageCoordinates ↦
    ∫ g, W (z.1, chart g) * acousticDirectionalAverage k v w τ η
      (fun a ↦ f a (g • pole)) (acousticAverageStep p v w τ η z.2) ∂haar
  have hF : Continuous (uncurry (fun (a : AcousticCylinder p) (g : G) ↦ f a (g • pole))) :=
    hf.comp (continuous_fst.prodMk (hpole.comp continuous_snd))
  refine ⟨F, contDiff_joined_directional_kernel_lift (τ := τ) (η := η) haar chart
    (contDiff_joinedShellRotationLiftKernel hφ τ radius mass) k hk v w hF, ?_⟩
  intro a q
  rw [joinedShellRotationAverage_eq_integral_rotationLift k v w τ η haar _ hf]
  apply integral_congr_ae
  refine Eventually.of_forall fun g ↦ ?_
  have hc : Continuous (fun z : AcousticCylinder p ↦ f z (g • pole)) :=
    hf.comp (continuous_id.prodMk continuous_const)
  change W ((fun i j ↦ (rotation (a⁻¹)).val i j), chart g) *
      acousticDirectionalAverage k v w τ η (fun z ↦ f z (g • pole))
        (acousticAverageStep p v w τ η q) = _
  rw [acoustic_directional_average_eq_integral_periodicKernel k v w τ η hc]
  have he : W ((fun i j ↦ (rotation (a⁻¹)).val i j), chart g) =
      joinedRotationDensity haar rotation φ τ radius (g * a⁻¹) := by
    simp only [W, chart, joinedShellRotationLiftKernel, joinedRotationDensity, mass,
      joinedRotationBump, ContinuousMap.coe_mk, map_mul, Units.val_mul, Matrix.trace,
      Matrix.diag_apply, Matrix.mul_apply]
  rw [he]

/-- In native radial and real torus coordinates the shell average is
smooth jointly with the inverse rotation matrix entries. -/
theorem exists_contDiff_joinedShellRotationAverage_native_lift {p : ℝ}
    {G Y : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableMul G] [TopologicalSpace Y] [MulAction G Y]
    (haar : Measure G) [IsFiniteMeasure haar] [Measure.IsMulRightInvariant haar]
    (rotation : G →* (Matrix (Fin 3) (Fin 3) ℝ)ˣ)
    (hrot : Continuous (fun g : G ↦ fun i j ↦ (rotation g).val i j))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {τ η : ℝ} (radius : ℝ)
    (k : AcousticAverageProfile) (hk : ContDiff ℝ ∞ k.toFun) (v w : ℝ × ℝ)
    (hτ : τ ≠ 0) (hη : η ≠ 0) (hdet : v.1 * w.2 - v.2 * w.1 ≠ 0)
    {f : AcousticCylinder p → Y → ℝ} (hf : Continuous (uncurry f))
    (pole : Y) (hpole : Continuous fun g : G ↦ g • pole) :
    ∃ F : Entries × (ℝ × (ℝ × ℝ)) → ℝ, ContDiff ℝ ∞ F ∧
      ∀ a (q : ℝ × (ℝ × ℝ)), F ((fun i j ↦ (rotation (a⁻¹)).val i j), q) =
        joinedShellRotationAverage k v w τ η haar
          (joinedRotationDensity haar rotation φ τ radius) f
          (q.1, (↑q.2.1, ↑q.2.2)) (a • pole) := by
  obtain ⟨F, hF, he⟩ := exists_contDiff_joinedShellRotationAverage_lift
    haar rotation hrot hφ τ η radius k hk v w hf pole hpole
  refine ⟨fun z ↦ F (z.1, joinedDirectionParameters v w τ η z.2),
    hF.comp (contDiff_fst.prodMk ((contDiff_joinedDirectionParameters v w τ η).comp contDiff_snd)),
    ?_⟩
  intro a q
  dsimp only
  exact (he a (joinedDirectionParameters v w τ η q)).trans
    (congrArg (fun z ↦ joinedShellRotationAverage k v w τ η haar
      (joinedRotationDensity haar rotation φ τ radius) f z (a • pole))
      (acousticAverageStep_joinedDirectionParameters p v w hτ hη hdet q))

end RotationLift

section NativeLifts

/-- The regular Cartesian radius on the hyperboloid equals distance to the
pole. -/
theorem joined_hyperbolic_distance_pole (z : Space) :
    hyperbolicChartDist z 0 = Real.arsinh ‖z‖ := by
  simp [hyperbolicChartDist, joinedHyperboloidBoost]

/-- Smoothness of the radial inverse on the positive scaled axis. -/
theorem contDiffAt_joined_radialXi {α L κ : ℝ} (hα : 0 < α) (hL : 0 < L)
    (hκ : 0 < κ) : ContDiffAt ℝ ∞ (radialXi α L) κ := by
  have hden : ContDiffAt ℝ ∞ (fun t : ℝ ↦ α * L * t) κ :=
    contDiffAt_const.mul contDiffAt_id
  have hinv : ContDiffAt ℝ ∞ (fun t : ℝ ↦ 1 / (α * L * t)) κ :=
    contDiffAt_const.div hden (mul_pos (mul_pos hα hL) hκ).ne'
  unfold radialXi
  exact ((Real.contDiffAt_log.mpr (one_div_ne_zero (mul_pos (mul_pos hα hL) hκ).ne')).comp
    κ hinv).div_const _

/-- Joined output in ball normalization on the Cartesian lift. -/
@[expose] noncomputable def joinedBallKernelOutputLift
    (ε α L : ℝ) (Ω : ℝ × ℝ) (H d : ℝ → ℝ)
    (B : (ℝ × ℝ) × Space → ℝ) (O : (ℝ × (ℝ × ℝ)) × Space → ℝ)
    (q : (ℝ × ℝ) × Space) : ℝ :=
  let r := Real.arsinh ‖q.2‖
  B q + (joinedAcousticSourceScale ε (d r) (radialKappa α L r))⁻¹ *
    O ((radialOuterCoordinate ε α L id r, q.1 + (H r) • (ε⁻¹ • Ω)), ‖q.2‖⁻¹ • q.2)

/-- Joined output in shell normalization on the lifted angular chart. -/
@[expose] noncomputable def joinedShellKernelOutputLift
    (ε α L : ℝ) (Ω : ℝ × ℝ) (H d : ℝ → ℝ)
    (B : (ℝ × ℝ) × Space → ℝ) (O : (ℝ × (ℝ × ℝ)) × Space → ℝ)
    (q : (ℝ × (ℝ × ℝ)) × Space) : ℝ :=
  let κ := 1 + ε * q.1.1
  let r := radialXi α L κ
  joinedAcousticSourceScale ε (d r) κ *
    B (q.1.2 - (H r) • (ε⁻¹ • Ω), Real.sinh r • q.2) + O q

/-- Both lifted output formulas represent the same source under the
radial, angular and normalization changes at every positive physical
radius, in particular on a neighborhood of the seam. -/
theorem joined_kernel_output_lifts_overlap {ε α L r : ℝ}
    (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L) (hr : 0 < r)
    (Ω θ : ℝ × ℝ) (H d : ℝ → ℝ) (hd : d r ≠ 0) {y : Space} (hy : ‖y‖ = 1)
    (B : (ℝ × ℝ) × Space → ℝ) (O : (ℝ × (ℝ × ℝ)) × Space → ℝ) :
    joinedShellKernelOutputLift ε α L Ω H d B O
        ((radialOuterCoordinate ε α L id r, θ + (H r) • (ε⁻¹ • Ω)), y) =
      joinedAcousticSourceScale ε (d r) (radialKappa α L r) *
        joinedBallKernelOutputLift ε α L Ω H d B O (θ, Real.sinh r • y) := by
  have hκ : 1 + ε * radialOuterCoordinate ε α L id r = radialKappa α L r := by
    change 1 + ε * ((radialKappa α L r - 1) / ε) = radialKappa α L r
    field_simp
    ring
  have hs := Real.sinh_pos_iff.mpr hr
  have hn : ‖Real.sinh r • y‖ = Real.sinh r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, hy, mul_one]
  have hdir : (Real.sinh r)⁻¹ • (Real.sinh r • y) = y := by
    rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  simp only [joinedShellKernelOutputLift, joinedBallKernelOutputLift, hκ,
    radialXi_radialKappa hα hL, add_sub_cancel_right, hn, Real.arsinh_sinh, hdir]
  have hscale : joinedAcousticSourceScale ε (d r) (radialKappa α L r) ≠ 0 :=
    div_ne_zero (mul_ne_zero hd (pow_ne_zero _ hε.ne'))
      (mul_ne_zero (by norm_num) (radial_kappa_pos hα hL).ne')
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hscale, one_mul]

/-- A smooth ambient shell output supported in the extended chart transfers
smoothly to the regular Cartesian lift. The transferred term is zero on a
neighborhood of the axis, where polar coordinates are singular. -/
theorem contDiff_joined_ball_normalized_output {ε α L K : ℝ}
    (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L)
    (haxis : 14 * K / 10 < radialKappa α L 0)
    (Ω : ℝ × ℝ) {H d : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (hd : ContDiff ℝ ∞ d)
    (hd₀ : ∀ r, d r ≠ 0)
    {B : (ℝ × ℝ) × Space → ℝ} {O : (ℝ × (ℝ × ℝ)) × Space → ℝ}
    (hB : ContDiff ℝ ∞ B) (hO : ContDiff ℝ ∞ O)
    (hO₀ : ∀ q, 14 * K / 10 ≤ 1 + ε * q.1.1 → O q = 0) :
    ContDiff ℝ ∞ (joinedBallKernelOutputLift ε α L Ω H d B O) := by
  unfold joinedBallKernelOutputLift
  let r := fun q : (ℝ × ℝ) × Space ↦ Real.arsinh ‖q.2‖
  let κ := radialKappa α L ∘ r
  let x := radialOuterCoordinate ε α L id ∘ r
  have hκ : ContDiff ℝ ∞ (radialKappa α L) := by
    unfold radialKappa
    fun_prop
  have hx (q : (ℝ × ℝ) × Space) : 1 + ε * x q = κ q := by
    change 1 + ε * ((κ q - 1) / ε) = κ q
    field_simp
    ring
  apply contDiff_iff_contDiffAt.mpr
  intro q
  change ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × Space ↦
    B z + (joinedAcousticSourceScale ε (d (r z)) (κ z))⁻¹ *
      O ((x z, z.1 + (H (r z)) • (ε⁻¹ • Ω)), ‖z.2‖⁻¹ • z.2)) q
  by_cases hq : q.2 = 0
  · have hc : Continuous κ := hκ.continuous.comp
      ((Real.contDiff_arsinh (n := ∞)).continuous.comp (continuous_norm.comp continuous_snd))
    have hqκ : 14 * K / 10 < κ q := by
      simpa only [κ, comp_apply, r, hq, norm_zero, Real.arsinh_zero] using haxis
    have hn : ∀ᶠ z in nhds q, 14 * K / 10 < κ z :=
      hc.continuousAt.eventually (lt_mem_nhds hqκ)
    refine hB.contDiffAt.congr_of_eventuallyEq (hn.mono fun z hz ↦ ?_)
    have hzero := hO₀ ((x z, z.1 + (H (r z)) • (ε⁻¹ • Ω)), ‖z.2‖⁻¹ • z.2)
      ((hx z).symm ▸ hz.le)
    dsimp only
    rw [hzero, mul_zero, add_zero]
  · have hnorm : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × Space ↦ ‖z.2‖) q :=
      (contDiffAt_norm ℝ hq).comp q contDiffAt_snd
    have hr : ContDiffAt ℝ ∞ r q := Real.contDiff_arsinh.contDiffAt.comp q hnorm
    have hκq : ContDiffAt ℝ ∞ κ q := hκ.contDiffAt.comp q hr
    have hxq : ContDiffAt ℝ ∞ x q := (hκq.sub contDiffAt_const).div_const _
    have hθ : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × Space ↦
        z.1 + (H (r z)) • (ε⁻¹ • Ω)) q :=
      contDiffAt_fst.add ((hH.contDiffAt.comp q hr).smul contDiffAt_const)
    have hdir : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × Space ↦ ‖z.2‖⁻¹ • z.2) q :=
      (hnorm.inv (norm_ne_zero_iff.mpr hq)).smul contDiffAt_snd
    have hk : κ q ≠ 0 := (radial_kappa_pos hα hL).ne'
    have hden : 4 * κ q ≠ 0 := mul_ne_zero (by norm_num) hk
    have hs : ContDiffAt ℝ ∞ (fun z ↦ joinedAcousticSourceScale ε (d (r z)) (κ z)) q :=
      ((hd.contDiffAt.comp q hr).mul contDiffAt_const).div
        (contDiffAt_const.mul hκq) hden
    have hs₀ : joinedAcousticSourceScale ε (d (r q)) (κ q) ≠ 0 :=
      div_ne_zero (mul_ne_zero (hd₀ _) (pow_ne_zero _ hε.ne')) hden
    exact hB.contDiffAt.add ((hs.inv hs₀).mul
      (hO.contDiffAt.comp q ((hxq.prodMk hθ).prodMk hdir)))

/-- On the shell side the physical contribution is smooth wherever the
scaled coordinate is positive. This is the unclamped lift through the seam. -/
theorem contDiffOn_joined_shell_normalized_output {ε α L : ℝ}
    (hα : 0 < α) (hL : 0 < L) (Ω : ℝ × ℝ)
    {H d : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (hd : ContDiff ℝ ∞ d)
    {B : (ℝ × ℝ) × Space → ℝ} {O : (ℝ × (ℝ × ℝ)) × Space → ℝ}
    (hB : ContDiff ℝ ∞ B) (hO : ContDiff ℝ ∞ O) :
    ContDiffOn ℝ ∞ (joinedShellKernelOutputLift ε α L Ω H d B O)
      {q | 0 < 1 + ε * q.1.1} := by
  unfold joinedShellKernelOutputLift
  intro q hq
  have hk : ContDiff ℝ ∞ (fun z : (ℝ × (ℝ × ℝ)) × Space ↦ 1 + ε * z.1.1) :=
    contDiff_const.add (contDiff_const.mul (contDiff_fst.comp contDiff_fst))
  have hr : ContDiffAt ℝ ∞ (fun z : (ℝ × (ℝ × ℝ)) × Space ↦
      radialXi α L (1 + ε * z.1.1)) q := by
    have hr' : ContDiffAt ℝ ∞ (radialXi α L) (1 + ε * q.1.1) :=
      contDiffAt_joined_radialXi hα hL hq
    exact hr'.fun_comp q hk.contDiffAt
  have ha : ContDiffAt ℝ ∞ (fun z : (ℝ × (ℝ × ℝ)) × Space ↦
      z.1.2 - H (radialXi α L (1 + ε * z.1.1)) • (ε⁻¹ • Ω)) q :=
    (contDiff_snd.comp contDiff_fst).contDiffAt.sub
      ((hH.contDiffAt.comp q hr).smul contDiffAt_const)
  have hy : ContDiffAt ℝ ∞ (fun z : (ℝ × (ℝ × ℝ)) × Space ↦
      Real.sinh (radialXi α L (1 + ε * z.1.1)) • z.2) q :=
    (Real.contDiff_sinh.contDiffAt.comp q hr).smul contDiffAt_snd
  have hs : ContDiffAt ℝ ∞ (fun z : (ℝ × (ℝ × ℝ)) × Space ↦
      joinedAcousticSourceScale ε (d (radialXi α L (1 + ε * z.1.1))) (1 + ε * z.1.1)) q :=
    ((hd.contDiffAt.comp q hr).mul contDiffAt_const).div
      (contDiffAt_const.mul hk.contDiffAt) (mul_ne_zero (by norm_num) (ne_of_gt hq))
  exact ((hs.mul (hB.contDiffAt.comp q (ha.prodMk hy))).add hO.contDiffAt).contDiffWithinAt

end NativeLifts

end NLW
