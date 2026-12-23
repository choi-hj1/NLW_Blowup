module

public import NLW.Radial.HyperbolicBallCover
public import NLW.Radial.BallRadialCutoff

import NLW.Cauchy.CompactIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Hyperbolic kernel regularization

Hyperbolic volume normalizes the spatial kernel at every center. The joint
ball average is symmetric and contractive, and derivatives along translation
and boost curves pass to the field. Centered derivative bounds control the
change of kernel under conjugation by the square root of the ball weight.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NLW

/-- The joined hyperbolic kernel is symmetric in its two arguments. -/
theorem joinedHyperbolicKernel_comm (φ : ℝ → ℝ) (τ mass : ℝ) (x y : Space) :
    joinedHyperbolicKernel φ τ mass x y = joinedHyperbolicKernel φ τ mass y x := by
  change φ (hyperbolicChartDist x y ^ 2 / τ ^ 2) / mass =
    φ (hyperbolicChartDist y x ^ 2 / τ ^ 2) / mass
  rw [hyperbolicChartDist_comm x y]

private theorem boost_zero_right (x : Space) : joinedHyperboloidBoost x 0 = x := by
  simp [joinedHyperboloidBoost]

private theorem hasDerivAt_time_smul_zero (v : Space) :
    HasDerivAt (fun t : ℝ ↦ joinedHyperboloidTime (t • v)) 0 0 := by
  have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
    (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖v‖ ^ 2)))
  have h' := h.sqrt (by norm_num)
  convert h' using 1
  · ext t
    simp only [joinedHyperboloidTime, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rfl
  · norm_num

/-- In coordinates centered at the pole the directional derivative of squared
distance is bounded by twice the distance times the direction's norm. -/
theorem abs_deriv_joinedHyperbolicSqDistance_at_pole_le (v y : Space) :
    |deriv (fun t : ℝ ↦ joinedHyperbolicSqDistance (t • v) y) 0| ≤
      2 * Real.arsinh ‖y‖ * ‖v‖ := by
  let d := fun t : ℝ ↦ Real.arsinh ‖joinedHyperboloidBoost (t • v) y‖
  have hd₀ : d 0 = Real.arsinh ‖y‖ := by
    change hyperbolicChartDist ((0 : ℝ) • v) y = _
    rw [zero_smul, hyperbolicChartDist_comm 0 y]
    simp only [hyperbolicChartDist, boost_zero_right]
  have hnon := Real.arsinh_nonneg_iff.mpr (norm_nonneg y)
  by_cases hy : y = 0
  · subst y
    have hmin : IsLocalMin (fun t : ℝ ↦ joinedHyperbolicSqDistance (t • v) 0) 0 := by
      apply Filter.Eventually.of_forall
      intro t
      simp only [zero_smul, joinedHyperbolicSqDistance, boost_zero_right, norm_zero,
        Real.arsinh_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact sq_nonneg _
    rw [← fderiv_apply_one_eq_deriv, hmin.fderiv_eq_zero]
    simp
  have hb : joinedHyperboloidBoost ((0 : ℝ) • v) y ≠ 0 := by
    intro h
    have hzero : d 0 = 0 := by
      change Real.arsinh ‖joinedHyperboloidBoost ((0 : ℝ) • v) y‖ = 0
      rw [h, norm_zero, Real.arsinh_zero]
    exact hy (norm_eq_zero.mp (Real.arsinh_eq_zero_iff.mp (hd₀.symm.trans hzero)))
  have hsmul := (hasDerivAt_id (0 : ℝ)).smul_const v
  have hboost : DifferentiableAt ℝ (fun t : ℝ ↦ joinedHyperboloidBoost (t • v) y) 0 := by
    apply hsmul.differentiableAt.add
    exact ((((hsmul.differentiableAt.inner ℝ (differentiableAt_const y)).div_const _).sub
      (hasDerivAt_time_smul_zero v).differentiableAt).smul (differentiableAt_const y))
  have hd : DifferentiableAt ℝ d 0 :=
    (Real.differentiable_arsinh _).comp 0 (hboost.norm ℝ hb)
  have hc : HasDerivAt (fun t ↦ Real.cosh (d t)) (-⟪v, y⟫_ℝ) 0 := by
    have ht := ((hasDerivAt_time_smul_zero v).mul_const (joinedHyperboloidTime y)).sub
      ((hasDerivAt_id (0 : ℝ)).mul_const (⟪v, y⟫_ℝ))
    have hval : 0 * joinedHyperboloidTime y - 1 * ⟪v, y⟫_ℝ = -⟪v, y⟫_ℝ := by
      rw [zero_mul, one_mul, zero_sub]
    refine (ht.congr_deriv hval).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    change Real.cosh (d t) = joinedHyperboloidTime (t • v) * joinedHyperboloidTime y -
      t * ⟪v, y⟫_ℝ
    rw [← real_inner_smul_left]
    exact cosh_arsinh_norm_joinedHyperboloidBoost _ _
  have hprod : ‖y‖ * deriv d 0 = -⟪v, y⟫_ℝ := by
    simpa only [hd₀, Real.sinh_arsinh] using hd.hasDerivAt.cosh.unique hc
  have ha : |deriv d 0| ≤ ‖v‖ := by
    have he := congrArg abs hprod
    rw [abs_mul, abs_of_nonneg (norm_nonneg y), abs_neg] at he
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hy)
    rw [he, mul_comm ‖y‖]
    exact abs_real_inner_le_norm v y
  change |deriv (d ^ 2) 0| ≤ _
  rw [(hd.hasDerivAt.pow 2).deriv, hd₀]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, abs_mul, abs_of_nonneg hnon,
    abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left ha (mul_nonneg zero_le_two hnon)

private theorem hasDerivAt_sqDistance_line (v y : Space) :
    HasDerivAt (fun t : ℝ ↦ joinedHyperbolicSqDistance (t • v) y)
      (deriv (fun t : ℝ ↦ joinedHyperbolicSqDistance (t • v) y) 0) 0 := by
  apply DifferentiableAt.hasDerivAt
  have hg : Differentiable ℝ (fun t : ℝ ↦ (t • v, y)) :=
    fun t ↦ (HasDerivAt.prodMk ((hasDerivAt_id t).smul_const v)
      (hasDerivAt_const t y)).differentiableAt
  exact ((contDiff_joinedHyperbolicSqDistance.differentiable (by simp)).comp hg).differentiableAt

/-- In the chart centered at the first argument, differentiation in a unit
direction costs one inverse power of the width on the kernel support. -/
theorem abs_deriv_joinedHyperbolicKernel_at_pole_le {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0)
    {M τ mass : ℝ} (hM : ∀ s, |deriv φ s| ≤ M) (hτ : 0 < τ) (hm : 0 < mass)
    (v y : Space) :
    |deriv (fun t : ℝ ↦ joinedHyperbolicKernel φ τ mass (t • v) y) 0| ≤
      (hyperbolicChartBall 0 (2 * τ)).indicator (fun _ ↦ 2 * M * ‖v‖ / (τ * mass)) y := by
  let d := hyperbolicChartDist y 0
  have hd : d = Real.arsinh ‖y‖ := by simp only [d, hyperbolicChartDist, boost_zero_right]
  have harg : joinedHyperbolicSqDistance ((0 : ℝ) • v) y / τ ^ 2 = d ^ 2 / τ ^ 2 := by
    rw [zero_smul]
    change hyperbolicChartDist 0 y ^ 2 / τ ^ 2 = _
    rw [hyperbolicChartDist_comm 0 y]
  have h := ((hφ.differentiable (by simp) _).hasDerivAt.comp 0
    ((hasDerivAt_sqDistance_line v y).div_const (τ ^ 2))).div_const mass
  change HasDerivAt (fun t : ℝ ↦ joinedHyperbolicKernel φ τ mass (t • v) y)
    (deriv φ (joinedHyperbolicSqDistance ((0 : ℝ) • v) y / τ ^ 2) *
      (deriv (fun t : ℝ ↦ joinedHyperbolicSqDistance (t • v) y) 0 / τ ^ 2) / mass) 0 at h
  rw [h.deriv, harg]
  have hM₀ := (abs_nonneg (deriv φ 0)).trans (hM 0)
  by_cases hy : d ≤ τ
  · have hmem : y ∈ hyperbolicChartBall 0 (2 * τ) := by
      change d < 2 * τ
      linarith only [hy, hτ]
    rw [indicator_of_mem hmem, abs_div, abs_mul, abs_div, abs_of_pos hm,
      abs_of_nonneg (sq_nonneg τ)]
    apply (div_le_div_of_nonneg_right _ hm.le).trans_eq
      (show M * (2 * τ * ‖v‖ / τ ^ 2) / mass = 2 * M * ‖v‖ / (τ * mass) by
        field_simp [hτ.ne', hm.ne'])
    apply mul_le_mul (hM _) _ (by positivity) hM₀
    apply div_le_div_of_nonneg_right _ (sq_nonneg τ)
    exact (abs_deriv_joinedHyperbolicSqDistance_at_pole_le v y).trans (by
      rw [← hd]
      gcongr)
  · have hs : 1 < d ^ 2 / τ ^ 2 := (lt_div_iff₀ (sq_pos_of_pos hτ)).mpr (by
      simpa only [one_mul] using pow_lt_pow_left₀ (lt_of_not_ge hy) hτ.le (by decide : (2 : ℕ) ≠ 0))
    have he : φ =ᶠ[𝓝 (d ^ 2 / τ ^ 2)] fun _ ↦ 0 :=
      (lt_mem_nhds hs).mono fun _ ht ↦ hcut _ ht.le
    rw [he.deriv_eq, deriv_const, zero_mul, zero_div, abs_zero]
    exact indicator_nonneg (fun _ _ ↦ by positivity) _

/-- The boost as a homeomorphism of the spatial Cartesian chart. -/
@[expose] noncomputable def hyperbolicChartBoostHomeomorph (c : Space) : Space ≃ₜ Space where
  toFun x := joinedHyperboloidBoost x c
  invFun x := joinedHyperboloidBoost x (-c)
  left_inv x := joinedHyperboloidBoost_neg_inverse x c
  right_inv x := by simpa only [neg_neg] using joinedHyperboloidBoost_neg_inverse x (-c)
  continuous_toFun := (contDiff_joinedHyperboloidBoost_fixed c).continuous
  continuous_invFun := (contDiff_joinedHyperboloidBoost_fixed (-c)).continuous

/-- The boost change of variables preserves hyperbolic volume. -/
theorem measurePreserving_hyperbolicChartBoost (c : Space) :
    MeasurePreserving (hyperbolicChartBoostHomeomorph c) hyperbolicChartVolume
      hyperbolicChartVolume := by
  let e := hyperbolicChartBoostHomeomorph c
  refine ⟨e.continuous.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply e.continuous.measurable hs]
  have h := hyperbolicChartVolume_boost_image c (e.continuous.measurable hs)
  change hyperbolicChartVolume (e '' (e ⁻¹' s)) = hyperbolicChartVolume (e ⁻¹' s) at h
  rw [image_preimage_eq _ e.surjective] at h
  exact h.symm

/-- Bochner integration in the hyperbolic chart is invariant under boosts. -/
theorem integral_hyperbolicChartBoost (c : Space) (f : Space → ℝ) :
    (∫ y, f (joinedHyperboloidBoost y c) ∂hyperbolicChartVolume) =
      ∫ y, f y ∂hyperbolicChartVolume :=
  (measurePreserving_hyperbolicChartBoost c).integral_comp
    (hyperbolicChartBoostHomeomorph c).toMeasurableEquiv.measurableEmbedding f

private theorem boost_center (c : Space) : joinedHyperboloidBoost c c = 0 := by
  have ht : joinedHyperboloidTime c ^ 2 = 1 + ‖c‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hd : 1 + joinedHyperboloidTime c ≠ 0 := by
    unfold joinedHyperboloidTime
    positivity
  have he : ‖c‖ ^ 2 / (1 + joinedHyperboloidTime c) =
      joinedHyperboloidTime c - 1 := by
    apply (div_eq_iff hd).mpr
    nlinarith only [ht]
  rw [joinedHyperboloidBoost, real_inner_self_eq_norm_sq, he,
    sub_sub_cancel_left, neg_smul, one_smul, add_neg_cancel]

/-- The squared-distance kernel is invariant under simultaneous boosts. -/
theorem joinedHyperbolicKernel_boost (φ : ℝ → ℝ) (τ mass : ℝ) (x y c : Space) :
    joinedHyperbolicKernel φ τ mass (joinedHyperboloidBoost x c)
      (joinedHyperboloidBoost y c) = joinedHyperbolicKernel φ τ mass x y := by
  change φ (hyperbolicChartDist _ _ ^ 2 / τ ^ 2) / mass =
    φ (hyperbolicChartDist x y ^ 2 / τ ^ 2) / mass
  rw [hyperbolicChartDist_boost]

/-- Normalizing mass of the squared-distance profile in hyperbolic volume. -/
@[expose] noncomputable def joinedHyperbolicKernelMass (φ : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ y, joinedHyperbolicKernel φ τ 1 0 y ∂hyperbolicChartVolume

/-- The kernel vanishes at distances beyond the width for a profile supported
below one in the squared-distance variable. -/
theorem joinedHyperbolicKernel_eq_zero_of_width_le {φ : ℝ → ℝ}
    (hφ : ∀ s ≥ 1, φ s = 0) {τ : ℝ} (hτ : 0 < τ) (mass : ℝ) {x y : Space}
    (hxy : τ ≤ hyperbolicChartDist x y) :
    joinedHyperbolicKernel φ τ mass x y = 0 := by
  change φ (hyperbolicChartDist x y ^ 2 / τ ^ 2) / mass = 0
  rw [hφ _ ((le_div_iff₀ (sq_pos_of_pos hτ)).mpr (by
    simpa only [one_mul] using pow_le_pow_left₀ hτ.le hxy 2)), zero_div]

private theorem hyperbolicChartVolume_le_euclidean : hyperbolicChartVolume ≤ volume := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [hyperbolicChartVolume, withDensity_apply _ hs, ← setLIntegral_one s]
  apply lintegral_mono
  intro x
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  apply inv_le_one_of_one_le₀
  exact Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg ‖x‖])

local instance : IsFiniteMeasureOnCompacts hyperbolicChartVolume :=
  ⟨fun s hs ↦ (hyperbolicChartVolume_le_euclidean s).trans_lt hs.measure_lt_top⟩

private theorem joinedHyperbolicKernel_hasCompactSupport {φ : ℝ → ℝ}
    (hφ : ∀ s ≥ 1, φ s = 0) {τ : ℝ} (hτ : 0 < τ) (mass : ℝ) (x : Space) :
    HasCompactSupport (joinedHyperbolicKernel φ τ mass x) := by
  have hb := isCompact_hyperbolicChartClosedBall x τ
  apply hb.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hb.isClosed
  intro y hy
  change hyperbolicChartDist y x ≤ τ
  rw [hyperbolicChartDist_comm y x]
  exact (lt_of_not_ge fun h ↦ hy (joinedHyperbolicKernel_eq_zero_of_width_le hφ hτ mass h)).le

/-- The mass is strictly positive for a nonnegative profile positive at the pole. -/
theorem joinedHyperbolicKernelMass_pos {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφ₀ : ∀ t, 0 ≤ φ t) (hφ₁ : ∀ s ≥ 1, φ s = 0)
    (hφpos : 0 < φ 0) {τ : ℝ} (hτ : 0 < τ) : 0 < joinedHyperbolicKernelMass φ τ := by
  let k := joinedHyperbolicKernel φ τ 1 0
  have hg : Continuous (fun y : Space ↦ ((0 : Space), y)) :=
    continuous_const.prodMk continuous_id
  have hcont : Continuous (fun q : Space × Space ↦ joinedHyperbolicKernel φ τ 1 q.1 q.2) :=
    (contDiff_joinedHyperbolicKernel hφ τ 1).continuous
  have hc : Continuous k := by
    change Continuous ((fun q : Space × Space ↦ joinedHyperbolicKernel φ τ 1 q.1 q.2) ∘
      (fun y : Space ↦ ((0 : Space), y)))
    exact Continuous.comp hcont hg
  have hh : ∀ x : Space, 0 < joinedHyperboloidTime x := fun x ↦
    Real.sqrt_pos.2 (by positivity)
  have hac : (volume : Measure Space) ≪ hyperbolicChartVolume :=
    withDensity_absolutelyContinuous' (by
      apply Measurable.aemeasurable
      apply Measurable.ennreal_ofReal
      unfold joinedHyperboloidTime
      fun_prop)
      (Eventually.of_forall fun x ↦ ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr (hh x))))
  let _ : Measure.IsOpenPosMeasure hyperbolicChartVolume :=
    ⟨fun _ hs hne hn ↦ hs.measure_ne_zero volume hne (hac hn)⟩
  apply hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (joinedHyperbolicKernel_hasCompactSupport hφ₁ hτ 1 0)
    (fun y ↦ div_nonneg (hφ₀ _) zero_le_one) (x := 0)
  change φ (hyperbolicChartDist 0 0 ^ 2 / τ ^ 2) / 1 ≠ 0
  rw [hyperbolicChartDist_self]
  simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, div_one] using hφpos.ne'

/-- Normalization at the pole gives row mass one at every center. -/
theorem integral_joinedHyperbolicKernel_eq_one {φ : ℝ → ℝ} {τ : ℝ}
    (hm : joinedHyperbolicKernelMass φ τ ≠ 0) (x : Space) :
    (∫ y, joinedHyperbolicKernel φ τ (joinedHyperbolicKernelMass φ τ) x y
      ∂hyperbolicChartVolume) = 1 := by
  calc
    _ = ∫ y, joinedHyperbolicKernel φ τ (joinedHyperbolicKernelMass φ τ) 0
        (joinedHyperboloidBoost y x) ∂hyperbolicChartVolume := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y ↦ by
        simpa only [boost_center] using (joinedHyperbolicKernel_boost φ τ
          (joinedHyperbolicKernelMass φ τ) x y x).symm
    _ = _ := by
      rw [integral_hyperbolicChartBoost]
      rw [show joinedHyperbolicKernel φ τ (joinedHyperbolicKernelMass φ τ) 0 =
        fun y ↦ joinedHyperbolicKernel φ τ 1 0 y / joinedHyperbolicKernelMass φ τ from
          funext fun y ↦ by simp only [joinedHyperbolicKernel, div_one],
        integral_div, ← joinedHyperbolicKernelMass, div_self hm]

/-- Normalization at the pole also gives column mass one by symmetry. -/
theorem integral_joinedHyperbolicKernel_eq_one_left {φ : ℝ → ℝ} {τ : ℝ}
    (hm : joinedHyperbolicKernelMass φ τ ≠ 0) (y : Space) :
    (∫ x, joinedHyperbolicKernel φ τ (joinedHyperbolicKernelMass φ τ) x y
      ∂hyperbolicChartVolume) = 1 := by
  simp_rw [joinedHyperbolicKernel_comm φ τ _ _ y]
  exact integral_joinedHyperbolicKernel_eq_one hm y

/-- The actual angular and hyperbolic average fixes constants. -/
theorem joinedHyperbolicTorusAverage_const {p : ℝ} {φ : ℝ → ℝ} {τ : ℝ}
    (hm : joinedHyperbolicKernelMass φ τ ≠ 0)
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η a : ℝ)
    (θ : AddCircle p × AddCircle p) (x : Space) :
    joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ (joinedHyperbolicKernelMass φ τ)
      k v w η (fun _ _ ↦ a) θ x = a := by
  simp only [joinedHyperbolicTorusAverage, acoustic_directional_average_const,
    integral_mul_const, integral_joinedHyperbolicKernel_eq_one hm, one_mul]

/-- The actual ball average commutes with spatial boosts. -/
theorem joinedHyperbolicTorusAverage_boost {p : ℝ} (φ : ℝ → ℝ) (τ mass : ℝ)
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    (f : (AddCircle p × AddCircle p) → Space → ℝ)
    (θ : AddCircle p × AddCircle p) (x c : Space) :
    joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ mass k v w η f θ
      (joinedHyperboloidBoost x c) =
      joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ mass k v w η
        (fun θ y ↦ f θ (joinedHyperboloidBoost y c)) θ x := by
  unfold joinedHyperbolicTorusAverage
  conv_lhs => rw [← integral_hyperbolicChartBoost c]
  simp_rw [joinedHyperbolicKernel_boost]

/-- Translation in the angles passes through the actual ball average. -/
theorem joinedHyperbolicTorusAverage_angle_add {p : ℝ} (φ : ℝ → ℝ) (τ mass : ℝ)
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    (f : (AddCircle p × AddCircle p) → Space → ℝ)
    (θ a : AddCircle p × AddCircle p) (x : Space) :
    joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ mass k v w η f (θ + a) x =
      joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ mass k v w η
        (fun θ y ↦ f (θ + a) y) θ x := by
  simp only [joinedHyperbolicTorusAverage, acousticDirectionalAverage, Prod.snd_add]
  conv_lhs => simp only [add_right_comm θ a]

/-- The square-root density ratio differs from one by at most twice the
logarithmic bound obtained on the centered chart. -/
theorem abs_sqrt_hyperbolicBallRho_ratio_sub_one_le
    (ε : ℝ) (N : ℕ) {ψ : ℝ → ℝ} (hψ : ∀ s, 0 ≤ ψ s) (ystar c : Space)
    {τ B : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hB : 0 ≤ B)
    (hscale : B * (τ * Real.cosh 2) ≤ 1)
    (hd : ∀ y ∈ closedBall (0 : Space) (Real.sinh τ),
      DifferentiableAt ℝ (fun u ↦ Real.log
        (hyperbolicBallRho ε N ψ ystar (joinedHyperboloidBoost u (-c)))) y)
    (hgrad : ∀ y ∈ closedBall (0 : Space) (Real.sinh τ),
      ‖fderiv ℝ (fun u ↦ Real.log
        (hyperbolicBallRho ε N ψ ystar (joinedHyperboloidBoost u (-c)))) y‖ ≤ B)
    {x : Space} (hx : x ∈ hyperbolicChartClosedBall c τ) :
    |Real.sqrt (hyperbolicBallRho ε N ψ ystar x /
        hyperbolicBallRho ε N ψ ystar c) - 1| ≤ B * (τ * Real.cosh 2) := by
  let A := B * (τ * Real.cosh 2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hr : 2 * (τ / 2) = τ := by ring
  have hcmp := hyperbolicBallRho_comparable_on_chart ε N hψ ystar c
    (r := τ / 2) (A := A) (by positivity) (by linarith only [hτ₁]) hB
    (by rw [hr]) (by simpa only [hr] using hd) (by simpa only [hr] using hgrad)
    (by simpa only [hr] using hx)
  have hc := hyperbolicBallRho_pos ε N hψ ystar c
  have hl := (le_div_iff₀ hc).mpr hcmp.1
  have hu := (div_le_iff₀ hc).mpr hcmp.2
  have hsqrt (a : ℝ) : Real.sqrt (Real.exp a) = Real.exp (a / 2) := (Real.exp_half a).symm
  have hl' := Real.sqrt_le_sqrt hl
  have hu' := Real.sqrt_le_sqrt hu
  rw [hsqrt] at hl' hu'
  have hA₁ : A ≤ 1 := hscale
  have hpa : |A / 2| = A / 2 := abs_of_nonneg (by linarith only [hA])
  have hna : |-A / 2| = A / 2 := by rw [abs_of_nonpos (by linarith only [hA])]; ring
  have hpos := Real.abs_exp_sub_one_le (x := A / 2) (by rw [hpa]; linarith only [hA₁])
  have hneg := Real.abs_exp_sub_one_le (x := -A / 2) (by rw [hna]; linarith only [hA₁])
  rw [hpa] at hpos
  rw [hna] at hneg
  exact abs_le.mpr ⟨by linarith only [hl', (abs_le.mp hneg).1],
    by linarith only [hu', (abs_le.mp hpos).2]⟩

/-- A kernel of width at most the separation between two supports cannot
pair data on one support with the multiplier on the other. -/
theorem mul_joinedHyperbolicKernel_mul_eq_zero_of_support_gap
    {φ : ℝ → ℝ} (hφ : ∀ s ≥ 1, φ s = 0) {τ : ℝ} (hτ : 0 < τ) (mass : ℝ)
    {a₁ b : Space → ℝ}
    (hgap : ∀ x ∈ Function.support a₁, ∀ y ∈ Function.support b,
      τ ≤ hyperbolicChartDist x y) (x y : Space) :
    a₁ x * joinedHyperbolicKernel φ τ mass x y * b y = 0 := by
  by_cases hx : a₁ x = 0
  · simp only [hx, zero_mul]
  by_cases hy : b y = 0
  · rw [hy, mul_zero]
  rw [joinedHyperbolicKernel_eq_zero_of_width_le hφ hτ mass (hgap x hx y hy), mul_zero, zero_mul]

/-- The derivative of the kernel in the first argument, measured in coordinates
centered at that argument. -/
@[expose] noncomputable def joinedHyperbolicCenteredKernelDeriv (φ : ℝ → ℝ) (τ mass : ℝ)
    (v x y : Space) : ℝ :=
  fderiv ℝ (fun q : Space × Space ↦ joinedHyperbolicKernel φ τ mass q.1 q.2)
    (0, joinedHyperboloidBoost y x) (v, 0)

/-- The centered derivative is obtained by differentiating along the inverse
boost of the straight line through the chart origin. -/
theorem hasDerivAt_joinedHyperbolicKernel_centered {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (τ mass : ℝ) (v x y : Space) :
    HasDerivAt (fun t : ℝ ↦ joinedHyperbolicKernel φ τ mass
      (joinedHyperboloidBoost (t • v) (-x)) y) (joinedHyperbolicCenteredKernelDeriv φ τ mass v x y)
      0 := by
  have h := ((contDiff_joinedHyperbolicKernel hφ τ mass).differentiable (by simp)
    ((0 : Space), joinedHyperboloidBoost y x)).hasFDerivAt
  have hg := HasDerivAt.prodMk ((hasDerivAt_id (0 : ℝ)).smul_const v)
    (hasDerivAt_const (0 : ℝ) (joinedHyperboloidBoost y x))
  have hd := h.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hg (by simp only [id_eq, zero_smul])
  have hderiv : (fderiv ℝ (fun q : Space × Space ↦ joinedHyperbolicKernel φ τ mass q.1 q.2)
      (0, joinedHyperboloidBoost y x)) ((1 : ℝ) • v, 0) =
        joinedHyperbolicCenteredKernelDeriv φ τ mass v x y := by
    rw [one_smul, joinedHyperbolicCenteredKernelDeriv]
  refine (hd.congr_deriv hderiv).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  change joinedHyperbolicKernel φ τ mass (joinedHyperboloidBoost (t • v) (-x)) y =
    joinedHyperbolicKernel φ τ mass (t • v) (joinedHyperboloidBoost y x)
  have hi := joinedHyperboloidBoost_neg_inverse (t • v) (-x)
  rw [neg_neg] at hi
  simpa only [hi] using (joinedHyperbolicKernel_boost φ τ mass
    (joinedHyperboloidBoost (t • v) (-x)) y x).symm

private theorem continuous_boost_pair :
    Continuous (fun q : Space × Space ↦ joinedHyperboloidBoost q.1 q.2) := by
  have ht : Continuous joinedHyperboloidTime := by unfold joinedHyperboloidTime; fun_prop
  unfold joinedHyperboloidBoost
  exact continuous_fst.add
    (((continuous_fst.inner continuous_snd).div (continuous_const.add (ht.comp continuous_snd))
      (fun q ↦ ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)))).sub (ht.comp continuous_fst)
      |>.smul continuous_snd)

private theorem continuous_joinedHyperbolicCenteredKernelDeriv {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (τ mass : ℝ) (v : Space) :
    Continuous (fun q : Space × Space ↦ joinedHyperbolicCenteredKernelDeriv φ τ mass v q.1 q.2) := by
  unfold joinedHyperbolicCenteredKernelDeriv
  have h := (contDiff_joinedHyperbolicKernel hφ τ mass).continuous_fderiv (by simp)
  have hg : Continuous (fun q : Space × Space ↦ ((0 : Space), joinedHyperboloidBoost q.2 q.1)) :=
    continuous_const.prodMk (continuous_boost_pair.comp (continuous_snd.prodMk continuous_fst))
  exact (h.comp hg).clm_apply continuous_const

/-- Row and column pointwise domination by the same hyperbolic ball bound. -/
theorem abs_joinedHyperbolicCenteredKernelDeriv_le {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0)
    {M τ mass : ℝ} (hM : ∀ s, |deriv φ s| ≤ M) (hτ : 0 < τ) (hm : 0 < mass)
    (v x y : Space) :
    |joinedHyperbolicCenteredKernelDeriv φ τ mass v x y| ≤
      (hyperbolicChartBall x (2 * τ)).indicator (fun _ ↦ 2 * M * ‖v‖ / (τ * mass)) y := by
  have hd := (hasDerivAt_joinedHyperbolicKernel_centered hφ τ mass v x y)
  have he : joinedHyperbolicCenteredKernelDeriv φ τ mass v x y =
      deriv (fun t : ℝ ↦ joinedHyperbolicKernel φ τ mass (t • v)
        (joinedHyperboloidBoost y x)) 0 := by
    rw [← hd.deriv]
    apply congrArg (fun f : ℝ → ℝ ↦ deriv f 0)
    funext t
    have hi := joinedHyperboloidBoost_neg_inverse (t • v) (-x)
    rw [neg_neg] at hi
    simpa only [hi] using (joinedHyperbolicKernel_boost φ τ mass
      (joinedHyperboloidBoost (t • v) (-x)) y x).symm
  have h := abs_deriv_joinedHyperbolicKernel_at_pole_le hφ hcut hM hτ hm
    v (joinedHyperboloidBoost y x)
  rw [← he] at h
  have hmem : joinedHyperboloidBoost y x ∈ hyperbolicChartBall 0 (2 * τ) ↔
      y ∈ hyperbolicChartBall x (2 * τ) := by
    change hyperbolicChartDist (joinedHyperboloidBoost y x) 0 < 2 * τ ↔
      hyperbolicChartDist y x < 2 * τ
    rw [← boost_center x, hyperbolicChartDist_boost]
  by_cases hy : y ∈ hyperbolicChartBall x (2 * τ)
  · rw [indicator_of_mem hy]
    rwa [indicator_of_mem (hmem.mpr hy)] at h
  · rw [indicator_of_notMem hy]
    rwa [indicator_of_notMem (mt hmem.mp hy)] at h

private theorem measure_ne_top_hyperbolicChartBall (x : Space) (r : ℝ) :
    hyperbolicChartVolume (hyperbolicChartBall x r) ≠ (⊤ : ℝ≥0∞) := by
  rw [hyperbolicChartVolume_ball x r]
  exact ((hyperbolicChartVolume_le_euclidean _).trans_lt measure_ball_lt_top).ne

/-- The row and column integrals of the absolute centered derivative are
both bounded by the same ball-volume to normalizing-mass ratio. -/
theorem integral_abs_joinedHyperbolicCenteredKernelDeriv_le {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0)
    {M τ mass : ℝ} (hM : ∀ s, |deriv φ s| ≤ M) (hτ : 0 < τ) (hm : 0 < mass)
    (v c : Space) :
    (∫ y, |joinedHyperbolicCenteredKernelDeriv φ τ mass v c y| ∂hyperbolicChartVolume) ≤
        hyperbolicChartVolume.real (hyperbolicChartBall 0 (2 * τ)) * (2 * M * ‖v‖ / (τ * mass)) ∧
    (∫ x, |joinedHyperbolicCenteredKernelDeriv φ τ mass v x c| ∂hyperbolicChartVolume) ≤
        hyperbolicChartVolume.real (hyperbolicChartBall 0 (2 * τ)) * (2 * M * ‖v‖ / (τ * mass)) := by
  let b := 2 * M * ‖v‖ / (τ * mass)
  let S := hyperbolicChartBall c (2 * τ)
  have hs : MeasurableSet S := measurableSet_hyperbolicChartBall _ _
  have hb : Integrable (S.indicator (fun _ ↦ b)) hyperbolicChartVolume := by
    apply (integrable_indicator_iff hs).mpr
    let _ : IsFiniteMeasure (hyperbolicChartVolume.restrict S) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (measure_ne_top_hyperbolicChartBall _ _).lt_top⟩
    exact integrable_const _
  have hin : (∫ y, S.indicator (fun _ ↦ b) y ∂hyperbolicChartVolume) =
      hyperbolicChartVolume.real (hyperbolicChartBall 0 (2 * τ)) * b := by
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul]
    congr 1
    unfold S Measure.real
    rw [hyperbolicChartVolume_ball c, hyperbolicChartVolume_ball 0]
  rw [← hin]
  constructor
  · refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) hb
      (.of_forall fun y ↦ abs_joinedHyperbolicCenteredKernelDeriv_le hφ hcut hM hτ hm v c y)
  · refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) hb ?_
    exact Eventually.of_forall fun x ↦ by
      have he : (hyperbolicChartBall x (2 * τ)).indicator (fun _ ↦ b) c =
          S.indicator (fun _ ↦ b) x := by
        simp only [S, indicator, hyperbolicChartBall, mem_ofPred_eq, hyperbolicChartDist_comm c x]
      rw [← he]
      exact abs_joinedHyperbolicCenteredKernelDeriv_le hφ hcut hM hτ hm v x c

private theorem ball_euclidean_volume_real (r : ℝ) (hr : 0 ≤ r) :
    (volume : Measure Space).real (ball 0 r) =
      r ^ 3 * (volume : Measure Space).real (ball 0 1) := by
  rw [Measure.real, Measure.addHaar_ball volume _ hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [Space, finrank_euclideanSpace, Fintype.card_fin, Measure.real]

private theorem sinh_le_bound {r : ℝ} (hr : 0 < r) (hr₂ : r ≤ 2) :
    Real.sinh r ≤ r * Real.cosh 2 := by
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hr
    Real.continuous_sinh.continuousOn (fun x _ ↦ Real.hasDerivAt_sinh x)
  rw [Real.sinh_zero, sub_zero, sub_zero] at he
  have h := Real.cosh_le_cosh.mpr
    (show |t| ≤ |(2 : ℝ)| by rw [abs_of_pos ht.1, abs_of_nonneg zero_le_two]; exact ht.2.le.trans hr₂)
  rw [he] at h
  exact (div_le_iff₀ hr).mp h |>.trans_eq (mul_comm _ _)

private theorem volume_hyperbolicChartBall_twice_le {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) :
    hyperbolicChartVolume.real (hyperbolicChartBall 0 (2 * τ)) ≤
      (2 * τ * Real.cosh 2) ^ 3 * (volume : Measure Space).real (ball 0 1) := by
  have hB := sinh_le_bound (r := 2 * τ) (by positivity) (by linarith only [hτ₁])
  have h := (hyperbolicChartVolume_le_euclidean (ball 0 (Real.sinh (2 * τ)))).trans
    (measure_mono (ball_subset_ball hB))
  have h' := ENNReal.toReal_mono measure_ball_lt_top.ne h
  change hyperbolicChartVolume.real (ball 0 (Real.sinh (2 * τ))) ≤
    (volume : Measure Space).real (ball 0 (2 * τ * Real.cosh 2)) at h'
  rw [ball_euclidean_volume_real _ (by positivity)] at h'
  rw [show hyperbolicChartVolume.real (hyperbolicChartBall 0 (2 * τ)) =
    hyperbolicChartVolume.real (ball 0 (Real.sinh (2 * τ))) from
      congrArg ENNReal.toReal (hyperbolicChartVolume_ball 0 (2 * τ))]
  exact h'

private theorem volume_hyperbolicChartBall_half_ge {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) :
    (Real.cosh 1)⁻¹ * ((τ / 2) ^ 3 * (volume : Measure Space).real (ball 0 1)) ≤
      hyperbolicChartVolume.real (hyperbolicChartBall 0 (τ / 2)) := by
  let B := ball (0 : Space) (Real.sinh (τ / 2))
  have hT (x : Space) (hx : x ∈ B) : joinedHyperboloidTime x ≤ Real.cosh 1 := by
    have hn : ‖x‖ < Real.sinh (τ / 2) := by
      simpa only [B, mem_ball_iff_norm, sub_zero] using hx
    rw [joinedHyperboloidTime, ← Real.cosh_arsinh]
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg (Real.arsinh_nonneg_iff.mpr (norm_nonneg x)), abs_one, ← Real.arsinh_sinh 1]
    exact Real.arsinh_le_arsinh.mpr (hn.le.trans (Real.sinh_le_sinh.mpr (by linarith only [hτ₁])))
  have hB : ENNReal.ofReal (Real.cosh 1)⁻¹ * volume B ≤ hyperbolicChartVolume B := by
    rw [← setLIntegral_const, hyperbolicChartVolume, withDensity_apply _ measurableSet_ball]
    exact setLIntegral_mono' measurableSet_ball fun x hx ↦
      ENNReal.ofReal_le_ofReal (inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (hT x hx))
  have h' := ENNReal.toReal_mono
    ((hyperbolicChartVolume_le_euclidean B).trans_lt measure_ball_lt_top).ne hB
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (Real.cosh_pos _).le)] at h'
  have hs := Real.self_le_sinh_iff.mpr (show 0 ≤ τ / 2 by positivity)
  have hv : (volume : Measure Space).real (ball 0 (τ / 2)) ≤ volume.real B :=
    measureReal_mono (ball_subset_ball hs) measure_ball_lt_top.ne
  rw [ball_euclidean_volume_real _ (by positivity)] at hv
  rw [show hyperbolicChartVolume.real (hyperbolicChartBall 0 (τ / 2)) =
    (hyperbolicChartVolume B).toReal from
      congrArg ENNReal.toReal (hyperbolicChartVolume_ball 0 (τ / 2))]
  exact (mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr (Real.cosh_pos _).le)).trans h'

private theorem mul_volume_half_le_joinedHyperbolicKernelMass {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0) (hφ₀ : ∀ s, 0 ≤ φ s)
    {m τ : ℝ} (hm : ∀ s ∈ Icc (0 : ℝ) (1 / 4), m ≤ φ s) (hτ : 0 < τ) :
    m * hyperbolicChartVolume.real (hyperbolicChartBall 0 (τ / 2)) ≤
      joinedHyperbolicKernelMass φ τ := by
  let S := hyperbolicChartBall (0 : Space) (τ / 2)
  have hs : MeasurableSet S := measurableSet_hyperbolicChartBall _ _
  have hcont : Continuous (fun q : Space × Space ↦ joinedHyperbolicKernel φ τ 1 q.1 q.2) :=
    (contDiff_joinedHyperbolicKernel hφ τ 1).continuous
  have hg : Continuous (fun y : Space ↦ ((0 : Space), y)) :=
    continuous_const.prodMk continuous_id
  have hc : Continuous (joinedHyperbolicKernel φ τ 1 0) := by
    change Continuous ((fun q : Space × Space ↦ joinedHyperbolicKernel φ τ 1 q.1 q.2) ∘
      (fun y : Space ↦ ((0 : Space), y)))
    exact Continuous.comp hcont hg
  have hi := hc.integrable_of_hasCompactSupport (μ := hyperbolicChartVolume) (joinedHyperbolicKernel_hasCompactSupport hcut hτ 1 0)
  have hj : Integrable (S.indicator (fun _ ↦ m)) hyperbolicChartVolume := by
    apply (integrable_indicator_iff hs).mpr
    let _ : IsFiniteMeasure (hyperbolicChartVolume.restrict S) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (measure_ne_top_hyperbolicChartBall _ _).lt_top⟩
    exact integrable_const _
  have hpt : ∀ y, S.indicator (fun _ ↦ m) y ≤ joinedHyperbolicKernel φ τ 1 0 y := by
    intro y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]
      change m ≤ φ (hyperbolicChartDist (0 : Space) y ^ 2 / τ ^ 2) / 1
      rw [div_one, hyperbolicChartDist_comm 0 y]
      apply hm _
      constructor
      · positivity
      · apply (div_le_iff₀ (sq_pos_of_pos hτ)).mpr
        have hy' : hyperbolicChartDist y 0 < τ / 2 := hy
        have h := pow_le_pow_left₀ (hyperbolicChartDist_nonneg y 0) hy'.le 2
        exact h.trans_eq (by ring)
    · rw [indicator_of_notMem hy]
      exact div_nonneg (hφ₀ _) zero_le_one
  simpa only [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_comm _ m,
    S, joinedHyperbolicKernelMass] using integral_mono hj hi hpt

/-- Both Schur bounds for the actual normalized kernel have a common
inverse-width constant, depending only on the profile bounds. -/
theorem schur_joinedHyperbolicCenteredKernelDeriv_le {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0) (hφ₀ : ∀ s, 0 ≤ φ s)
    {m M τ : ℝ} (hm : 0 < m) (hp : ∀ s ∈ Icc (0 : ℝ) (1 / 4), m ≤ φ s)
    (hM : ∀ s, |deriv φ s| ≤ M) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (v c : Space) :
    let A := 128 * (Real.cosh 2) ^ 3 * Real.cosh 1 * M * ‖v‖ / (m * τ)
    (∫ y, |joinedHyperbolicCenteredKernelDeriv φ τ (joinedHyperbolicKernelMass φ τ) v c y|
        ∂hyperbolicChartVolume) ≤ A ∧
    (∫ x, |joinedHyperbolicCenteredKernelDeriv φ τ (joinedHyperbolicKernelMass φ τ) v x c|
        ∂hyperbolicChartVolume) ≤ A := by
  let mass := joinedHyperbolicKernelMass φ τ
  have hmass : 0 < mass := joinedHyperbolicKernelMass_pos hφ hφ₀ hcut
    (hm.trans_le (hp 0 (by norm_num))) hτ
  have hM₀ := (abs_nonneg (deriv φ 0)).trans (hM 0)
  have hlo := (mul_le_mul_of_nonneg_left (volume_hyperbolicChartBall_half_ge hτ hτ₁)
    hm.le).trans (mul_volume_half_le_joinedHyperbolicKernelMass hφ hcut hφ₀ hp hτ)
  let C := 64 * (Real.cosh 2) ^ 3 * Real.cosh 1 / m
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hvol : hyperbolicChartVolume.real (hyperbolicChartBall 0 (2 * τ)) ≤ C * mass := by
    refine (volume_hyperbolicChartBall_twice_le hτ hτ₁).trans ?_
    refine (mul_le_mul_of_nonneg_left hlo hC).trans_eq' ?_
    dsimp only [C]
    field_simp [hm.ne', (Real.cosh_pos 1).ne']
    ring
  have h := integral_abs_joinedHyperbolicCenteredKernelDeriv_le hφ hcut hM hτ hmass v c
  have h' := mul_le_mul_of_nonneg_right hvol (show 0 ≤ 2 * M * ‖v‖ / (τ * mass) by positivity)
  have he : C * mass * (2 * M * ‖v‖ / (τ * mass)) =
      128 * (Real.cosh 2) ^ 3 * Real.cosh 1 * M * ‖v‖ / (m * τ) := by
    dsimp only [C]
    field_simp [hm.ne', hτ.ne', hmass.ne']
    ring
  exact ⟨h.1.trans (h'.trans_eq he), h.2.trans (h'.trans_eq he)⟩

/-- The angular marginal of the periodized directional kernel. -/
@[expose] noncomputable def joinedHyperbolicAngleMeasure (p : ℝ)
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (τ η : ℝ) :
    Measure (AddCircle p × AddCircle p) :=
  (acousticPeriodicKernel p k v w τ η).map Prod.snd

/-- The angular marginal is a probability measure. -/
theorem isProbabilityMeasure_joinedHyperbolicAngleMeasure (p : ℝ)
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (τ η : ℝ) :
    IsProbabilityMeasure (joinedHyperbolicAngleMeasure p k v w τ η) := by
  let ν := acousticPeriodicKernel p k v w τ η
  have h := acoustic_directional_average_eq_integral_periodicKernel k v w τ η
    (f := fun _ : AcousticCylinder p ↦ (1 : ℝ)) continuous_const 0
  rw [acoustic_directional_average_const, integral_const, smul_eq_mul, mul_one] at h
  have hν : ν.real univ = 1 := h.symm
  have ht : ν univ ≠ (⊤ : ℝ≥0∞) := (ENNReal.toReal_ne_zero.mp (by rw [← Measure.real, hν]; norm_num)).2
  refine ⟨?_⟩
  rw [joinedHyperbolicAngleMeasure, Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ]
  have he := ENNReal.ofReal_toReal ht
  change ENNReal.ofReal (ν.real univ) = ν univ at he
  simpa only [hν, ENNReal.ofReal_one] using he.symm

/-- The actual ball average factors into its spatial kernel and the angular
probability measure. -/
theorem joinedHyperbolicTorusAverage_eq_angular_marginal {p : ℝ}
    (φ : ℝ → ℝ) (τ mass : ℝ) (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {f : (AddCircle p × AddCircle p) → Space → ℝ} (hf : Continuous (uncurry f))
    (θ : AddCircle p × AddCircle p) (x : Space) :
    joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ mass k v w η f θ x =
      ∫ y, joinedHyperbolicKernel φ τ mass x y *
        (∫ a, f (θ + a) y ∂joinedHyperbolicAngleMeasure p k v w τ η) ∂hyperbolicChartVolume := by
  rw [joinedHyperbolicTorusAverage_eq_integral_periodicKernel _ _ _ _ _ _ _ _ hf]
  apply integral_congr_ae
  refine Eventually.of_forall fun y ↦ congrArg (fun t : ℝ ↦ joinedHyperbolicKernel φ τ mass x y * t) ?_
  have hc : Continuous (fun a : AddCircle p × AddCircle p ↦ f (θ + a) y) :=
    hf.comp ((continuous_const.add continuous_id).prodMk continuous_const)
  rw [joinedHyperbolicAngleMeasure, integral_map measurable_snd.aemeasurable hc.aestronglyMeasurable]

/-- Differentiating a family of fields in the actual ball average averages
its field derivative, with a fixed center and fixed widths. -/
theorem hasDerivAt_joinedHyperbolicTorusAverage_field {p : ℝ} [Fact (0 < p)]
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0)
    {τ : ℝ} (hτ : 0 < τ) (mass : ℝ) (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {f g : ℝ → (AddCircle p × AddCircle p) → Space → ℝ}
    (hf : Continuous (fun q : ℝ × ((AddCircle p × AddCircle p) × Space) ↦ f q.1 q.2.1 q.2.2))
    (hg : Continuous (fun q : ℝ × ((AddCircle p × AddCircle p) × Space) ↦ g q.1 q.2.1 q.2.2))
    (hd : ∀ t a y, HasDerivAt (fun s ↦ f s a y) (g t a y) t)
    (θ : AddCircle p × AddCircle p) (x : Space) (t : ℝ) :
    HasDerivAt (fun s ↦ joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ mass
      k v w η (f s) θ x)
      (joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ mass k v w η (g t) θ x) t := by
  let T := AddCircle p × AddCircle p
  let S := hyperbolicChartClosedBall x τ
  let μ := Measure.comap (Subtype.val : S → Space) hyperbolicChartVolume
  let ν := joinedHyperbolicAngleMeasure p k v w τ η
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_joinedHyperbolicAngleMeasure p k v w τ η
  have hc : IsCompact S := isCompact_hyperbolicChartClosedBall x τ
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hc
  have hs : MeasurableSet S := measurableSet_hyperbolicChartClosedBall x τ
  let _ : IsFiniteMeasure μ := ⟨by
    rw [comap_subtypeVal_apply hs, image_univ, Subtype.range_coe]
    exact hc.measure_lt_top⟩
  let K := joinedHyperbolicKernel φ τ mass x
  have hK : Continuous K := by
    have H : Continuous (fun q : Space × Space ↦ joinedHyperbolicKernel φ τ mass q.1 q.2) :=
      (contDiff_joinedHyperbolicKernel hφ τ mass).continuous
    change Continuous ((fun q : Space × Space ↦ joinedHyperbolicKernel φ τ mass q.1 q.2) ∘
      (fun y : Space ↦ (x, y)))
    exact H.comp (continuous_const.prodMk continuous_id)
  let F := fun s (q : S × T) ↦ K q.1 * f s (θ + q.2) q.1
  let G := fun s (q : S × T) ↦ K q.1 * g s (θ + q.2) q.1
  have hArg : Continuous (fun q : ℝ × (S × T) ↦
      (q.1, (θ + q.2.2, (q.2.1 : Space)))) :=
    continuous_fst.prodMk ((continuous_const.add (continuous_snd.comp continuous_snd)).prodMk
      (continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)))
  have hKer : Continuous (fun q : ℝ × (S × T) ↦ K q.2.1) :=
    hK.comp (continuous_subtypeVal.comp (continuous_fst.comp continuous_snd))
  have hF : Continuous (uncurry F) := hKer.mul (hf.comp hArg)
  have hG : Continuous (uncurry G) := hKer.mul (hg.comp hArg)
  have hInt (a : T → Space → ℝ) (ha : Continuous (uncurry a)) :
      joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ mass k v w η a θ x =
        ∫ q : S × T, K q.1 * a (θ + q.2) q.1 ∂μ.prod ν := by
    rw [joinedHyperbolicTorusAverage_eq_angular_marginal _ _ _ _ _ _ _ ha]
    have hJ : Continuous (fun q : S × T ↦ K q.1 * a (θ + q.2) q.1) :=
      (hK.comp (continuous_subtypeVal.comp continuous_fst)).mul
        (ha.comp ((continuous_const.add continuous_snd).prodMk (continuous_subtypeVal.comp continuous_fst)))
    rw [integral_prod _ (hJ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp_rw [integral_const_mul]
    rw [integral_subtype_comap hs (fun y : Space ↦ K y * ∫ d, a (θ + d) y ∂ν)]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hn : τ ≤ hyperbolicChartDist x y := by
      rw [hyperbolicChartDist_comm x y]
      exact le_of_lt (lt_of_not_ge hy)
    have hk : K y = 0 := joinedHyperbolicKernel_eq_zero_of_width_le hcut hτ mass hn
    rw [hk, zero_mul]
  have hf' (s : ℝ) : Continuous (uncurry (f s)) := hf.comp (continuous_const.prodMk continuous_id)
  have hg' (s : ℝ) : Continuous (uncurry (g s)) := hg.comp (continuous_const.prodMk continuous_id)
  have he : (fun s ↦ joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ mass
      k v w η (f s) θ x) = fun s ↦ ∫ q : S × T, F s q ∂μ.prod ν :=
    funext fun s ↦ hInt (f s) (hf' s)
  rw [he, hInt (g t) (hg' t)]
  exact hasDerivAt_compact_integral hF hG (fun s q ↦ (hd s (θ + q.2) q.1).const_mul _) t

private theorem acousticAngleStep_add' (p : ℝ) (b : ℝ × ℝ) (s t : ℝ) :
    acousticAngleStep p b (s + t) = acousticAngleStep p b s + acousticAngleStep p b t := by
  simp only [acousticAngleStep, add_mul, AddCircle.coe_add, Prod.mk_add_mk]

/-- The normalized ball average commutes with the angular derivative along the fixed translation
direction, including the derivative in the slow time. -/
theorem hasDerivAt_joinedHyperbolicTorusAverage_angle {p : ℝ} [Fact (0 < p)]
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0)
    {τ : ℝ} (hτ : 0 < τ) (mass : ℝ) (k : AcousticAverageProfile) (v w b : ℝ × ℝ) (η : ℝ)
    {f g : (AddCircle p × AddCircle p) → Space → ℝ}
    (hf : Continuous (uncurry f)) (hg : Continuous (uncurry g))
    (hd : ∀ a y, HasDerivAt (fun s ↦ f (a + acousticAngleStep p b s) y) (g a y) 0)
    (θ : AddCircle p × AddCircle p) (x : Space) :
    HasDerivAt (fun s ↦ joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ mass
      k v w η f (θ + acousticAngleStep p b s) x)
      (joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ mass k v w η g θ x) 0 := by
  have hstep : Continuous (acousticAngleStep p b) := by
    unfold acousticAngleStep
    exact ((AddCircle.continuous_mk' p).comp (continuous_id.mul continuous_const)).prodMk
      ((AddCircle.continuous_mk' p).comp (continuous_id.mul continuous_const))
  let F := fun s a y ↦ f (a + acousticAngleStep p b s) y
  let G := fun s a y ↦ g (a + acousticAngleStep p b s) y
  have hc : Continuous (fun q : ℝ × ((AddCircle p × AddCircle p) × Space) ↦
      (q.2.1 + acousticAngleStep p b q.1, q.2.2)) :=
    ((continuous_fst.comp continuous_snd).add (hstep.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_snd)
  have hD (s : ℝ) (a : AddCircle p × AddCircle p) (y : Space) :
      HasDerivAt (fun t ↦ F t a y) (G s a y) s := by
    have hs := HasDerivAt.comp_of_eq s (hd (a + acousticAngleStep p b s) y)
      ((hasDerivAt_id s).sub_const s) (by simp only [id_eq, sub_self])
    rw [mul_one] at hs
    exact hs.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      change f (a + acousticAngleStep p b t) y =
        f (a + acousticAngleStep p b s + acousticAngleStep p b (t - s)) y
      rw [add_assoc, ← acousticAngleStep_add', show s + (t - s) = t by ring])
  have h := hasDerivAt_joinedHyperbolicTorusAverage_field hφ hcut hτ mass k v w η
    (f := F) (g := G) (hf.comp hc) (hg.comp hc) hD θ x 0
  have hzero : acousticAngleStep p b 0 = 0 := by simp [acousticAngleStep]
  have hG : G 0 = g := by
    funext a y
    simp only [G, hzero, add_zero]
  rw [hG] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
    joinedHyperbolicTorusAverage_angle_add φ τ mass k v w η f θ (acousticAngleStep p b s) x)

/-- Differentiating the average along a curve of boosts transfers that
derivative to the boosted field under the averaging integral. -/
theorem hasDerivAt_joinedHyperbolicTorusAverage_boost {p : ℝ} [Fact (0 < p)]
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0)
    {τ : ℝ} (hτ : 0 < τ) (mass : ℝ) (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {c : ℝ → Space} (hc : Continuous c)
    {f : (AddCircle p × AddCircle p) → Space → ℝ} (hf : Continuous (uncurry f))
    {g : ℝ → (AddCircle p × AddCircle p) → Space → ℝ}
    (hg : Continuous (fun q : ℝ × ((AddCircle p × AddCircle p) × Space) ↦ g q.1 q.2.1 q.2.2))
    (hd : ∀ s a y, HasDerivAt (fun t ↦ f a (joinedHyperboloidBoost y (c t))) (g s a y) s)
    (θ : AddCircle p × AddCircle p) (x : Space) (s : ℝ) :
    HasDerivAt (fun t ↦ joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ mass
      k v w η f θ (joinedHyperboloidBoost x (c t)))
      (joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ mass k v w η (g s) θ x) s := by
  have hArg : Continuous (fun q : ℝ × ((AddCircle p × AddCircle p) × Space) ↦
      (q.2.1, joinedHyperboloidBoost q.2.2 (c q.1))) :=
    (continuous_fst.comp continuous_snd).prodMk
      (continuous_boost_pair.comp ((continuous_snd.comp continuous_snd).prodMk (hc.comp continuous_fst)))
  have h := hasDerivAt_joinedHyperbolicTorusAverage_field hφ hcut hτ mass k v w η
    (f := fun t a y ↦ f a (joinedHyperboloidBoost y (c t))) (hf.comp hArg) hg hd θ x s
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦
    joinedHyperbolicTorusAverage_boost φ τ mass k v w η f θ x (c t))

/-- The normalized ball average is a contraction for the supremum bound. -/
theorem abs_joinedHyperbolicTorusAverage_le {p : ℝ} {φ : ℝ → ℝ} {τ : ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφ₀ : ∀ t, 0 ≤ φ t) (hcut : ∀ s ≥ 1, φ s = 0)
    (hφpos : 0 < φ 0) (hτ : 0 < τ)
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {f : (AddCircle p × AddCircle p) → Space → ℝ} (hf : Continuous (uncurry f))
    {C : ℝ} (hC : ∀ a y, |f a y| ≤ C) (θ : AddCircle p × AddCircle p) (x : Space) :
    |joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ (joinedHyperbolicKernelMass φ τ)
      k v w η f θ x| ≤ C := by
  let mass := joinedHyperbolicKernelMass φ τ
  have hm : 0 < mass := joinedHyperbolicKernelMass_pos hφ hφ₀ hcut hφpos hτ
  let ν := joinedHyperbolicAngleMeasure p k v w τ η
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_joinedHyperbolicAngleMeasure p k v w τ η
  let K := joinedHyperbolicKernel φ τ mass x
  have hK₀ (y : Space) : 0 ≤ K y := div_nonneg (hφ₀ _) hm.le
  have hK : Continuous K := by
    change Continuous ((fun q : Space × Space ↦ joinedHyperbolicKernel φ τ mass q.1 q.2) ∘
      (fun y : Space ↦ (x, y)))
    exact (contDiff_joinedHyperbolicKernel hφ τ mass).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hKi := hK.integrable_of_hasCompactSupport (μ := hyperbolicChartVolume) (joinedHyperbolicKernel_hasCompactSupport hcut hτ mass x)
  rw [joinedHyperbolicTorusAverage_eq_angular_marginal _ _ _ _ _ _ _ hf]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ y, K y * C ∂hyperbolicChartVolume := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) (hKi.mul_const C) ?_
      exact Eventually.of_forall fun y ↦ by
        change |K y * (∫ a, f (θ + a) y ∂ν)| ≤ K y * C
        rw [abs_mul, abs_of_nonneg (hK₀ y)]
        apply mul_le_mul_of_nonneg_left _ (hK₀ y)
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_of_norm_le (μ := ν) (integrable_const C)
          (Eventually.of_forall fun a ↦ by rw [Real.norm_eq_abs]; exact hC (θ + a) y)).trans_eq
            (by simp)
    _ = C := by
      rw [integral_mul_const]
      change (∫ y, joinedHyperbolicKernel φ τ (joinedHyperbolicKernelMass φ τ) x y
        ∂hyperbolicChartVolume) * C = C
      rw [integral_joinedHyperbolicKernel_eq_one hm.ne', one_mul]

private theorem integrable_abs_joinedHyperbolicCenteredKernelDeriv {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0)
    {M τ mass : ℝ} (hM : ∀ s, |deriv φ s| ≤ M) (hτ : 0 < τ) (hm : 0 < mass)
    (v c : Space) :
    Integrable (fun y ↦ |joinedHyperbolicCenteredKernelDeriv φ τ mass v c y|)
      hyperbolicChartVolume ∧
    Integrable (fun x ↦ |joinedHyperbolicCenteredKernelDeriv φ τ mass v x c|)
      hyperbolicChartVolume := by
  let b := 2 * M * ‖v‖ / (τ * mass)
  let S := hyperbolicChartBall c (2 * τ)
  have hs : MeasurableSet S := measurableSet_hyperbolicChartBall _ _
  have hb : Integrable (S.indicator (fun _ ↦ b)) hyperbolicChartVolume := by
    apply (integrable_indicator_iff hs).mpr
    let _ : IsFiniteMeasure (hyperbolicChartVolume.restrict S) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (measure_ne_top_hyperbolicChartBall _ _).lt_top⟩
    exact integrable_const _
  have h := continuous_joinedHyperbolicCenteredKernelDeriv hφ τ mass v
  constructor
  · refine hb.mono' ((h.comp (continuous_const.prodMk continuous_id)).abs.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      exact abs_joinedHyperbolicCenteredKernelDeriv_le hφ hcut hM hτ hm v c y
  · refine hb.mono' ((h.comp (continuous_id.prodMk continuous_const)).abs.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      have he : (hyperbolicChartBall x (2 * τ)).indicator (fun _ ↦ b) c =
          S.indicator (fun _ ↦ b) x := by
        simp only [S, indicator, hyperbolicChartBall, mem_ofPred_eq, hyperbolicChartDist_comm c x]
      rw [← he]
      exact abs_joinedHyperbolicCenteredKernelDeriv_le hφ hcut hM hτ hm v x c

/-- The density ratio pays for the inverse width in each centered derivative
Schur integral. The chart hypotheses are uniform at both integration centers. -/
theorem schur_hyperbolicBallRho_centeredKernelDeriv_mul_ratio_le
    (ε : ℝ) (N : ℕ) {ψ : ℝ → ℝ} (hψ : ∀ s, 0 ≤ ψ s) (ystar : Space)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0) (hφ₀ : ∀ s, 0 ≤ φ s)
    {m M τ B : ℝ} (hm : 0 < m) (hp : ∀ s ∈ Icc (0 : ℝ) (1 / 4), m ≤ φ s)
    (hM : ∀ s, |deriv φ s| ≤ M) (hτ : 0 < τ) (hτ₁ : 2 * τ ≤ 1) (hB : 0 ≤ B)
    (hscale : B * ((2 * τ) * Real.cosh 2) ≤ 1)
    (hd : ∀ c y : Space, y ∈ closedBall 0 (Real.sinh (2 * τ)) →
      DifferentiableAt ℝ (fun u ↦ Real.log
        (hyperbolicBallRho ε N ψ ystar (joinedHyperboloidBoost u (-c)))) y)
    (hgrad : ∀ c y : Space, y ∈ closedBall 0 (Real.sinh (2 * τ)) →
      ‖fderiv ℝ (fun u ↦ Real.log
        (hyperbolicBallRho ε N ψ ystar (joinedHyperboloidBoost u (-c)))) y‖ ≤ B)
    (v c : Space) :
    let ρ := hyperbolicBallRho ε N ψ ystar
    let D := joinedHyperbolicCenteredKernelDeriv φ τ (joinedHyperbolicKernelMass φ τ) v
    let A := 256 * Real.cosh 2 ^ 4 * Real.cosh 1 * M * ‖v‖ * B / m
    (∫ y, |D c y * (Real.sqrt (ρ y / ρ c) - 1)| ∂hyperbolicChartVolume) ≤ A ∧
    (∫ x, |D x c * (Real.sqrt (ρ c / ρ x) - 1)| ∂hyperbolicChartVolume) ≤ A := by
  let mass := joinedHyperbolicKernelMass φ τ
  let ρ := hyperbolicBallRho ε N ψ ystar
  let D := joinedHyperbolicCenteredKernelDeriv φ τ mass v
  let a := B * ((2 * τ) * Real.cosh 2)
  let A := 256 * Real.cosh 2 ^ 4 * Real.cosh 1 * M * ‖v‖ * B / m
  change (∫ y, |D c y * (Real.sqrt (ρ y / ρ c) - 1)| ∂hyperbolicChartVolume) ≤ A ∧
    (∫ x, |D x c * (Real.sqrt (ρ c / ρ x) - 1)| ∂hyperbolicChartVolume) ≤ A
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hmass : 0 < mass := joinedHyperbolicKernelMass_pos hφ hφ₀ hcut
    (hm.trans_le (hp 0 (by norm_num))) hτ
  have hpt (x y : Space) : |D x y * (Real.sqrt (ρ y / ρ x) - 1)| ≤ |D x y| * a := by
    by_cases hxy : y ∈ hyperbolicChartBall x (2 * τ)
    · rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact abs_sqrt_hyperbolicBallRho_ratio_sub_one_le ε N hψ ystar x
        (by positivity : 0 < 2 * τ) hτ₁ hB hscale (hd x) (hgrad x)
        (show hyperbolicChartDist y x ≤ 2 * τ from (show hyperbolicChartDist y x < 2 * τ from hxy).le)
    · have hz := abs_joinedHyperbolicCenteredKernelDeriv_le hφ hcut hM hτ hmass v x y
      rw [indicator_of_notMem hxy] at hz
      have he : D x y = 0 := abs_eq_zero.mp (le_antisymm hz (abs_nonneg _))
      simp only [he, zero_mul, abs_zero, le_refl]
  have hi := integrable_abs_joinedHyperbolicCenteredKernelDeriv hφ hcut hM hτ hmass v c
  have hSchur := schur_joinedHyperbolicCenteredKernelDeriv_le hφ hcut hφ₀ hm hp hM hτ
    (by linarith only [hτ₁]) v c
  have hcancel :
      (128 * Real.cosh 2 ^ 3 * Real.cosh 1 * M * ‖v‖ / (m * τ)) * a = A := by
    dsimp only [a, A]
    field_simp [hm.ne', hτ.ne']
    ring
  constructor
  · refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (hi.1.mul_const a) (Eventually.of_forall (hpt c))).trans ?_
    rw [integral_mul_const]
    exact (mul_le_mul_of_nonneg_right hSchur.1 ha).trans_eq hcancel
  · refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (hi.2.mul_const a) (Eventually.of_forall fun x ↦ hpt x c)).trans ?_
    rw [integral_mul_const]
    exact (mul_le_mul_of_nonneg_right hSchur.2 ha).trans_eq hcancel

private theorem sq_integral_mul_le_integral_mul_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {K f : X → ℝ} (hK : ∀ y, 0 ≤ K y)
    (hi : Integrable K μ) (hm : (∫ y, K y ∂μ) = 1)
    (h₁ : Integrable (fun y ↦ K y * f y) μ)
    (h₂ : Integrable (fun y ↦ K y * f y ^ 2) μ) :
    (∫ y, K y * f y ∂μ) ^ 2 ≤ ∫ y, K y * f y ^ 2 ∂μ := by
  let a := ∫ y, K y * f y ∂μ
  have hN : (0 : ℝ) ≤ ∫ y, K y * (f y - a) ^ 2 ∂μ :=
    integral_nonneg (fun y ↦ mul_nonneg (hK y) (sq_nonneg _))
  have he : (∫ y, (K y * f y ^ 2 - (2 * a) * (K y * f y)) + a ^ 2 * K y ∂μ) =
      (∫ y, K y * f y ^ 2 ∂μ) - (2 * a) * (∫ y, K y * f y ∂μ) + a ^ 2 := by
    calc
      _ = (∫ y, K y * f y ^ 2 - (2 * a) * (K y * f y) ∂μ) +
          ∫ y, a ^ 2 * K y ∂μ := integral_add (h₂.sub (h₁.const_mul _)) (hi.const_mul _)
      _ = _ := by
        have hs : (∫ y, K y * f y ^ 2 - (2 * a) * (K y * f y) ∂μ) =
            (∫ y, K y * f y ^ 2 ∂μ) - ∫ y, (2 * a) * (K y * f y) ∂μ :=
          integral_sub h₂ (h₁.const_mul _)
        rw [hs, integral_const_mul, integral_const_mul, hm, mul_one]
  rw [show (fun y ↦ K y * (f y - a) ^ 2) =
      (fun y ↦ (K y * f y ^ 2 - (2 * a) * (K y * f y)) + a ^ 2 * K y) from
    funext fun y ↦ by ring, he] at hN
  change a ^ 2 ≤ _
  change 0 ≤ (∫ y, K y * f y ^ 2 ∂μ) - (2 * a) * a + a ^ 2 at hN
  linarith only [hN]

/-- The normalized spatial kernel contracts the squared integral of a
continuous compactly supported field. -/
theorem integral_sq_joinedHyperbolicKernel_average_le {φ : ℝ → ℝ} {τ : ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφ₀ : ∀ t, 0 ≤ φ t) (hcut : ∀ s ≥ 1, φ s = 0)
    (hφpos : 0 < φ 0) (hτ : 0 < τ)
    {f : Space → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    (∫ x, (∫ y, joinedHyperbolicKernel φ τ (joinedHyperbolicKernelMass φ τ) x y *
      f y ∂hyperbolicChartVolume) ^ 2 ∂hyperbolicChartVolume) ≤
      ∫ y, f y ^ 2 ∂hyperbolicChartVolume := by
  let μ := hyperbolicChartVolume
  let mass := joinedHyperbolicKernelMass φ τ
  let K := joinedHyperbolicKernel φ τ mass
  have hm : 0 < mass := joinedHyperbolicKernelMass_pos hφ hφ₀ hcut hφpos hτ
  have hK (x y : Space) : 0 ≤ K x y := div_nonneg (hφ₀ _) hm.le
  have hrow (x : Space) : (∫ y, K x y ∂μ) = 1 := integral_joinedHyperbolicKernel_eq_one hm.ne' x
  have hcol (y : Space) : (∫ x, K x y ∂μ) = 1 := integral_joinedHyperbolicKernel_eq_one_left hm.ne' y
  have hc : Continuous (uncurry K) := (contDiff_joinedHyperbolicKernel hφ τ mass).continuous
  have hcx (x : Space) : Continuous (K x) := hc.uncurry_left x
  have hxs (x : Space) : HasCompactSupport (K x) :=
    joinedHyperbolicKernel_hasCompactSupport hcut hτ mass x
  have hys (y : Space) : HasCompactSupport (fun x ↦ K x y) := by
    simp_rw [K, joinedHyperbolicKernel_comm φ τ mass _ y]
    exact hxs y
  have hKint (x : Space) : Integrable (K x) μ := (hcx x).integrable_of_hasCompactSupport (hxs x)
  have hi (x : Space) : Integrable (fun y ↦ K x y * f y) μ :=
    ((hcx x).mul hf).integrable_of_hasCompactSupport (hxs x).mul_right
  have hi₂ (x : Space) : Integrable (fun y ↦ K x y * f y ^ 2) μ :=
    ((hcx x).mul (hf.pow 2)).integrable_of_hasCompactSupport (hxs x).mul_right
  have hff : HasCompactSupport (fun y ↦ f y ^ 2) := by
    change HasCompactSupport (f ^ 2)
    rw [pow_two]
    exact hfc.mul_right
  have hf₂ : Integrable (fun y ↦ f y ^ 2) μ :=
    (hf.pow 2).integrable_of_hasCompactSupport hff
  let F : Space × Space → ℝ := fun q ↦ K q.1 q.2 * f q.2 ^ 2
  have hF : Continuous F := hc.mul ((hf.comp continuous_snd).pow 2)
  have hm₂ (y : Space) : (∫ x, F (x, y) ∂μ) = f y ^ 2 := by
    change (∫ x, K x y * f y ^ 2 ∂μ) = _
    rw [integral_mul_const, hcol, one_mul]
  have hFi : Integrable F (μ.prod μ) := by
    apply (integrable_prod_iff' hF.aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall fun y ↦ by
        change Integrable (fun x ↦ K x y * f y ^ 2) μ
        exact ((hc.uncurry_right y).integrable_of_hasCompactSupport (hys y)).mul_const _
    · convert hf₂ using 1
      ext y
      rw [← hm₂ y]
      exact integral_congr_ae (Eventually.of_forall fun x ↦
        Real.norm_of_nonneg (mul_nonneg (hK x y) (sq_nonneg _)))
  calc
    _ ≤ ∫ x, ∫ y, F (x, y) ∂μ ∂μ := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hFi.integral_prod_left ?_
      exact Eventually.of_forall fun x ↦ sq_integral_mul_le_integral_mul_sq (hK x)
        (hKint x) (hrow x) (hi x) (hi₂ x)
    _ = _ := by
      rw [← integral_prod F hFi, integral_prod_symm F hFi]
      simp_rw [hm₂]
      rfl

/-- With an angle fixed, the actual ball average contracts the spatial squared
integral against the average of the shifted input energies. -/
theorem integral_sq_joinedHyperbolicTorusAverage_le {p : ℝ} [Fact (0 < p)]
    {φ : ℝ → ℝ} {τ : ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ₀ : ∀ t, 0 ≤ φ t)
    (hcut : ∀ s ≥ 1, φ s = 0) (hφpos : 0 < φ 0) (hτ : 0 < τ)
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {f : (AddCircle p × AddCircle p) → Space → ℝ} (hf : Continuous (uncurry f))
    {S : Set Space} (hS : IsCompact S) (hfs : ∀ a y, y ∉ S → f a y = 0)
    (θ : AddCircle p × AddCircle p) :
    (∫ x, (joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ (joinedHyperbolicKernelMass φ τ)
      k v w η f θ x) ^ 2 ∂hyperbolicChartVolume) ≤
      ∫ y, (∫ a, f (θ + a) y ^ 2 ∂joinedHyperbolicAngleMeasure p k v w τ η)
        ∂hyperbolicChartVolume := by
  let ν := joinedHyperbolicAngleMeasure p k v w τ η
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_joinedHyperbolicAngleMeasure p k v w τ η
  let g := fun y ↦ ∫ a, f (θ + a) y ∂ν
  let G := fun y ↦ ∫ a, f (θ + a) y ^ 2 ∂ν
  have hj : Continuous (fun q : Space × (AddCircle p × AddCircle p) ↦ f (θ + q.2) q.1) :=
    hf.comp ((continuous_const.add continuous_snd).prodMk continuous_fst)
  have hg : Continuous g := continuous_compact_integral hj
  have hG : Continuous G := continuous_compact_integral (hj.pow 2)
  have hgs : HasCompactSupport g := by
    apply hS.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hS.isClosed
    intro y hy
    by_contra hn
    apply hy
    change (∫ a, f (θ + a) y ∂ν) = 0
    exact (integral_congr_ae (Eventually.of_forall fun a ↦ hfs (θ + a) y hn)).trans
      (integral_zero _ _)
  have hGs : HasCompactSupport G := by
    apply hS.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hS.isClosed
    intro y hy
    by_contra hn
    apply hy
    change (∫ a, f (θ + a) y ^ 2 ∂ν) = 0
    have he : ∀ a, f (θ + a) y ^ 2 = 0 := fun a ↦ by rw [hfs (θ + a) y hn]; norm_num
    exact (integral_congr_ae (Eventually.of_forall he)).trans (integral_zero _ _)
  simp_rw [joinedHyperbolicTorusAverage_eq_angular_marginal _ _ _ _ _ _ _ hf]
  refine (integral_sq_joinedHyperbolicKernel_average_le hφ hφ₀ hcut hφpos hτ hg hgs).trans ?_
  have hGi : Integrable G hyperbolicChartVolume := hG.integrable_of_hasCompactSupport hGs
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hGi ?_
  exact Eventually.of_forall fun y ↦ by
    have h : Continuous (fun a : AddCircle p × AddCircle p ↦ f (θ + a) y) :=
      hf.comp ((continuous_const.add continuous_id).prodMk continuous_const)
    have h₁ := h.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
    have h₂ := (h.pow 2).integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
    simpa only [one_mul] using sq_integral_mul_le_integral_mul_sq
      (μ := ν) (K := fun _ ↦ 1) (f := fun a ↦ f (θ + a) y)
      (fun _ ↦ zero_le_one) (integrable_const 1) (by simp)
      (by simpa only [one_mul] using h₁) (by
        simp only [one_mul]
        change Integrable ((fun a ↦ f (θ + a) y) ^ 2) ν
        exact h₂)

/-- A source supported on the inner hyperbolic ball cannot reach the
interface multiplier through a kernel of width smaller than the radial gap. -/
theorem mul_ballRadialMultiplier_joinedHyperbolicKernel_eq_zero
    {φ : ℝ → ℝ} (hcut : ∀ s ≥ 1, φ s = 0) {τ : ℝ} (hτ : 0 < τ) (mass : ℝ)
    {ε P rc R : ℝ} (hL : 0 < Real.log ε⁻¹ ^ 2)
    {r : ℝ → ℝ} (hr : Monotone r) (hsep : r (R + τ) - rc ≤ -2 * Real.log ε⁻¹ ^ 2)
    (ρc : Space → ℝ) {b : Space → ℝ}
    (hb : Function.support b ⊆ hyperbolicChartClosedBall 0 R) (x y : Space) :
    ballRadialMultiplier ε P (ρc x) rc (r (hyperbolicChartDist x 0)) *
        joinedHyperbolicKernel φ τ mass x y * b y = 0 := by
  apply mul_joinedHyperbolicKernel_mul_eq_zero_of_support_gap hcut hτ mass
    (a₁ := fun z ↦ ballRadialMultiplier ε P (ρc z) rc (r (hyperbolicChartDist z 0))) (b := b)
  intro z hz u hu
  by_contra! h
  have hu' : hyperbolicChartDist u 0 ≤ R := hb hu
  have hz' : hyperbolicChartDist z 0 ≤ R + τ := by
    have htri := hyperbolicChartDist_triangle z u 0
    linarith only [htri, h, hu']
  have hr' := (sub_le_sub_right (hr hz') rc).trans hsep
  apply hz
  change ballRadialEnvelope ε P (ρc z) rc (r (hyperbolicChartDist z 0)) *
    ballRadialCutoff ε (r (hyperbolicChartDist z 0) - rc) = 0
  rw [ballRadialCutoff_eq_zero hL hr', mul_zero]

/-- The density ratio in square-root conjugation has a single log derivative
in the moving output chart. -/
theorem hasDerivAt_sqrt_hyperbolicBallRho_ratio_centered
    (ε : ℝ) (N : ℕ) {ψ : ℝ → ℝ} (hψ : ∀ s, 0 ≤ ψ s) (ystar x y v : Space)
    (hd : DifferentiableAt ℝ (fun z ↦ Real.log
      (hyperbolicBallRho ε N ψ ystar (joinedHyperboloidBoost z (-x)))) 0) :
    let ρ := hyperbolicBallRho ε N ψ ystar
    let ℓ := fun z ↦ Real.log (ρ (joinedHyperboloidBoost z (-x)))
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (ρ y / ρ (joinedHyperboloidBoost (t • v) (-x))))
      (-(Real.sqrt (ρ y / ρ x) * fderiv ℝ ℓ 0 v / 2)) 0 := by
  let ρ := hyperbolicBallRho ε N ψ ystar
  let ℓ := fun z ↦ Real.log (ρ (joinedHyperboloidBoost z (-x)))
  have hp (z : Space) : 0 < ρ z := hyperbolicBallRho_pos ε N hψ ystar z
  have hx : joinedHyperboloidBoost 0 (-x) = x := by
    simpa only [boost_center] using joinedHyperboloidBoost_neg_inverse x x
  let u := fun t : ℝ ↦ (Real.log (ρ y) - ℓ (t • v)) / 2
  have he (t : ℝ) :
      Real.exp (u t) = Real.sqrt (ρ y / ρ (joinedHyperboloidBoost (t • v) (-x))) := by
    dsimp only [u, ℓ]
    rw [Real.exp_half, Real.exp_sub, Real.exp_log (hp y), Real.exp_log (hp _)]
  have hg := hd.hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ))
    ((hasDerivAt_id (0 : ℝ)).smul_const v) (by simp only [id_eq, zero_smul])
  have hgu : HasDerivAt (fun t : ℝ ↦ ℓ (t • v)) (fderiv ℝ ℓ 0 v) 0 := by
    simpa only [Function.comp_def, id_eq, one_smul] using hg
  have hU : HasDerivAt u (-fderiv ℝ ℓ 0 v / 2) 0 := by
    exact (((hasDerivAt_const (0 : ℝ) (Real.log (ρ y))).sub hgu).div_const 2).congr_deriv (by rw [zero_sub])
  have hExp := hU.exp
  have hExp₀ : Real.exp (u 0) = Real.sqrt (ρ y / ρ x) := by
    rw [he, zero_smul, hx]
  have hval : Real.exp (u 0) * (-fderiv ℝ ℓ 0 v / 2) =
      -(Real.sqrt (ρ y / ρ x) * fderiv ℝ ℓ 0 v / 2) := by rw [hExp₀]; ring
  exact (hExp.congr_deriv hval).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (he t).symm)

/-- Differentiation of the conjugated kernel difference has the width-costing
kernel derivative and the width-free derivative of the density ratio. -/
theorem hasDerivAt_joinedHyperbolicKernel_mul_sqrt_ratio_sub_centered
    (ε : ℝ) (N : ℕ) {ψ : ℝ → ℝ} (hψ : ∀ s, 0 ≤ ψ s)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (τ mass : ℝ) (ystar x y v : Space)
    (hd : DifferentiableAt ℝ (fun z ↦ Real.log
      (hyperbolicBallRho ε N ψ ystar (joinedHyperboloidBoost z (-x)))) 0) :
    let ρ := hyperbolicBallRho ε N ψ ystar
    let ℓ := fun z ↦ Real.log (ρ (joinedHyperboloidBoost z (-x)))
    HasDerivAt (fun t : ℝ ↦ joinedHyperbolicKernel φ τ mass (joinedHyperboloidBoost (t • v) (-x)) y *
      (Real.sqrt (ρ y / ρ (joinedHyperboloidBoost (t • v) (-x))) - 1))
      (joinedHyperbolicCenteredKernelDeriv φ τ mass v x y * (Real.sqrt (ρ y / ρ x) - 1) -
        joinedHyperbolicKernel φ τ mass x y * (Real.sqrt (ρ y / ρ x) * fderiv ℝ ℓ 0 v / 2)) 0 := by
  have hx : joinedHyperboloidBoost 0 (-x) = x := by
    simpa only [boost_center] using joinedHyperboloidBoost_neg_inverse x x
  have hK := hasDerivAt_joinedHyperbolicKernel_centered hφ τ mass v x y
  have hρ := hasDerivAt_sqrt_hyperbolicBallRho_ratio_centered ε N hψ ystar x y v hd
  have h := hK.mul (hρ.sub_const 1)
  refine h.congr_deriv ?_
  simp only [zero_smul, hx, mul_neg]
  ring

/-- The normalized actual ball average contracts the joint angular and
spatial squared integral for continuous fields supported on a compact spatial set. -/
theorem integral_sq_joinedHyperbolicTorusAverage_le_joint {p : ℝ} [Fact (0 < p)]
    (μ : Measure (AddCircle p × AddCircle p)) [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    {φ : ℝ → ℝ} {τ : ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ₀ : ∀ t, 0 ≤ φ t)
    (hcut : ∀ s ≥ 1, φ s = 0) (hφpos : 0 < φ 0) (hτ : 0 < τ)
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {f : (AddCircle p × AddCircle p) → Space → ℝ} (hf : Continuous (uncurry f))
    {S : Set Space} (hS : IsCompact S) (hfs : ∀ a y, y ∉ S → f a y = 0) :
    (∫ θ, (∫ x, (joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ (joinedHyperbolicKernelMass φ τ)
      k v w η f θ x) ^ 2 ∂hyperbolicChartVolume) ∂μ) ≤
      ∫ θ, (∫ y, f θ y ^ 2 ∂hyperbolicChartVolume) ∂μ := by
  let T := AddCircle p × AddCircle p
  let ν := joinedHyperbolicAngleMeasure p k v w τ η
  let H := hyperbolicChartVolume
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_joinedHyperbolicAngleMeasure p k v w τ η
  let F : (T × Space) × T → ℝ := fun q ↦ f (q.1.1 + q.2) q.1.2 ^ 2
  let G : T × Space → ℝ := fun q ↦ f q.1 q.2 ^ 2
  have hFc : Continuous F := (hf.comp (((continuous_fst.comp continuous_fst).add continuous_snd)
    |>.prodMk (continuous_snd.comp continuous_fst))).pow 2
  have hGc : Continuous G := hf.pow 2
  have hK : IsCompact ((univ : Set T) ×ˢ S) := isCompact_univ.prod hS
  have hGs : HasCompactSupport G := by
    apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    intro q hq
    refine ⟨mem_univ _, ?_⟩
    by_contra hn
    exact hq (by change f q.1 q.2 ^ 2 = 0; rw [hfs _ _ hn]; norm_num)
  have hGi := hGc.integrable_of_hasCompactSupport (μ := μ.prod H) hGs
  let J : T × Space → ℝ := fun q ↦ ∫ a, F (q, a) ∂ν
  have hJc : Continuous J := continuous_compact_integral hFc
  have hJs : HasCompactSupport J := by
    apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    intro q hq
    refine ⟨mem_univ _, ?_⟩
    by_contra hn
    apply hq
    change (∫ a, f (q.1 + a) q.2 ^ 2 ∂ν) = 0
    have hz (a : T) : f (q.1 + a) q.2 ^ 2 = 0 := by rw [hfs _ _ hn]; norm_num
    exact (integral_congr_ae (Eventually.of_forall hz)).trans (integral_zero _ _)
  have hJi : Integrable J (μ.prod H) := hJc.integrable_of_hasCompactSupport hJs
  have hθ (y : Space) : (∫ θ, J (θ, y) ∂μ) = ∫ θ, G (θ, y) ∂μ := by
    let E : T × T → ℝ := fun q ↦ f (q.1 + q.2) y ^ 2
    have hE : Continuous E := (hf.comp ((continuous_fst.add continuous_snd).prodMk continuous_const)).pow 2
    have hEi := hE.integrable_of_hasCompactSupport (μ := μ.prod ν) (HasCompactSupport.of_compactSpace _)
    change (∫ θ, ∫ a, E (θ, a) ∂ν ∂μ) = _
    rw [← integral_prod E hEi, integral_prod_symm E hEi]
    have he (a : T) : (∫ θ, E (θ, a) ∂μ) = ∫ θ, G (θ, y) ∂μ := by
      change (∫ θ, f (θ + a) y ^ 2 ∂μ) = ∫ θ, f θ y ^ 2 ∂μ
      simp_rw [add_comm _ a]
      exact integral_add_left_eq_self (μ := μ) (fun θ ↦ f θ y ^ 2) a
    rw [show (fun a : T ↦ ∫ θ, E (θ, a) ∂μ) = fun _ ↦ ∫ θ, G (θ, y) ∂μ from funext he]
    exact integral_eq_const (Eventually.of_forall fun _ ↦ rfl)
  calc
    _ ≤ ∫ θ, ∫ y, J (θ, y) ∂H ∂μ := by
      refine integral_mono_of_nonneg
        (Eventually.of_forall fun _ ↦ integral_nonneg (fun _ ↦ sq_nonneg _)) hJi.integral_prod_left ?_
      exact Eventually.of_forall fun θ ↦
        integral_sq_joinedHyperbolicTorusAverage_le hφ hφ₀ hcut hφpos hτ k v w η hf hS hfs θ
    _ = _ := by
      rw [← integral_prod J hJi, integral_prod_symm J hJi]
      rw [show (fun y : Space ↦ ∫ θ, J (θ, y) ∂μ) = fun y ↦ ∫ θ, G (θ, y) ∂μ from funext hθ]
      rw [← integral_prod_symm G hGi, integral_prod G hGi]

private theorem measurePreserving_neg_unitInterval :
    let μ := (volume : Measure ℝ).restrict (Icc (-1) 1)
    MeasurePreserving (fun a : ℝ ↦ -a) μ μ := by
  let I := Icc (-1 : ℝ) 1
  let μ := (volume : Measure ℝ).restrict I
  refine ⟨measurable_neg, Measure.ext fun s hs ↦ ?_⟩
  have he : (fun a : ℝ ↦ -a) ⁻¹' I = I := by
    ext a
    change -a ∈ Icc (-1 : ℝ) 1 ↔ a ∈ Icc (-1 : ℝ) 1
    constructor
    · intro h
      exact ⟨by linarith only [h.2], by linarith only [h.1]⟩
    · intro h
      exact ⟨by linarith only [h.2], by linarith only [h.1]⟩
  have hsI : MeasurableSet I := measurableSet_Icc
  have hn : MeasurePreserving (fun a : ℝ ↦ -a) (volume : Measure ℝ) volume :=
    Measure.measurePreserving_neg volume
  change μ.map (fun a : ℝ ↦ -a) s = μ s
  rw [Measure.map_apply measurable_neg hs]
  change (volume.restrict I : Measure ℝ) ((fun a : ℝ ↦ -a) ⁻¹' s) = (volume.restrict I) s
  rw [Measure.restrict_apply (measurable_neg hs), Measure.restrict_apply hs]
  calc
    _ = volume ((fun a : ℝ ↦ -a) ⁻¹' (s ∩ I)) := by rw [preimage_inter, he]
    _ = _ := by rw [← Measure.map_apply measurable_neg (hs.inter hsI), hn.map_eq]

/-- The actual angular marginal is invariant under reflection of the angular
displacement. This uses the even profile before periodization. -/
theorem measurePreserving_neg_joinedHyperbolicAngleMeasure (p : ℝ)
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (τ η : ℝ) :
    MeasurePreserving (fun a : AddCircle p × AddCircle p ↦ -a)
      (joinedHyperbolicAngleMeasure p k v w τ η) (joinedHyperbolicAngleMeasure p k v w τ η) := by
  let W : AcousticAverageCoordinates → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (k.toFun q.1 * (k.toFun q.2.1 * k.toFun q.2.2))
  let S := acousticAverageStep p v w τ η
  let U := acousticAverageBox.withDensity W
  have hm : MeasurePreserving (fun q : AcousticAverageCoordinates ↦ -q) acousticAverageBox acousticAverageBox :=
    measurePreserving_neg_unitInterval.prod
      (measurePreserving_neg_unitInterval.prod measurePreserving_neg_unitInterval)
  have hk := k.contDiff.continuous
  have hW : Measurable W := by
    change Measurable (fun q : AcousticAverageCoordinates ↦ ENNReal.ofReal (k.toFun q.1 * (k.toFun q.2.1 * k.toFun q.2.2)))
    fun_prop
  have hWe (q : AcousticAverageCoordinates) : W (-q) = W q := by
    change ENNReal.ofReal (k.toFun (-q.1) * (k.toFun (-q.2.1) * k.toFun (-q.2.2))) = W q
    rw [k.even q.1, k.even q.2.1, k.even q.2.2]
  have hU : MeasurePreserving (fun q : AcousticAverageCoordinates ↦ -q) U U := by
    refine ⟨measurable_neg, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (measurable_neg hs),
      withDensity_apply _ hs]
    nth_rw 2 [← hm.map_eq]
    rw [setLIntegral_map hs hW measurable_neg]
    exact setLIntegral_congr_fun (measurable_neg hs) (fun q _ ↦ (hWe q).symm)
  have hstep (b : ℝ × ℝ) : Continuous (acousticAngleStep p b) := by
    unfold acousticAngleStep
    exact ((AddCircle.continuous_mk' p).comp (continuous_id.mul continuous_const)).prodMk
      ((AddCircle.continuous_mk' p).comp (continuous_id.mul continuous_const))
  have hS : Measurable S := by
    have hc : Continuous S := by
      unfold S acousticAverageStep
      exact (continuous_const.mul continuous_fst).prodMk
        (((hstep v).comp (continuous_const.mul (continuous_fst.comp continuous_snd))).add
          ((hstep w).comp (continuous_const.mul (continuous_snd.comp continuous_snd))))
    exact hc.measurable
  have he : (fun a : AddCircle p × AddCircle p ↦ -a) ∘ Prod.snd ∘ S =
      (Prod.snd ∘ S) ∘ (fun q : AcousticAverageCoordinates ↦ -q) := by
    funext q
    have hn (b : ℝ × ℝ) (s : ℝ) : acousticAngleStep p b (-s) = -acousticAngleStep p b s := by
      unfold acousticAngleStep
      ext <;> simp only [neg_mul, AddCircle.coe_neg] <;> rfl
    change -(acousticAngleStep p v (τ * q.2.1) + acousticAngleStep p w (τ * η * q.2.2)) =
      acousticAngleStep p v (τ * -q.2.1) + acousticAngleStep p w (τ * η * -q.2.2)
    simp only [mul_neg, hn, neg_add_rev, add_comm]
  refine ⟨measurable_neg, ?_⟩
  change ((U.map S).map Prod.snd).map (fun a : AddCircle p × AddCircle p ↦ -a) =
    (U.map S).map Prod.snd
  rw [Measure.map_map measurable_snd hS, Measure.map_map measurable_neg (measurable_snd.comp hS), he,
    ← Measure.map_map (measurable_snd.comp hS) measurable_neg, hU.map_eq]

private theorem continuous_hyperbolicBallRho_of_log_chart
    (ε : ℝ) (N : ℕ) {ψ : ℝ → ℝ} (hψ : ∀ s, 0 ≤ ψ s) (ystar : Space)
    (hd : ∀ c : Space, DifferentiableAt ℝ (fun u ↦ Real.log
      (hyperbolicBallRho ε N ψ ystar (joinedHyperboloidBoost u (-c)))) 0) :
    Continuous (hyperbolicBallRho ε N ψ ystar) := by
  apply continuous_iff_continuousAt.mpr
  intro c
  have hc := Real.continuous_exp.continuousAt.comp (hd c).continuousAt
  have hb := (contDiff_joinedHyperboloidBoost_fixed c).continuous.continuousAt (x := c)
  have h := hc.comp_of_eq hb (boost_center c)
  have he : (fun u ↦ Real.exp (Real.log (hyperbolicBallRho ε N ψ ystar
      (joinedHyperboloidBoost (joinedHyperboloidBoost u c) (-c))))) =
        hyperbolicBallRho ε N ψ ystar := by
    funext u
    rw [joinedHyperboloidBoost_neg_inverse, Real.exp_log (hyperbolicBallRho_pos ε N hψ ystar u)]
  change ContinuousAt (fun u ↦ Real.exp (Real.log (hyperbolicBallRho ε N ψ ystar
    (joinedHyperboloidBoost (joinedHyperboloidBoost u c) (-c))))) c at h
  rwa [he] at h

/-- The full output derivative of the conjugated kernel difference has
two width-uniform Schur bounds. -/
theorem schur_deriv_joinedHyperbolicKernel_mul_sqrt_ratio_sub_le
    (ε : ℝ) (N : ℕ) {ψ : ℝ → ℝ} (hψ : ∀ s, 0 ≤ ψ s) (ystar : Space)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0) (hφ₀ : ∀ s, 0 ≤ φ s)
    {m M τ B : ℝ} (hm : 0 < m) (hp : ∀ s ∈ Icc (0 : ℝ) (1 / 4), m ≤ φ s)
    (hM : ∀ s, |deriv φ s| ≤ M) (hτ : 0 < τ) (hτ₁ : 2 * τ ≤ 1) (hB : 0 ≤ B)
    (hscale : B * ((2 * τ) * Real.cosh 2) ≤ 1)
    (hd : ∀ c y : Space, y ∈ closedBall 0 (Real.sinh (2 * τ)) →
      DifferentiableAt ℝ (fun u ↦ Real.log
        (hyperbolicBallRho ε N ψ ystar (joinedHyperboloidBoost u (-c)))) y)
    (hgrad : ∀ c y : Space, y ∈ closedBall 0 (Real.sinh (2 * τ)) →
      ‖fderiv ℝ (fun u ↦ Real.log
        (hyperbolicBallRho ε N ψ ystar (joinedHyperboloidBoost u (-c)))) y‖ ≤ B)
    (v c : Space) :
    let ρ := hyperbolicBallRho ε N ψ ystar
    let K := joinedHyperbolicKernel φ τ (joinedHyperbolicKernelMass φ τ)
    let W := fun x y ↦ deriv (fun t : ℝ ↦ K (joinedHyperboloidBoost (t • v) (-x)) y *
      (Real.sqrt (ρ y / ρ (joinedHyperboloidBoost (t • v) (-x))) - 1)) 0
    let A := 256 * Real.cosh 2 ^ 4 * Real.cosh 1 * M * ‖v‖ * B / m + B * ‖v‖
    (∫ y, |W c y| ∂hyperbolicChartVolume) ≤ A ∧
    (∫ x, |W x c| ∂hyperbolicChartVolume) ≤ A := by
  let ρ := hyperbolicBallRho ε N ψ ystar
  let mass := joinedHyperbolicKernelMass φ τ
  let K := joinedHyperbolicKernel φ τ mass
  let D := joinedHyperbolicCenteredKernelDeriv φ τ mass v
  let L := fun x (z : Space) ↦ Real.log (ρ (joinedHyperboloidBoost z (-x)))
  let a := B * ((2 * τ) * Real.cosh 2)
  let R := fun x y ↦ Real.sqrt (ρ y / ρ x)
  let E := fun x y ↦ |D x y * (R x y - 1)|
  let W := fun x y ↦ deriv (fun t : ℝ ↦ K (joinedHyperboloidBoost (t • v) (-x)) y *
    (Real.sqrt (ρ y / ρ (joinedHyperboloidBoost (t • v) (-x))) - 1)) 0
  have h0 : (0 : Space) ∈ closedBall 0 (Real.sinh (2 * τ)) :=
    mem_closedBall_self (Real.sinh_nonneg_iff.mpr (by positivity))
  have h₀ (x : Space) : DifferentiableAt ℝ (L x) 0 := hd x 0 h0
  have hρ : Continuous ρ := continuous_hyperbolicBallRho_of_log_chart ε N hψ ystar h₀
  have hpos (x : Space) : 0 < ρ x := hyperbolicBallRho_pos ε N hψ ystar x
  have hmass : 0 < mass := joinedHyperbolicKernelMass_pos hφ hφ₀ hcut
    (hm.trans_le (hp 0 (by norm_num))) hτ
  have hKa (x y : Space) : 0 ≤ K x y := div_nonneg (hφ₀ _) hmass.le
  have hclose (x y : Space) (hxy : y ∈ hyperbolicChartClosedBall x (2 * τ)) :
      |R x y - 1| ≤ a :=
    abs_sqrt_hyperbolicBallRho_ratio_sub_one_le ε N hψ ystar x
      (by positivity : 0 < 2 * τ) hτ₁ hB hscale (hd x) (hgrad x) hxy
  have hED (x y : Space) : E x y ≤ |D x y| * a := by
    by_cases hxy : y ∈ hyperbolicChartBall x (2 * τ)
    · exact (abs_mul (D x y) (R x y - 1)).le.trans
        (mul_le_mul_of_nonneg_left (hclose x y (show hyperbolicChartDist y x ≤ 2 * τ from
          (show hyperbolicChartDist y x < 2 * τ from hxy).le)) (abs_nonneg _))
    · have hh := abs_joinedHyperbolicCenteredKernelDeriv_le hφ hcut hM hτ hmass v x y
      rw [indicator_of_notMem hxy] at hh
      have hz : D x y = 0 := abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
      simp only [E, hz, zero_mul, abs_zero, le_refl]
  have hW (x y : Space) : |W x y| ≤ E x y + K x y * (B * ‖v‖) := by
    have hw := (hasDerivAt_joinedHyperbolicKernel_mul_sqrt_ratio_sub_centered ε N hψ
      hφ τ mass ystar x y v (h₀ x)).deriv
    change W x y = D x y * (R x y - 1) - K x y * (R x y * fderiv ℝ (L x) 0 v / 2) at hw
    rw [hw]
    have htri (u z : ℝ) : |u - z| ≤ |u| + |z| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le u 0 z
    refine (htri _ _).trans (add_le_add (le_refl (E x y)) ?_)
    by_cases hxy : y ∈ hyperbolicChartBall x (2 * τ)
    · have hR := (abs_le.mp (hclose x y (show hyperbolicChartDist y x ≤ 2 * τ from
        (show hyperbolicChartDist y x < 2 * τ from hxy).le))).2
      have ha₁ : a ≤ 1 := hscale
      have hR₂ : R x y / 2 ≤ 1 := by linarith only [hR, ha₁]
      have hR₀ : 0 ≤ R x y := Real.sqrt_nonneg _
      have hL : |fderiv ℝ (L x) 0 v| ≤ B * ‖v‖ := by
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ (L x) 0).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hgrad x 0 h0) (norm_nonneg _))
      rw [abs_mul, abs_of_nonneg (hKa x y), abs_div, abs_mul, abs_of_nonneg hR₀,
        abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
      apply mul_le_mul_of_nonneg_left _ (hKa x y)
      rw [mul_div_right_comm]
      exact (mul_le_of_le_one_left (abs_nonneg _) hR₂).trans hL
    · have hh : 2 * τ ≤ hyperbolicChartDist y x := le_of_not_gt hxy
      have hz : K x y = 0 := joinedHyperbolicKernel_eq_zero_of_width_le hcut hτ mass
        (by rw [hyperbolicChartDist_comm x y]; linarith only [hh, hτ])
      rw [hz, zero_mul, zero_mul, abs_zero]
  have hKc : Continuous (uncurry K) := (contDiff_joinedHyperbolicKernel hφ τ mass).continuous
  have hDc : Continuous (uncurry D) := continuous_joinedHyperbolicCenteredKernelDeriv hφ τ mass v
  have hRc : Continuous (uncurry R) :=
    ((hρ.comp continuous_snd).div (hρ.comp continuous_fst) (fun q ↦ (hpos q.1).ne')).sqrt
  have hEc : Continuous (uncurry E) := (hDc.mul (hRc.sub continuous_const)).abs
  have hi := integrable_abs_joinedHyperbolicCenteredKernelDeriv hφ hcut hM hτ hmass v c
  have hEr : Integrable (E c) hyperbolicChartVolume := by
    refine (hi.1.mul_const a).mono' (hEc.uncurry_left c).aestronglyMeasurable ?_
    exact Eventually.of_forall fun y ↦ (Real.norm_of_nonneg (abs_nonneg _)).trans_le (hED c y)
  have hEl : Integrable (fun x ↦ E x c) hyperbolicChartVolume := by
    refine (hi.2.mul_const a).mono' (hEc.uncurry_right c).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (abs_nonneg _)).trans_le (hED x c)
  have hKr : Integrable (K c) hyperbolicChartVolume := (hKc.uncurry_left c).integrable_of_hasCompactSupport
    (joinedHyperbolicKernel_hasCompactSupport hcut hτ mass c)
  have hKl : Integrable (fun x ↦ K x c) hyperbolicChartVolume := by
    simp_rw [K, joinedHyperbolicKernel_comm φ τ mass _ c]
    exact hKr
  have hs := schur_hyperbolicBallRho_centeredKernelDeriv_mul_ratio_le ε N hψ ystar
    hφ hcut hφ₀ hm hp hM hτ hτ₁ hB hscale hd hgrad v c
  dsimp only
  constructor
  · refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (hEr.add (hKr.mul_const _)) (Eventually.of_forall (hW c))).trans ?_
    have hh := integral_add hEr (hKr.mul_const (B * ‖v‖))
    rw [← show (∫ y, (E c + fun x ↦ K c x * (B * ‖v‖)) y ∂hyperbolicChartVolume) =
      (∫ y, E c y + K c y * (B * ‖v‖) ∂hyperbolicChartVolume) from rfl] at hh
    rw [hh, integral_mul_const]
    change (∫ y, E c y ∂hyperbolicChartVolume) +
      (∫ y, joinedHyperbolicKernel φ τ mass c y ∂hyperbolicChartVolume) * (B * ‖v‖) ≤ _
    rw [integral_joinedHyperbolicKernel_eq_one hmass.ne', one_mul]
    exact add_le_add hs.1 le_rfl
  · refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (hEl.add (hKl.mul_const _)) (Eventually.of_forall fun x ↦ hW x c)).trans ?_
    have hh := integral_add hEl (hKl.mul_const (B * ‖v‖))
    rw [← show (∫ x, ((fun x ↦ E x c) + fun x ↦ K x c * (B * ‖v‖)) x ∂hyperbolicChartVolume) =
      (∫ x, E x c + K x c * (B * ‖v‖) ∂hyperbolicChartVolume) from rfl] at hh
    rw [hh, integral_mul_const]
    change (∫ x, E x c ∂hyperbolicChartVolume) +
      (∫ x, joinedHyperbolicKernel φ τ mass x c ∂hyperbolicChartVolume) * (B * ‖v‖) ≤ _
    rw [integral_joinedHyperbolicKernel_eq_one_left hmass.ne', one_mul]
    exact add_le_add hs.2 le_rfl

/-- The spatial kernel gives a symmetric pairing on continuous compactly
supported fields in hyperbolic volume. -/
theorem integral_joinedHyperbolicKernel_average_mul_comm
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (τ mass : ℝ)
    {f g : Space → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfs : HasCompactSupport f) (hgs : HasCompactSupport g) :
    (∫ x, (∫ y, joinedHyperbolicKernel φ τ mass x y * f y ∂hyperbolicChartVolume) * g x
      ∂hyperbolicChartVolume) =
    ∫ x, f x * (∫ y, joinedHyperbolicKernel φ τ mass x y * g y ∂hyperbolicChartVolume)
      ∂hyperbolicChartVolume := by
  let V := hyperbolicChartVolume
  let K := joinedHyperbolicKernel φ τ mass
  let F : Space × Space → ℝ := fun q ↦ K q.1 q.2 * f q.2 * g q.1
  have hK : Continuous (uncurry K) := (contDiff_joinedHyperbolicKernel hφ τ mass).continuous
  have hF : Continuous F := (hK.mul (hf.comp continuous_snd)).mul (hg.comp continuous_fst)
  have hFs : HasCompactSupport F := by
    have hc : IsCompact (tsupport g ×ˢ tsupport f) := IsCompact.prod hgs hfs
    apply hc.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hc.isClosed
    intro q hq
    refine ⟨subset_closure ?_, subset_closure ?_⟩
    · intro h
      exact hq (by change K q.1 q.2 * f q.2 * g q.1 = 0; rw [h, mul_zero])
    · intro h
      exact hq (by change K q.1 q.2 * f q.2 * g q.1 = 0; rw [h, mul_zero, zero_mul])
  have hi := hF.integrable_of_hasCompactSupport (μ := V.prod V) hFs
  calc
    _ = ∫ x, ∫ y, F (x, y) ∂V ∂V := by simp only [F, K, V, integral_mul_const]
    _ = ∫ y, ∫ x, F (x, y) ∂V ∂V := (integral_prod F hi).symm.trans (integral_prod_symm F hi)
    _ = _ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun y ↦ ?_
      change (∫ x, F (x, y) ∂V) = f y * (∫ x, K y x * g x ∂V)
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x ↦ by dsimp only [F, K]; rw [joinedHyperbolicKernel_comm φ τ mass x y]; ring

/-- The angular marginal gives a symmetric pairing for the finite
translation-invariant angular measure. -/
theorem integral_joinedHyperbolicAngle_average_mul_comm {p : ℝ} [Fact (0 < p)]
    (μ : Measure (AddCircle p × AddCircle p)) [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (τ η : ℝ)
    {f g : (AddCircle p × AddCircle p) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    let ν := joinedHyperbolicAngleMeasure p k v w τ η
    (∫ θ, (∫ a, f (θ + a) ∂ν) * g θ ∂μ) =
    ∫ θ, f θ * (∫ a, g (θ + a) ∂ν) ∂μ := by
  let T := AddCircle p × AddCircle p
  let ν := joinedHyperbolicAngleMeasure p k v w τ η
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_joinedHyperbolicAngleMeasure p k v w τ η
  let F : T × T → ℝ := fun q ↦ f (q.1 + q.2) * g q.1
  let G : T × T → ℝ := fun q ↦ f q.1 * g (q.1 + -q.2)
  have hF : Continuous F := (hf.comp (continuous_fst.add continuous_snd)).mul (hg.comp continuous_fst)
  have hG : Continuous G := (hf.comp continuous_fst).mul
    (hg.comp (continuous_fst.add continuous_snd.neg))
  have hiF := hF.integrable_of_hasCompactSupport (μ := μ.prod ν) (HasCompactSupport.of_compactSpace _)
  have hiG := hG.integrable_of_hasCompactSupport (μ := μ.prod ν) (HasCompactSupport.of_compactSpace _)
  have htrans (a : T) : (∫ θ, F (θ, a) ∂μ) = ∫ θ, G (θ, a) ∂μ := by
    have h := integral_add_left_eq_self (μ := μ) (fun θ ↦ G (θ, a)) a
    convert h using 1
    congr 1
    funext θ
    change f (θ + a) * g θ = f (a + θ) * g (a + θ + -a)
    rw [add_comm a θ, add_neg_cancel_right]
  have hneg := measurePreserving_neg_joinedHyperbolicAngleMeasure p k v w τ η
  change (∫ θ, (∫ a, f (θ + a) ∂ν) * g θ ∂μ) =
    ∫ θ, f θ * (∫ a, g (θ + a) ∂ν) ∂μ
  calc
    _ = ∫ θ, ∫ a, F (θ, a) ∂ν ∂μ := by simp only [F, integral_mul_const]
    _ = ∫ a, ∫ θ, F (θ, a) ∂μ ∂ν :=
      (integral_prod F hiF).symm.trans (integral_prod_symm F hiF)
    _ = ∫ a, ∫ θ, G (θ, a) ∂μ ∂ν := by simp_rw [htrans]
    _ = ∫ θ, ∫ a, G (θ, a) ∂ν ∂μ :=
      (integral_prod_symm G hiG).symm.trans (integral_prod G hiG)
    _ = _ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun θ ↦ ?_
      simp only [G, integral_const_mul]
      congr 1
      exact hneg.integral_comp (MeasurableEquiv.neg T).measurableEmbedding (fun a ↦ g (θ + a))

/-- The actual joint ball average is symmetric on continuous fields with
compact spatial support, for hyperbolic volume and the invariant angle measure. -/
theorem integral_joinedHyperbolicTorusAverage_mul_comm {p : ℝ} [Fact (0 < p)]
    (μ : Measure (AddCircle p × AddCircle p)) [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (τ mass : ℝ)
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {f g : (AddCircle p × AddCircle p) → Space → ℝ}
    (hf : Continuous (uncurry f)) (hg : Continuous (uncurry g))
    {S : Set Space} (hS : IsCompact S)
    (hfs : ∀ a y, y ∉ S → f a y = 0) (hgs : ∀ a y, y ∉ S → g a y = 0) :
    (∫ θ, (∫ x, joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ mass k v w η f θ x *
      g θ x ∂hyperbolicChartVolume) ∂μ) =
    ∫ θ, (∫ x, joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ mass k v w η g θ x *
      f θ x ∂hyperbolicChartVolume) ∂μ := by
  let T := AddCircle p × AddCircle p
  let V := hyperbolicChartVolume
  let σ := Measure.comap (Subtype.val : S → Space) V
  let ν := joinedHyperbolicAngleMeasure p k v w τ η
  let K := joinedHyperbolicKernel φ τ mass
  let P := fun (a : T → Space → ℝ) θ x ↦ ∫ d, a (θ + d) x ∂ν
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_joinedHyperbolicAngleMeasure p k v w τ η
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hs : MeasurableSet S := hS.isClosed.measurableSet
  let _ : IsFiniteMeasure σ := ⟨by
    rw [comap_subtypeVal_apply hs, image_univ, Subtype.range_coe]
    exact hS.measure_lt_top⟩
  have hK : Continuous (uncurry K) := (contDiff_joinedHyperbolicKernel hφ τ mass).continuous
  have hP {a : T → Space → ℝ} (ha : Continuous (uncurry a)) : Continuous (uncurry (P a)) := by
    change Continuous (fun q : T × Space ↦ ∫ d, a (q.1 + d) q.2 ∂ν)
    apply continuous_compact_integral
    exact ha.comp (((continuous_fst.comp continuous_fst).add continuous_snd).prodMk
      (continuous_snd.comp continuous_fst))
  have hP₀ {a : T → Space → ℝ} (ha : ∀ θ x, x ∉ S → a θ x = 0) (θ : T) (x : Space)
      (hx : x ∉ S) : P a θ x = 0 :=
    (integral_congr_ae (Eventually.of_forall fun d ↦ ha (θ + d) x hx)).trans (integral_zero _ _)
  have hpair {a b : T → Space → ℝ} (ha : Continuous (uncurry a)) (hb : Continuous (uncurry b))
      (ha₀ : ∀ θ x, x ∉ S → a θ x = 0) (hb₀ : ∀ θ x, x ∉ S → b θ x = 0) :
      (∫ θ, (∫ x, joinedHyperbolicTorusAverage V φ τ mass k v w η a θ x * b θ x ∂V) ∂μ) =
        ∫ q : S × S, K q.1 q.2 * (∫ θ, P a θ q.2 * b θ q.1 ∂μ) ∂σ.prod σ := by
    let F : T × (S × S) → ℝ := fun q ↦ K q.2.1 q.2.2 * P a q.1 q.2.2 * b q.1 q.2.1
    have hc₁ : Continuous (fun q : T × (S × S) ↦ (q.2.1 : Space)) :=
      continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)
    have hc₂ : Continuous (fun q : T × (S × S) ↦ (q.2.2 : Space)) :=
      continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)
    have hF : Continuous F := ((hK.comp (hc₁.prodMk hc₂)).mul
      ((hP ha).comp (continuous_fst.prodMk hc₂))).mul (hb.comp (continuous_fst.prodMk hc₁))
    have hi := hF.integrable_of_hasCompactSupport (μ := μ.prod (σ.prod σ))
      (HasCompactSupport.of_compactSpace _)
    calc
      _ = ∫ θ, ∫ q : S × S, F (θ, q) ∂σ.prod σ ∂μ := by
        apply integral_congr_ae
        refine Eventually.of_forall fun θ ↦ ?_
        change (∫ x, joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ mass k v w η a θ x *
          b θ x ∂V) = _
        have he (x : Space) : joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ mass k v w η a θ x =
            ∫ y, K x y * P a θ y ∂V :=
          joinedHyperbolicTorusAverage_eq_angular_marginal φ τ mass k v w η ha θ x
        simp_rw [he]
        have hFθc : Continuous (fun q : S × S ↦ F (θ, q)) :=
          hF.comp (continuous_const.prodMk continuous_id)
        have hFθ := hFθc.integrable_of_hasCompactSupport
          (μ := σ.prod σ) (HasCompactSupport.of_compactSpace _)
        rw [integral_prod (fun q ↦ F (θ, q)) hFθ]
        have hx₀ (x : Space) (hx : x ∉ S) : (∫ y, K x y * P a θ y ∂V) * b θ x = 0 := by
          rw [hb₀ θ x hx, mul_zero]
        have hy₀ (x y : Space) (hy : y ∉ S) : K x y * P a θ y = 0 := by
          rw [hP₀ ha₀ θ y hy, mul_zero]
        change (∫ x, (∫ y, K x y * P a θ y ∂V) * b θ x ∂V) = _
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hx₀,
          ← integral_subtype_comap hs (fun x : Space ↦ (∫ y, K x y * P a θ y ∂V) * b θ x)]
        apply integral_congr_ae
        refine Eventually.of_forall fun x ↦ ?_
        change (∫ y, K x y * P a θ y ∂V) * b θ x =
          ∫ y : S, K x y * P a θ y * b θ x ∂σ
        rw [integral_mul_const, ← setIntegral_eq_integral_of_forall_compl_eq_zero (hy₀ x),
          ← integral_subtype_comap hs (fun y : Space ↦ K x y * P a θ y)]
      _ = ∫ q : S × S, ∫ θ, F (θ, q) ∂μ ∂σ.prod σ :=
        (integral_prod F hi).symm.trans (integral_prod_symm F hi)
      _ = _ := by simp only [F, mul_assoc, integral_const_mul]
  change (∫ θ, (∫ x, joinedHyperbolicTorusAverage V φ τ mass k v w η f θ x * g θ x ∂V) ∂μ) =
    ∫ θ, (∫ x, joinedHyperbolicTorusAverage V φ τ mass k v w η g θ x * f θ x ∂V) ∂μ
  rw [hpair hf hg hfs hgs, hpair hg hf hgs hfs]
  rw [← integral_prod_swap (fun q : S × S ↦ K q.1 q.2 * ∫ θ, P g θ q.2 * f θ q.1 ∂μ)]
  apply integral_congr_ae
  refine Eventually.of_forall fun q ↦ ?_
  change K q.1 q.2 * (∫ θ, P f θ q.2 * g θ q.1 ∂μ) =
    K q.2 q.1 * (∫ θ, P g θ q.1 * f θ q.2 ∂μ)
  rw [show K q.1 q.2 = K q.2 q.1 from joinedHyperbolicKernel_comm φ τ mass _ _]
  apply congrArg (fun z : ℝ ↦ K q.2 q.1 * z)
  have hfg := integral_joinedHyperbolicAngle_average_mul_comm μ k v w τ η
    (f := fun θ ↦ f θ (q.2 : Space)) (g := fun θ ↦ g θ (q.1 : Space))
    (hf.uncurry_right (q.2 : Space)) (hg.uncurry_right (q.1 : Space))
  exact hfg.trans (integral_congr_ae (Eventually.of_forall fun θ ↦ mul_comm _ _))

end NLW
