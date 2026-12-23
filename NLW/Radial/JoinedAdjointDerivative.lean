module

public import NLW.Radial.JoinedSymmetricCoreEstimate

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import NLW.Cauchy.CompactIntegral

/-! # First derivatives of the joined adjoint test correction -/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology

namespace NLW

local notation "Torus[" p "]" => (AddCircle p × AddCircle p)
local notation "Field[" p "]" => (Torus[p] → Space → ℝ)

private theorem contDiff_adjoint_centered_chart (x : Space) :
    ContDiff ℝ 1 (fun z : Space ↦ joinedHyperboloidBoost z (-x)) := by
  have ht : ContDiff ℝ 1 joinedHyperboloidTime := by
    unfold joinedHyperboloidTime
    exact (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun _ ↦ by positivity
  unfold joinedHyperboloidBoost
  exact contDiff_id.add (((contDiff_id.inner ℝ contDiff_const).div_const _).sub ht |>.smul contDiff_const)

private theorem adjoint_centered_pole (x : Space) : joinedHyperboloidBoost 0 (-x) = x := by
  simp [joinedHyperboloidBoost, joinedHyperboloidTime]

/-- The square-root ratio of any positive chart density is within one width
of one, under a centered logarithmic gradient bound. -/
theorem abs_sqrt_joined_density_ratio_sub_one_le
    {ρ : Space → ℝ} (hρ : ContDiff ℝ 1 ρ) (hpos : ∀ x, 0 < ρ x)
    {r B : ℝ} (hr : 0 < r) (hr₁ : r ≤ 2) (hB : 0 ≤ B)
    (hscale : B * (r * Real.cosh 2) ≤ 1)
    (hgrad : ∀ x z : Space, z ∈ Metric.closedBall 0 (Real.sinh r) →
      ‖fderiv ℝ (fun y ↦ Real.log (ρ (joinedHyperboloidBoost y (-x)))) z‖ ≤ B)
    {x y : Space} (hy : y ∈ hyperbolicChartClosedBall x r) :
    |Real.sqrt (ρ y / ρ x) - 1| ≤ B * (r * Real.cosh 2) := by
  let A := B * (r * Real.cosh 2)
  let ρx := fun z ↦ ρ (joinedHyperboloidBoost z (-x))
  have hy' : joinedHyperboloidBoost y x ∈ Metric.closedBall (0 : Space) (Real.sinh r) := by
    rw [mem_closedBall_iff_norm, sub_zero, ← Real.sinh_arsinh ‖joinedHyperboloidBoost y x‖,
      Real.sinh_le_sinh]
    exact hy
  have hs : Real.sinh r ≤ r * Real.cosh 2 := by
    obtain ⟨t, ht, heq⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hr
      Real.continuous_sinh.continuousOn (fun x _ ↦ Real.hasDerivAt_sinh x)
    rw [Real.sinh_zero, sub_zero, sub_zero] at heq
    have hc : Real.cosh t ≤ Real.cosh 2 := Real.cosh_le_cosh.mpr (by
      rw [abs_of_nonneg ht.1.le, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact ht.2.le.trans hr₁)
    rw [heq] at hc
    simpa only [mul_comm] using (div_le_iff₀ hr).mp hc
  have hdiff (z : Space) : DifferentiableAt ℝ (fun a ↦ Real.log (ρx a)) z :=
    ((hρ.comp (contDiff_adjoint_centered_chart x)).differentiable (by norm_num) z).log (hpos _).ne'
  have hcmp := chart_weight_comparable_of_log_fderiv_le (w := ρx)
    (Real.sinh_nonneg_iff.mpr hr.le) hB (mul_le_mul_of_nonneg_left hs hB)
    (fun z _ ↦ hpos (joinedHyperboloidBoost z (-x))) (fun z _ ↦ hdiff z) (hgrad x) hy'
  simp only [ρx, joinedHyperboloidBoost_neg_inverse, adjoint_centered_pole] at hcmp
  have hl := Real.sqrt_le_sqrt ((le_div_iff₀ (hpos x)).mpr hcmp.1)
  have hu := Real.sqrt_le_sqrt ((div_le_iff₀ (hpos x)).mpr hcmp.2)
  rw [← Real.exp_half] at hl hu
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hA₁ : A ≤ 1 := hscale
  have hp : |A / 2| = A / 2 := abs_of_nonneg (by linarith only [hA])
  have hn : |-A / 2| = A / 2 := by rw [abs_of_nonpos (by linarith only [hA])]; ring
  have hexp₁ := Real.abs_exp_sub_one_le (x := A / 2) (by rw [hp]; linarith only [hA₁])
  have hexp₂ := Real.abs_exp_sub_one_le (x := -A / 2) (by rw [hn]; linarith only [hA₁])
  rw [hp] at hexp₁
  rw [hn] at hexp₂
  exact abs_le.mpr ⟨by linarith only [hl, (abs_le.mp hexp₂).1],
    by linarith only [hu, (abs_le.mp hexp₁).2]⟩

/-- The effective test density has logarithmic gradient bounded by twice
the multiplier's logarithmic gradient bound plus that of the field density. -/
theorem norm_fderiv_log_joined_effective_density_le
    {ρ b : Space → ℝ} (hρ : ContDiff ℝ 1 ρ) (hb : ContDiff ℝ 1 b)
    (hρpos : ∀ x, 0 < ρ x) (hbpos : ∀ x, 0 < b x)
    {B L : ℝ} (x z : Space)
    (hB : ‖fderiv ℝ (fun y ↦ Real.log (ρ (joinedHyperboloidBoost y (-x)))) z‖ ≤ B)
    (hL : ‖fderiv ℝ (fun y ↦ Real.log (b (joinedHyperboloidBoost y (-x)))) z‖ ≤ L) :
    ‖fderiv ℝ (fun y ↦ Real.log (b (joinedHyperboloidBoost y (-x)) ^ 2 /
      ρ (joinedHyperboloidBoost y (-x)))) z‖ ≤ 2 * L + B := by
  let F := fun y ↦ Real.log (b (joinedHyperboloidBoost y (-x)))
  let G := fun y ↦ Real.log (ρ (joinedHyperboloidBoost y (-x)))
  have hF : DifferentiableAt ℝ F z :=
    ((hb.comp (contDiff_adjoint_centered_chart x)).differentiable (by norm_num) z).log (hbpos _).ne'
  have hG : DifferentiableAt ℝ G z :=
    ((hρ.comp (contDiff_adjoint_centered_chart x)).differentiable (by norm_num) z).log (hρpos _).ne'
  have he : (fun y ↦ Real.log (b (joinedHyperboloidBoost y (-x)) ^ 2 /
      ρ (joinedHyperboloidBoost y (-x)))) = fun y ↦ (2 : ℝ) • F y - G y := by
    funext y
    rw [Real.log_div (pow_ne_zero _ (hbpos _).ne') (hρpos _).ne', Real.log_pow]
    rfl
  rw [he]
  change ‖fderiv ℝ ((2 : ℝ) • F - G) z‖ ≤ _
  rw [((hF.hasFDerivAt.const_smul (2 : ℝ)).sub hG.hasFDerivAt).fderiv]
  exact (norm_sub_le _ _).trans (by
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]
    exact add_le_add (mul_le_mul_of_nonneg_left hL zero_le_two) hB)


private theorem adjoint_chart_volume_le :
    hyperbolicChartVolume ≤ (volume : Measure Space) := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [hyperbolicChartVolume, withDensity_apply _ hs, ← setLIntegral_one s]
  apply lintegral_mono
  intro x
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  apply inv_le_one_of_one_le₀
  unfold joinedHyperboloidTime
  exact Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg ‖x‖])

local instance : IsFiniteMeasureOnCompacts hyperbolicChartVolume :=
  ⟨fun s hs ↦ (adjoint_chart_volume_le s).trans_lt hs.measure_lt_top⟩

private theorem adjoint_integrable_kernel_slice
    {J : Space → Space → ℝ} (hJ : Continuous (uncurry J)) {R : ℝ}
    (hs : ∀ x y, R < hyperbolicChartDist x y → J x y = 0) (c : Space) :
    Integrable (J c) hyperbolicChartVolume ∧
      Integrable (fun x ↦ J x c) hyperbolicChartVolume := by
  have hrow : HasCompactSupport (J c) := by
    apply (isCompact_hyperbolicChartClosedBall c R).of_isClosed_subset isClosed_closure
    apply closure_minimal _ (isCompact_hyperbolicChartClosedBall c R).isClosed
    intro y hy
    by_contra hn
    have hd : R < hyperbolicChartDist y c := lt_of_not_ge hn
    exact hy (by rw [hs c y (hyperbolicChartDist_comm y c ▸ hd)])
  have hcol : HasCompactSupport (fun x ↦ J x c) := by
    apply (isCompact_hyperbolicChartClosedBall c R).of_isClosed_subset isClosed_closure
    apply closure_minimal _ (isCompact_hyperbolicChartClosedBall c R).isClosed
    intro x hx
    by_contra hn
    exact hx (hs x c (lt_of_not_ge hn))
  exact ⟨(hJ.uncurry_left c).integrable_of_hasCompactSupport hrow,
    (hJ.uncurry_right c).integrable_of_hasCompactSupport hcol⟩



private theorem adjoint_integral_density_defect_eq_sub
    {p : ℝ} [Fact (0 < p)] {ρ : Space → ℝ} (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (τ : ℝ) (k : AcousticAverageProfile)
    (v w : ℝ × ℝ) (η : ℝ)
    {f : (AddCircle p × AddCircle p) → Space → ℝ} (hf : Continuous (uncurry f))
    {S : Set Space} (hS : IsCompact S) (hfs : ∀ a y, y ∉ S → f a y = 0)
    (θ : AddCircle p × AddCircle p) (x : Space) :
    joinedHyperbolicDensityConjugate ρ φ τ k v w η f θ x -
      joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ (joinedHyperbolicKernelMass φ τ)
        k v w η f θ x =
      ∫ y, joinedHyperbolicChartDensityDefect ρ φ τ (joinedHyperbolicKernelMass φ τ) x y *
        (∫ a, f (θ + a) y ∂joinedHyperbolicAngleMeasure p k v w τ η)
        ∂hyperbolicChartVolume := by
  let ν := joinedHyperbolicAngleMeasure p k v w τ η
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_joinedHyperbolicAngleMeasure p k v w τ η
  let K := joinedHyperbolicKernel φ τ (joinedHyperbolicKernelMass φ τ)
  let P (y : Space) := ∫ a, f (θ + a) y ∂ν
  have hP : Continuous P := by
    apply continuous_compact_integral
    exact hf.comp ((continuous_const.add continuous_snd).prodMk continuous_fst)
  have hP₀ (y : Space) (hy : y ∉ S) : P y = 0 := by
    simp only [P, hfs _ y hy, integral_zero]
  have hK : Continuous (K x) := by
    unfold K joinedHyperbolicKernel
    exact (hφ.comp ((contDiff_joinedHyperbolicSqDistance.continuous.comp
      (continuous_const.prodMk continuous_id)).div_const _)).div_const _
  have hi {J : Space → ℝ} (hJ : Continuous J) :
      Integrable (fun y ↦ J y * P y) hyperbolicChartVolume := by
    apply (hJ.mul hP).integrable_of_hasCompactSupport
    apply hS.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hS.isClosed
    intro y hy
    by_contra hys
    apply hy
    change J y * P y = 0
    rw [hP₀ y hys, mul_zero]
  have hw : Continuous (uncurry fun a y ↦ Real.sqrt (ρ y) * f a y) :=
    (hρ.sqrt.comp continuous_snd).mul hf
  unfold joinedHyperbolicDensityConjugate
  rw [joinedHyperbolicTorusAverage_eq_angular_marginal _ _ _ _ _ _ _ hw,
    joinedHyperbolicTorusAverage_eq_angular_marginal _ _ _ _ _ _ _ hf]
  change (Real.sqrt (ρ x))⁻¹ * (∫ y, K x y * (∫ a, Real.sqrt (ρ y) * f (θ + a) y ∂ν) ∂hyperbolicChartVolume) -
    (∫ y, K x y * P y ∂hyperbolicChartVolume) = _
  have hinner (y : Space) : (∫ a, Real.sqrt (ρ y) * f (θ + a) y ∂ν) =
      Real.sqrt (ρ y) * P y := integral_const_mul _ _
  simp_rw [hinner]
  have he (y : Space) : (Real.sqrt (ρ x))⁻¹ * (K x y * (Real.sqrt (ρ y) * P y)) =
      (K x y * Real.sqrt (ρ y / ρ x)) * P y := by
    rw [Real.sqrt_div (hpos y).le, div_eq_mul_inv]
    ring
  rw [← integral_const_mul]
  simp_rw [he]
  have hki : Integrable (fun y ↦ K x y * Real.sqrt (ρ y / ρ x) * P y)
      hyperbolicChartVolume := hi (hK.mul ((hρ.div_const _).sqrt))
  rw [← integral_sub hki (hi hK)]
  apply integral_congr_ae
  exact Eventually.of_forall fun y ↦ by
    change K x y * Real.sqrt (ρ y / ρ x) * P y - K x y * P y =
      K x y * (Real.sqrt (ρ y / ρ x) - 1) * P y
    ring

private theorem adjoint_longitudinal_profile_eNorm_mass (k : AcousticAverageProfile) :
    let m := (volume : Measure ℝ).restrict (Icc (-1) 1)
    (∫⁻ st : ℝ × ℝ, ‖-deriv k.toFun st.1 * k.toFun st.2‖ₑ ∂m.prod m) =
      ENNReal.ofReal (∫ r in Icc (-1 : ℝ) 1, |deriv k.toFun r|) := by
  dsimp only
  let m := (volume : Measure ℝ).restrict (Icc (-1) 1)
  have hi : Integrable (deriv k.toFun) m :=
    (k.contDiff.continuous_deriv (by simp)).continuousOn.integrableOn_compact isCompact_Icc
  have hk : Integrable k.toFun m := k.contDiff.continuous.continuousOn.integrableOn_compact isCompact_Icc
  have h1 : (∫⁻ r, ‖deriv k.toFun r‖ₑ ∂m) = ENNReal.ofReal (∫ r in Icc (-1 : ℝ) 1, |deriv k.toFun r|) := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hi]
    rfl
  have h2 : (∫⁻ r, ‖k.toFun r‖ₑ ∂m) = 1 := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hk]
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (k.nonneg _)]
    have hmass : (∫ r in Icc (-1 : ℝ) 1, k.toFun r) = 1 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hs ↦ by
        by_contra h
        exact hs (Ioo_subset_Icc_self (k.support_subset h))), k.integral_eq_one]
    rw [hmass, ENNReal.ofReal_one]
  simp_rw [eNorm_mul, eNorm_neg]
  rw [lintegral_prod_mul (f := fun r ↦ ‖deriv k.toFun r‖ₑ) (g := fun r ↦ ‖k.toFun r‖ₑ),
    h1, h2, mul_one]
  · exact hi.aestronglyMeasurable.aemeasurable.eNorm
  · exact hk.aestronglyMeasurable.aemeasurable.eNorm


private theorem adjoint_normalized_kernel_mass
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0)
    (hφ₀ : ∀ s, 0 ≤ φ s) (hφpos : 0 < φ 0) {τ : ℝ} (hτ : 0 < τ) :
    let K := joinedHyperbolicKernel φ τ (joinedHyperbolicKernelMass φ τ)
    (∀ x, (∫⁻ y, ‖K x y‖ₑ ∂hyperbolicChartVolume) = 1) ∧
      (∀ y, (∫⁻ x, ‖K x y‖ₑ ∂hyperbolicChartVolume) = 1) := by
  let mass := joinedHyperbolicKernelMass φ τ
  let K := joinedHyperbolicKernel φ τ mass
  have hmass : 0 < mass := joinedHyperbolicKernelMass_pos hφ hφ₀ hcut hφpos hτ
  have hK : Continuous (uncurry K) := (contDiff_joinedHyperbolicKernel hφ τ mass).continuous
  have hK₀ (x y : Space) : 0 ≤ K x y := div_nonneg (hφ₀ _) hmass.le
  have hz (x y : Space) (hxy : τ < hyperbolicChartDist x y) : K x y = 0 :=
    joinedHyperbolicKernel_eq_zero_of_width_le hcut hτ mass hxy.le
  constructor
  · intro x
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (adjoint_integrable_kernel_slice hK hz x).1]
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hK₀ x _)]
    rw [integral_joinedHyperbolicKernel_eq_one hmass.ne', ENNReal.ofReal_one]
  · intro y
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (adjoint_integrable_kernel_slice hK hz y).2]
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hK₀ _ y)]
    rw [integral_joinedHyperbolicKernel_eq_one_left hmass.ne', ENNReal.ofReal_one]

private theorem continuous_adjoint_angleStep (p : ℝ) (v : ℝ × ℝ) :
    Continuous (acousticAngleStep p v) :=
  ((AddCircle.continuous_mk' p).comp (continuous_id.mul continuous_const)).prodMk
    ((AddCircle.continuous_mk' p).comp (continuous_id.mul continuous_const))

private theorem adjoint_density_defect_schur
    {ρ : Space → ℝ} (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0)
    (hφ₀ : ∀ s, 0 ≤ φ s) (hφpos : 0 < φ 0) {τ A : ℝ} (hτ : 0 < τ)
    (_hA : 0 ≤ A)
    (hratio : ∀ x y, y ∈ hyperbolicChartClosedBall x τ →
      |Real.sqrt (ρ y / ρ x) - 1| ≤ τ * A) :
    let W := joinedHyperbolicChartDensityDefect ρ φ τ (joinedHyperbolicKernelMass φ τ)
    Continuous (uncurry W) ∧
      (∀ x, (∫⁻ y, ‖W x y‖ₑ ∂hyperbolicChartVolume) ≤ ENNReal.ofReal (τ * A)) ∧
      (∀ y, (∫⁻ x, ‖W x y‖ₑ ∂hyperbolicChartVolume) ≤ ENNReal.ofReal (τ * A)) := by
  let mass := joinedHyperbolicKernelMass φ τ
  let K := joinedHyperbolicKernel φ τ mass
  let W := joinedHyperbolicChartDensityDefect ρ φ τ mass
  have hK : Continuous (uncurry K) := (contDiff_joinedHyperbolicKernel hφ τ mass).continuous
  have hW : Continuous (uncurry W) :=
    hK.mul ((((hρ.comp continuous_snd).div (hρ.comp continuous_fst)
      (fun q ↦ (hpos q.1).ne')).sqrt).sub continuous_const)
  obtain ⟨row, col⟩ := adjoint_normalized_kernel_mass hφ hcut hφ₀ hφpos hτ
  have hpoint (x y : Space) : ‖W x y‖ₑ ≤ ENNReal.ofReal (τ * A) * ‖K x y‖ₑ := by
    by_cases hy : y ∈ hyperbolicChartClosedBall x τ
    · rw [show W x y = K x y * (Real.sqrt (ρ y / ρ x) - 1) by rfl,
        eNorm_mul, mul_comm (ENNReal.ofReal (τ * A)), Real.eNorm_eq_ofReal_abs (Real.sqrt (ρ y / ρ x) - 1)]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hratio x y hy))
    · have hd : τ < hyperbolicChartDist x y := hyperbolicChartDist_comm y x ▸ lt_of_not_ge hy
      rw [show W x y = K x y * (Real.sqrt (ρ y / ρ x) - 1) by rfl,
        show K x y = 0 from joinedHyperbolicKernel_eq_zero_of_width_le hcut hτ mass hd.le,
        zero_mul, eNorm_zero]
      exact bot_le
  refine ⟨hW, fun x ↦ (lintegral_mono (hpoint x)).trans_eq ?_,
    fun y ↦ (lintegral_mono (fun x ↦ hpoint x y)).trans_eq ?_⟩
  · rw [lintegral_const_mul _ (hK.uncurry_left x).measurable.eNorm, row x, mul_one]
  · rw [lintegral_const_mul _ (hK.uncurry_right y).measurable.eNorm, col y, mul_one]

private theorem adjoint_longitudinal_conjugate_defect_of_schur
    {p : ℝ} [Fact (0 < p)] (μ : Measure (AddCircle p × AddCircle p))
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {ρ : Space → ℝ} (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {τ B : ℝ} (hτ : 0 < τ)
    (hr : ∀ x, (∫⁻ y, ‖joinedHyperbolicChartDensityDefect ρ φ τ
      (joinedHyperbolicKernelMass φ τ) x y‖ₑ ∂hyperbolicChartVolume) ≤
      ENNReal.ofReal (τ * B))
    (hc : ∀ y, (∫⁻ x, ‖joinedHyperbolicChartDensityDefect ρ φ τ
      (joinedHyperbolicKernelMass φ τ) x y‖ₑ ∂hyperbolicChartVolume) ≤
      ENNReal.ofReal (τ * B))
    {f df : (AddCircle p × AddCircle p) → Space → ℝ}
    (hf : Continuous (uncurry f)) (hdf : Continuous (uncurry df))
    (hd : ∀ θ y, HasDerivAt (fun t ↦ f (θ + acousticAngleStep p v t) y) (df θ y) 0)
    {S : Set Space} (hS : IsCompact S) (hdfs : ∀ a y, y ∉ S → df a y = 0) :
    eLpNorm (fun q ↦ joinedHyperbolicDensityConjugate ρ φ τ k v w η df q.1 q.2 -
      joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ (joinedHyperbolicKernelMass φ τ)
        k v w η df q.1 q.2) 2 (μ.prod hyperbolicChartVolume) ≤
      ENNReal.ofReal (B) * ENNReal.ofReal (∫ r in Icc (-1 : ℝ) 1, |deriv k.toFun r|) *
        eLpNorm (uncurry f) 2 (μ.prod hyperbolicChartVolume) := by
  let J := joinedHyperbolicChartDensityDefect ρ φ τ (joinedHyperbolicKernelMass φ τ)
  let L (x y : Space) := τ⁻¹ * J x y
  let A := ENNReal.ofReal (B)
  let m := (volume : Measure ℝ).restrict (Icc (-1) 1)
  let shift (st : ℝ × ℝ) :=
    acousticAngleStep p v (τ * st.1) + acousticAngleStep p w (τ * η * st.2)
  let g (st : ℝ × ℝ) := -deriv k.toFun st.1 * k.toFun st.2
  have hs : Measurable shift :=
    (((continuous_adjoint_angleStep p v).comp (continuous_const.mul continuous_fst)).add
      ((continuous_adjoint_angleStep p w).comp (continuous_const.mul continuous_snd))).measurable
  have hg : Measurable g :=
    (((k.contDiff.continuous_deriv (by simp)).comp continuous_fst).neg.mul
      (k.contDiff.continuous.comp continuous_snd)).measurable
  have hJ : Continuous (uncurry J) :=
    (contDiff_joinedHyperbolicKernel hφ τ (joinedHyperbolicKernelMass φ τ)).continuous.mul
      ((((hρ.comp continuous_snd).div (hρ.comp continuous_fst) (fun q ↦ (hpos q.1).ne')).sqrt).sub
        continuous_const)
  have hL : Measurable (uncurry L) := measurable_const.mul hJ.measurable
  have hscale' : ENNReal.ofReal τ⁻¹ * ENNReal.ofReal (τ * B) = A := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hτ.le)]
    congr 1
    calc
      _ = (τ⁻¹ * τ) * (B) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hτ.ne', one_mul]
  have row (x : Space) : (∫⁻ y, ‖L x y‖ₑ ∂hyperbolicChartVolume) ≤ A := by
    have hj : Measurable (fun y ↦ ‖J x y‖ₑ) := (hJ.uncurry_left x).measurable.eNorm
    simp only [L, eNorm_mul, Real.eNorm_eq_ofReal (inv_nonneg.mpr hτ.le)]
    rw [lintegral_const_mul _ hj, ← hscale']
    exact mul_le_mul' le_rfl (hr x)
  have col (y : Space) : (∫⁻ x, ‖L x y‖ₑ ∂hyperbolicChartVolume) ≤ A := by
    have hj : Measurable (fun x ↦ ‖J x y‖ₑ) := (hJ.uncurry_right y).measurable.eNorm
    simp only [L, eNorm_mul, Real.eNorm_eq_ofReal (inv_nonneg.mpr hτ.le)]
    rw [lintegral_const_mul _ hj, ← hscale']
    exact mul_le_mul' le_rfl (hc y)
  have hA (θ : AddCircle p × AddCircle p) (y : Space) :
      (∫ a, df (θ + a) y ∂joinedHyperbolicAngleMeasure p k v w τ η) =
        τ⁻¹ * ∫ st, g st * f (θ + shift st) y ∂m.prod m := by
    have hf' : Continuous (fun a ↦ f a y) := hf.comp (continuous_id.prodMk continuous_const)
    have hdf' : Continuous (fun a ↦ df a y) := hdf.comp (continuous_id.prodMk continuous_const)
    rw [integral_joinedHyperbolicAngleMeasure_longitudinalDeriv_eq k v w hτ.ne' η
      hf' hdf' (fun a ↦ hd a y) θ]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun s ↦ by dsimp only [g, shift]; ring
  have hF (θ : AddCircle p × AddCircle p) (x : Space) :
      joinedHyperbolicDensityConjugate ρ φ τ k v w η df θ x -
        joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ (joinedHyperbolicKernelMass φ τ)
          k v w η df θ x =
        ∫ y, L x y * (∫ st, g st * f (θ + shift st) y ∂m.prod m) ∂hyperbolicChartVolume := by
    rw [adjoint_integral_density_defect_eq_sub hρ hpos hφ.continuous τ k v w η hdf hS hdfs]
    apply integral_congr_ae
    refine Eventually.of_forall fun y ↦ ?_
    change J x y * (∫ a, df (θ + a) y ∂joinedHyperbolicAngleMeasure p k v w τ η) =
      L x y * (∫ st, g st * f (θ + shift st) y ∂m.prod m)
    rw [hA θ y]
    dsimp only [L]
    ring
  have he : (fun q : (AddCircle p × AddCircle p) × Space ↦
      joinedHyperbolicDensityConjugate ρ φ τ k v w η df q.1 q.2 -
        joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ (joinedHyperbolicKernelMass φ τ)
          k v w η df q.1 q.2) =
      fun q ↦ ∫ y, L q.2 y * (∫ st, g st * f (q.1 + shift st) y ∂m.prod m) ∂hyperbolicChartVolume :=
    funext fun q ↦ hF q.1 q.2
  rw [he]
  have h := eLpNorm_sq_hyperbolic_kernel_with_angular_shifts_le μ (m.prod m) hs hg hL row col hf.measurable
  have hmass : (∫⁻ st, ‖g st‖ₑ ∂m.prod m) = ENNReal.ofReal (∫ r in Icc (-1 : ℝ) 1, |deriv k.toFun r|) :=
    adjoint_longitudinal_profile_eNorm_mass k
  rw [hmass] at h
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp


  simpa only [A, ENNReal.rpow_two, mul_pow, pow_two, mul_assoc, mul_left_comm, mul_comm] using h

private theorem adjoint_eLpNorm_mul_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {b f : X → ℝ} (hb : Measurable b) (hf : Measurable f) {M : ℝ}
    (hM : 0 ≤ M) (hbound : ∀ x, |b x| ≤ M) :
    eLpNorm (fun x ↦ b x * f x) 2 μ ≤ ENNReal.ofReal M * eLpNorm f 2 μ := by
  have h := eLpNorm_mono (μ := μ) (p := 2) ((hb.mul hf).aestronglyMeasurable)
    (g := M • f) (fun x ↦ by
      simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, Pi.smul_apply, smul_eq_mul, abs_of_nonneg hM]
      exact mul_le_mul_of_nonneg_right (hbound x) (abs_nonneg _))
  rwa [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hM] at h

/-- A continuously differentiable lifted field provides the continuous
time jet needed to transfer differentiation to the averaging profile. -/
theorem exists_continuous_joinedCore_time_jet {p : ℝ} (v : ℝ × ℝ) {F : Field[p]}
    (hF : ∀ θ, ContDiff ℝ 1 (joinedCoreLift F θ)) :
    ∃ G : Field[p], Continuous (uncurry G) ∧
      ∀ θ x, HasDerivAt (fun t ↦ F (θ + acousticAngleStep p v t) x) (G θ x) 0 := by
  refine ⟨joinedCoreDeriv v .time F, ?_, fun θ x ↦ ?_⟩
  · exact continuous_uncurry_of_joinedCoreLift
      (contDiff_joinedCoreLift_deriv (n := 0) v .time 0 (hF 0)).continuous
  · have h := hasDerivAt_joinedCoreDeriv_time v θ x 0 (hF θ)
    have hzero : acousticAngleStep p v 0 = 0 := by
      simp only [acousticAngleStep, zero_mul, AddCircle.coe_zero, Prod.zero_eq_mk]
    rwa [hzero, add_zero] at h

/-- The physical time derivative of the full adjoint correction is bounded
by first-order ball energy. The next time jet is used only to transfer the
derivative to the angular profile. -/
theorem eLpNorm_joinedCoreDeriv_time_adjointTestDefect_le
    {p : ℝ} [Fact (0 < p)] (μ : Measure (Torus[p]))
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {ρ b : Space → ℝ} (hρ : ContDiff ℝ 1 ρ) (hb : ContDiff ℝ 1 b)
    (hpos : ∀ x, 0 < ρ x) (hbpos : ∀ x, 0 < b x)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0)
    (hφ₀ : ∀ s, 0 ≤ φ s) (hφpos : 0 < φ 0)
    {τ B L M : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hscale : (2 * L + B) * (τ * Real.cosh 2) ≤ 1)
    (hgradρ : ∀ x z : Space, z ∈ Metric.closedBall 0 (Real.sinh τ) →
      ‖fderiv ℝ (fun y ↦ Real.log (ρ (joinedHyperboloidBoost y (-x)))) z‖ ≤ B)
    (hgradb : ∀ x z : Space, z ∈ Metric.closedBall 0 (Real.sinh τ) →
      ‖fderiv ℝ (fun y ↦ Real.log (b (joinedHyperboloidBoost y (-x)))) z‖ ≤ L)
    (hM : 0 ≤ M) (hbM : ∀ x, b x ≤ M)
    {R J : ℝ} (hJ : 0 ≤ J) (hlo : ∀ x ∈ hyperbolicChartClosedBall 0 R, 1 ≤ J * ρ x)
    {f df dg : Field[p]} (hf : Continuous (uncurry f)) (hdf : Continuous (uncurry df))
    (hdg : Continuous (uncurry dg))
    (hjet : ∀ θ x, HasDerivAt
      (fun t ↦ (df - f) (θ + acousticAngleStep p v t) x) (dg θ x) 0)
    (hfs : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → f θ x = 0)
    (hdfs : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → df θ x = 0)
    (hreg : ∀ θ, ContDiff ℝ 1 (joinedCoreLift
      (joinedCoreAdjointTestDefect ρ φ τ k v w η (fun _ x ↦ b x) f df) θ)) :
    eLpNorm (uncurry (joinedCoreDeriv v .time
      (joinedCoreAdjointTestDefect ρ φ τ k v w η (fun _ x ↦ b x) f df)))
      2 (μ.prod hyperbolicChartVolume) ≤
      (ENNReal.ofReal M * (ENNReal.ofReal ((2 * L + B) * Real.cosh 2) +
        ENNReal.ofReal (B * Real.cosh 2)) *
        ENNReal.ofReal (∫ s in Icc (-1 : ℝ) 1, |deriv k.toFun s|) *
        (2 * ENNReal.ofReal (Real.sqrt J))) * joinedBallChartEnergy μ R ρ f df := by
  let β := fun x ↦ b x ^ 2 / ρ x
  let A := joinedHyperbolicDensityConjugate (p := p) ρ φ τ k v w η
  let H := joinedHyperbolicDensityConjugate (p := p) β φ τ k v w η
  let Q := joinedHyperbolicTorusAverage (p := p) hyperbolicChartVolume φ τ (joinedHyperbolicKernelMass φ τ) k v w η
  let g : Field[p] := df - f
  let V := μ.prod hyperbolicChartVolume
  let S := hyperbolicChartClosedBall 0 R
  let a : Torus[p] × Space → ℝ := fun q ↦ H dg q.1 q.2 - Q dg q.1 q.2
  let c : Torus[p] × Space → ℝ := fun q ↦ A dg q.1 q.2 - Q dg q.1 q.2
  let D := ENNReal.ofReal (∫ s in Icc (-1 : ℝ) 1, |deriv k.toFun s|)
  have hβ : ContDiff ℝ 1 β := (hb.pow 2).div hρ fun x ↦ (hpos x).ne'
  have hβpos (x : Space) : 0 < β x := div_pos (pow_pos (hbpos x) _) (hpos x)
  have hS := isCompact_hyperbolicChartClosedBall 0 R
  have hg : Continuous (uncurry g) := hdf.sub hf
  have hdgs (θ : Torus[p]) (x : Space) (hx : x ∉ S) : dg θ x = 0 := by
    simpa only [Pi.sub_apply, hdfs _ _ hx, hfs _ _ hx, sub_self, deriv_const]
      using (hjet θ x).deriv.symm
  have hgradβ (x z : Space) (hz : z ∈ Metric.closedBall 0 (Real.sinh τ)) :=
    norm_fderiv_log_joined_effective_density_le hρ hb hpos hbpos x z (hgradρ x z hz) (hgradb x z hz)
  have hscaleρ : B * (τ * Real.cosh 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (show B ≤ 2 * L + B by linarith only [hL])
      (by positivity)).trans hscale
  obtain ⟨_, hrowβ, hcolβ⟩ := adjoint_density_defect_schur hβ.continuous hβpos
    hφ hcut hφ₀ hφpos hτ (show 0 ≤ (2 * L + B) * Real.cosh 2 by positivity)
    (fun x y hy ↦ (abs_sqrt_joined_density_ratio_sub_one_le hβ hβpos hτ
      (hτ₁.trans (by norm_num)) (by positivity) hscale hgradβ hy).trans_eq (by ring))
  obtain ⟨_, hrowρ, hcolρ⟩ := adjoint_density_defect_schur hρ.continuous hpos
    hφ hcut hφ₀ hφpos hτ (show 0 ≤ B * Real.cosh 2 by positivity)
    (fun x y hy ↦ (abs_sqrt_joined_density_ratio_sub_one_le hρ hpos hτ
      (hτ₁.trans (by norm_num)) hB hscaleρ hgradρ hy).trans_eq (by ring))
  have ha : eLpNorm a 2 V ≤ ENNReal.ofReal ((2 * L + B) * Real.cosh 2) * D * eLpNorm (uncurry g) 2 V :=
    adjoint_longitudinal_conjugate_defect_of_schur μ k v w η hβ.continuous hβpos hφ hτ
      hrowβ hcolβ hg hdg hjet hS hdgs
  have hc : eLpNorm c 2 V ≤ ENNReal.ofReal (B * Real.cosh 2) * D * eLpNorm (uncurry g) 2 V :=
    adjoint_longitudinal_conjugate_defect_of_schur μ k v w η hρ.continuous hpos hφ hτ
      hrowρ hcolρ hg hdg hjet hS hdgs
  have hs₀ : acousticAngleStep p v 0 = 0 := by
    simp only [acousticAngleStep, zero_mul, AddCircle.coe_zero, Prod.zero_eq_mk]
  have he (θ : Torus[p]) (x : Space) :
      joinedCoreDeriv v .time (joinedCoreAdjointTestDefect ρ φ τ k v w η (fun _ y ↦ b y) f df) θ x =
        b x * (a (θ, x) - c (θ, x)) := by
    have h₁ := hasDerivAt_joinedCoreDeriv_time v θ x 0 (hreg θ)
    rw [hs₀, add_zero] at h₁
    have h₂ := ((hasDerivAt_joinedHyperbolicDensityConjugate_angle hβ.continuous hφ hcut hτ
      k v w v η hg hdg hjet θ x).sub
      (hasDerivAt_joinedHyperbolicDensityConjugate_angle hρ.continuous hφ hcut hτ
        k v w v η hg hdg hjet θ x)).const_mul (b x)
    have h₃ := h₂.congr_of_eventuallyEq (Eventually.of_forall fun t ↦
      joinedCoreAdjointTestDefect_eq_density_change hρ.continuous hpos hbpos hφ τ k v w η hf hdf
        hfs hdfs (θ + acousticAngleStep p v t) x)
    rw [h₁.unique h₃]
    dsimp only [a, c, A, H, β]
    ring
  have hA := continuous_joinedHyperbolicDensityConjugate_of_support hρ.continuous hpos hφ τ k v w η hdg hdgs
  have hH := continuous_joinedHyperbolicDensityConjugate_of_support hβ.continuous hβpos hφ τ k v w η hdg hdgs
  have hm : Measurable (a - c) := by
    have he' : a - c = uncurry (H dg) - uncurry (A dg) := by
      funext q
      dsimp only [a, c, Pi.sub_apply, uncurry]
      ring
    rw [he']
    exact hH.measurable.sub hA.measurable
  obtain ⟨_, _, hgE⟩ := eLpNorm_joinedBallChart_field_time_test_le μ hf.measurable hdf.measurable hfs hdfs hJ hlo
  change eLpNorm (uncurry g) 2 V ≤ _ at hgE
  change eLpNorm (fun q ↦ joinedCoreDeriv v .time _ q.1 q.2) 2 V ≤ _
  simp_rw [he]
  refine (adjoint_eLpNorm_mul_le V (b := b ∘ Prod.snd) (hb.continuous.measurable.comp measurable_snd)
    hm hM (fun q ↦ by simpa only [comp_apply, abs_of_pos (hbpos q.2)] using hbM q.2)).trans ?_
  calc
    _ ≤ ENNReal.ofReal M * (eLpNorm a 2 V + eLpNorm c 2 V) :=
      mul_le_mul' le_rfl (eLpNorm_sub_le (by norm_num))
    _ ≤ ENNReal.ofReal M * (ENNReal.ofReal ((2 * L + B) * Real.cosh 2) * D * eLpNorm (uncurry g) 2 V +
        ENNReal.ofReal (B * Real.cosh 2) * D * eLpNorm (uncurry g) 2 V) :=
      mul_le_mul' le_rfl (add_le_add ha hc)
    _ = (ENNReal.ofReal M * (ENNReal.ofReal ((2 * L + B) * Real.cosh 2) +
        ENNReal.ofReal (B * Real.cosh 2)) * D) * eLpNorm (uncurry g) 2 V := by
      rw [← add_mul, ← add_mul, ← mul_assoc, ← mul_assoc]
    _ ≤ _ := by
      simpa only [D, V, g, uncurry, Pi.sub_apply, mul_assoc] using mul_le_mul' (le_refl
        (ENNReal.ofReal M * (ENNReal.ofReal ((2 * L + B) * Real.cosh 2) +
          ENNReal.ofReal (B * Real.cosh 2)) * D)) hgE



private theorem adjoint_centered_density_deriv_formula
    {ρ : Space → ℝ} (hρ : ContDiff ℝ 1 ρ) (hpos : ∀ x, 0 < ρ x)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (τ mass : ℝ) (u x y : Space) :
    joinedHyperbolicChartDensityDefectDeriv ρ φ τ mass u x y =
      joinedHyperbolicCenteredKernelDeriv φ τ mass u x y * (Real.sqrt (ρ y / ρ x) - 1) -
        joinedHyperbolicKernel φ τ mass x y *
          (Real.sqrt (ρ y / ρ x) *
            fderiv ℝ (fun z ↦ Real.log (ρ (joinedHyperboloidBoost z (-x)))) 0 u / 2) := by
  let ℓ := fun z ↦ Real.log (ρ (joinedHyperboloidBoost z (-x)))
  let F := fun t : ℝ ↦ (Real.log (ρ y) - ℓ (t • u)) / 2
  have hℓ : DifferentiableAt ℝ ℓ 0 :=
    ((hρ.comp (contDiff_adjoint_centered_chart x)).differentiable (by norm_num) 0).log (hpos _).ne'
  have hstep : HasDerivAt (fun t : ℝ ↦ ℓ (t • u)) (fderiv ℝ ℓ 0 u) 0 := by
    simpa only [comp_def, id_eq, one_smul] using hℓ.hasFDerivAt.comp_hasDerivAt_of_eq
      (x := (0 : ℝ)) ((hasDerivAt_id (0 : ℝ)).smul_const u) (by simp only [id_eq, zero_smul])
  have hF : HasDerivAt F (-fderiv ℝ ℓ 0 u / 2) 0 :=
    (((hasDerivAt_const (0 : ℝ) (Real.log (ρ y))).sub hstep).div_const 2).congr_deriv (by rw [zero_sub])
  have he (t : ℝ) :
      Real.exp (F t) = Real.sqrt (ρ y / ρ (joinedHyperboloidBoost (t • u) (-x))) := by
    dsimp only [F, ℓ]
    rw [Real.exp_half, Real.exp_sub, Real.exp_log (hpos y), Real.exp_log (hpos _)]
  have hr := (hF.exp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (he t).symm))
  have h := (hasDerivAt_joinedHyperbolicKernel_centered hφ τ mass u x y).mul (hr.sub_const 1)
  have h₀ : Real.exp (F 0) = Real.sqrt (ρ y / ρ x) := by
    rw [he, zero_smul, adjoint_centered_pole]
  have heq : ((fun t : ℝ ↦ joinedHyperbolicKernel φ τ mass (joinedHyperboloidBoost (t • u) (-x)) y) *
      (fun t ↦ Real.sqrt (ρ y / ρ (joinedHyperboloidBoost (t • u) (-x))) - 1)) =
      fun t ↦ joinedHyperbolicChartDensityDefect ρ φ τ mass (joinedHyperboloidBoost (t • u) (-x)) y := by
    funext t
    rw [Pi.mul_apply, joinedHyperbolicChartDensityDefect]
  rw [joinedHyperbolicChartDensityDefectDeriv, ← heq]
  exact (h.congr_deriv (by rw [h₀, zero_smul, adjoint_centered_pole]; ring)).deriv

private theorem adjoint_continuous_centered_geometry :
    Continuous (fun q : Space × Space ↦ joinedHyperboloidBoost q.1 q.2) := by
  have ht : Continuous joinedHyperboloidTime := by unfold joinedHyperboloidTime; fun_prop
  unfold joinedHyperboloidBoost
  exact continuous_fst.add
    (((continuous_fst.inner continuous_snd).div (continuous_const.add (ht.comp continuous_snd))
      (fun q ↦ ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)))).sub (ht.comp continuous_fst)
      |>.smul continuous_snd)

private theorem adjoint_continuous_centered_kernel {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (τ mass : ℝ) (u : Space) :
    Continuous (uncurry (joinedHyperbolicCenteredKernelDeriv φ τ mass u)) := by
  unfold joinedHyperbolicCenteredKernelDeriv
  have h := (contDiff_joinedHyperbolicKernel hφ τ mass).continuous_fderiv (by simp)
  have hg : Continuous (fun q : Space × Space ↦ ((0 : Space), joinedHyperboloidBoost q.2 q.1)) :=
    continuous_const.prodMk (adjoint_continuous_centered_geometry.comp (continuous_snd.prodMk continuous_fst))
  exact (h.comp hg).clm_apply continuous_const

private theorem adjoint_continuous_log_center_deriv {ρ : Space → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hpos : ∀ x, 0 < ρ x) (u : Space) :
    Continuous (fun x ↦ fderiv ℝ (fun z ↦ Real.log (ρ (joinedHyperboloidBoost z (-x)))) 0 u) := by
  have he (x : Space) :
      fderiv ℝ (fun z ↦ Real.log (ρ (joinedHyperboloidBoost z (-x)))) 0 u =
        fderiv ℝ (fun z ↦ Real.log (ρ z)) x
          (u + (⟪u, x⟫_ℝ / (1 + joinedHyperboloidTime x)) • x) := by
    have h₁ := (((hρ.log (fun x ↦ (hpos x).ne')).differentiable (by norm_num) x).hasFDerivAt
      |>.comp_hasDerivAt_of_eq (x := (0 : ℝ)) (hasDerivAt_joinedHyperboloidBoost_centered_line x u)
      (by rw [zero_smul, adjoint_centered_pole])).deriv
    have h₂ := (((hρ.comp (contDiff_adjoint_centered_chart x)).log
      (fun z ↦ (hpos (joinedHyperboloidBoost z (-x))).ne')).differentiable (by norm_num) 0).hasFDerivAt
      |>.comp_hasDerivAt_of_eq (x := (0 : ℝ)) ((hasDerivAt_id (0 : ℝ)).smul_const u)
        (by simp only [id_eq, zero_smul])
    exact (by simpa only [comp_def, id_eq, one_smul] using h₂.deriv.symm.trans h₁)
  simp_rw [he]
  have ht : Continuous joinedHyperboloidTime := by unfold joinedHyperboloidTime; fun_prop
  exact ((hρ.log (fun x ↦ (hpos x).ne')).continuous_fderiv (by norm_num)).clm_apply
    (continuous_const.add (((continuous_const.inner continuous_id).div (continuous_const.add ht)
      (fun x ↦ by
        change 1 + joinedHyperboloidTime x ≠ 0
        unfold joinedHyperboloidTime
        positivity)).smul continuous_id))

private theorem continuous_adjoint_density_defect_deriv
    {ρ : Space → ℝ} (hρ : ContDiff ℝ 1 ρ) (hpos : ∀ x, 0 < ρ x)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (τ mass : ℝ) (u : Space) :
    Continuous (uncurry (joinedHyperbolicChartDensityDefectDeriv ρ φ τ mass u)) := by
  let K := joinedHyperbolicKernel φ τ mass
  let D := joinedHyperbolicCenteredKernelDeriv φ τ mass u
  let L := fun x ↦ fderiv ℝ (fun y ↦ Real.log (ρ (joinedHyperboloidBoost y (-x)))) 0 u
  let F := fun q : Space × Space ↦ Real.sqrt (ρ q.2 / ρ q.1)
  have hF : Continuous F := ((hρ.continuous.comp continuous_snd).div
    (hρ.continuous.comp continuous_fst) (fun q ↦ (hpos q.1).ne')).sqrt
  have hw : uncurry (joinedHyperbolicChartDensityDefectDeriv ρ φ τ mass u) =
      fun q ↦ D q.1 q.2 * (F q - 1) - K q.1 q.2 * (F q * L q.1 / 2) :=
    funext fun q ↦ adjoint_centered_density_deriv_formula hρ hpos hφ τ mass u q.1 q.2
  rw [hw]
  exact ((adjoint_continuous_centered_kernel hφ τ mass u).mul (hF.sub continuous_const)).sub
    ((contDiff_joinedHyperbolicKernel hφ τ mass).continuous.mul
      ((hF.mul ((adjoint_continuous_log_center_deriv hρ hpos u).comp continuous_fst)).div_const 2))

/-- A centered derivative of the change to a general positive density
is bounded by a constant independent of the spatial width. -/
theorem eLpNorm_deriv_joined_density_conjugate_sub_le
    {p : ℝ} [Fact (0 < p)] (μ : Measure (Torus[p]))
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {ρ : Space → ℝ} (hρ : ContDiff ℝ 1 ρ) (hpos : ∀ x, 0 < ρ x)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0) (hφ₀ : ∀ s, 0 ≤ φ s)
    {m M τ B : ℝ} (hm : 0 < m) (hp : ∀ s ∈ Icc (0 : ℝ) (1 / 4), m ≤ φ s)
    (hM : ∀ s, |deriv φ s| ≤ M) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hB : 0 ≤ B)
    (hscale : B * ((2 * τ) * Real.cosh 2) ≤ 1)
    (hgrad : ∀ x z : Space, z ∈ Metric.closedBall 0 (Real.sinh (2 * τ)) →
      ‖fderiv ℝ (fun y ↦ Real.log (ρ (joinedHyperboloidBoost y (-x)))) z‖ ≤ B)
    (u : Space) {f : Field[p]} (hf : Continuous (uncurry f))
    {S : Set Space} (hS : IsCompact S) (hfs : ∀ θ x, x ∉ S → f θ x = 0) :
    let A := joinedHyperbolicDensityConjugate ρ φ τ k v w η f
    let Q := joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ (joinedHyperbolicKernelMass φ τ) k v w η f
    eLpNorm (fun q : Torus[p] × Space ↦ deriv (fun t : ℝ ↦
      A q.1 (joinedHyperboloidBoost (t • u) (-q.2)) -
        Q q.1 (joinedHyperboloidBoost (t • u) (-q.2))) 0) 2 (μ.prod hyperbolicChartVolume) ≤
      ENNReal.ofReal ((256 * Real.cosh 2 ^ 4 * Real.cosh 1 * M * ‖u‖ * B / m) + B * ‖u‖) *
        eLpNorm (uncurry f) 2 (μ.prod hyperbolicChartVolume) := by
  dsimp only
  let mass := joinedHyperbolicKernelMass φ τ
  let K := joinedHyperbolicKernel φ τ mass
  let D := joinedHyperbolicCenteredKernelDeriv φ τ mass u
  let W := joinedHyperbolicChartDensityDefectDeriv ρ φ τ mass u
  let L := fun x ↦ fderiv ℝ (fun y ↦ Real.log (ρ (joinedHyperboloidBoost y (-x)))) 0 u
  let F := fun q : Space × Space ↦ Real.sqrt (ρ q.2 / ρ q.1)
  let a := B * ((2 * τ) * Real.cosh 2)
  let d := B * ‖u‖
  let Z := 128 * Real.cosh 2 ^ 3 * Real.cosh 1 * M * ‖u‖ / (m * τ)
  have hφpos : 0 < φ 0 := hm.trans_le (hp 0 (by norm_num))
  have hmass : 0 < mass := joinedHyperbolicKernelMass_pos hφ hφ₀ hcut hφpos hτ
  have hK : Continuous (uncurry K) := (contDiff_joinedHyperbolicKernel hφ τ mass).continuous
  have hD : Continuous (uncurry D) := adjoint_continuous_centered_kernel hφ τ mass u
  have hW : Continuous (uncurry W) := continuous_adjoint_density_defect_deriv hρ hpos hφ τ mass u
  have hLbd (x : Space) : |L x| ≤ d :=
    (ContinuousLinearMap.le_opNorm _ u).trans (mul_le_mul_of_nonneg_right
      (hgrad x 0 (Metric.mem_closedBall_self (Real.sinh_nonneg_iff.mpr (by positivity)))) (norm_nonneg _))
  have hDbound (x y : Space) := abs_joinedHyperbolicCenteredKernelDeriv_le hφ hcut hM hτ hmass u x y
  have hDzero (x y : Space) (hy : y ∉ hyperbolicChartBall x (2 * τ)) : D x y = 0 := by
    have h := hDbound x y
    rw [indicator_of_notMem hy] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  have hKzero (x y : Space) (hy : y ∉ hyperbolicChartBall x (2 * τ)) : K x y = 0 := by
    have hd : 2 * τ ≤ hyperbolicChartDist y x := le_of_not_gt hy
    rw [hyperbolicChartDist_comm] at hd
    exact joinedHyperbolicKernel_eq_zero_of_width_le hcut hτ mass (by linarith only [hd, hτ])
  have hpoint (x y : Space) :
      ‖W x y‖ₑ ≤ ENNReal.ofReal a * ‖D x y‖ₑ + ENNReal.ofReal d * ‖K x y‖ₑ := by
    by_cases hy : y ∈ hyperbolicChartBall x (2 * τ)
    · have hy' : y ∈ hyperbolicChartClosedBall x (2 * τ) := le_of_lt (show hyperbolicChartDist y x < 2 * τ from hy)
      have hratio : |F (x, y) - 1| ≤ a := abs_sqrt_joined_density_ratio_sub_one_le hρ hpos
        (by positivity) (by linarith only [hτ₁]) hB hscale hgrad hy'
      have hFle : F (x, y) ≤ 2 := by
        linarith only [(abs_le.mp hratio).2, hscale]
      have hprod : |F (x, y) * L x / 2| ≤ d := by
        rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 2 from zero_le_two), abs_mul,
          abs_of_nonneg (show 0 ≤ F (x, y) from Real.sqrt_nonneg _)]
        exact (div_le_iff₀ zero_lt_two).mpr
          ((mul_le_mul hFle (hLbd x) (abs_nonneg _) zero_le_two).trans_eq (mul_comm _ _))
      have he : W x y = D x y * (F (x, y) - 1) - K x y * (F (x, y) * L x / 2) :=
        adjoint_centered_density_deriv_formula hρ hpos hφ τ mass u x y
      rw [he]
      refine eNorm_sub_le.trans ?_
      rw [eNorm_mul, eNorm_mul, mul_comm (ENNReal.ofReal a), mul_comm (ENNReal.ofReal d)]
      apply add_le_add
      · exact mul_le_mul' le_rfl (by rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hratio)
      · exact mul_le_mul' le_rfl (by rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hprod)
    · have he : W x y = D x y * (F (x, y) - 1) - K x y * (F (x, y) * L x / 2) :=
        adjoint_centered_density_deriv_formula hρ hpos hφ τ mass u x y
      rw [he, hDzero x y hy, hKzero x y hy, zero_mul, zero_mul, sub_self, eNorm_zero]
      exact bot_le
  obtain ⟨hKr, hKc⟩ := adjoint_normalized_kernel_mass hφ hcut hφ₀ hφpos hτ
  have hDs (x y : Space) (hd : 2 * τ < hyperbolicChartDist x y) : D x y = 0 :=
    hDzero x y (fun hy ↦ (not_lt_of_ge hd.le) (hyperbolicChartDist_comm y x ▸ hy))
  have hDr (x : Space) : (∫⁻ y, ‖D x y‖ₑ ∂hyperbolicChartVolume) ≤ ENNReal.ofReal Z := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (adjoint_integrable_kernel_slice hD hDs x).1]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [Real.norm_eq_abs] using
        (schur_joinedHyperbolicCenteredKernelDeriv_le hφ hcut hφ₀ hm hp hM hτ hτ₁ u x).1)
  have hDc (y : Space) : (∫⁻ x, ‖D x y‖ₑ ∂hyperbolicChartVolume) ≤ ENNReal.ofReal Z := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (adjoint_integrable_kernel_slice hD hDs y).2]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [Real.norm_eq_abs] using
        (schur_joinedHyperbolicCenteredKernelDeriv_le hφ hcut hφ₀ hm hp hM hτ hτ₁ u y).2)
  have hZ : 0 ≤ Z := by
    have := (abs_nonneg (deriv φ 0)).trans (hM 0)
    dsimp [Z]
    positivity
  have he : ENNReal.ofReal a * ENNReal.ofReal Z + ENNReal.ofReal d =
      ENNReal.ofReal ((256 * Real.cosh 2 ^ 4 * Real.cosh 1 * M * ‖u‖ * B / m) + B * ‖u‖) := by
    rw [← ENNReal.ofReal_mul (show 0 ≤ a by dsimp [a]; positivity),
      ← ENNReal.ofReal_add (mul_nonneg (show 0 ≤ a by dsimp [a]; positivity) hZ)
        (mul_nonneg hB (norm_nonneg _))]
    congr 1
    dsimp only [a, Z, d]
    field_simp [hm.ne', hτ.ne']; ring
  have hr (x : Space) : (∫⁻ y, ‖W x y‖ₑ ∂hyperbolicChartVolume) ≤
      ENNReal.ofReal a * ENNReal.ofReal Z + ENNReal.ofReal d := by
    apply (lintegral_mono (hpoint x)).trans
    have hdm := (hD.uncurry_left x).measurable.eNorm
    have hkm := (hK.uncurry_left x).measurable.eNorm
    rw [lintegral_add_left (show Measurable (fun z ↦ ENNReal.ofReal a * _) from measurable_const.mul hdm), lintegral_const_mul _ hdm,
      lintegral_const_mul _ hkm, hKr x, mul_one]
    exact add_le_add (mul_le_mul' le_rfl (hDr x)) le_rfl
  have hc (y : Space) : (∫⁻ x, ‖W x y‖ₑ ∂hyperbolicChartVolume) ≤
      ENNReal.ofReal a * ENNReal.ofReal Z + ENNReal.ofReal d := by
    apply (lintegral_mono (fun x ↦ hpoint x y)).trans
    have hdm := (hD.uncurry_right y).measurable.eNorm
    have hkm := (hK.uncurry_right y).measurable.eNorm
    rw [lintegral_add_left (show Measurable (fun z ↦ ENNReal.ofReal a * _) from measurable_const.mul hdm), lintegral_const_mul _ hdm,
      lintegral_const_mul _ hkm, hKc y, mul_one]
    exact add_le_add (mul_le_mul' le_rfl (hDc y)) le_rfl
  simp_rw [(hasDerivAt_joinedHyperbolicDensityConjugate_sub hρ hpos hφ τ k v w η hf hS hfs _ _ u).deriv]
  rw [← he]
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  simpa only [ENNReal.rpow_two, pow_two] using
    eLpNorm_sq_joinedHyperbolicAngularKernel_le_of_schur μ k v w τ η hW.measurable hr hc hf.measurable



private theorem adjoint_density_conjugate_sub_le
    {p : ℝ} [Fact (0 < p)] (μ : Measure (Torus[p]))
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {ρ : Space → ℝ} (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0)
    (hφ₀ : ∀ s, 0 ≤ φ s) (hφpos : 0 < φ 0)
    {τ A : ℝ} (hτ : 0 < τ) (hA : 0 ≤ A)
    (hratio : ∀ x y, y ∈ hyperbolicChartClosedBall x τ → |Real.sqrt (ρ y / ρ x) - 1| ≤ τ * A)
    {f : Field[p]} (hf : Continuous (uncurry f))
    {S : Set Space} (hS : IsCompact S) (hfs : ∀ θ x, x ∉ S → f θ x = 0) :
    eLpNorm (fun q ↦ joinedHyperbolicDensityConjugate ρ φ τ k v w η f q.1 q.2 -
      joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ (joinedHyperbolicKernelMass φ τ)
        k v w η f q.1 q.2) 2 (μ.prod hyperbolicChartVolume) ≤
      ENNReal.ofReal (τ * A) * eLpNorm (uncurry f) 2 (μ.prod hyperbolicChartVolume) := by
  obtain ⟨hW, hr, hc⟩ := adjoint_density_defect_schur hρ hpos hφ hcut hφ₀ hφpos hτ hA hratio
  simp_rw [adjoint_integral_density_defect_eq_sub hρ hpos hφ.continuous τ k v w η hf hS hfs]
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  simpa only [ENNReal.rpow_two, pow_two] using
    eLpNorm_sq_joinedHyperbolicAngularKernel_le_of_schur μ k v w τ η hW.measurable hr hc hf.measurable

private theorem adjoint_centered_fderiv
    {F : Space → ℝ} {x u : Space} (hF : DifferentiableAt ℝ F x) :
    deriv (fun t : ℝ ↦ F (joinedHyperboloidBoost (t • u) (-x))) 0 =
      fderiv ℝ F x (u + (⟪u, x⟫_ℝ / (1 + joinedHyperboloidTime x)) • x) :=
  (hF.hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) (hasDerivAt_joinedHyperboloidBoost_centered_line x u)
    (by rw [zero_smul, adjoint_centered_pole])).deriv

/-- Centered differentiation preserves continuity on the lifted physical core. -/
theorem continuous_joinedCore_centered_deriv {p : ℝ} {F : Field[p]}
    (hF : ∀ θ, ContDiff ℝ 1 (joinedCoreLift F θ)) (u : Space) :
    Continuous (fun q : Torus[p] × Space ↦ deriv
      (fun t : ℝ ↦ F q.1 (joinedHyperboloidBoost (t • u) (-q.2))) 0) := by
  apply continuous_uncurry_of_joinedCoreLift (F := fun θ x ↦ deriv
    (fun t : ℝ ↦ F θ (joinedHyperboloidBoost (t • u) (-x))) 0)
  let d := fun x : Space ↦ u + (⟪u, x⟫_ℝ / (1 + joinedHyperboloidTime x)) • x
  have ht : Continuous joinedHyperboloidTime := by unfold joinedHyperboloidTime; fun_prop
  have hd : Continuous d := continuous_const.add (((continuous_const.inner continuous_id).div
    (continuous_const.add ht) (fun x ↦ by
      change 1 + joinedHyperboloidTime x ≠ 0
      unfold joinedHyperboloidTime
      positivity)).smul continuous_id)
  have he : joinedCoreLift (fun θ x ↦ deriv
      (fun t : ℝ ↦ F θ (joinedHyperboloidBoost (t • u) (-x))) 0) 0 =
      fun q ↦ fderiv ℝ (joinedCoreLift F 0) q (0, d q.2) := by
    funext q
    have hcurve := HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) q.1)
      (hasDerivAt_joinedHyperboloidBoost_centered_line q.2 u)
    have h := ((hF 0).differentiable (by norm_num) q).hasFDerivAt.comp_hasDerivAt_of_eq
      (x := (0 : ℝ)) hcurve (by rw [zero_smul, adjoint_centered_pole])
    exact h.deriv
  rw [he]
  exact ((hF 0).continuous_fderiv (by norm_num)).clm_apply (continuous_const.prodMk (hd.comp continuous_snd))

private theorem measurable_adjoint_centered_density_defect
    {p : ℝ} [Fact (0 < p)] {ρ : Space → ℝ} (hρ : ContDiff ℝ 1 ρ) (hpos : ∀ x, 0 < ρ x)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (τ : ℝ) (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {f : Field[p]} (hf : Continuous (uncurry f))
    {S : Set Space} (hS : IsCompact S) (hfs : ∀ θ x, x ∉ S → f θ x = 0) (u : Space) :
    Measurable (fun q : Torus[p] × Space ↦ deriv (fun t : ℝ ↦
      joinedHyperbolicDensityConjugate ρ φ τ k v w η f q.1 (joinedHyperboloidBoost (t • u) (-q.2)) -
        joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ (joinedHyperbolicKernelMass φ τ)
          k v w η f q.1 (joinedHyperboloidBoost (t • u) (-q.2))) 0) := by
  let mass := joinedHyperbolicKernelMass φ τ
  let W := joinedHyperbolicChartDensityDefectDeriv ρ φ τ mass u
  have hW : Continuous (uncurry W) := continuous_adjoint_density_defect_deriv hρ hpos hφ τ mass u
  let ν := joinedHyperbolicAngleMeasure p k v w τ η
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_joinedHyperbolicAngleMeasure p k v w τ η
  let G (q : Torus[p] × Space) := ∫ a, f (q.1 + a) q.2 ∂ν
  have hG : Continuous G := continuous_compact_integral
    (hf.comp (((continuous_fst.comp continuous_fst).add continuous_snd).prodMk
      (continuous_snd.comp continuous_fst)))
  let _ : SigmaFinite hyperbolicChartVolume :=
    SigmaFinite.withDensity_of_ne_top' (fun _ ↦ ENNReal.ofReal_ne_top)
  simp_rw [(hasDerivAt_joinedHyperbolicDensityConjugate_sub hρ hpos hφ τ k v w η hf hS hfs _ _ u).deriv]
  have hi : Continuous (fun q : (Torus[p] × Space) × Space ↦ W q.1.2 q.2 * G (q.1.1, q.2)) :=
    (hW.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).mul
      (hG.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  exact hi.measurable.stronglyMeasurable.integral_prod_right'.measurable

private theorem adjoint_centered_b_deriv_le {b : Space → ℝ} (hb : ContDiff ℝ 1 b)
    (hbpos : ∀ x, 0 < b x) {M L : ℝ} (hbM : ∀ x, b x ≤ M)
    (hgrad : ∀ x, ‖fderiv ℝ (fun z ↦ Real.log (b (joinedHyperboloidBoost z (-x)))) 0‖ ≤ L)
    (x u : Space) :
    |deriv (fun t : ℝ ↦ b (joinedHyperboloidBoost (t • u) (-x))) 0| ≤ M * (L * ‖u‖) := by
  let F := fun z ↦ Real.log (b (joinedHyperboloidBoost z (-x)))
  have hF : DifferentiableAt ℝ F 0 :=
    ((hb.comp (contDiff_adjoint_centered_chart x)).differentiable (by norm_num) 0).log (hbpos _).ne'
  have h := (hF.hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ))
    ((hasDerivAt_id (0 : ℝ)).smul_const u) (by simp only [id_eq, zero_smul])).exp
  have he (t : ℝ) : Real.exp (F (id t • u)) = b (joinedHyperboloidBoost (t • u) (-x)) :=
    Real.exp_log (hbpos _)
  have hderiv := (h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (he t).symm)).deriv
  simp only [comp_def, id_eq, zero_smul, one_smul] at hderiv
  rw [show Real.exp (F 0) = b x from by
    dsimp only [F]
    rw [Real.exp_log (hbpos _), adjoint_centered_pole]] at hderiv
  rw [hderiv, abs_mul, abs_of_pos (hbpos x)]
  exact mul_le_mul (hbM x) ((ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_mul_of_nonneg_right (hgrad x) (norm_nonneg _))) (abs_nonneg _) ((hbpos x).le.trans (hbM x))



/-- The centered spatial derivative of the actual adjoint test correction
is bounded by native first-order energy, including the derivative of the
positive spatial multiplier. -/
theorem eLpNorm_deriv_joinedCoreAdjointTestDefect_centered_le
    {p : ℝ} [Fact (0 < p)] (μ : Measure (Torus[p]))
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {ρ b : Space → ℝ} (hρ : ContDiff ℝ 1 ρ) (hb : ContDiff ℝ 1 b)
    (hpos : ∀ x, 0 < ρ x) (hbpos : ∀ x, 0 < b x)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0) (hφ₀ : ∀ s, 0 ≤ φ s)
    {m P τ B L M : ℝ} (hm : 0 < m) (hp : ∀ s ∈ Icc (0 : ℝ) (1 / 4), m ≤ φ s)
    (hP : ∀ s, |deriv φ s| ≤ P) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hscale : (2 * L + B) * ((2 * τ) * Real.cosh 2) ≤ 1)
    (hgradρ : ∀ x z : Space, z ∈ Metric.closedBall 0 (Real.sinh (2 * τ)) →
      ‖fderiv ℝ (fun y ↦ Real.log (ρ (joinedHyperboloidBoost y (-x)))) z‖ ≤ B)
    (hgradb : ∀ x z : Space, z ∈ Metric.closedBall 0 (Real.sinh (2 * τ)) →
      ‖fderiv ℝ (fun y ↦ Real.log (b (joinedHyperboloidBoost y (-x)))) z‖ ≤ L)
    (hM : 0 ≤ M) (hbM : ∀ x, b x ≤ M)
    {R J : ℝ} (hJ : 0 ≤ J) (hlo : ∀ x ∈ hyperbolicChartClosedBall 0 R, 1 ≤ J * ρ x)
    {f df : Field[p]} (hf : Continuous (uncurry f)) (hdf : Continuous (uncurry df))
    (hfs : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → f θ x = 0)
    (hdfs : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → df θ x = 0)
    (u : Space) :
    let r := joinedCoreAdjointTestDefect ρ φ τ k v w η (fun _ x ↦ b x) f df
    let C := fun A ↦ ENNReal.ofReal (256 * Real.cosh 2 ^ 4 * Real.cosh 1 * P * ‖u‖ * A / m + A * ‖u‖)
    let D := ENNReal.ofReal ((2 * L + B) * Real.cosh 2) + ENNReal.ofReal (B * Real.cosh 2)
    eLpNorm (fun q : Torus[p] × Space ↦ deriv
      (fun t : ℝ ↦ r q.1 (joinedHyperboloidBoost (t • u) (-q.2))) 0) 2 (μ.prod hyperbolicChartVolume) ≤
      ((ENNReal.ofReal M * (C (2 * L + B) + C B) + ENNReal.ofReal (M * (L * ‖u‖)) * D) *
        (2 * ENNReal.ofReal (Real.sqrt J))) * joinedBallChartEnergy μ R ρ f df := by
  intro r C D
  let β := fun x ↦ b x ^ 2 / ρ x
  let A := joinedHyperbolicDensityConjugate (p := p) ρ φ τ k v w η
  let H := joinedHyperbolicDensityConjugate (p := p) β φ τ k v w η
  let Q := joinedHyperbolicTorusAverage (p := p) hyperbolicChartVolume φ τ (joinedHyperbolicKernelMass φ τ) k v w η
  let g : Field[p] := df - f
  let V := μ.prod hyperbolicChartVolume
  let S := hyperbolicChartClosedBall 0 R
  let o (x : Space) (t : ℝ) := joinedHyperboloidBoost (t • u) (-x)
  let a (q : Torus[p] × Space) := deriv (fun t ↦ H g q.1 (o q.2 t) - Q g q.1 (o q.2 t)) 0
  let c (q : Torus[p] × Space) := deriv (fun t ↦ A g q.1 (o q.2 t) - Q g q.1 (o q.2 t)) 0
  let e (q : Torus[p] × Space) := H g q.1 q.2 - A g q.1 q.2
  let db (q : Torus[p] × Space) := deriv (fun t ↦ b (o q.2 t)) 0
  have hβ : ContDiff ℝ 1 β := (hb.pow 2).div hρ fun x ↦ (hpos x).ne'
  have hβpos (x : Space) : 0 < β x := div_pos (pow_pos (hbpos x) _) (hpos x)
  have hφpos : 0 < φ 0 := hm.trans_le (hp 0 (by norm_num))
  have hS := isCompact_hyperbolicChartClosedBall 0 R
  have hg : Continuous (uncurry g) := hdf.sub hf
  have hgs (θ : Torus[p]) (x : Space) (hx : x ∉ S) : g θ x = 0 := by
    simp only [g, Pi.sub_apply, hdfs _ _ hx, hfs _ _ hx, sub_self]
  have hgradβ (x z : Space) (hz : z ∈ Metric.closedBall 0 (Real.sinh (2 * τ))) :=
    norm_fderiv_log_joined_effective_density_le hρ hb hpos hbpos x z (hgradρ x z hz) (hgradb x z hz)
  have hscaleρ : B * ((2 * τ) * Real.cosh 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (show B ≤ 2 * L + B by linarith only [hL]) (by positivity)).trans hscale
  have hsmall (x : Space) : Metric.closedBall x (Real.sinh τ) ⊆ Metric.closedBall x (Real.sinh (2 * τ)) :=
    Metric.closedBall_subset_closedBall (Real.sinh_le_sinh.mpr (by linarith only [hτ]))
  have ha : eLpNorm a 2 V ≤ C (2 * L + B) * eLpNorm (uncurry g) 2 V :=
    eLpNorm_deriv_joined_density_conjugate_sub_le μ k v w η hβ hβpos hφ hcut hφ₀ hm hp
      hP hτ hτ₁ (by positivity) hscale hgradβ u hg hS hgs
  have hc : eLpNorm c 2 V ≤ C B * eLpNorm (uncurry g) 2 V :=
    eLpNorm_deriv_joined_density_conjugate_sub_le μ k v w η hρ hpos hφ hcut hφ₀ hm hp
      hP hτ hτ₁ hB hscaleρ hgradρ u hg hS hgs
  have haM : Measurable a := measurable_adjoint_centered_density_defect hβ hβpos hφ τ k v w η hg hS hgs u
  have hcM : Measurable c := measurable_adjoint_centered_density_defect hρ hpos hφ τ k v w η hg hS hgs u
  have hA := continuous_joinedHyperbolicDensityConjugate_of_support hρ.continuous hpos hφ τ k v w η hg hgs
  have hH := continuous_joinedHyperbolicDensityConjugate_of_support hβ.continuous hβpos hφ τ k v w η hg hgs
  have heM : Measurable e := hH.measurable.sub hA.measurable
  have hdb (x : Space) : DifferentiableAt ℝ b x := hb.differentiable (by norm_num) x
  have hdbM : Measurable db := by
    have hh : db = fun q ↦ fderiv ℝ b q.2
        (u + (⟪u, q.2⟫_ℝ / (1 + joinedHyperboloidTime q.2)) • q.2) :=
      funext fun q ↦ adjoint_centered_fderiv (hdb q.2)
    rw [hh]
    have ht : Continuous joinedHyperboloidTime := by unfold joinedHyperboloidTime; fun_prop
    exact (((hb.continuous_fderiv (by norm_num)).comp continuous_snd).clm_apply
      (continuous_const.add (((continuous_const.inner continuous_snd).div
        (continuous_const.add (ht.comp continuous_snd)) (fun q ↦ by
          change 1 + joinedHyperboloidTime q.2 ≠ 0
          unfold joinedHyperboloidTime
          positivity)).smul continuous_snd))).measurable
  have hdbbd (q : Torus[p] × Space) : |db q| ≤ M * (L * ‖u‖) :=
    adjoint_centered_b_deriv_le hb hbpos hbM (fun x ↦ hgradb x 0
      (Metric.mem_closedBall_self (Real.sinh_nonneg_iff.mpr (by positivity)))) q.2 u
  have hscale' (F : ℝ) (hF : 0 ≤ F) (h : F * ((2 * τ) * Real.cosh 2) ≤ 1) :
      F * (τ * Real.cosh 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by nlinarith only [hτ, Real.cosh_pos 2]) hF).trans h
  have h₁ := adjoint_density_conjugate_sub_le μ k v w η hβ.continuous hβpos hφ hcut hφ₀ hφpos hτ
    (show 0 ≤ (2 * L + B) * Real.cosh 2 by positivity) (fun x y hy ↦
      (abs_sqrt_joined_density_ratio_sub_one_le hβ hβpos hτ (hτ₁.trans (by norm_num))
        (by positivity) (hscale' _ (by positivity) hscale) (fun c z hz ↦ hgradβ c z (hsmall 0 hz)) hy).trans_eq
        (by ring)) hg hS hgs
  have h₂ := adjoint_density_conjugate_sub_le μ k v w η hρ.continuous hpos hφ hcut hφ₀ hφpos hτ
    (show 0 ≤ B * Real.cosh 2 by positivity) (fun x y hy ↦
      (abs_sqrt_joined_density_ratio_sub_one_le hρ hpos hτ (hτ₁.trans (by norm_num))
        hB (hscale' _ hB hscaleρ) (fun c z hz ↦ hgradρ c z (hsmall 0 hz)) hy).trans_eq
        (by ring)) hg hS hgs
  have heE : eLpNorm e 2 V ≤ D * eLpNorm (uncurry g) 2 V := by
    have he : e = (fun q ↦ H g q.1 q.2 - Q g q.1 q.2) - (fun q ↦ A g q.1 q.2 - Q g q.1 q.2) := by
      funext q
      dsimp only [e, Pi.sub_apply]
      ring
    rw [he]
    refine (eLpNorm_sub_le (by norm_num)).trans ((add_le_add h₁ h₂).trans ?_)
    rw [← add_mul]
    exact mul_le_mul' (add_le_add
      (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (by positivity) hτ₁))
      (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (by positivity) hτ₁))) le_rfl
  have heq (q : Torus[p] × Space) : deriv (fun t : ℝ ↦ r q.1 (o q.2 t)) 0 =
      b q.2 * (a q - c q) + db q * e q := by
    have h₁ := hasDerivAt_joinedHyperbolicDensityConjugate_sub hβ hβpos hφ τ k v w η hg hS hgs q.1 q.2 u
    have h₂ := hasDerivAt_joinedHyperbolicDensityConjugate_sub hρ hpos hφ τ k v w η hg hS hgs q.1 q.2 u
    have hD : HasDerivAt (fun t ↦ H g q.1 (o q.2 t) - A g q.1 (o q.2 t)) (a q - c q) 0 := by
      rw [show a q = _ from h₁.deriv, show c q = _ from h₂.deriv]
      exact (h₁.sub h₂).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by dsimp only [A, H, Q, o, Pi.sub_apply]; ring)
    have hdb' : HasDerivAt (fun t ↦ b (o q.2 t)) (db q) 0 :=
      ((hdb q.2).hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ))
        (hasDerivAt_joinedHyperboloidBoost_centered_line q.2 u)
        (by rw [zero_smul, adjoint_centered_pole])).differentiableAt.hasDerivAt
    have h := (hdb'.mul hD).congr_of_eventuallyEq (Eventually.of_forall fun t ↦
      joinedCoreAdjointTestDefect_eq_density_change hρ.continuous hpos hbpos hφ τ k v w η hf hdf
        hfs hdfs q.1 (o q.2 t))
    simpa only [r, o, zero_smul, adjoint_centered_pole, e, add_comm (db q * e q)] using h.deriv
  obtain ⟨_, _, hgE⟩ := eLpNorm_joinedBallChart_field_time_test_le μ hf.measurable hdf.measurable hfs hdfs hJ hlo
  change eLpNorm (uncurry g) 2 V ≤ _ at hgE
  change eLpNorm (fun q : Torus[p] × Space ↦ deriv (fun t : ℝ ↦ r q.1 (o q.2 t)) 0) 2 V ≤ _
  simp_rw [heq]
  change eLpNorm ((fun q ↦ b q.2 * (a q - c q)) + (fun q ↦ db q * e q)) 2 V ≤ _
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  have hterm₁ := adjoint_eLpNorm_mul_le V (b := b ∘ Prod.snd) (hb.continuous.measurable.comp measurable_snd)
    (haM.sub hcM) hM (fun q ↦ by simpa only [comp_apply, abs_of_pos (hbpos q.2)] using hbM q.2)
  have hterm₂ := adjoint_eLpNorm_mul_le V hdbM heM (show 0 ≤ M * (L * ‖u‖) by positivity) hdbbd
  have hac := (eLpNorm_sub_le (f := a) (g := c) (μ := V) (by norm_num)).trans
    ((add_le_add ha hc).trans_eq (add_mul _ _ _).symm)
  refine (add_le_add (hterm₁.trans (mul_le_mul' le_rfl hac))
    (hterm₂.trans (mul_le_mul' le_rfl heE))).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← add_mul]
  simpa only [mul_assoc] using mul_le_mul' (le_refl
    (ENNReal.ofReal M * (C (2 * L + B) + C B) + ENNReal.ofReal (M * (L * ‖u‖)) * D)) hgE



/-- On a fixed ball the global boost slot is bounded by the three centered
Cartesian slots. The conversion constant depends only on the ball and boost. -/
theorem exists_eLpNorm_joinedCoreDeriv_boost_le_centered
    (R : ℝ) (u : Space) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℝ} (μ : Measure (Torus[p] × Space)) (v : ℝ × ℝ)
      {F : Field[p]}, (∀ θ, ContDiff ℝ 1 (joinedCoreLift F θ)) →
      (∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → F θ x = 0) →
      eLpNorm (uncurry (joinedCoreDeriv v (.boost u) F)) 2 μ ≤
        ENNReal.ofReal K * ∑ i : Fin 3, eLpNorm (fun q : Torus[p] × Space ↦ deriv
          (fun t : ℝ ↦ F q.1 (joinedHyperboloidBoost
            (t • EuclideanSpace.basisFun (Fin 3) ℝ i) (-q.2))) 0) 2 μ := by
  let S := hyperbolicChartClosedBall 0 R
  let d (x : Space) := joinedHyperboloidTime x • u - (⟪u, x⟫_ℝ / (1 + joinedHyperboloidTime x)) • x
  let E := EuclideanSpace.basisFun (Fin 3) ℝ
  have ht : Continuous joinedHyperboloidTime := by unfold joinedHyperboloidTime; fun_prop
  have hd : Continuous d := (ht.smul continuous_const).sub (((continuous_const.inner continuous_id).div
    (continuous_const.add ht) (fun x ↦ by
      change 1 + joinedHyperboloidTime x ≠ 0
      unfold joinedHyperboloidTime
      positivity)).smul continuous_id)
  obtain ⟨K, hK⟩ := (isCompact_hyperbolicChartClosedBall 0 R).exists_bound_of_continuousOn hd.continuousOn
  refine ⟨max K 0, le_max_right _ _, ?_⟩
  intro p μ v F hF hsupport
  let C (i : Fin 3) (q : Torus[p] × Space) :=
    deriv (fun t : ℝ ↦ F q.1 (joinedHyperboloidBoost (t • E i) (-q.2))) 0
  let c (i : Fin 3) (q : Torus[p] × Space) := S.indicator (fun x ↦ ⟪E i, d x⟫_ℝ) q.2
  have hcm (i : Fin 3) : Measurable (c i) :=
    (((continuous_const.inner hd).measurable).indicator (measurableSet_hyperbolicChartClosedBall _ _)).comp
      measurable_snd
  have hc (i : Fin 3) (q : Torus[p] × Space) : |c i q| ≤ max K 0 := by
    by_cases hq : q.2 ∈ S
    · dsimp only [c]
      rw [indicator_of_mem hq]
      exact (abs_real_inner_le_norm _ _).trans (by rw [E.norm_eq_one, one_mul]; exact (hK _ hq).trans (le_max_left _ _))
    · dsimp only [c]
      rw [indicator_of_notMem hq, abs_zero]
      exact le_max_right _ _
  have hsum : uncurry (joinedCoreDeriv v (.boost u) F) = ∑ i, fun q ↦ c i q * C i q := by
    funext q
    rw [Finset.sum_apply]
    by_cases hq : q.2 ∈ S
    · let G := fun z ↦ F q.1 (joinedHyperboloidBoost z (-q.2))
      have hslice : Differentiable ℝ (F q.1) := by
        have hh : joinedCoreLift F q.1 ∘ Prod.mk (0 : ℝ × ℝ) = F q.1 := by
          funext x
          simp only [comp_apply, joinedCoreLift, Prod.fst_zero, Prod.snd_zero, AddCircle.coe_zero,
            ← Prod.zero_eq_mk, add_zero]
        rw [← hh]
        exact ((hF q.1).differentiable (by norm_num)).comp (Differentiable.prodMk (differentiable_const (0 : ℝ × ℝ)) differentiable_id)
      have hG : DifferentiableAt ℝ G 0 :=
        hslice.differentiableAt.comp 0 ((contDiff_adjoint_centered_chart q.2).differentiable (by norm_num) 0)
      have hdir (a : Space) :
          deriv (fun t : ℝ ↦ F q.1 (joinedHyperboloidBoost (t • a) (-q.2))) 0 = fderiv ℝ G 0 a := by
        simpa only [G, comp_def, id_eq, one_smul] using
          (hG.hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) ((hasDerivAt_id (0 : ℝ)).smul_const a)
            (by simp only [id_eq, zero_smul])).deriv
      change joinedCoreDeriv v (.boost u) F q.1 q.2 = _
      rw [← deriv_joinedCore_boost_orbit v u q.1 q.2 (hF q.1),
        deriv_joinedHyperboloidBoost_orbit_eq_centered hslice.differentiableAt u]
      change deriv (fun t : ℝ ↦ F q.1 (joinedHyperboloidBoost (t • d q.2) (-q.2))) 0 =
        ∑ i : Fin 3, c i q * C i q
      rw [hdir]
      have hcoe (i : Fin 3) : c i q = ⟪E i, d q.2⟫_ℝ := indicator_of_mem hq _
      have hderiv (i : Fin 3) : C i q = fderiv ℝ G 0 (E i) := hdir (E i)
      simp only [hcoe, hderiv, ← smul_eq_mul, ← map_smul, ← map_sum, E.sum_repr']
    · have hcont : Continuous (fun t : ℝ ↦ joinedHyperboloidBoost q.2 (t • (-u))) :=
        adjoint_continuous_centered_geometry.comp (continuous_const.prodMk (continuous_id.smul continuous_const))
      have hclosed : IsClosed S := (isCompact_hyperbolicChartClosedBall 0 R).isClosed
      have hne : joinedHyperboloidBoost q.2 ((0 : ℝ) • (-u)) ∈ Sᶜ := by
        simpa [joinedHyperboloidBoost, S] using hq
      have he := hcont.continuousAt.eventually_mem (hclosed.isOpen_compl.mem_nhds hne)
      have hz : deriv (fun t : ℝ ↦ F q.1 (joinedHyperboloidBoost q.2 (t • (-u)))) 0 = 0 :=
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
          (he.mono fun t ht ↦ hsupport _ _ ht)).deriv
      change joinedCoreDeriv v (.boost u) F q.1 q.2 = _
      rw [← deriv_joinedCore_boost_orbit v u q.1 q.2 (hF q.1), hz]
      simp only [c, indicator_of_notMem hq, zero_mul, Finset.sum_const_zero]
  rw [hsum]
  refine (eLpNorm_sum_le (by norm_num)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ adjoint_eLpNorm_mul_le μ (hcm i)
    (continuous_joinedCore_centered_deriv hF (E i)).measurable (le_max_right _ _) (hc i)



/-- The actual global boost derivative of the positive-multiplier adjoint
correction is controlled by the native ball energy. The geometry constant
is chosen on the fixed enlarged ball before the smoothing width. -/
theorem exists_eLpNorm_joinedCoreDeriv_boost_adjointTestDefect_le
    {p : ℝ} [Fact (0 < p)] (μ : Measure (Torus[p]))
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {ρ b : Space → ℝ} (hρ : ContDiff ℝ 1 ρ) (hb : ContDiff ℝ 1 b)
    (hpos : ∀ x, 0 < ρ x) (hbpos : ∀ x, 0 < b x)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0) (hφ₀ : ∀ s, 0 ≤ φ s)
    {m P B L M : ℝ} (hm : 0 < m) (hp : ∀ s ∈ Icc (0 : ℝ) (1 / 4), m ≤ φ s)
    (hP : ∀ s, |deriv φ s| ≤ P) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hM : 0 ≤ M) (hbM : ∀ x, b x ≤ M)
    {R J : ℝ} (hJ : 0 ≤ J) (hlo : ∀ x ∈ hyperbolicChartClosedBall 0 R, 1 ≤ J * ρ x)
    (u : Space) :
    let C := fun A ↦ ENNReal.ofReal (256 * Real.cosh 2 ^ 4 * Real.cosh 1 * P * A / m + A)
    let D := ENNReal.ofReal ((2 * L + B) * Real.cosh 2) + ENNReal.ofReal (B * Real.cosh 2)
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {τ : ℝ}, 0 < τ → τ ≤ 1 →
      (2 * L + B) * ((2 * τ) * Real.cosh 2) ≤ 1 →
      (∀ x z : Space, z ∈ Metric.closedBall 0 (Real.sinh (2 * τ)) →
        ‖fderiv ℝ (fun y ↦ Real.log (ρ (joinedHyperboloidBoost y (-x)))) z‖ ≤ B) →
      (∀ x z : Space, z ∈ Metric.closedBall 0 (Real.sinh (2 * τ)) →
        ‖fderiv ℝ (fun y ↦ Real.log (b (joinedHyperboloidBoost y (-x)))) z‖ ≤ L) →
      ∀ {f df : Field[p]}, Continuous (uncurry f) → Continuous (uncurry df) →
        (∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → f θ x = 0) →
        (∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → df θ x = 0) →
        let r := joinedCoreAdjointTestDefect ρ φ τ k v w η (fun _ x ↦ b x) f df
        (∀ θ, ContDiff ℝ 1 (joinedCoreLift r θ)) →
        eLpNorm (uncurry (joinedCoreDeriv v (.boost u) r)) 2 (μ.prod hyperbolicChartVolume) ≤
          (ENNReal.ofReal K * 3 *
            (ENNReal.ofReal M * (C (2 * L + B) + C B) + ENNReal.ofReal (M * L) * D) *
            (2 * ENNReal.ofReal (Real.sqrt J))) * joinedBallChartEnergy μ R ρ f df := by
  intro C D
  obtain ⟨K, hK, hgeometry⟩ := exists_eLpNorm_joinedCoreDeriv_boost_le_centered (R + 1) u
  refine ⟨K, hK, ?_⟩
  intro τ hτ hτ₁ hscale hgradρ hgradb f df hf hdf hfs hdfs r hreg
  let β := fun x ↦ b x ^ 2 / ρ x
  let g : Field[p] := df - f
  let E := joinedBallChartEnergy μ R ρ f df
  let V := μ.prod hyperbolicChartVolume
  let A := (ENNReal.ofReal M * (C (2 * L + B) + C B) + ENNReal.ofReal (M * L) * D) *
    (2 * ENNReal.ofReal (Real.sqrt J))
  have hβ : Continuous β := (hb.continuous.pow 2).div hρ.continuous fun x ↦ (hpos x).ne'
  have hg : Continuous (uncurry g) := hdf.sub hf
  have hgs (θ : Torus[p]) (x : Space) (hx : x ∉ hyperbolicChartClosedBall 0 R) : g θ x = 0 := by
    simp only [g, Pi.sub_apply, hfs _ _ hx, hdfs _ _ hx, sub_self]
  have hr (θ : Torus[p]) (x : Space) (hx : x ∉ hyperbolicChartClosedBall 0 (R + 1)) : r θ x = 0 := by
    have hx' : x ∉ hyperbolicChartClosedBall 0 (R + τ) := by
      intro hx'
      exact hx (show hyperbolicChartDist x 0 ≤ R + 1 from
        (show hyperbolicChartDist x 0 ≤ R + τ from hx').trans (add_le_add_right hτ₁ R))
    change joinedCoreAdjointTestDefect ρ φ τ k v w η (fun _ y ↦ b y) f df θ x = 0
    rw [joinedCoreAdjointTestDefect_eq_density_change hρ.continuous hpos hbpos hφ τ k v w η hf hdf
        hfs hdfs θ x,
      joinedHyperbolicDensityConjugate_eq_zero_outside hβ hcut hτ k v w η hg hgs θ hx',
      joinedHyperbolicDensityConjugate_eq_zero_outside hρ.continuous hcut hτ k v w η hg hgs θ hx',
      sub_self, mul_zero]
  have hcenter (i : Fin 3) : eLpNorm (fun q : Torus[p] × Space ↦ deriv (fun t : ℝ ↦
      r q.1 (joinedHyperboloidBoost (t • EuclideanSpace.basisFun (Fin 3) ℝ i) (-q.2))) 0) 2 V ≤ A * E := by
    simpa only [(EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one, mul_one, C, D, A, E, V, r] using
      eLpNorm_deriv_joinedCoreAdjointTestDefect_centered_le μ k v w η hρ hb hpos hbpos hφ hcut hφ₀
        hm hp hP hτ hτ₁ hB hL hscale hgradρ hgradb hM hbM hJ hlo hf hdf hfs hdfs
        (EuclideanSpace.basisFun (Fin 3) ℝ i)
  refine (hgeometry V v hreg hr).trans ?_
  refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ ↦ hcenter i)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, A, E, mul_assoc]

end NLW
