module

public import NLW.Radial.JoinedHighOrderActualAverage
public import NLW.Radial.SmallProductBallSobolev
public import NLW.Radial.SmallProductPeriod

import NLW.Cauchy.CompactIntegral
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Averages in the two angles

Lemma B.1 (the averages in the angles). Functions of period one in both angles are integrated over a
period cell. The average in one angle is symmetric on continuous periodic functions. For `τ ≠ 0` and
smooth `g`, the absolute value of the average of width `τ` of the derivative of `g` in the same
angle is at most `C |τ|⁻¹` times the average of width `2 τ` of `|g|`, with a numerical `C`. The
derivatives along a fixed direction are antisymmetric on smooth periodic functions. -/

public section

open MeasureTheory Metric Set
open scoped ContDiff

namespace NLW

/-- A function of period one in both angles. -/
@[expose] def SmallAnglePeriodic (g : ℝ × ℝ → ℝ) : Prop :=
  ∀ i θ, g (θ + smallCoordinates i) = g θ

/-- The average in the angle `i` with width `τ`. -/
@[expose] noncomputable def smallAngleMean (i : Fin 2) (τ : ℝ) (g : ℝ × ℝ → ℝ) (θ : ℝ × ℝ) : ℝ :=
  ∫ k : Icc (-1 : ℝ) 1, g (θ + (τ * (k : ℝ)) • smallCoordinates i) ∂joinedKernelMeasure

section Integral

private theorem ae_mem : ∀ᵐ θ ∂smallTorusMeasure, θ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  rw [smallTorusMeasure, Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)

/-- A continuous function is integrable over the period cell. -/
theorem integrable_smallTorus {g : ℝ × ℝ → ℝ} (hg : Continuous g) : Integrable g smallTorusMeasure := by
  rw [smallTorusMeasure, Measure.prod_restrict]
  exact hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

/-- The integral of a continuous periodic function over a period cell is invariant under
translations. -/
theorem integral_smallTorus_add {g : ℝ × ℝ → ℝ} (hg : Continuous g) (hp : SmallAnglePeriodic g)
    (v : ℝ × ℝ) : ∫ θ, g (θ + v) ∂smallTorusMeasure = ∫ θ, g θ ∂smallTorusMeasure := by
  have hper (h : ℝ → ENNReal) : (∫⁻ θ, h (g (θ + v)) ∂smallTorusMeasure =
      ∫⁻ θ, h (g θ) ∂smallTorusMeasure) ∨ ¬ Measurable h := by
    by_cases hm : Measurable h
    · refine Or.inl (lintegral_smallTorusMeasure_add (φ := fun θ => h (g θ))
        (hm.comp hg.measurable) (fun r s => ?_) (fun r s => ?_) v)
      · have h₁ := hp 0 (r, s)
        simp only [smallCoordinates, ite_true, Prod.mk_add_mk, add_zero] at h₁
        rw [h₁]
      · have h₁ := hp 1 (r, s)
        simp only [smallCoordinates, one_ne_zero, ite_false, Prod.mk_add_mk, add_zero] at h₁
        rw [h₁]
    · exact Or.inr hm
  have h₁ := (hper ENNReal.ofReal).resolve_right (not_not.2 ENNReal.measurable_ofReal)
  have h₂ := (hper fun x => ENNReal.ofReal (-x)).resolve_right
    (not_not.2 (ENNReal.measurable_ofReal.comp measurable_neg))
  have hi : Integrable (fun θ => g (θ + v)) smallTorusMeasure :=
    integrable_smallTorus (hg.comp (continuous_id.add continuous_const))
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_smallTorus hg)]
  rw [h₁, h₂]

/-- The integral of a derivative along a fixed direction of a smooth periodic function over a period
cell vanishes. -/
theorem integral_smallTorus_fderiv {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hp : SmallAnglePeriodic g)
    (v : ℝ × ℝ) : ∫ θ, fderiv ℝ g θ v ∂smallTorusMeasure = 0 := by
  have hd : Continuous fun θ => fderiv ℝ g θ v :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdp : SmallAnglePeriodic fun θ => fderiv ℝ g θ v := fun i θ => by
    have h : (fun y => g (y + smallCoordinates i)) = g := funext (hp i)
    dsimp only
    rw [← fderiv_comp_add_right, h]
  have hj : Continuous fun p : ℝ × (ℝ × ℝ) => fderiv ℝ g (p.2 + p.1 • v) v :=
    hd.comp (continuous_snd.add (continuous_fst.smul continuous_const))
  have hline (θ : ℝ × ℝ) (t : ℝ) : HasDerivAt (fun t : ℝ => g (θ + t • v)) (fderiv ℝ g (θ + t • v) v) t := by
    have h₁ : HasDerivAt (fun t : ℝ => θ + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add θ
    exact ((hg.differentiable (by simp) (θ + t • v)).hasFDerivAt).comp_hasDerivAt t h₁
  have hftc (θ : ℝ × ℝ) : ∫ t in Icc (0 : ℝ) 1, fderiv ℝ g (θ + t • v) v = g (θ + v) - g θ := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hline θ t)
        ((hj.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]
    simp
  have hint : Integrable (fun p : ℝ × (ℝ × ℝ) => fderiv ℝ g (p.2 + p.1 • v) v)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod smallTorusMeasure) := by
    rw [smallTorusMeasure, Measure.prod_restrict, Measure.prod_restrict]
    exact hj.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have h₁ := integral_integral_swap (f := fun (t : ℝ) θ => fderiv ℝ g (θ + t • v) v) hint
  have h₂ (t : ℝ) : ∫ θ, fderiv ℝ g (θ + t • v) v ∂smallTorusMeasure =
      ∫ θ, fderiv ℝ g θ v ∂smallTorusMeasure := integral_smallTorus_add hd hdp (t • v)
  simp only [h₂, hftc] at h₁
  have hi : Integrable (fun θ => g (θ + v)) smallTorusMeasure :=
    integrable_smallTorus (hg.continuous.comp (continuous_id.add continuous_const))
  rw [integral_sub hi (integrable_smallTorus hg.continuous), integral_smallTorus_add hg.continuous hp, sub_self] at h₁
  simpa using h₁

/-- The derivatives along a fixed direction are antisymmetric on smooth periodic functions. -/
theorem integral_smallTorus_skew {g h : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hgp : SmallAnglePeriodic g) (hhp : SmallAnglePeriodic h) (v : ℝ × ℝ) :
    ∫ θ, g θ * fderiv ℝ h θ v ∂smallTorusMeasure = -∫ θ, fderiv ℝ g θ v * h θ ∂smallTorusMeasure := by
  have h₁ := integral_smallTorus_fderiv (hg.mul hh) (fun i θ => by
    dsimp only [Pi.mul_apply]
    rw [hgp i θ, hhp i θ]) v
  have hd (θ : ℝ × ℝ) : fderiv ℝ (fun x => g x * h x) θ v =
      g θ * fderiv ℝ h θ v + fderiv ℝ g θ v * h θ := by
    rw [fderiv_fun_mul (hg.differentiable (by simp) θ) (hh.differentiable (by simp) θ)]
    change g θ * fderiv ℝ h θ v + h θ * fderiv ℝ g θ v = _
    ring
  have hi₁ : Integrable (fun θ => g θ * fderiv ℝ h θ v) smallTorusMeasure := integrable_smallTorus
    (hg.continuous.mul ((hh.continuous_fderiv (by simp)).clm_apply continuous_const))
  have hi₂ : Integrable (fun θ => fderiv ℝ g θ v * h θ) smallTorusMeasure := integrable_smallTorus
    (((hg.continuous_fderiv (by simp)).clm_apply continuous_const).mul hh.continuous)
  simp only [hd] at h₁
  rw [integral_add hi₁ hi₂] at h₁
  linarith

end Integral

section Mean

variable {i : Fin 2} {τ : ℝ} {g h : ℝ × ℝ → ℝ}

private theorem continuous_shift (hg : Continuous g) (i : Fin 2) (τ : ℝ) :
    Continuous fun p : (ℝ × ℝ) × Icc (-1 : ℝ) 1 =>
      g (p.1 + (τ * (p.2 : ℝ)) • smallCoordinates i) :=
  hg.comp (continuous_fst.add ((continuous_const.mul
    (continuous_subtypeVal.comp continuous_snd)).smul continuous_const))

theorem continuous_smallAngleMean (hg : Continuous g) : Continuous (smallAngleMean i τ g) :=
  continuous_compact_integral (F := fun θ (k : Icc (-1 : ℝ) 1) =>
    g (θ + (τ * (k : ℝ)) • smallCoordinates i)) (continuous_shift hg i τ)

theorem smallAnglePeriodic_smallAngleMean (hg : SmallAnglePeriodic g) :
    SmallAnglePeriodic (smallAngleMean i τ g) := fun j θ => by
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  dsimp only
  rw [add_right_comm]
  exact hg j _

theorem integrable_smallAngleMean (hg : Continuous g) (θ : ℝ × ℝ) : Integrable
    (fun k : Icc (-1 : ℝ) 1 => g (θ + (τ * (k : ℝ)) • smallCoordinates i)) joinedKernelMeasure :=
  ((continuous_shift hg i τ).comp (continuous_const.prodMk
    continuous_id)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem smallAngleMean_mono (hg : Continuous g) (hh : Continuous h) (hgh : ∀ θ, g θ ≤ h θ)
    (θ : ℝ × ℝ) : smallAngleMean i τ g θ ≤ smallAngleMean i τ h θ :=
  integral_mono (integrable_smallAngleMean hg θ) (integrable_smallAngleMean hh θ) fun _ => hgh _

theorem abs_smallAngleMean_le (θ : ℝ × ℝ) :
    |smallAngleMean i τ g θ| ≤ smallAngleMean i τ (fun θ => |g θ|) θ :=
  norm_integral_le_integral_norm (fun k : Icc (-1 : ℝ) 1 =>
    g (θ + (τ * (k : ℝ)) • smallCoordinates i))

theorem smallAngleMean_const_mul (c : ℝ) (θ : ℝ × ℝ) :
    smallAngleMean i τ (fun θ => c * g θ) θ = c * smallAngleMean i τ g θ := integral_const_mul _ _

theorem smallAngleMean_eq (θ : ℝ × ℝ) : smallAngleMean i τ g θ =
    ∫ v : ℝ, joinedShellKernel v * g (θ + (τ * v) • smallCoordinates i) :=
  integral_joinedKernelMeasure fun v => g (θ + (τ * v) • smallCoordinates i)

private theorem kernel_even (v : ℝ) : joinedShellKernel (-v) = joinedShellKernel v := by
  rw [joinedShellKernel, joinedShellKernel, ContDiffBump.neg]

private theorem smallAngleMean_neg (θ : ℝ × ℝ) : smallAngleMean i (-τ) g θ = smallAngleMean i τ g θ := by
  rw [smallAngleMean_eq, smallAngleMean_eq, ← integral_neg_eq_self
    fun v : ℝ => joinedShellKernel v * g (θ + (τ * v) • smallCoordinates i)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  rw [kernel_even, neg_mul, mul_neg]

/-- The average in one angle is symmetric on continuous periodic functions. -/
theorem integral_smallAngleMean_mul (hg : Continuous g) (hh : Continuous h) (hgp : SmallAnglePeriodic g)
    (hhp : SmallAnglePeriodic h) : ∫ θ, smallAngleMean i τ g θ * h θ ∂smallTorusMeasure =
      ∫ θ, g θ * smallAngleMean i τ h θ ∂smallTorusMeasure := by
  have hint {f f' : ℝ × ℝ → ℝ} (hf : Continuous f) (hf' : Continuous f') (t : ℝ) :
      Integrable (fun p : (ℝ × ℝ) × Icc (-1 : ℝ) 1 =>
        f (p.1 + (t * (p.2 : ℝ)) • smallCoordinates i) * f' p.1)
          (smallTorusMeasure.prod joinedKernelMeasure) := by
    have hc := (continuous_shift hf i t).mul (hf'.comp continuous_fst)
    have hm : (smallTorusMeasure.prod joinedKernelMeasure : Measure ((ℝ × ℝ) × Icc (-1 : ℝ) 1)) =
        (((volume : Measure (ℝ × ℝ)).prod joinedKernelMeasure).restrict
          ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ univ)) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ, smallTorusMeasure, Measure.prod_restrict]
      rfl
    rw [hm]
    exact hc.continuousOn.integrableOn_compact ((isCompact_Icc.prod isCompact_Icc).prod isCompact_univ)
  have h₁ : ∫ θ, smallAngleMean i τ g θ * h θ ∂smallTorusMeasure = ∫ k : Icc (-1 : ℝ) 1,
      ∫ θ, g (θ + (τ * (k : ℝ)) • smallCoordinates i) * h θ ∂smallTorusMeasure ∂joinedKernelMeasure := by
    rw [← integral_integral_swap (hint hg hh τ)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun θ => (integral_mul_const _ _).symm)
  have h₂ : ∫ θ, g θ * smallAngleMean i τ h θ ∂smallTorusMeasure = ∫ k : Icc (-1 : ℝ) 1,
      ∫ θ, h (θ + (-τ * (k : ℝ)) • smallCoordinates i) * g θ ∂smallTorusMeasure
        ∂joinedKernelMeasure := by
    rw [← integral_integral_swap (hint hh hg (-τ))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    dsimp only
    rw [← smallAngleMean_neg, mul_comm]
    exact (integral_mul_const _ _).symm
  rw [h₁, h₂]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  dsimp only
  set v := (τ * (k : ℝ)) • smallCoordinates i with hv
  have hv' : (-τ * (k : ℝ)) • smallCoordinates i = -v := by rw [neg_mul, neg_smul]
  have hc : Continuous fun θ => h (θ + -v) * g θ :=
    (hh.comp (continuous_id.add continuous_const)).mul hg
  rw [hv', ← integral_smallTorus_add hc (fun j θ => by
    rw [add_right_comm, hhp j, hgp j]) v]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  dsimp only
  rw [add_neg_cancel_right, mul_comm]

end Mean

section Width

variable {i : Fin 2} {τ : ℝ} {g : ℝ × ℝ → ℝ}

private noncomputable def bumpMass : ℝ := ∫ x, joinedShellBump x

private theorem bumpMass_pos : 0 < bumpMass := by
  have h : Integrable joinedShellBump :=
    joinedShellBump.continuous.integrable_of_hasCompactSupport joinedShellBump.hasCompactSupport
  exact (integral_pos_iff_support_of_nonneg (fun x => joinedShellBump.nonneg) h).2
    (by
      rw [joinedShellBump.support_eq]
      exact measure_ball_pos _ _ joinedShellBump.rOut_pos)

private theorem half_eq {v : ℝ} (hv : |v| ≤ 1) : joinedShellKernel (1 / 2 * v) = bumpMass⁻¹ := by
  have h : joinedShellBump (1 / 2 * v) = 1 := by
    refine joinedShellBump.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    change 1 / 2 * |v| ≤ 1 / 2
    linarith
  rw [joinedShellKernel, h, one_div]
  rfl

private theorem kernel_nonneg (v : ℝ) : 0 ≤ joinedShellKernel v :=
  div_nonneg joinedShellBump.nonneg bumpMass_pos.le

private theorem kernel_eq_zero {v : ℝ} (hv : 1 < |v|) : joinedShellKernel v = 0 := by
  rw [joinedShellKernel, joinedShellBump.zero_of_le_dist, zero_div]
  rw [dist_zero_right, Real.norm_eq_abs]
  exact hv.le

private theorem kernel_contDiff : ContDiff ℝ 1 joinedShellKernel :=
  joinedShellBump.contDiff.div_const _

private theorem kernel_support : HasCompactSupport joinedShellKernel :=
  joinedShellBump.hasCompactSupport.mono fun v hv h => hv (by
    change joinedShellBump v / _ = 0
    rw [h, zero_div])

private theorem kernel_le (v : ℝ) : joinedShellKernel v ≤ joinedShellKernel (1 / 2 * v) := by
  rcases le_or_gt |v| 1 with h | h
  · rw [half_eq h, joinedShellKernel, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_pos.2 bumpMass_pos).le joinedShellBump.le_one
  · rw [kernel_eq_zero h]
    exact kernel_nonneg _

private theorem kernel_deriv_eq_zero {v : ℝ} (hv : 1 < |v|) : deriv joinedShellKernel v = 0 := by
  have h : joinedShellKernel =ᶠ[nhds v] fun _ => 0 := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hv)] with w hw
    exact kernel_eq_zero hw
  rw [h.deriv_eq, deriv_const]

private theorem exists_kernel_deriv_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ,
    |deriv joinedShellKernel v| ≤ C * joinedShellKernel (1 / 2 * v) := by
  obtain ⟨M, hM⟩ := (kernel_contDiff.continuous_deriv le_rfl).bounded_above_of_compact_support
    kernel_support.deriv
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M * bumpMass, mul_nonneg hM₀ bumpMass_pos.le, fun v => ?_⟩
  rcases le_or_gt |v| 1 with h | h
  · rw [half_eq h, mul_assoc, mul_inv_cancel₀ bumpMass_pos.ne', mul_one]
    exact hM v
  · rw [kernel_deriv_eq_zero h, abs_zero]
    exact mul_nonneg (mul_nonneg hM₀ bumpMass_pos.le) (kernel_nonneg _)

/-- The average of twice the width in the variable of the average of width `τ`. -/
private theorem integral_half (τ : ℝ) (g : ℝ × ℝ → ℝ) (θ : ℝ × ℝ) :
    ∫ v : ℝ, joinedShellKernel (1 / 2 * v) * g (θ + (τ * v) • smallCoordinates i) =
      2 * smallAngleMean i (2 * τ) g θ := by
  have h := Measure.integral_comp_mul_left
    (fun u : ℝ => joinedShellKernel u * g (θ + (2 * τ * u) • smallCoordinates i)) (1 / 2)
  rw [smallAngleMean_eq]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)) (h.trans ?_)
  · dsimp only
    rw [show 2 * τ * (1 / 2 * v) = τ * v by ring]
  · rw [smul_eq_mul, one_div, inv_inv, abs_two]

private theorem integrable_half (hg : Continuous g) (τ : ℝ) (θ : ℝ × ℝ) : Integrable fun v : ℝ =>
    joinedShellKernel (1 / 2 * v) * g (θ + (τ * v) • smallCoordinates i) := by
  have h₁ : HasCompactSupport fun v : ℝ => joinedShellKernel (1 / 2 * v) :=
    kernel_support.comp_homeomorph (Homeomorph.mulLeft₀ (1 / 2 : ℝ) (by norm_num))
  exact ((kernel_contDiff.continuous.comp (continuous_const.mul continuous_id)).mul
    (hg.comp (continuous_const.add ((continuous_const.mul continuous_id).smul
      continuous_const)))).integrable_of_hasCompactSupport h₁.mul_right

/-- The average of a nonnegative continuous function is at most twice its average with twice the
width. -/
theorem smallAngleMean_le_two_mul (hg : Continuous g) (hg₀ : ∀ θ, 0 ≤ g θ) (θ : ℝ × ℝ) :
    smallAngleMean i τ g θ ≤ 2 * smallAngleMean i (2 * τ) g θ := by
  rw [← integral_half, smallAngleMean_eq]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun v =>
    mul_nonneg (kernel_nonneg v) (hg₀ _)) (integrable_half hg τ θ) (Filter.Eventually.of_forall fun v =>
      mul_le_mul_of_nonneg_right (kernel_le v) (hg₀ _))

/-- Lemma B.1 (the averages in the angles): the average of the derivative of a smooth function in
the same angle is bounded by `C |τ|⁻¹` times the average of the absolute value of the function with
twice the width, for every `τ ≠ 0`. The constant is numerical. -/
theorem exists_abs_smallAngleMean_deriv_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {τ : ℝ}, τ ≠ 0 →
    ∀ (i : Fin 2) {g : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ g → ∀ θ,
      |smallAngleMean i τ (fun θ => fderiv ℝ g θ (smallCoordinates i)) θ| ≤
        C * |τ|⁻¹ * smallAngleMean i (2 * τ) (fun θ => |g θ|) θ := by
  obtain ⟨C, hC, h⟩ := exists_kernel_deriv_le
  refine ⟨2 * C, by positivity, fun {τ} hτ i {g} hg θ => ?_⟩
  set e := smallCoordinates i
  have hl (v : ℝ) : HasDerivAt (fun v : ℝ => τ⁻¹ * g (θ + (τ * v) • e))
      (fderiv ℝ g (θ + (τ * v) • e) e) v := by
    have h₁ : HasDerivAt (fun v : ℝ => θ + (τ * v) • e) (τ • e) v := by
      simpa using (((hasDerivAt_id v).const_mul τ).smul_const e).const_add θ
    refine ((((hg.differentiable (by simp) (θ + (τ * v) • e)).hasFDerivAt).comp_hasDerivAt v
      h₁).const_mul τ⁻¹).congr_deriv ?_
    rw [map_smul, smul_eq_mul, inv_mul_cancel_left₀ hτ]
  have hc : Continuous fun v : ℝ => τ⁻¹ * g (θ + (τ * v) • e) :=
    continuous_const.mul (hg.continuous.comp (continuous_const.add ((continuous_const.mul
      continuous_id).smul continuous_const)))
  have hc' : Continuous fun v : ℝ => fderiv ℝ g (θ + (τ * v) • e) e :=
    ((hg.continuous_fderiv (by simp)).comp (continuous_const.add ((continuous_const.mul
      continuous_id).smul continuous_const))).clm_apply continuous_const
  have hk := kernel_contDiff.continuous
  have hk' := kernel_contDiff.continuous_deriv le_rfl
  have hparts := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := joinedShellKernel) (v := fun v : ℝ => τ⁻¹ * g (θ + (τ * v) • e))
    (fun v _ => (kernel_contDiff.differentiable one_ne_zero v).hasDerivAt) (fun v _ => hl v)
    ((hk.mul hc').integrable_of_hasCompactSupport kernel_support.mul_right)
    ((hk'.mul hc).integrable_of_hasCompactSupport kernel_support.deriv.mul_right)
    ((hk.mul hc).integrable_of_hasCompactSupport kernel_support.mul_right)
  rw [smallAngleMean_eq, hparts, abs_neg]
  have h₁ : 2 * C * |τ|⁻¹ * smallAngleMean i (2 * τ) (fun θ => |g θ|) θ = ∫ v : ℝ,
      C * |τ|⁻¹ * (joinedShellKernel (1 / 2 * v) * |g (θ + (τ * v) • e)|) := by
    rw [integral_const_mul, integral_half τ (fun θ => |g θ|) θ]
    ring
  rw [h₁]
  change ‖(∫ _ : ℝ, _ : ℝ)‖ ≤ _
  refine norm_integral_le_of_norm_le ((integrable_half hg.continuous.abs τ θ).const_mul _)
    (Filter.Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv]
  calc
    _ ≤ C * joinedShellKernel (1 / 2 * v) * (|τ|⁻¹ * |g (θ + (τ * v) • e)|) :=
      mul_le_mul_of_nonneg_right (h v) (by positivity)
    _ = _ := by ring

end Width

end NLW
