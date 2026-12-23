module

public import NLW.Radial.SmallProductEstimate
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The radial average and its commutator with a radial function

Proposition 5.8, step 3 of the proof, and Section 5.4, (5.36). On weighted norms with a weight
independent of the radial variable the radial average of width `τ` is bounded after an enlargement
of the interval by `|τ|`. The commutator with a radial function `t`, applied to `∂_x u`, is bounded
by the norm of `u` itself. The kernel gains the factor `τ` from the difference of the values of `t`
and loses it in the integration by parts. The bound is therefore uniform in `τ`, and it includes `τ
= 0`.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal NNReal

namespace NLW

local notation "Space₃" => EuclideanSpace ℝ (Fin 3)
local notation "Cell" => (ℝ × ℝ) × Space₃
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer

section Kernel

private theorem bump_pos : 0 < ∫ x, joinedShellBump x := by
  refine integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ)) joinedShellBump.continuous
    (joinedShellBump.continuous.integrable_of_hasCompactSupport joinedShellBump.hasCompactSupport)
    (fun x => joinedShellBump.nonneg) ?_
  rw [joinedShellBump.one_of_mem_closedBall
    (Metric.mem_closedBall_self joinedShellBump.rIn_pos.le)]
  exact one_ne_zero

private theorem kernel_nonneg (v : ℝ) : 0 ≤ joinedShellKernel v :=
  div_nonneg joinedShellBump.nonneg bump_pos.le

private theorem kernel_contDiff : ContDiff ℝ 1 joinedShellKernel :=
  joinedShellBump.contDiff.div_const _

private theorem kernel_support : HasCompactSupport joinedShellKernel :=
  joinedShellBump.hasCompactSupport.comp_left (g := fun y : ℝ => y / ∫ x, joinedShellBump x)
    (zero_div _)

private theorem kernel_eq_zero {v : ℝ} (hv : v ∉ Icc (-1 : ℝ) 1) :
    joinedShellKernel v = 0 ∧ deriv joinedShellKernel v = 0 := by
  have h {x : ℝ} (hx : x ∉ Icc (-1 : ℝ) 1) : joinedShellKernel x = 0 := by
    have h : joinedShellBump x = 0 := by
      refine joinedShellBump.zero_of_le_dist ?_
      change (1 : ℝ) ≤ dist x 0
      rw [Real.dist_eq, sub_zero]
      by_contra h
      exact hx (abs_le.1 (lt_of_not_ge h).le)
    rw [joinedShellKernel, h, zero_div]
  refine ⟨h hv, ?_⟩
  have h₁ : joinedShellKernel =ᶠ[nhds v] fun _ => 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hv] with x hx using h hx
  rw [h₁.deriv_eq, deriv_const]

/-- The measure bounding the kernel of the average and its derivative. -/
@[expose] noncomputable def smallKernelMeasure : Measure ℝ :=
  volume.withDensity fun v => ENNReal.ofReal (|deriv joinedShellKernel v| + joinedShellKernel v)

/-- The numerical constant of the averages. -/
@[expose] noncomputable def smallKernelConstant : ℝ :=
  ∫ v, (|deriv joinedShellKernel v| + joinedShellKernel v)

private theorem density_integrable :
    Integrable fun v => |deriv joinedShellKernel v| + joinedShellKernel v :=
  integrable_deriv_joinedShellKernel.abs.add integrable_joinedShellKernel

private theorem density_nonneg (v : ℝ) : 0 ≤ |deriv joinedShellKernel v| + joinedShellKernel v :=
  add_nonneg (abs_nonneg _) (kernel_nonneg v)

private theorem density_measurable :
    Measurable fun v => ENNReal.ofReal (|deriv joinedShellKernel v| + joinedShellKernel v) :=
  (((kernel_contDiff.continuous_deriv le_rfl).abs.add kernel_contDiff.continuous).measurable).ennreal_ofReal

theorem smallKernelConstant_nonneg : 0 ≤ smallKernelConstant :=
  integral_nonneg density_nonneg

theorem smallKernelMeasure_univ : smallKernelMeasure univ = ENNReal.ofReal smallKernelConstant := by
  rw [smallKernelMeasure, withDensity_apply _ .univ, Measure.restrict_univ, smallKernelConstant,
    ofReal_integral_eq_lintegral_ofReal density_integrable (Filter.Eventually.of_forall density_nonneg)]

instance smallProductRadial_isFiniteMeasure : IsFiniteMeasure smallKernelMeasure :=
  ⟨by rw [smallKernelMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

theorem ae_smallKernelMeasure : ∀ᵐ v ∂smallKernelMeasure, v ∈ Icc (-1 : ℝ) 1 := by
  rw [smallKernelMeasure, ae_withDensity_iff density_measurable]
  refine Filter.Eventually.of_forall fun v hv => ?_
  by_contra h
  obtain ⟨h₁, h₂⟩ := kernel_eq_zero h
  rw [h₁, h₂, abs_zero, add_zero, ENNReal.ofReal_zero] at hv
  exact hv rfl

/-- An integral with a kernel bounded by the density. -/
private theorem enorm_integral_kernel_le {g φ : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hφ : Continuous φ)
    (hg : ∀ v, |g v| ≤ B * (|deriv joinedShellKernel v| + joinedShellKernel v)) :
    ‖∫ v, g v * φ v‖ₑ ≤ ENNReal.ofReal B * ∫⁻ v, ‖φ v‖ₑ ∂smallKernelMeasure := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [smallKernelMeasure, lintegral_withDensity_eq_lintegral_mul _ density_measurable
    hφ.measurable.eNorm, ← lintegral_const_mul _ (density_measurable.mul hφ.measurable.eNorm)]
  refine lintegral_mono fun v => ?_
  rw [Pi.mul_apply, eNorm_mul, ← mul_assoc, ← ENNReal.ofReal_mul hB]
  refine mul_le_mul_left ?_ _
  rw [← ofReal_norm, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (hg v)

end Kernel

section Pointwise

private theorem line_continuous (u : Smooth) (z : Outer) (τ : ℝ) :
    Continuous fun v : ℝ => (u : Outer → ℝ) (z + (τ * v) • joinedRadialUnit) :=
  (joinedSmoothAlgebra_contDiff u).continuous.comp (by fun_prop)

/-- The average at a point is bounded by the values on the segment. -/
theorem enorm_radialAverage_le (τ : ℝ) (u : Smooth) (z : Outer) :
    ‖(joinedSmoothAverage joinedRadialUnit τ u : Outer → ℝ) z‖ₑ ≤ ENNReal.ofReal 1 *
      ∫⁻ v, ‖(u : Outer → ℝ) (z + (τ * v) • joinedRadialUnit)‖ₑ ∂smallKernelMeasure := by
  rw [joinedSmoothAverage_eq_integral]
  refine enorm_integral_kernel_le zero_le_one (line_continuous u z τ) fun v => ?_
  rw [one_mul, abs_of_nonneg (kernel_nonneg v)]
  exact le_add_of_nonneg_left (abs_nonneg _)

private theorem hasDerivAt_line (u : Smooth) (z : Outer) (τ v : ℝ) :
    HasDerivAt (fun v : ℝ => (u : Outer → ℝ) (z + (τ * v) • joinedRadialUnit))
      (τ * (joinedSmoothRadial u : Outer → ℝ) (z + (τ * v) • joinedRadialUnit)) v := by
  have h₁ : HasDerivAt (fun v : ℝ => z + (τ * v) • joinedRadialUnit) (τ • joinedRadialUnit) v := by
    have h := (((hasDerivAt_id' v).const_mul τ).smul_const joinedRadialUnit).const_add z
    rwa [mul_one] at h
  have h₂ := ((joinedSmoothAlgebra_contDiff u).differentiable (by simp)
    (z + (τ * v) • joinedRadialUnit)).hasFDerivAt.comp_hasDerivAt v h₁
  have h₃ : fderiv ℝ (u : Outer → ℝ) (z + (τ * v) • joinedRadialUnit) (τ • joinedRadialUnit) =
      τ * (joinedSmoothRadial u : Outer → ℝ) (z + (τ * v) • joinedRadialUnit) := by
    change _ = τ * fderiv ℝ (u : Outer → ℝ) _ (joinedRadialUnit + 0)
    rw [add_zero, map_smul, smul_eq_mul]
  rw [← h₃]
  exact h₂

/-- Proposition 5.8, step 3 of the proof: the commutator of the radial average with a radial
function of derivative at most `B`, after one derivative `∂_x`. The derivative is moved to the
kernel. -/
theorem enorm_radialAverage_comm_le {t : ℝ → ℝ} (ht : ContDiff ℝ ∞ t) {B : ℝ} (hB : 0 ≤ B)
    (hBt : ∀ x, |deriv t x| ≤ B) (τ : ℝ) (u : Smooth) (z : Outer) :
    ‖(joinedSmoothRadialFunction t ht * joinedSmoothAverage joinedRadialUnit τ (joinedSmoothRadial u) -
      joinedSmoothAverage joinedRadialUnit τ (joinedSmoothRadialFunction t ht * joinedSmoothRadial u) :
        Smooth).1 z‖ₑ ≤ ENNReal.ofReal B *
      ∫⁻ v, ‖(u : Outer → ℝ) (z + (τ * v) • joinedRadialUnit)‖ₑ ∂smallKernelMeasure := by
  set φ : ℝ → ℝ := fun v => (u : Outer → ℝ) (z + (τ * v) • joinedRadialUnit) with hφ
  set ψ : ℝ → ℝ := fun v => (joinedSmoothRadial u : Outer → ℝ) (z + (τ * v) • joinedRadialUnit)
    with hψ
  have hφc : Continuous φ := line_continuous u z τ
  have hψc : Continuous ψ := line_continuous (joinedSmoothRadial u) z τ
  have hshift (v : ℝ) : (z + (τ * v) • joinedRadialUnit).1 = z.1 + τ * v := joinedRadialUnit_shift z _
  have htc : Continuous t := ht.continuous
  have hint {g : ℝ → ℝ} (hg : Continuous g) (hs : ∀ v, joinedShellKernel v = 0 → g v = 0) :
      Integrable g :=
    hg.integrable_of_hasCompactSupport (kernel_support.mono fun v hv h => hv (hs v h))
  set g : ℝ → ℝ := fun v => joinedShellKernel v * (t z.1 - t (z.1 + τ * v)) with hg
  have hgc : Continuous g := kernel_contDiff.continuous.mul (by fun_prop)
  have hval : (joinedSmoothRadialFunction t ht *
      joinedSmoothAverage joinedRadialUnit τ (joinedSmoothRadial u) -
      joinedSmoothAverage joinedRadialUnit τ (joinedSmoothRadialFunction t ht * joinedSmoothRadial u) :
        Smooth).1 z = ∫ v, g v * ψ v := by
    change t z.1 * (joinedSmoothAverage joinedRadialUnit τ (joinedSmoothRadial u) : Outer → ℝ) z -
      (joinedSmoothAverage joinedRadialUnit τ (joinedSmoothRadialFunction t ht *
        joinedSmoothRadial u) : Outer → ℝ) z = _
    rw [joinedSmoothAverage_eq_integral, joinedSmoothAverage_eq_integral, ← integral_const_mul,
      ← integral_sub]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      change t z.1 * (joinedShellKernel v * ψ v) - joinedShellKernel v *
        (t (z + (τ * v) • joinedRadialUnit).1 * ψ v) = g v * ψ v
      rw [hshift, hg]
      ring
    · exact hint (continuous_const.mul (kernel_contDiff.continuous.mul hψc))
        fun v hv => by rw [hv, zero_mul, mul_zero]
    · exact hint (kernel_contDiff.continuous.mul (line_continuous
        (joinedSmoothRadialFunction t ht * joinedSmoothRadial u) z τ)) fun v hv => by
          rw [hv, zero_mul]
  rw [hval]
  rcases eq_or_ne τ 0 with rfl | hτ
  · have h : (fun v => g v * ψ v) = fun _ => 0 := by
      funext v
      rw [hg]
      simp
    rw [h, integral_zero, eNorm_zero]
    exact zero_le
  -- integration by parts
  set g' : ℝ → ℝ := fun v => deriv joinedShellKernel v * (t z.1 - t (z.1 + τ * v)) +
    joinedShellKernel v * (-(deriv t (z.1 + τ * v) * τ)) with hg'
  have hg'c : Continuous g' := ((kernel_contDiff.continuous_deriv le_rfl).mul (by fun_prop)).add
    (kernel_contDiff.continuous.mul (((ht.continuous_deriv (by simp)).comp
      (by fun_prop : Continuous fun v : ℝ => z.1 + τ * v)).mul continuous_const).neg)
  have hd (v : ℝ) : HasDerivAt g (g' v) v := by
    have h₁ : HasDerivAt (fun v => z.1 + τ * v) τ v := by
      have h := ((hasDerivAt_id' v).const_mul τ).const_add z.1
      rwa [mul_one] at h
    have h₂ := ((ht.differentiable (by simp) (z.1 + τ * v)).hasDerivAt.comp v h₁).const_sub (t z.1)
    exact (kernel_contDiff.differentiable one_ne_zero v).hasDerivAt.mul h₂
  have hφd (v : ℝ) : HasDerivAt φ (τ * ψ v) v := hasDerivAt_line u z τ v
  have hgs : HasCompactSupport g := kernel_support.mono fun v hv h => hv (by
    rw [hg]
    simp only
    rw [h, zero_mul])
  have hg's : HasCompactSupport g' := by
    have h : g' = deriv g := funext fun v => (hd v).deriv.symm
    rw [h]
    exact hgs.deriv
  have hparts := integral_mul_deriv_eq_deriv_mul_of_integrable (u := g) (v := φ) (u' := g')
    (v' := fun v => τ * ψ v) (fun v _ => hd v) (fun v _ => hφd v)
    ((hgc.mul (continuous_const.mul hψc)).integrable_of_hasCompactSupport hgs.mul_right)
    ((hg'c.mul hφc).integrable_of_hasCompactSupport hg's.mul_right)
    ((hgc.mul hφc).integrable_of_hasCompactSupport hgs.mul_right)
  have heq : ∫ v, g v * ψ v = ∫ v, -(τ⁻¹ * g' v) * φ v := by
    have h₁ : (fun v => g v * (τ * ψ v)) = fun v => τ * (g v * ψ v) := by
      funext v
      ring
    have h₂ : (fun v => -(τ⁻¹ * g' v) * φ v) = fun v => -τ⁻¹ * (g' v * φ v) := by
      funext v
      ring
    rw [h₁, integral_const_mul] at hparts
    rw [h₂, integral_const_mul, neg_mul, ← mul_neg, ← hparts, ← mul_assoc, inv_mul_cancel₀ hτ,
      one_mul]
  rw [heq]
  refine enorm_integral_kernel_le hB hφc fun v => ?_
  by_cases hv : v ∈ Icc (-1 : ℝ) 1
  · have hlip : |t z.1 - t (z.1 + τ * v)| ≤ B * |τ| := by
      have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := t) (s := univ)
        (x := z.1 + τ * v) (y := z.1) (C := B)
        (fun x _ => ht.differentiable (by simp) x) (fun x _ => hBt x) convex_univ
        (mem_univ _) (mem_univ _)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_add_cancel_left, abs_neg, abs_mul] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ hB)
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 hv)
    have hτ₀ : 0 < |τ| := abs_pos.2 hτ
    rw [abs_neg, abs_mul, abs_inv, inv_mul_le_iff₀ hτ₀, hg']
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_of_nonneg (kernel_nonneg v)]
    have h₁ := mul_le_mul_of_nonneg_left hlip (abs_nonneg (deriv joinedShellKernel v))
    have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hBt (z.1 + τ * v)) hτ₀.le)
      (kernel_nonneg v)
    refine (add_le_add h₁ h₂).trans (le_of_eq ?_)
    ring
  · obtain ⟨h₁, h₂⟩ := kernel_eq_zero hv
    have h : g' v = 0 := by
      rw [hg']
      simp only
      rw [h₁, h₂, zero_mul, zero_mul, add_zero]
    rw [h, mul_zero, neg_zero, abs_zero]
    exact mul_nonneg hB (density_nonneg v)

end Pointwise

section Norm

variable {S : ℝ} {ρ : Cell → ℝ} (hρ : Continuous ρ)

/-- A function bounded pointwise by an average over radial translations of
length at most `δ` is bounded in the weighted norm after an enlargement of the
interval by `δ`. The enlargement may be smaller where `u` vanishes. -/
theorem smallSeminorm_le_of_translates {F u : Smooth} {τ δ B a b a' b' : ℝ} (hB : 0 ≤ B)
    (hτ : |τ| ≤ δ)
    (hu : ∀ z : Outer, z.1 ∈ Icc (a - δ) (b + δ) → z.1 ∉ Icc a' b' → (u : Outer → ℝ) z = 0)
    (hF : ∀ z : Outer, ‖(F : Outer → ℝ) z‖ₑ ≤ ENNReal.ofReal B *
      ∫⁻ v, ‖(u : Outer → ℝ) (z + (τ * v) • joinedRadialUnit)‖ₑ ∂smallKernelMeasure) :
    smallSeminorm S a b hρ F ≤ B * smallKernelConstant * smallSeminorm S a' b' hρ u := by
  set q := smallKernelConstant with hq
  have hq₀ : 0 ≤ q := smallKernelConstant_nonneg
  set V := smallSeminorm S a' b' hρ u with hV
  have hV₀ : 0 ≤ V := apply_nonneg _ _
  have huV := (smallSeminorm_le_iff hρ hV₀ u).1 le_rfl
  set μ := (volume : Measure ℝ).prod (smallCellMeasure S) with hμ
  have hρm : Measurable fun z : Outer => ENNReal.ofReal (ρ z.2) :=
    (hρ.comp continuous_snd).measurable.ennreal_ofReal
  set Φ : Outer → ℝ≥0∞ := (Icc a' b' ×ˢ univ).indicator fun z =>
    ENNReal.ofReal (ρ z.2) * ‖(u : Outer → ℝ) z‖ₑ ^ (2 : ℝ) with hΦ
  have hΦm : Measurable Φ := (hρm.mul (measurable_smooth_sq u)).indicator (measurableSet_Icc.prod .univ)
  have hshift (t : ℝ) : MeasurePreserving (fun z : Outer => z + t • joinedRadialUnit) μ μ := by
    have h := (measurePreserving_add_right (volume : Measure ℝ) t).prod
      (MeasurePreserving.id (smallCellMeasure S))
    convert h using 1
    funext z
    simp [joinedRadialUnit, Prod.ext_iff]
  have hsm : Measurable fun p : Outer × ℝ => p.1 + (τ * p.2) • joinedRadialUnit :=
    (by fun_prop : Continuous fun p : Outer × ℝ => p.1 + (τ * p.2) • joinedRadialUnit).measurable
  rw [smallSeminorm_le_iff hρ (by positivity)]
  have hpoint (z : Outer) (hz : z ∈ Icc a b ×ˢ (univ : Set Cell)) :
      ENNReal.ofReal (ρ z.2) * ‖(F : Outer → ℝ) z‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal B ^ (2 : ℝ) * ENNReal.ofReal q *
          ∫⁻ v, Φ (z + (τ * v) • joinedRadialUnit) ∂smallKernelMeasure := by
    have hum : Measurable fun v : ℝ => ‖(u : Outer → ℝ) (z + (τ * v) • joinedRadialUnit)‖ₑ :=
      (line_continuous u z τ).measurable.eNorm
    have h₁ : (∫⁻ v, ‖(u : Outer → ℝ) (z + (τ * v) • joinedRadialUnit)‖ₑ ∂smallKernelMeasure) ^
        (2 : ℝ) ≤ ENNReal.ofReal q *
          ∫⁻ v, ‖(u : Outer → ℝ) (z + (τ * v) • joinedRadialUnit)‖ₑ ^ (2 : ℝ) ∂smallKernelMeasure := by
      have h := ENNReal.lintegral_mul_le_Lp_mul_Lq smallKernelMeasure Real.HolderConjugate.two_two
        hum.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
      simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at h
      have h₂ := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div, inv_mul_cancel₀ (two_ne_zero' ℝ), ENNReal.rpow_one, ENNReal.rpow_one,
        smallKernelMeasure_univ, mul_comm] at h₂
      exact h₂
    calc
      _ ≤ ENNReal.ofReal (ρ z.2) * (ENNReal.ofReal B ^ (2 : ℝ) * (ENNReal.ofReal q *
          ∫⁻ v, ‖(u : Outer → ℝ) (z + (τ * v) • joinedRadialUnit)‖ₑ ^ (2 : ℝ)
            ∂smallKernelMeasure)) := by
        refine mul_le_mul_right ((ENNReal.rpow_le_rpow (hF z) (by norm_num)).trans ?_) _
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        exact mul_le_mul_right h₁ _
      _ = ENNReal.ofReal B ^ (2 : ℝ) * ENNReal.ofReal q * ∫⁻ v, ENNReal.ofReal (ρ z.2) *
          ‖(u : Outer → ℝ) (z + (τ * v) • joinedRadialUnit)‖ₑ ^ (2 : ℝ) ∂smallKernelMeasure := by
        rw [lintegral_const_mul _ (hum.pow_const _)]
        ring
      _ ≤ _ := by
        refine mul_le_mul_right (lintegral_mono_ae ?_) _
        filter_upwards [ae_smallKernelMeasure] with v hv
        have hs : (z + (τ * v) • joinedRadialUnit).1 ∈ Icc (a - δ) (b + δ) := by
          have h : |τ * v| ≤ δ := by
            rw [abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 hv)).trans hτ
          rw [joinedRadialUnit_shift]
          have h₁ := abs_le.1 h
          exact ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
        have hρz : ρ (z + (τ * v) • joinedRadialUnit).2 = ρ z.2 := by
          congr 1
          simp [joinedRadialUnit, Prod.ext_iff]
        by_cases hm : (z + (τ * v) • joinedRadialUnit).1 ∈ Icc a' b'
        · rw [hΦ, indicator_of_mem (⟨hm, mem_univ _⟩ : z + (τ * v) • joinedRadialUnit ∈
            Icc a' b' ×ˢ (univ : Set Cell)), hρz]
        · rw [hu _ hs hm, eNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero]
          exact zero_le
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal B ^ (2 : ℝ) * ENNReal.ofReal q *
        ∫⁻ v, Φ (z + (τ * v) • joinedRadialUnit) ∂smallKernelMeasure ∂μ :=
      (setLIntegral_mono' (measurableSet_Icc.prod .univ) hpoint).trans
        (setLIntegral_le_lintegral _ _)
    _ = ENNReal.ofReal B ^ (2 : ℝ) * ENNReal.ofReal q *
        ∫⁻ _v, ∫⁻ z, Φ z ∂μ ∂smallKernelMeasure := by
      have hm : Measurable fun z : Outer => ∫⁻ v, Φ (z + (τ * v) • joinedRadialUnit)
          ∂smallKernelMeasure := (hΦm.comp hsm).lintegral_prod_right'
      have hj : Measurable (Function.uncurry fun (z : Outer) (v : ℝ) =>
        Φ (z + (τ * v) • joinedRadialUnit)) := hΦm.comp hsm
      rw [lintegral_const_mul _ hm, lintegral_lintegral_swap hj.aemeasurable]
      congr 1
      exact lintegral_congr fun v => (hshift (τ * v)).lintegral_comp hΦm
    _ ≤ ENNReal.ofReal B ^ (2 : ℝ) * ENNReal.ofReal q *
        (ENNReal.ofReal V ^ (2 : ℝ) * ENNReal.ofReal q) := by
      rw [lintegral_const, smallKernelMeasure_univ, hΦ,
        lintegral_indicator (measurableSet_Icc.prod .univ)]
      exact mul_le_mul_right (mul_le_mul_left huV _) _
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hB,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        show ENNReal.ofReal q ^ (2 : ℝ) = ENNReal.ofReal q * ENNReal.ofReal q by
          rw [ENNReal.rpow_two, sq]]
      ring

end Norm

end NLW
