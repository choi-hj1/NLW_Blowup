module

public import NLW.Radial.OuterAverage
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Families of compactly supported functions in `L²`

Lemma 5.5. A jointly continuous family of functions supported in a fixed compact set is continuous
in `L²`, and it is differentiable in a real parameter when the pointwise derivative is jointly
continuous. This is used for the chart fields along the flow of the phase torus.
-/

public section

open Filter MeasureTheory Set
open scoped Topology Uniformity

namespace NLW

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {K : Set X}

/-- A bound on a compact set controls the norm in `L²`. -/
theorem exists_wavePacket_lp_bound (hK : IsCompact K) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ (g : Lp ℂ 2 μ) {δ : ℝ}, 0 ≤ δ → (∀ᵐ v ∂μ, v ∈ K → ‖g v‖ ≤ δ) →
      (∀ᵐ v ∂μ, v ∉ K → g v = 0) → ‖g‖ ≤ δ * κ := by
  let i : Lp ℂ 2 μ := indicatorConstLp 2 hK.measurableSet hK.measure_lt_top.ne (1 : ℂ)
  refine ⟨‖i‖, norm_nonneg _, fun g δ hδ h₁ h₂ => ?_⟩
  have h : ‖g‖ ≤ ‖(δ : ℂ) • i‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [h₁, h₂, Lp.coeFn_smul (δ : ℂ) i,
      (indicatorConstLp_coeFn : i =ᵐ[μ] K.indicator fun _ => (1 : ℂ))] with v hv₁ hv₂ hv₃ hv₄
    rw [hv₃, Pi.smul_apply, hv₄]
    by_cases hv : v ∈ K
    · rw [indicator_of_mem hv, smul_eq_mul, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hδ]
      exact hv₁ hv
    · rw [hv₂ hv, norm_zero]
      exact norm_nonneg _
  rwa [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ] at h

/-- A jointly continuous family supported in a compact set is continuous in `L²`. -/
theorem continuous_wavePacket_lp {Θ : Type*} [TopologicalSpace Θ] (hK : IsCompact K)
    {F : Θ → X → ℂ} (hF : Continuous (Function.uncurry F)) (h₀ : ∀ θ, ∀ v ∉ K, F θ v = 0)
    {f : Θ → Lp ℂ 2 μ} (hf : ∀ θ, f θ =ᵐ[μ] F θ) : Continuous f := by
  obtain ⟨κ, hκ, hb⟩ := exists_wavePacket_lp_bound (μ := μ) hK
  rw [continuous_iff_continuousAt]
  intro θ₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨U, hU, hU'⟩ := hK.mem_uniformity_of_prod (s := univ) (q := θ₀) hF.continuousOn
    (mem_univ _) (Metric.dist_mem_uniformity (show 0 < δ / (κ + 1) by positivity))
  rw [nhdsWithin_univ] at hU
  filter_upwards [hU] with θ hθ
  rw [dist_eq_norm]
  have h := hb (f θ - f θ₀) (show 0 ≤ δ / (κ + 1) by positivity) (by
    filter_upwards [hf θ, hf θ₀, Lp.coeFn_sub (f θ) (f θ₀)] with v h₁ h₂ h₃ hv
    rw [h₃, Pi.sub_apply, h₁, h₂, ← dist_eq_norm]
    exact (hU' θ hθ v hv).le) (by
    filter_upwards [hf θ, hf θ₀, Lp.coeFn_sub (f θ) (f θ₀)] with v h₁ h₂ h₃ hv
    rw [h₃, Pi.sub_apply, h₁, h₂, h₀ _ v hv, h₀ _ v hv, sub_zero])
  refine h.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  linarith only [hδ, mul_add δ κ 1]

/-- A family supported in a compact set, differentiable in a real parameter with jointly
continuous derivative, is differentiable in `L²`. -/
theorem hasDerivAt_wavePacket_lp (hK : IsCompact K) {F F' : ℝ → X → ℂ}
    (hF' : Continuous (Function.uncurry F')) (hd : ∀ t v, HasDerivAt (fun s => F s v) (F' t v) t)
    (h₀ : ∀ t, ∀ v ∉ K, F t v = 0) {f : ℝ → Lp ℂ 2 μ} {f' : Lp ℂ 2 μ}
    (hf : ∀ t, f t =ᵐ[μ] F t) (hf' : f' =ᵐ[μ] F' 0) : HasDerivAt f f' 0 := by
  obtain ⟨κ, hκ, hb⟩ := exists_wavePacket_lp_bound (μ := μ) hK
  have h₀' (v : X) (hv : v ∉ K) : F' 0 v = 0 := by
    have h := hd 0 v
    rw [show (fun s => F s v) = fun _ => 0 from funext fun s => h₀ s v hv] at h
    exact h.unique (hasDerivAt_const 0 0)
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro δ hδ
  have hδ' : 0 < δ / (κ + 1) := by positivity
  obtain ⟨U, hU, hU'⟩ := hK.mem_uniformity_of_prod (s := univ) (q := (0 : ℝ)) hF'.continuousOn
    (mem_univ _) (Metric.dist_mem_uniformity hδ')
  rw [nhdsWithin_univ] at hU
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
  have hpoint (v : X) (hv : v ∈ K) : ‖F t v - F 0 v - t • F' 0 v‖ ≤ δ / (κ + 1) * |t| := by
    have h := (convex_ball (0 : ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => F s v - s • F' 0 v) (f' := fun s => F' s v - F' 0 v) (C := δ / (κ + 1))
      (fun s _ => ((hd s v).sub (by simpa using (hasDerivAt_id s).smul_const (F' 0 v))).hasDerivWithinAt)
      (fun s hs => by
        rw [← dist_eq_norm]
        exact (hU' s (hrU hs) v hv).le)
      (Metric.mem_ball_self hr) ht
    rw [sub_zero, Real.norm_eq_abs, zero_smul, sub_zero] at h
    rwa [sub_right_comm]
  have h := hb (f t - f 0 - t • f') (show 0 ≤ δ / (κ + 1) * |t| by positivity) (by
    filter_upwards [hf t, hf 0, hf', Lp.coeFn_sub (f t - f 0) (t • f'), Lp.coeFn_sub (f t) (f 0),
      Lp.coeFn_smul t f'] with v h₁ h₂ h₃ h₄ h₅ h₆ hv
    rw [h₄, Pi.sub_apply, h₅, Pi.sub_apply, h₆, Pi.smul_apply, h₁, h₂, h₃]
    exact hpoint v hv) (by
    filter_upwards [hf t, hf 0, hf', Lp.coeFn_sub (f t - f 0) (t • f'), Lp.coeFn_sub (f t) (f 0),
      Lp.coeFn_smul t f'] with v h₁ h₂ h₃ h₄ h₅ h₆ hv
    rw [h₄, Pi.sub_apply, h₅, Pi.sub_apply, h₆, Pi.smul_apply, h₁, h₂, h₃, h₀ _ v hv, h₀ _ v hv,
      h₀' v hv, smul_zero, sub_zero, sub_zero])
  rw [sub_zero, Real.norm_eq_abs]
  refine h.trans ?_
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg t)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [hδ, mul_add δ κ 1]

end NLW
