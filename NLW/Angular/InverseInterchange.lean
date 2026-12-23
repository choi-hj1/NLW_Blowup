module

public import NLW.Angular.InhomogeneousHeat
public import NLW.Angular.ModeInterchange

import NLW.Angular.MeanTimeDecay
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity

/-! # Integral representation and time bounds for the angular heat inverse -/

public section

open MeasureTheory Set
open scoped ContDiff

namespace NLW

/-- The sum of the forward mode integrands for a spatially varying source. -/
@[expose] noncomputable def angularHeatForward (r b x : ℝ) (f : ℝ → Space → ℝ)
    (y : UnitSphere) (t : ℝ) : ℝ :=
  ∑' l, heatModeForwardIntegrand (zonalEigen r l) b x (heatSourceMode f y l) t

/-- The sum of the backward mode integrands for a spatially varying source. -/
@[expose] noncomputable def angularHeatBackward (r b x : ℝ) (f : ℝ → Space → ℝ)
    (y : UnitSphere) (t : ℝ) : ℝ :=
  ∑' l, heatModeBackwardIntegrand (zonalEigen r l) b x (heatSourceMode f y l) t

theorem measurable_angularHeatForward {f : ℝ → Space → ℝ}
    (hcont : Continuous (Function.uncurry f)) (r b x : ℝ) (y : UnitSphere) :
    Measurable (angularHeatForward r b x f y) := by
  apply Measurable.tsum
  intro l
  have hcut : Continuous (fun t : ℝ => spectralCutoff ((b + t) * zonalEigen r l)) :=
    contDiff_spectralCutoff.continuous.comp (by fun_prop)
  have hg := continuous_heatSourceMode hcont y l
  unfold heatModeForwardIntegrand
  exact (((by fun_prop : Continuous (fun t : ℝ => Real.exp (-zonalEigen r l * (x - t)))).mul
    (continuous_const.sub hcut)).mul hg).measurable

theorem measurable_angularHeatBackward {f : ℝ → Space → ℝ}
    (hcont : Continuous (Function.uncurry f)) (r b x : ℝ) (y : UnitSphere) :
    Measurable (angularHeatBackward r b x f y) := by
  apply Measurable.tsum
  intro l
  have hcut : Continuous (fun t : ℝ => spectralCutoff ((b + t) * zonalEigen r l)) :=
    contDiff_spectralCutoff.continuous.comp (by fun_prop)
  have hg := continuous_heatSourceMode hcont y l
  unfold heatModeBackwardIntegrand
  exact (((by fun_prop : Continuous (fun t : ℝ => Real.exp (zonalEigen r l * (t - x)))).mul
    hcut).mul hg).measurable

/-- The modal inverse equals the difference of its time integrals on smooth
sources with quadratic decay of the source and its sixth spherical Laplacian. -/
theorem angularHeatInverse_eq_integrals {f : ℝ → Space → ℝ} {A r b a x : ℝ}
    (hcont : Continuous (Function.uncurry f)) (hf : ∀ t, ContDiff ℝ ∞ (f t))
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hb : 1 ≤ b) (hax : a ≤ x)
    (hsize : ∀ t, a ≤ t → ∀ y : UnitSphere, |f t (y : Space)| ≤ A * ((1 + t / b) ^ 2)⁻¹)
    (hlap : ∀ t, a ≤ t → ∀ y : UnitSphere,
      |(sphericalLaplaceAt^[6]) (f t) (y : Space)| ≤ A * ((1 + t / b) ^ 2)⁻¹)
    (y : UnitSphere) :
    IntegrableOn (angularHeatForward r b x f y) (Ioc a x) ∧
      IntegrableOn (angularHeatBackward r b x f y) (Ioi x) ∧
      angularHeatInverse r b a f x y =
        (∫ t in Ioc a x, angularHeatForward r b x f y t) -
          ∫ t in Ioi x, angularHeatBackward r b x f y t := by
  obtain ⟨c, _, hc, _, hdecay⟩ := exists_heatSourceMode_majorant hf hA hsize hlap r
  have heig (l : ℕ) : 0 ≤ zonalEigen r l := by unfold zonalEigen; positivity
  obtain ⟨_, hfi, hbi, hs⟩ := hasSum_heat_mode_inverse_integral_tsum
    heig (continuous_heatSourceMode hcont y) ha hb hax hc (hdecay y)
  exact ⟨hfi, hbi, hs.tsum_eq⟩

private theorem abs_integral_Ioc_le_of_time_decay {F : ℝ → ℝ} {C a b x : ℝ}
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 < b) (hax : a ≤ x)
    (hbound : ∀ t ∈ Ioo a x, |F t| ≤ C * ((1 + t / b) ^ 2)⁻¹) :
    |∫ t in Ioc a x, F t| ≤ C * b := by
  have hcont : ContinuousOn (fun t : ℝ => C * ((1 + t / b) ^ 2)⁻¹) (Icc a x) :=
    continuousOn_const.mul
      (((continuous_const.add (continuous_id.div_const b)).pow 2).continuousOn.inv₀
        (fun t ht => pow_ne_zero _ (ne_of_gt
          (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (ha.trans ht.1) hb.le)))))
  have hmajor := (hcont.intervalIntegrable_of_Icc (μ := volume) hax).1
  have hae : ∀ᵐ t ∂volume.restrict (Ioc a x), ‖F t‖ ≤ C * ((1 + t / b) ^ 2)⁻¹ := by
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))]
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    simpa only [Real.norm_eq_abs] using hbound t ht
  have h := norm_integral_le_of_norm_le hmajor hae
  have heq : (∫ t in Ioc a x, ((1 + t / b) ^ 2)⁻¹) =
      b * ((1 + a / b)⁻¹ - (1 + x / b)⁻¹) := by
    rw [← intervalIntegral.integral_of_le hax, integral_inv_one_add_div_sq hb ha hax]
  rw [Real.norm_eq_abs, integral_const_mul, heq, ← mul_assoc] at h
  have hdiff : (1 + a / b)⁻¹ - (1 + x / b)⁻¹ ≤ 1 := by
    refine (sub_le_self _ (by have hx := ha.trans hax; positivity)).trans ?_
    simpa only [inv_one] using inv_anti₀ (show (0 : ℝ) < 1 by positivity)
      (le_add_of_nonneg_right (div_nonneg ha hb.le))
  exact h.trans (mul_le_of_le_one_right (mul_nonneg hC hb.le) hdiff)

private theorem abs_integral_Ioi_le_of_time_decay {F : ℝ → ℝ} {C b x : ℝ}
    (hC : 0 ≤ C) (hb : 0 < b) (hx : 0 ≤ x)
    (j : ℕ) (hbound : ∀ t ∈ Ioi x, |F t| ≤ C * ((1 + t / b) ^ (j + 2))⁻¹) :
    |∫ t in Ioi x, F t| ≤ C * (b / (j + 1 : ℕ)) * ((1 + x / b) ^ (j + 1))⁻¹ := by
  let G := fun t : ℝ => C * ((1 + max t 0 / b) ^ (j + 2))⁻¹
  have hG_cont : Continuous G := by
    unfold G
    apply Continuous.const_mul
    apply Continuous.inv₀ (by fun_prop)
    intro t
    positivity
  have hG_nn (t : ℝ) : 0 ≤ G t := by unfold G; positivity
  have hG_eq {t : ℝ} (ht : 0 ≤ t) : G t = C * ((1 + t / b) ^ (j + 2))⁻¹ := by
    simp [G, max_eq_left ht]
  obtain ⟨hGi, hbG⟩ := integrableOn_Ioi_and_abs_integral_le_of_scaled_time_decay hb hx
    hG_cont j (fun t ht => by rw [abs_of_nonneg (hG_nn t), hG_eq (hx.trans ht.le)])
  have hae : ∀ᵐ t ∂volume.restrict (Ioi x), ‖F t‖ ≤ G t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, hG_eq (hx.trans ht.le)]
    exact hbound t ht
  have h := norm_integral_le_of_norm_le hGi hae
  rw [Real.norm_eq_abs] at h
  exact h.trans ((le_abs_self _).trans hbG)

/-- Pointwise multiplier bounds on the open forward interval and the backward
tail give a bound for the inverse. The decay scale `d` may be chosen independently
of the cutoff scale `b`, and a decay factor depending only on `x` may be included
in the forward constant. -/
theorem abs_angularHeatInverse_le_of_integrand_bounds
    {f : ℝ → Space → ℝ} {r b d a x A C₁ C₂ : ℝ} {y : UnitSphere}
    (hcont : Continuous (Function.uncurry f)) (hf : ∀ t, ContDiff ℝ ∞ (f t))
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hb : 1 ≤ b) (hax : a ≤ x)
    (hsize : ∀ t, a ≤ t → ∀ z : UnitSphere, |f t (z : Space)| ≤ A * ((1 + t / b) ^ 2)⁻¹)
    (hlap : ∀ t, a ≤ t → ∀ z : UnitSphere,
      |(sphericalLaplaceAt^[6]) (f t) (z : Space)| ≤ A * ((1 + t / b) ^ 2)⁻¹)
    (hd : 0 < d) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (j : ℕ)
    (hforward : ∀ t ∈ Ioo a x, |angularHeatForward r b x f y t| ≤ C₁ * ((1 + t / d) ^ 2)⁻¹)
    (hbackward : ∀ t ∈ Ioi x,
      |angularHeatBackward r b x f y t| ≤ C₂ * ((1 + t / d) ^ (j + 2))⁻¹) :
    |angularHeatInverse r b a f x y| ≤
      C₁ * d + C₂ * (d / (j + 1 : ℕ)) * ((1 + x / d) ^ (j + 1))⁻¹ := by
  rw [(angularHeatInverse_eq_integrals hcont hf hA ha hb hax hsize hlap y).2.2]
  exact (abs_sub _ _).trans (add_le_add
    (abs_integral_Ioc_le_of_time_decay hC₁ ha hd hax hforward)
    (abs_integral_Ioi_le_of_time_decay hC₂ hd (ha.trans hax) j hbackward))

end NLW
