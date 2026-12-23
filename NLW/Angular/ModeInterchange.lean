module

public import NLW.Angular.HeatDuhamel

import NLW.Angular.MeanTimeDecay
import NLW.Angular.ModeBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity

/-! # Summation under the heat-mode Duhamel integrals -/

public section

open Filter MeasureTheory Set

namespace NLW

/-- The forward integrand in the scalar heat inverse. -/
@[expose] noncomputable def heatModeForwardIntegrand (μ b x : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-μ * (x - t)) * (1 - spectralCutoff ((b + t) * μ)) * g t

/-- The backward integrand in the scalar heat inverse. -/
@[expose] noncomputable def heatModeBackwardIntegrand (μ b x : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (μ * (t - x)) * spectralCutoff ((b + t) * μ) * g t

private theorem integrate_dominated_series {ν : Measure ℝ} {F : ℕ → ℝ → ℝ}
    {c : ℕ → ℝ} {W : ℝ → ℝ} (hc : Summable c) (hW : Integrable W ν)
    (hF : ∀ n, Continuous (F n)) (hbound : ∀ᵐ t ∂ν, ∀ n, ‖F n t‖ ≤ c n * W t) :
    (∀ n, Integrable (F n) ν) ∧ Integrable (fun t => ∑' n, F n t) ν ∧
      HasSum (fun n => ∫ t, F n t ∂ν) (∫ t, ∑' n, F n t ∂ν) := by
  have hfi (n : ℕ) : Integrable (F n) ν :=
    (hW.const_mul (c n)).mono' (hF n).aestronglyMeasurable (hbound.mono fun _ h => h n)
  have hmajor (t : ℝ) : Summable (fun n => c n * W t) := hc.mul_right _
  have hsum_bound : ∀ᵐ t ∂ν, ‖∑' n, F n t‖ ≤ (∑' n, c n) * W t := by
    filter_upwards [hbound] with t ht
    simpa only [tsum_mul_right] using tsum_of_norm_bounded (hmajor t).hasSum ht
  refine ⟨hfi, (hW.const_mul _).mono' ?_ hsum_bound, ?_⟩
  · exact (Measurable.tsum fun n => (hF n).measurable).aestronglyMeasurable
  · refine hasSum_integral_of_dominated_convergence (fun n t => c n * W t)
      (fun n => (hF n).aestronglyMeasurable) (fun n => hbound.mono fun _ h => h n)
      (Eventually.of_forall hmajor) (by simpa only [tsum_mul_right] using hW.const_mul (∑' n, c n)) ?_
    exact hbound.mono fun t ht => ((hmajor t).of_norm_bounded ht).hasSum

/-- Summable modal coefficients and quadratic time decay justify integrating both
series in the forward-minus-backward representation of the heat inverse. -/
theorem hasSum_heat_mode_inverse_integral_tsum
    {μ c : ℕ → ℝ} {g : ℕ → ℝ → ℝ} {b a x : ℝ}
    (hμ : ∀ n, 0 ≤ μ n) (hg : ∀ n, Continuous (g n))
    (ha : 0 ≤ a) (hb : 1 ≤ b) (hax : a ≤ x)
    (hcs : Summable c)
    (hdecay : ∀ n t, a ≤ t → |g n t| ≤ c n * ((1 + t / b) ^ 2)⁻¹) :
    let F := fun n => heatModeForwardIntegrand (μ n) b x (g n)
    let B := fun n => heatModeBackwardIntegrand (μ n) b x (g n)
    (∀ n, IntegrableOn (F n) (Ioc a x) ∧ IntegrableOn (B n) (Ioi x)) ∧
      IntegrableOn (fun t => ∑' n, F n t) (Ioc a x) ∧
      IntegrableOn (fun t => ∑' n, B n t) (Ioi x) ∧
      HasSum (fun n => heatModeInverse (μ n) b a (g n) x)
        ((∫ t in Ioc a x, ∑' n, F n t) - ∫ t in Ioi x, ∑' n, B n t) := by
  dsimp only
  let W := fun t : ℝ => ((1 + max t 0 / b) ^ 2)⁻¹
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hW_eq {t : ℝ} (ht : 0 ≤ t) : W t = ((1 + t / b) ^ 2)⁻¹ := by
    simp [W, max_eq_left ht]
  have hW_nonneg (t : ℝ) : 0 ≤ W t := by dsimp [W]; positivity
  have hW_cont : Continuous W := by
    unfold W
    apply Continuous.inv₀ (by fun_prop)
    intro t
    positivity
  have hW : IntegrableOn W (Ioi a) :=
    (integrableOn_Ioi_and_abs_integral_le_of_scaled_time_decay hb' ha hW_cont 0
      (M := 1) (fun t ht => by
        rw [abs_of_nonneg (hW_nonneg t), hW_eq (ha.trans ht.le), one_mul])).1
  have hg_int (n : ℕ) : IntegrableOn (g n) (Ioi a) :=
    (integrableOn_Ioi_and_abs_integral_le_of_scaled_time_decay hb' ha (hg n) 0
      (fun t ht => hdecay n t ht.le)).1
  have hcut (n : ℕ) : Continuous (fun t : ℝ => spectralCutoff ((b + t) * μ n)) :=
    contDiff_spectralCutoff.continuous.comp (by fun_prop)
  have hforward_cont (n : ℕ) :
      Continuous (heatModeForwardIntegrand (μ n) b x (g n)) := by
    unfold heatModeForwardIntegrand
    exact ((by fun_prop : Continuous (fun t : ℝ => Real.exp (-μ n * (x - t)))).mul
      (continuous_const.sub (hcut n))).mul (hg n)
  have hbackward_cont (n : ℕ) :
      Continuous (heatModeBackwardIntegrand (μ n) b x (g n)) := by
    unfold heatModeBackwardIntegrand
    exact ((by fun_prop : Continuous (fun t : ℝ => Real.exp (μ n * (t - x)))).mul
      (hcut n)).mul (hg n)
  have hforward_bound : ∀ᵐ t ∂volume.restrict (Ioc a x), ∀ n,
      ‖heatModeForwardIntegrand (μ n) b x (g n) t‖ ≤ c n * (Real.exp 1 * W t) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht n
    have ht₀ := ha.trans ht.1.le
    have hmult :
        |Real.exp (-μ n * (x - t)) * (1 - spectralCutoff ((b + t) * μ n))| ≤ Real.exp 1 := by
      simpa using abs_exp_mul_one_sub_spectralCutoff_le 0 (hμ n) hb ht₀ ht.2
    rw [Real.norm_eq_abs, heatModeForwardIntegrand, abs_mul]
    calc
      _ ≤ Real.exp 1 * (c n * W t) :=
        mul_le_mul hmult (by rw [hW_eq ht₀]; exact hdecay n t ht.1.le)
          (abs_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [mul_left_comm]
  have hbackward_bound : ∀ᵐ t ∂volume.restrict (Ioi x), ∀ n,
      ‖heatModeBackwardIntegrand (μ n) b x (g n) t‖ ≤ c n * (Real.exp 2 * W t) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht n
    have hat := hax.trans ht.le
    have hmult := abs_exp_mul_spectralCutoff_le (hμ n) hb (ha.trans hax) ht.le
    rw [Real.norm_eq_abs, heatModeBackwardIntegrand, abs_mul]
    calc
      _ ≤ Real.exp 2 * (c n * W t) :=
        mul_le_mul hmult (by rw [hW_eq (ha.trans hat)]; exact hdecay n t hat)
          (abs_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [mul_left_comm]
  obtain ⟨hfi, hf_sum, hf⟩ := integrate_dominated_series hcs
    ((hW.mono_set (show Ioc a x ⊆ Ioi a from fun _ ht => ht.1)).const_mul (Real.exp 1))
    hforward_cont hforward_bound
  obtain ⟨hbi, hb_sum, hback⟩ := integrate_dominated_series hcs
    ((hW.mono_set (Ioi_subset_Ioi hax)).const_mul (Real.exp 2))
    hbackward_cont hbackward_bound
  refine ⟨fun n => ⟨hfi n, hbi n⟩, hf_sum, hb_sum, ?_⟩
  convert hf.sub hback using 1
  funext n
  simpa only [intervalIntegral.integral_of_le hax, heatModeForwardIntegrand,
    heatModeBackwardIntegrand] using heat_mode_inverse_eq_forward_sub_backward (hg n) (hg_int n) hax

theorem heat_mode_inverse_tsum_eq_integral_tsum
    {μ c : ℕ → ℝ} {g : ℕ → ℝ → ℝ} {b a x : ℝ}
    (hμ : ∀ n, 0 ≤ μ n) (hg : ∀ n, Continuous (g n))
    (ha : 0 ≤ a) (hb : 1 ≤ b) (hax : a ≤ x)
    (hcs : Summable c)
    (hdecay : ∀ n t, a ≤ t → |g n t| ≤ c n * ((1 + t / b) ^ 2)⁻¹) :
    (∑' n, heatModeInverse (μ n) b a (g n) x) =
      (∫ t in Ioc a x, ∑' n, heatModeForwardIntegrand (μ n) b x (g n) t) -
      ∫ t in Ioi x, ∑' n, heatModeBackwardIntegrand (μ n) b x (g n) t :=
  (hasSum_heat_mode_inverse_integral_tsum hμ hg ha hb hax hcs hdecay).2.2.2.tsum_eq

end NLW
