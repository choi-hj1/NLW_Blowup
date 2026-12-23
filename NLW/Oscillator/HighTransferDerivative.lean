module

public import NLW.Oscillator.PulseHighTransfer
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import NLW.Oscillator.ComplexTransferJet
import NLW.Oscillator.HighGeneratorDerivative
import NLW.Oscillator.HighScatter
import NLW.Oscillator.IntegralGrowth
import Mathlib.Tactic.Ring

/-!
# High-frequency derivative of the complex Hill transfer

The integrated generator controls the incoming wave. Its frequency derivative
has zero initial data, and the first absolute moment of the potential controls
its forcing. The resulting bound applies to the actual truncated oscillator pulse.
-/

public section

open MeasureTheory Set

namespace NLW

/-- Bounds on the zeroth and weighted first absolute moments on an ordered interval
control the sum of the norms of the two frequency derivatives of its Hill transfer. -/
theorem norm_deriv_hillTransferA_add_norm_deriv_hillTransferB_le
    {W : ℝ → ℝ} (hW : Continuous W) {u a b M₀ M₁ : ℝ} (hu : 1 ≤ u) (hab : a ≤ b)
    (h₀ : (∫ t in a..b, |W t|) ≤ M₀)
    (h₁ : (∫ t in a..b, (1 + |t|) * |W t|) ≤ M₁) :
    ‖deriv (fun v => transferA v (hillTransfer v hW a b)) u‖ +
        ‖deriv (fun v => transferB v (hillTransfer v hW a b)) u‖ ≤
      (2 * Real.exp M₀ ^ 2 * M₁) / u := by
  have hu₀ : 0 < u := zero_lt_one.trans_le hu
  let L := freeCoeffGenerator W u
  let D := freeCoeffGeneratorDu W u
  let Y := hillComplexCoeffs u hW a
  let Z := hillComplexCoeffsDu u hW a
  have hL : ContinuousOn L (Icc a b) := continuousOn_freeCoeffGenerator hW.continuousOn u
  have hD : Continuous (fun t => D t) := by
    simpa only [D, (hasDerivAt_freeCoeffGenerator W hu₀.ne' _).deriv] using
      continuous_deriv_freeCoeffGenerator hW hu₀
  have hY' (t : ℝ) : HasDerivAt Y (L t (Y t)) t :=
    hasDerivAt_hillComplexCoeffs hW hu₀.ne'
  have hZ' (t : ℝ) : HasDerivAt Z (L t (Z t) + D t (Y t)) t :=
    hasDerivAt_hillComplexCoeffsDu_time hW hu₀
  have hY : Continuous Y := continuous_iff_continuousAt.mpr fun t => (hY' t).continuousAt
  have hZ : Continuous Z := continuous_iff_continuousAt.mpr fun t => (hZ' t).continuousAt
  have hYa : ‖Y a‖ = 1 := by
    change ‖hillComplexCoeffs u hW a a‖ = 1
    rw [hill_complex_coeffs_initial hW hu₀.ne', Prod.norm_def, norm_one, norm_zero,
      max_eq_left zero_le_one]
  have hLa : (∫ t in a..b, ‖L t‖) ≤ M₀ := by
    calc
      _ ≤ ∫ t in a..b, |W t| := by
        apply intervalIntegral.integral_mono_on hab
          (hL.norm.intervalIntegrable_of_Icc hab) (hW.abs.intervalIntegrable a b)
        intro t _
        exact (norm_freeCoeffGenerator_le W hu₀ t).trans (div_le_self (abs_nonneg _) hu)
      _ ≤ M₀ := h₀
  have hYbound (t : ℝ) (ht : t ∈ Icc a b) : ‖Y t‖ ≤ Real.exp M₀ := by
    have h := norm_le_mul_exp_integral_of_hasDerivAt_linear
      (g := fun _ => 0) hY.continuousOn hL continuousOn_const
      (fun s _ => by rw [add_zero]; exact hY' s) t ht
    simp only [hYa, norm_zero, intervalIntegral.integral_zero, add_zero, one_mul] at h
    apply h.trans (Real.exp_le_exp.mpr ?_)
    exact (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (ae_of_all _ fun s => norm_nonneg (L s)) (hL.norm.intervalIntegrable_of_Icc hab)).trans hLa
  have hDa : (∫ t in a..b, ‖D t‖) ≤ M₁ / u := by
    have h := (intervalIntegral_norm_deriv_freeCoeffGenerator_le hW hu hab).2
    simp_rw [(hasDerivAt_freeCoeffGenerator W hu₀.ne' _).deriv] at h
    exact h.trans (div_le_div_of_nonneg_right h₁ hu₀.le)
  have hg : Continuous (fun t => D t (Y t)) := hD.clm_apply hY
  have hforcing : (∫ t in a..b, ‖D t (Y t)‖) ≤ Real.exp M₀ * (M₁ / u) := by
    calc
      _ ≤ ∫ t in a..b, Real.exp M₀ * ‖D t‖ := by
        apply intervalIntegral.integral_mono_on hab (hg.norm.intervalIntegrable a b)
          ((continuous_const.mul hD.norm).intervalIntegrable a b)
        intro t ht
        change ‖D t (Y t)‖ ≤ Real.exp M₀ * ‖D t‖
        rw [mul_comm (Real.exp M₀)]
        exact ((D t).le_opNorm (Y t)).trans
          (mul_le_mul_of_nonneg_left (hYbound t ht) (norm_nonneg (D t)))
      _ = Real.exp M₀ * (∫ t in a..b, ‖D t‖) := intervalIntegral.integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hDa (Real.exp_pos _).le
  have hvariation := norm_le_mul_exp_integral_of_hasDerivAt_linear
    hZ.continuousOn hL hg.continuousOn (fun t _ => hZ' t) b ⟨hab, le_rfl⟩
  have hZa : Z a = 0 := hill_complex_coeffs_du_initial hW hu₀
  rw [hZa, norm_zero, zero_add] at hvariation
  have hZbound : ‖Z b‖ ≤ (Real.exp M₀ * (M₁ / u)) * Real.exp M₀ :=
    hvariation.trans (mul_le_mul hforcing (Real.exp_le_exp.mpr hLa) (Real.exp_pos _).le
      ((intervalIntegral.integral_nonneg_of_forall hab fun t => norm_nonneg (D t (Y t))).trans
        hforcing))
  rw [(hasDerivAt_hillTransferA_freq hW hu₀).deriv,
    (hasDerivAt_hillTransferB_freq hW hu₀).deriv]
  change ‖(Z b).1‖ + ‖(Z b).2‖ ≤ _
  calc
    _ ≤ ‖Z b‖ + ‖Z b‖ := add_le_add (norm_fst_le _) (norm_snd_le _)
    _ ≤ 2 * ((Real.exp M₀ * (M₁ / u)) * Real.exp M₀) := by
      rw [two_mul]
      exact add_le_add hZbound hZbound
    _ = _ := by ring

/-- For a continuous real potential with integrable zeroth and weighted first
absolute moments, the same bound holds on every ordered interval using the
moments on the whole real line. -/
theorem norm_deriv_hillTransferA_add_norm_deriv_hillTransferB_le_of_integrable
    {W : ℝ → ℝ} (hW : Continuous W) {u a b : ℝ} (hu : 1 ≤ u) (hab : a ≤ b)
    (h₀ : Integrable (fun t => |W t|))
    (h₁ : Integrable (fun t => (1 + |t|) * |W t|)) :
    ‖deriv (fun v => transferA v (hillTransfer v hW a b)) u‖ +
        ‖deriv (fun v => transferB v (hillTransfer v hW a b)) u‖ ≤
      (2 * Real.exp (∫ t, |W t|) ^ 2 * (∫ t, (1 + |t|) * |W t|)) / u := by
  apply norm_deriv_hillTransferA_add_norm_deriv_hillTransferB_le hW hu hab
  · rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_le_integral h₀ (ae_of_all _ fun t => abs_nonneg (W t))
  · rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_le_integral h₁ (ae_of_all _ fun t =>
      mul_nonneg (add_nonneg zero_le_one (abs_nonneg t)) (abs_nonneg (W t)))

/-- For the actual truncated pulse transfer, the sum of the norms of the
transmission and reflection derivatives is at most C / u for u ≥ 1.
The same positive constant works for every normalized oscillator of odd degree
at least three. -/
theorem exists_norm_deriv_pulseHillTransferA_add_norm_deriv_pulseHillTransferB_le :
    ∃ C > (0 : ℝ), ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
      (hp : Odd p) (hp₃ : 3 ≤ p) (hη : 0 < η),
      (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1)) →
      (hP : ∀ t, HasDerivAt P (v t) t) → (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t) →
      (hP₀ : 0 < P 0) → (hv₀ : v 0 = 0) →
      (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi)) →
      ∀ {u : ℝ}, 1 ≤ u →
        let hp₁ : 1 < p := (by decide : 1 < 3).trans_le hp₃
        let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
        let hends := oscillator_zero_at_quarter_period_endpoints
          hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
        ‖deriv (fun w => transferA w (pulseHillTransfer w hp₁ hη hPc hends.1 hends.2)) u‖ +
            ‖deriv (fun w => transferB w (pulseHillTransfer w hp₁ hη hPc hends.1 hends.2)) u‖ ≤
          C / u := by
  obtain ⟨M₀, _, hmoment₀⟩ := exists_integral_weighted_abs_truncatedScaledPotential_le 0
  obtain ⟨M₁, hM₁, hmoment₁⟩ := exists_integral_weighted_abs_truncatedScaledPotential_le 1
  refine ⟨2 * Real.exp M₀ ^ 2 * M₁, mul_pos (mul_pos zero_lt_two
    (pow_pos (Real.exp_pos _) _)) hM₁, ?_⟩
  intro p P v η hp hp₃ hη hscale hP hv hP₀ hv₀ hleast u hu
  let W := truncatedScaledPotential p P η
  have hab : -(Real.pi * η / 2) ≤ Real.pi * η / 2 :=
    neg_le_self (div_nonneg (mul_nonneg Real.pi_pos.le hη.le) zero_le_two)
  obtain ⟨hi₀, hb₀, _⟩ := hmoment₀ hp hp₃ hη hscale hP hv hP₀ hv₀ hleast
  obtain ⟨hi₁, hb₁, _⟩ := hmoment₁ hp hp₃ hη hscale hP hv hP₀ hv₀ hleast
  simp only [pow_zero, one_mul] at hi₀ hb₀
  simp only [pow_one] at hi₁ hb₁
  dsimp only
  unfold pulseHillTransfer
  apply norm_deriv_hillTransferA_add_norm_deriv_hillTransferB_le _ hu hab
  · rw [intervalIntegral.integral_of_le hab]
    exact (setIntegral_le_integral hi₀ (ae_of_all _ fun t => abs_nonneg (W t))).trans hb₀
  · rw [intervalIntegral.integral_of_le hab]
    exact (setIntegral_le_integral hi₁ (ae_of_all _ fun t =>
      mul_nonneg (add_nonneg zero_le_one (abs_nonneg t)) (abs_nonneg (W t)))).trans hb₁

end NLW
