module

public import NLW.Oscillator.PulseUniform
public import NLW.Oscillator.TransferJet

import Mathlib.Tactic.Positivity

/-!
# Integrated generator bounds for a single pulse

The absolute moments of the actual potentials control the regular generator
and all its frequency derivatives up to a fixed order, uniformly on time intervals.
-/

public section

open MeasureTheory Set

namespace NLW

private theorem integrable_and_interval_bound_of_domination {f g : ℝ → ℝ} {M : ℝ}
    (hf : Continuous f) (hf₀ : ∀ t, 0 ≤ f t) (hg : Integrable g)
    (hfg : ∀ t, f t ≤ g t) (hM : (∫ t, g t) ≤ M) :
    Integrable f ∧ ∀ a b : ℝ, |(∫ t in a..b, f t)| ≤ M := by
  have hfi : Integrable f := hg.mono' hf.aestronglyMeasurable <|
    ae_of_all _ fun t => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hf₀ t)] using hfg t
  refine ⟨hfi, fun a b => ?_⟩
  rw [intervalIntegral.abs_integral_eq_abs_integral_uIoc,
    abs_of_nonneg (integral_nonneg hf₀)]
  exact (setIntegral_mono_on hfi.integrableOn hg.integrableOn measurableSet_uIoc
    (fun t _ => hfg t)).trans
    ((setIntegral_le_integral hg (ae_of_all _ fun t => (hf₀ t).trans (hfg t))).trans hM)

private theorem pulse_moment_and_generator_jet_bounds {k : ℕ} {W : ℝ → ℝ} {M : ℝ}
    (hW : Continuous W)
    (hI : Integrable (fun t : ℝ => (1 + |t|) ^ (k + 2) * |W t|))
    (hM : (∫ t : ℝ, (1 + |t|) ^ (k + 2) * |W t|) ≤ M) :
    (∀ j ≤ k + 2,
      Integrable (fun t : ℝ => (1 + |t|) ^ j * |W t|) ∧
      ∀ a b : ℝ, |(∫ t in a..b, (1 + |t|) ^ j * |W t|)| ≤ M) ∧
    (∀ j ≤ k, ∀ u : ℝ,
      Integrable (fun t : ℝ => ‖realTransferGeneratorJet j u t (W t)‖) ∧
      ∀ a b : ℝ, |(∫ t in a..b, ‖realTransferGeneratorJet j u t (W t)‖)| ≤
        (2 * 2 ^ k) * M) := by
  have weight_le (t : ℝ) {j : ℕ} (hj : j ≤ k + 2) :
      (1 + |t|) ^ j * |W t| ≤ (1 + |t|) ^ (k + 2) * |W t| :=
    mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg t)) hj) (abs_nonneg _)
  constructor
  · intro j hj
    refine integrable_and_interval_bound_of_domination ?_ (fun _ => by positivity)
      hI (fun t => weight_le t hj) hM
    fun_prop
  · intro j hj u
    have hjoint : Continuous (fun t : ℝ => ((u, t), W t)) :=
      (continuous_const.prodMk continuous_id).prodMk hW
    refine integrable_and_interval_bound_of_domination
      ((continuous_realTransferGeneratorJet j).comp hjoint).norm
      (fun _ => norm_nonneg _) (hI.const_mul (2 * 2 ^ k)) (fun t => ?_) ?_
    · calc
        _ ≤ (2 * 2 ^ j) * ((1 + |t|) ^ (j + 2) * |W t|) := by
          simpa only [realTransferGeneratorJet, mul_assoc] using
            norm_iteratedDeriv_realTransferGenerator_le j u t (W t)
        _ ≤ _ := mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) zero_le_two)
          (weight_le t (Nat.add_le_add_right hj 2)) (by positivity) (by positivity)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hM (by positivity)

/-- One constant, depending only on the maximum jet order, controls the absolute
moments of the truncated and limiting pulses and the integrated operator norms of
their regular generator jets. The differences have the same bounds with the factor
`1 / (p + 1)`. All integrands are integrable on the whole line, and the interval
estimates hold in either orientation. The unweighted generator estimates are the
order-zero instances. -/
theorem exists_pulse_generator_jet_moment_bounds (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ},
      Odd p → 3 ≤ p → 0 < η →
      η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1) →
      (∀ t, HasDerivAt P (v t) t) → (∀ t, HasDerivAt v (-(P t ^ p)) t) →
      0 < P 0 → v 0 = 0 →
      IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi) →
      let W := truncatedScaledPotential p P η
      let W₀ := fun t : ℝ => 2 / Real.cosh t ^ 2
      (∀ j ≤ k + 2,
        Integrable (fun t : ℝ => (1 + |t|) ^ j * |W t|) ∧
        Integrable (fun t : ℝ => (1 + |t|) ^ j * |W₀ t|) ∧
        Integrable (fun t : ℝ => (1 + |t|) ^ j * |W t - W₀ t|) ∧
        ∀ a b : ℝ,
          |(∫ t in a..b, (1 + |t|) ^ j * |W t|)| ≤ C ∧
          |(∫ t in a..b, (1 + |t|) ^ j * |W₀ t|)| ≤ C ∧
          |(∫ t in a..b, (1 + |t|) ^ j * |W t - W₀ t|)| ≤ C / ((p : ℝ) + 1)) ∧
      (∀ j ≤ k, ∀ u : ℝ,
        Integrable (fun t : ℝ => ‖realTransferGeneratorJet j u t (W t)‖) ∧
        Integrable (fun t : ℝ => ‖realTransferGeneratorJet j u t (W₀ t)‖) ∧
        Integrable (fun t : ℝ =>
          ‖realTransferGeneratorJet j u t (W t) - realTransferGeneratorJet j u t (W₀ t)‖) ∧
        ∀ a b : ℝ,
          |(∫ t in a..b, ‖realTransferGeneratorJet j u t (W t)‖)| ≤ C ∧
          |(∫ t in a..b, ‖realTransferGeneratorJet j u t (W₀ t)‖)| ≤ C ∧
          |(∫ t in a..b,
            ‖realTransferGeneratorJet j u t (W t) - realTransferGeneratorJet j u t (W₀ t)‖)| ≤
              C / ((p : ℝ) + 1)) := by
  obtain ⟨A, hA, htruncated⟩ := exists_integral_weighted_abs_truncatedScaledPotential_le (k + 2)
  obtain ⟨B, hB, hlimit, hlimitBound, _⟩ := exists_integral_weighted_abs_limiting_pulse_le (k + 2)
  obtain ⟨D, hD, hdifference⟩ := exists_weighted_abs_pulse_difference_tail_and_interval_le (k + 2)
  let M := max A (max B D)
  let C : ℝ := (2 * 2 ^ k) * M
  have hAM : A ≤ M := le_max_left _ _
  have hBM : B ≤ M := (le_max_left B D).trans (le_max_right _ _)
  have hDM : D ≤ M := (le_max_right B D).trans (le_max_right _ _)
  have hM : 0 < M := hA.trans_le hAM
  have hcoef : (1 : ℝ) ≤ 2 * 2 ^ k :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  have hMC : M ≤ C := le_mul_of_one_le_left hM.le hcoef
  refine ⟨C, mul_pos (zero_lt_one.trans_le hcoef) hM, ?_⟩
  intro p P v η hp hp₃ hη hscale hP hv hP₀ hv₀ hleast
  dsimp only
  have hp₁ : 1 < p := (by decide : 1 < 3).trans_le hp₃
  have hW := continuous_truncatedScaledPotential hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  have hW₀ : Continuous (fun t : ℝ => 2 / Real.cosh t ^ 2) :=
    continuous_const.div (Real.continuous_cosh.pow 2)
      (fun t => pow_ne_zero 2 (Real.cosh_pos t).ne')
  obtain ⟨htruncated, htruncatedBound, _⟩ := htruncated hp hp₃ hη hscale hP hv hP₀ hv₀ hleast
  obtain ⟨hdifference, htail, _⟩ := hdifference hp hp₃ hη hscale hP hv hP₀ hv₀ hleast
  have hdenom : 0 < (p : ℝ) + 1 := by positivity
  have hdifferenceBound :
      (∫ t : ℝ, (1 + |t|) ^ (k + 2) *
        |truncatedScaledPotential p P η t - 2 / Real.cosh t ^ 2|) ≤ M / ((p : ℝ) + 1) := by
    have h := (htail 0 univ MeasurableSet.univ (fun t _ => abs_nonneg t)).2
    rw [setIntegral_univ, neg_zero, zero_div, Real.exp_zero, mul_one, pulseExponent,
      mul_one_div] at h
    exact h.trans (div_le_div_of_nonneg_right hDM hdenom.le)
  obtain ⟨hWmom, hWjet⟩ :=
    pulse_moment_and_generator_jet_bounds hW htruncated (htruncatedBound.trans hAM)
  obtain ⟨hW₀mom, hW₀jet⟩ :=
    pulse_moment_and_generator_jet_bounds hW₀ hlimit (hlimitBound.trans hBM)
  obtain ⟨hDiffMom, hDiffJet⟩ :=
    pulse_moment_and_generator_jet_bounds (hW.sub hW₀) hdifference hdifferenceBound
  constructor
  · intro j hj
    obtain ⟨h₁, h₁bound⟩ := hWmom j hj
    obtain ⟨h₂, h₂bound⟩ := hW₀mom j hj
    obtain ⟨h₃, h₃bound⟩ := hDiffMom j hj
    exact ⟨h₁, h₂, h₃, fun a b => ⟨(h₁bound a b).trans hMC, (h₂bound a b).trans hMC,
      (h₃bound a b).trans (div_le_div_of_nonneg_right hMC hdenom.le)⟩⟩
  · intro j hj u
    obtain ⟨h₁, h₁bound⟩ := hWjet j hj u
    obtain ⟨h₂, h₂bound⟩ := hW₀jet j hj u
    obtain ⟨h₃, h₃bound⟩ := hDiffJet j hj u
    simp only [realTransferGeneratorJet, iteratedDeriv_realTransferGenerator_sub]
    exact ⟨h₁, h₂, h₃, fun a b => ⟨h₁bound a b, h₂bound a b,
      by simpa only [C, realTransferGeneratorJet, Pi.sub_apply, ← mul_div_assoc] using h₃bound a b⟩⟩

end NLW
