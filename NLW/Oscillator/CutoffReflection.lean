module

public import NLW.Oscillator.CutoffComparison
public import NLW.Oscillator.CutoffWronskian
public import NLW.Oscillator.RationalComparison

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reflection for cutoff potentials near the rational potential -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace NLW

private theorem cutoff_indicator_eq {V : ℝ → ℂ} {R : ℝ}
    (hzero : ∀ t ∉ Icc (-R) R, V t = 0) :
    (Icc (-R) R).indicator V = V := by
  funext t
  by_cases ht : t ∈ Icc (-R) R
  · exact indicator_of_mem ht V
  · rw [indicator_of_notMem ht, hzero t ht]

private theorem integral_norm_le_of_rational_error {P : ℝ → ℂ} (hP : Integrable P) :
    (∫ t, ‖P t‖) ≤ (∫ t, ‖P t - rationalPotential t‖) + 2 * Real.pi := by
  rw [← integral_norm_rationalPotential]
  change _ ≤ (∫ t, ‖(P - rationalPotential) t‖) + ∫ t, ‖rationalPotential t‖
  rw [← integral_add (hP.sub integrable_rationalPotential).norm
    integrable_rationalPotential.norm]
  exact integral_mono hP.norm
    ((hP.sub integrable_rationalPotential).norm.add integrable_rationalPotential.norm)
    (fun t => by simpa only [Pi.sub_apply, sub_add_cancel] using
      norm_add_le (P t - rationalPotential t) (rationalPotential t))

private theorem hasDerivAt_rational_velocity (t : ℝ) :
    HasDerivAt (deriv rationalMode) (-((1 + rationalPotential t) * rationalMode t)) t := by
  simpa only [neg_mul] using hasDerivAt_deriv_rationalMode t

/-- A continuous potential on the cutoff interval, extended by zero off it, has
a global incoming-normalized solution. Its position and velocity are uniformly
close to the rational mode with error controlled by the integral discrepancy. -/
theorem exists_cutoff_oscillator_solution_with_rational_comparison
    {V : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R) (hV : ContinuousOn V (Icc (-R) R))
    (hzero : ∀ t ∉ Icc (-R) R, V t = 0) :
    ∃ (g dg : ℝ → ℂ) (A B : ℂ),
      Continuous dg ∧
      (∀ t, HasDerivAt g (dg t) t) ∧
      (∀ t ∈ Ioo (-R) R, HasDerivAt dg (-((1 + V t) * g t)) t) ∧
      (∀ t, t < -R ∨ R < t → HasDerivAt dg (-g t) t) ∧
      (∀ t ≤ -R, freeCoeffPair 1 g dg t = (1, 0)) ∧
      (∀ t ≥ R, freeCoeffPair 1 g dg t = (A, B)) ∧
      (∀ t, ‖(g t, dg t) - (rationalMode t, deriv rationalMode t)‖ ≤
        2 * (Real.exp ((∫ x, ‖V x‖) + 2 * Real.pi) * (∫ x, ‖V x - rationalPotential x‖))) := by
  obtain ⟨g, dg, ⟨A, B⟩, hdgc, hg, hmid, htail, hgl, hgr⟩ :=
    exists_cutoff_oscillator_solution (neg_le_self hR) hV (1, 0)
  refine ⟨g, dg, A, B, hdgc, hg, hmid, htail, hgl, hgr, fun t => ?_⟩
  rw [← integral_norm_rationalPotential]
  exact norm_phase_sub_le_of_cutoff_potential (neg_le_self hR) hV hzero
    continuous_rationalPotential integrable_rationalPotential hdgc hg hmid htail
    hasDerivAt_rationalMode hasDerivAt_rational_velocity hgl
    tendsto_freeCoeffPair_rationalMode_atBot t

/-- The forward Wronskian identity in terms of the constant free amplitudes of a
cutoff solution and the asymptotic free amplitudes of a reflectionless solution. -/
theorem integral_sub_potential_mul_eq_cutoff_reflection
    {V W g dg f df : ℝ → ℂ} {R : ℝ} {A B τ : ℂ}
    (hR : 0 ≤ R) (hV : ContinuousOn V (Icc (-R) R))
    (hzero : ∀ t ∉ Icc (-R) R, V t = 0) (hW : Integrable W)
    (hdgc : Continuous dg)
    (hg : ∀ t, HasDerivAt g (dg t) t)
    (hmid : ∀ t ∈ Ioo (-R) R, HasDerivAt dg (-((1 + V t) * g t)) t)
    (htail : ∀ t, t < -R ∨ R < t → HasDerivAt dg (-g t) t)
    (hf : ∀ t, HasDerivAt f (df t) t)
    (hdf : ∀ t, HasDerivAt df (-((1 + W t) * f t)) t)
    (hgl : ∀ t ≤ -R, freeCoeffPair 1 g dg t = (1, 0))
    (hgr : ∀ t ≥ R, freeCoeffPair 1 g dg t = (A, B))
    (hfl : Tendsto (freeCoeffPair 1 f df) atBot (𝓝 (1, 0)))
    (hfr : Tendsto (freeCoeffPair 1 f df) atTop (𝓝 (τ, 0))) :
    (∫ t, (V t - W t) * g t * f t) = 2 * Complex.I * B * τ := by
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hl : Tendsto (freeCoeffPair 1 g dg) atBot (𝓝 (1, 0)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_le_atBot (-R)] with t ht
      exact (hgl t ht).symm)
  have hr : Tendsto (freeCoeffPair 1 g dg) atTop (𝓝 (A, B)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop R] with t ht
      exact (hgr t ht).symm)
  have hdg (t : ℝ) (hl : t ≠ -R) (hr : t ≠ R) :
      HasDerivAt dg (-((1 + (Icc (-R) R).indicator V t) * g t)) t := by
    by_cases ht : t ∈ Icc (-R) R
    · rw [indicator_of_mem ht]
      exact hmid t ⟨lt_of_le_of_ne ht.1 hl.symm, lt_of_le_of_ne ht.2 hr⟩
    · rw [indicator_of_notMem ht, add_zero, one_mul]
      exact htail t (by simpa only [mem_Icc, not_and_or, not_le] using ht)
  simpa only [cutoff_indicator_eq hzero] using
    integral_shifted_cutoff_sub_potential_mul_eq_forward_reflection
      hR hV hW hgc hdgc (fun t _ _ => hg t) hdg hf hdf hl hfl hr hfr

/-- A single positive error tolerance works for all radii and all positive
scales. If the cutoff potential, the reflectionless comparison potential, and
their scaled difference meet the three stated integral bounds, the normalized
cutoff trajectory has reflected modulus at least `(π / exp 2) * s`. Its phase
also obeys the full uniform comparison with the rational mode. -/
theorem exists_cutoff_oscillator_solution_with_rational_reflection :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {V W f df : ℝ → ℂ} {R s : ℝ} {τ : ℂ},
        0 ≤ R → 0 < s →
        ContinuousOn V (Icc (-R) R) → (∀ t ∉ Icc (-R) R, V t = 0) →
        Continuous W → Integrable W →
        (∀ t, HasDerivAt f (df t) t) →
        (∀ t, HasDerivAt df (-((1 + W t) * f t)) t) →
        Tendsto (freeCoeffPair 1 f df) atBot (𝓝 (1, 0)) →
        Tendsto (freeCoeffPair 1 f df) atTop (𝓝 (τ, 0)) → ‖τ‖ = 1 →
        (∫ t, ‖W t - rationalPotential t‖) ≤ ε →
        (∫ t, ‖V t - rationalPotential t‖) ≤ ε →
        (∫ t, ‖(V t - W t) / (s : ℂ) - 3 * rationalPotential t‖) ≤ ε →
        ∃ (g dg : ℝ → ℂ) (A B : ℂ),
          Continuous dg ∧
          (∀ t, HasDerivAt g (dg t) t) ∧
          (∀ t ∈ Ioo (-R) R, HasDerivAt dg (-((1 + V t) * g t)) t) ∧
          (∀ t, t < -R ∨ R < t → HasDerivAt dg (-g t) t) ∧
          (∀ t ≤ -R, freeCoeffPair 1 g dg t = (1, 0)) ∧
          (∀ t ≥ R, freeCoeffPair 1 g dg t = (A, B)) ∧
          (∀ t, ‖(g t, dg t) - (rationalMode t, deriv rationalMode t)‖ ≤
            2 * (Real.exp ((∫ x, ‖V x‖) + 2 * Real.pi) *
              (∫ x, ‖V x - rationalPotential x‖))) ∧
          (Real.pi / Real.exp 2) * s ≤ ‖B‖ := by
  let K : ℝ := 2 * Real.exp (4 * Real.pi + 1)
  let M : ℝ := 1 + K
  let ε : ℝ := min 1 ((4 * Real.pi / Real.exp 2) / (M ^ 2 + 12 * Real.pi * M * K))
  have hK : 0 < K := by dsimp [K]; positivity
  have hM : 1 ≤ M := le_add_of_nonneg_right hK.le
  have hden : 0 < M ^ 2 + 12 * Real.pi * M * K := by positivity
  have hε : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hbudget : ε * (M ^ 2 + 12 * Real.pi * M * K) ≤ 4 * Real.pi / Real.exp 2 :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  refine ⟨ε, hε, ?_⟩
  intro V W f df R s τ hR hs hV hzero hW hiW hf hdf hfl hfr hτ heW heV heD
  have hiV : Integrable V := by
    rw [← cutoff_indicator_eq hzero]
    exact hV.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hnV : (∫ t, ‖V t‖) ≤ 2 * Real.pi + 1 :=
    (integral_norm_le_of_rational_error hiV).trans (by linarith only [heV, hε₁])
  have hnW : (∫ t, ‖W t‖) ≤ 2 * Real.pi + 1 :=
    (integral_norm_le_of_rational_error hiW).trans (by linarith only [heW, hε₁])
  obtain ⟨g, dg, A, B, hdgc, hg, hmid, htail, hgl, hgr, hphase⟩ :=
    exists_cutoff_oscillator_solution_with_rational_comparison hR hV hzero
  have hclose {P : ℝ → ℂ} (hnP : (∫ x, ‖P x‖) ≤ 2 * Real.pi + 1)
      (heP : (∫ x, ‖P x - rationalPotential x‖) ≤ ε) :
      2 * (Real.exp ((∫ x, ‖P x‖) + 2 * Real.pi) * (∫ x, ‖P x - rationalPotential x‖)) ≤
        K * ε := by
    rw [show K * ε = 2 * (Real.exp (4 * Real.pi + 1) * ε) by dsimp [K]; ring]
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul (Real.exp_le_exp.mpr ?_) heP
        (integral_nonneg (fun _ => norm_nonneg _)) (Real.exp_pos _).le) zero_le_two
    linarith only [hnP]
  have hgδ (t : ℝ) : ‖g t - rationalMode t‖ ≤ K * ε :=
    (norm_fst_le ((g t, dg t) - (rationalMode t, deriv rationalMode t))).trans
      ((hphase t).trans (hclose hnV heV))
  have hfδ (t : ℝ) : ‖f t - rationalMode t‖ ≤ K * ε := by
    have h := norm_position_sub_le_of_complex_potentials_tendsto_atBot
      hW continuous_rationalPotential hiW integrable_rationalPotential
      hf hdf hasDerivAt_rationalMode hasDerivAt_rational_velocity
      hfl tendsto_freeCoeffPair_rationalMode_atBot t
    rw [integral_norm_rationalPotential] at h
    exact h.trans (hclose hnW heW)
  have hmode {z : ℂ} {t : ℝ} (hz : ‖z - rationalMode t‖ ≤ K * ε) : ‖z‖ ≤ M := by
    have h := norm_add_le (z - rationalMode t) (rationalMode t)
    rw [sub_add_cancel] at h
    have hδε : K * ε ≤ K := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hε₁ hK.le
    dsimp only [M]
    linarith only [h, hz, hδε, norm_rationalMode_le_one t]
  have hi := integral_sub_potential_mul_eq_cutoff_reflection hR hV hzero hiW hdgc
    hg hmid htail hf hdf hgl hgr hfl hfr
  have hB : 2 * Complex.I * τ * B = ∫ t, (V t - W t) * g t * f t := by
    rw [hi]
    ring
  have herr : M ^ 2 * (∫ t, ‖(V t - W t) / (s : ℂ) - 3 * rationalPotential t‖) +
      12 * Real.pi * M * (K * ε) ≤ 4 * Real.pi / Real.exp 2 := by
    calc
      _ ≤ M ^ 2 * ε + 12 * Real.pi * M * (K * ε) :=
        add_le_add (mul_le_mul_of_nonneg_left heD (sq_nonneg M)) le_rfl
      _ = ε * (M ^ 2 + 12 * Real.pi * M * K) := by ring
      _ ≤ _ := hbudget
  have hτ₂ : ‖τ‖ ≤ 2 := hτ.le.trans one_le_two
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hreflect := norm_reflection_ge_of_rational_comparison hs hiV hiW hfc hgc hM
    (fun t => hmode (hfδ t)) (fun t => hmode (hgδ t)) hfδ hgδ hτ₂ hB herr
  exact ⟨g, dg, A, B, hdgc, hg, hmid, htail, hgl, hgr, hphase, hreflect.2⟩

end NLW
