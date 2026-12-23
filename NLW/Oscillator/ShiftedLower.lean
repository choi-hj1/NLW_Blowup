module

public import NLW.Oscillator.CutoffReflection
public import NLW.Oscillator.ShiftedLimit

import NLW.Oscillator.ReflectionThreshold

/-! # A uniform lower bound for reflection on the shifted line -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace NLW

/-- The two shifted-line comparison estimates imply a uniform lower bound for
reflection. The large-frequency and small-perturbation thresholds depend only on
the comparison constant. The solution has exact free phases on both tails, and
its velocity is the global first derivative, including at the cutoff endpoints. -/
theorem exists_cutoff_oscillator_solution_with_shifted_reflection {C : ℝ} (hC : 0 < C) :
    ∃ u₁ s₀ : ℝ, 1 ≤ u₁ ∧ 0 < s₀ ∧
      ∀ {s u R : ℝ} {V : ℝ → ℂ}, 0 < s → s ≤ s₀ → u₁ ≤ u → 0 ≤ R →
        ContinuousOn V (Icc (-R) R) → (∀ t ∉ Icc (-R) R, V t = 0) →
        (∫ t, ‖shiftedReflectionlessPotential u t - rationalPotential t‖) ≤ C / u →
        (∫ t, ‖(V t - shiftedReflectionlessPotential u t) / (s : ℂ) -
              3 * rationalPotential t‖) ≤ C * (s + 1 / u) →
        ∃ (g dg : ℝ → ℂ) (A B : ℂ),
          Continuous dg ∧
          (∀ t, HasDerivAt g (dg t) t) ∧
          deriv g = dg ∧
          (∀ t ∈ Ioo (-R) R, HasDerivAt dg (-((1 + V t) * g t)) t) ∧
          (∀ t, t < -R ∨ R < t → HasDerivAt dg (-g t) t) ∧
          (∀ t ≤ -R, freeCoeffPair 1 g dg t = (1, 0)) ∧
          (∀ t ≥ R, freeCoeffPair 1 g dg t = (A, B)) ∧
          Tendsto (freeCoeffPair 1 g dg) atBot (𝓝 (1, 0)) ∧
          Tendsto (freeCoeffPair 1 g dg) atTop (𝓝 (A, B)) ∧
          (∀ t ≤ -R, (g t, dg t) = cutoffFreeWave (1, 0) t) ∧
          (∀ t ≥ R, (g t, dg t) = cutoffFreeWave (A, B) t) ∧
          (∀ t, ‖(g t, dg t) - (rationalMode t, deriv rationalMode t)‖ ≤
            2 * (Real.exp ((∫ x, ‖V x‖) + 2 * Real.pi) *
              (∫ x, ‖V x - rationalPotential x‖))) ∧
          (∫ t, (V t - shiftedReflectionlessPotential u t) * g t *
            shiftedReflectionlessMode u t) =
            2 * Complex.I * B * (((u : ℂ) * Complex.I - 1) / ((u : ℂ) * Complex.I + 1)) ∧
          Real.pi * s / Real.exp 2 ≤ ‖B‖ := by
  obtain ⟨ε, hε, hreflect⟩ := exists_cutoff_oscillator_solution_with_rational_reflection
  obtain ⟨u₁, s₀, hu₁, hs₀, hthreshold⟩ := exists_rational_reflection_thresholds hC hε
  refine ⟨u₁, s₀, hu₁, hs₀, ?_⟩
  intro s u R V hs hsmall hlarge hR hV hzero hWerr hscaled
  have hu : 1 ≤ u := hu₁.trans hlarge
  have hW := continuous_shiftedReflectionlessPotential hu
  have hiW := integrable_shiftedReflectionlessPotential hu
  have hiV : Integrable V := by
    have heq : (Icc (-R) R).indicator V = V := by
      funext t
      by_cases ht : t ∈ Icc (-R) R
      · exact indicator_of_mem ht V
      · rw [indicator_of_notMem ht, hzero t ht]
    rw [← heq]
    exact hV.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hiScaled : Integrable (fun t =>
      (V t - shiftedReflectionlessPotential u t) / (s : ℂ) - 3 * rationalPotential t) :=
    ((hiV.sub hiW).div_const (s : ℂ)).sub (integrable_rationalPotential.const_mul 3)
  have hWerr' : (∫⁻ t, ‖shiftedReflectionlessPotential u t - rationalPotential t‖ₑ) ≤
      ENNReal.ofReal (C / u) := by
    calc
      _ = ENNReal.ofReal (∫ t, ‖shiftedReflectionlessPotential u t - rationalPotential t‖) := by
        simpa only [Pi.sub_apply] using
          (ofReal_integral_norm_eq_lintegral_eNorm (hiW.sub integrable_rationalPotential)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hWerr
  have hscaled' : (∫⁻ t, ‖(V t - shiftedReflectionlessPotential u t) / (s : ℂ) -
        3 * rationalPotential t‖ₑ) ≤ ENNReal.ofReal (C * (1 / u + s)) := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hiScaled, add_comm (1 / u) s]
    exact ENNReal.ofReal_le_ofReal hscaled
  obtain ⟨_, _, hWe, hDe, hVe, _, _⟩ :=
    hthreshold hlarge hs hsmall hiV.aestronglyMeasurable hW.aestronglyMeasurable hWerr' hscaled'
  have hf (t : ℝ) :
      HasDerivAt (shiftedReflectionlessMode u) (deriv (shiftedReflectionlessMode u) t) t := by
    have h := hasDerivAt_shiftedReflectionlessMode hu t
    rw [h.deriv]
    exact h
  have hdf (t : ℝ) :
      HasDerivAt (deriv (shiftedReflectionlessMode u))
        (-((1 + shiftedReflectionlessPotential u t) * shiftedReflectionlessMode u t)) t := by
    simpa only [neg_mul] using hasDerivAt_deriv_shiftedReflectionlessMode hu t
  have hfl := tendsto_freeCoeffPair_shiftedReflectionlessMode_atBot hu
  have hfr := tendsto_freeCoeffPair_shiftedReflectionlessMode_atTop hu
  obtain ⟨g, dg, A, B, hdgc, hg, hmid, htail, hgl, hgr, hphase, hB⟩ :=
    hreflect hR hs hV hzero hW hiW hf hdf hfl hfr
      (norm_shiftedReflectionlessMode_transmission u) hWe hVe hDe
  have hbot : Tendsto (freeCoeffPair 1 g dg) atBot (𝓝 (1, 0)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_le_atBot (-R)] with t ht
      exact (hgl t ht).symm)
  have htop : Tendsto (freeCoeffPair 1 g dg) atTop (𝓝 (A, B)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop R] with t ht
      exact (hgr t ht).symm)
  have hfree (t : ℝ) : cutoffFreeWave (freeCoeffPair 1 g dg t) t = (g t, dg t) :=
    cutoff_free_wave_reconstruct g dg t
  refine ⟨g, dg, A, B, hdgc, hg, funext fun t => (hg t).deriv, hmid, htail, hgl, hgr,
    hbot, htop, ?_, ?_, hphase, ?_, ?_⟩
  · intro t ht
    rw [← hfree t, hgl t ht]
  · intro t ht
    rw [← hfree t, hgr t ht]
  · exact integral_sub_potential_mul_eq_cutoff_reflection hR hV hzero hiW hdgc
      hg hmid htail hf hdf hgl hgr hfl hfr
  · simpa only [div_mul_eq_mul_div] using hB

end NLW
