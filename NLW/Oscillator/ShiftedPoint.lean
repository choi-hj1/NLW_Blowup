module

public import NLW.Oscillator.PeriodicAnalytic
public import NLW.Oscillator.ShiftedReflectionless
public import NLW.Oscillator.StripRescaling
public import NLW.Oscillator.StripWidth

import Mathlib.Tactic.Ring

/-! # Pointwise and measurable properties of the rescaled shifted potentials -/

public section

open MeasureTheory Set

namespace NLW

/-- A horizontal slice of a strip-analytic potential is continuous whenever
its height is strictly inside the strip. -/
theorem continuous_strip_slice {W : ℂ → ℂ} {K h : ℝ}
    (hW : AnalyticOnNhd ℂ W (horizontalStrip K)) (hh : |h| < K) :
    Continuous (fun t : ℝ => W ((t : ℂ) + (h : ℂ) * Complex.I)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have ht : (t : ℂ) + (h : ℂ) * Complex.I ∈ horizontalStrip K := by
    simpa only [horizontalStrip, mem_ofPred_eq, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re, mul_one, mul_zero,
      add_zero, zero_add] using hh
  have hline : Continuous (fun x : ℝ => (x : ℂ) + (h : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  exact (hW _ ht).continuousAt.comp (f := fun x : ℝ => (x : ℂ) + (h : ℂ) * Complex.I)
    hline.continuousAt

/-- The strip slice in the coordinates of the rescaled upper edge is continuous. -/
theorem continuous_strip_rescaled_slice {W : ℂ → ℂ} {K h : ℝ}
    (hW : AnalyticOnNhd ℂ W (horizontalStrip K)) (hh : |h| < K) (u : ℝ) :
    Continuous (fun x : ℝ => W ((x : ℂ) / (u : ℂ) + (h : ℂ) * Complex.I)) := by
  simpa only [id_eq, Complex.ofReal_div] using
    (continuous_strip_slice hW hh).comp' (continuous_id.div_const u)

private theorem strip_slice_argument_eq (K u t : ℝ) :
    (t : ℂ) + Complex.I * ((K - 1 / u : ℝ) : ℂ) =
      Complex.I * (K : ℂ) + ((t : ℂ) - Complex.I * ((1 / u : ℝ) : ℂ)) := by
  rw [Complex.ofReal_sub]
  ring

/-- At nonzero parameters the translated potential agrees with the cutoff
in pole-centered coordinates used in the discrete strip estimates. -/
theorem stripTranslatedPotential_eq_cutoff {W : ℝ → ℂ → ℂ} {K T : ℝ → ℝ}
    {s : ℝ} (hs : s ≠ 0) (u : ℝ) :
    stripTranslatedPotential W K T s u =
      fun t => if |t| ≤ T s then
        W s (Complex.I * (K s : ℂ) + ((t : ℂ) - Complex.I * ((1 / u : ℝ) : ℂ)))
      else 0 := by
  funext t
  simp only [stripTranslatedPotential, hs, false_or, strip_slice_argument_eq]

private theorem abs_div_le_iff_mem_rescaled_Icc {u T x : ℝ} (hu : 0 < u) :
    |x / u| ≤ T ↔ x ∈ Icc (-(u * T)) (u * T) := by
  rw [abs_div, abs_of_pos hu, div_le_iff₀ hu, mul_comm T u, abs_le]
  rfl

/-- On the closed rescaled interval, the potential has the uncut horizontal-slice
formula, including at both endpoints. -/
theorem stripRescale_translated_eqOn {W : ℝ → ℂ → ℂ} {K T : ℝ → ℝ} {s u : ℝ}
    (hu : 0 < u) :
    EqOn (stripRescale u (stripTranslatedPotential W K T s u))
      (fun x => W s ((x : ℂ) / (u : ℂ) +
        ((K s - 1 / u : ℝ) : ℂ) * Complex.I) / (u : ℂ) ^ 2)
      (Icc (-(u * T s)) (u * T s)) := by
  intro x hx
  dsimp only []
  rw [stripRescale, stripTranslatedPotential,
    ite_eq_left (Or.inr ((abs_div_le_iff_mem_rescaled_Icc hu).2 hx)), Complex.ofReal_div,
    mul_comm Complex.I]
  exact (div_eq_inv_mul _ _).symm

/-- The rescaled nonzero-parameter potential vanishes outside the closed
rescaled interval. -/
theorem stripRescale_translated_eq_zero_of_notMem {W : ℝ → ℂ → ℂ} {K T : ℝ → ℝ}
    {s u x : ℝ} (hs : s ≠ 0) (hu : 0 < u) (hx : x ∉ Icc (-(u * T s)) (u * T s)) :
    stripRescale u (stripTranslatedPotential W K T s u) x = 0 := by
  rw [stripRescale, stripTranslatedPotential,
    ite_eq_right (fun h => h.elim hs (fun hcut => hx ((abs_div_le_iff_mem_rescaled_Icc hu).1 hcut))),
    mul_zero]

/-- The topological support of the rescaled nonzero-parameter potential lies
in the closed rescaled interval. -/
theorem tsupport_stripRescale_translated_subset {W : ℝ → ℂ → ℂ} {K T : ℝ → ℝ}
    {s u : ℝ} (hs : s ≠ 0) (hu : 0 < u) :
    tsupport (stripRescale u (stripTranslatedPotential W K T s u)) ⊆
      Icc (-(u * T s)) (u * T s) := by
  apply closure_minimal _ isClosed_Icc
  exact Function.support_subset_iff'.2 fun _ hx =>
    stripRescale_translated_eq_zero_of_notMem hs hu hx

/-- The rescaled potential is continuous relative to the closed cutoff interval
when its horizontal slice is strictly inside the strip. -/
theorem continuousOn_stripRescale_translated {W : ℝ → ℂ → ℂ} {K T : ℝ → ℝ} {s u : ℝ}
    (hu : 0 < u) (hW : AnalyticOnNhd ℂ (W s) (horizontalStrip (K s)))
    (hh : 0 < K s - 1 / u) (hK : K s - 1 / u < K s) :
    ContinuousOn (stripRescale u (stripTranslatedPotential W K T s u))
      (Icc (-(u * T s)) (u * T s)) := by
  have hslice := continuous_strip_rescaled_slice hW (by rwa [abs_of_pos hh]) u
  exact (hslice.div_const _).continuousOn.congr (stripRescale_translated_eqOn hu)

/-- The translated slice is measurable, with the cutoff for nonzero parameters
and on the whole line for the zero parameter. -/
theorem measurable_stripTranslatedPotential {W : ℝ → ℂ → ℂ} {K T : ℝ → ℝ}
    {s u : ℝ} (hW : AnalyticOnNhd ℂ (W s) (horizontalStrip (K s)))
    (hh : 0 < K s - 1 / u) (hK : K s - 1 / u < K s) :
    Measurable (stripTranslatedPotential W K T s u) := by
  have hslice := continuous_strip_slice hW (by rwa [abs_of_pos hh])
  unfold stripTranslatedPotential
  simp only [mul_comm Complex.I]
  by_cases hs : s = 0
  · simpa only [hs, true_or, ite_true] using hslice.measurable
  · simp only [hs, false_or]
    exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      hslice.measurable measurable_const

/-- The translated potential is almost everywhere strongly measurable before
rescaling, as required for the strip comparison estimates. -/
theorem aestronglyMeasurable_stripTranslatedPotential {W : ℝ → ℂ → ℂ} {K T : ℝ → ℝ}
    {s u : ℝ} {μ : Measure ℝ} (hW : AnalyticOnNhd ℂ (W s) (horizontalStrip (K s)))
    (hh : 0 < K s - 1 / u) (hK : K s - 1 / u < K s) :
    AEStronglyMeasurable (stripTranslatedPotential W K T s u) μ :=
  (measurable_stripTranslatedPotential hW hh hK).aestronglyMeasurable

/-- Rescaling the translated potential preserves its almost everywhere strong
measurability under the interior-height hypotheses. -/
theorem aestronglyMeasurable_stripRescale_translated {W : ℝ → ℂ → ℂ} {K T : ℝ → ℝ}
    {s u : ℝ} {μ : Measure ℝ} (hW : AnalyticOnNhd ℂ (W s) (horizontalStrip (K s)))
    (hh : 0 < K s - 1 / u) (hK : K s - 1 / u < K s) :
    AEStronglyMeasurable (stripRescale u (stripTranslatedPotential W K T s u)) μ := by
  have hm := (measurable_stripTranslatedPotential (T := T) hW hh hK).comp
    (continuous_id.div_const u).measurable
  exact (measurable_const.mul hm).aestronglyMeasurable

/-- The uncut limiting slice in pole-centered coordinates rescales exactly
to the reflectionless potential. -/
theorem stripRescale_limiting_eq_shiftedReflectionlessPotential (u : ℝ) :
    stripRescale u (fun t => (2 : ℂ) /
      Complex.cosh (Complex.I * (Real.pi / 2 : ℝ) + ((t : ℂ) -
        Complex.I * ((1 / u : ℝ) : ℂ))) ^ 2) =
      shiftedReflectionlessPotential u := by
  funext x
  have harg : Complex.I * (Real.pi / 2 : ℝ) + (((x / u : ℝ) : ℂ) -
      Complex.I * ((1 / u : ℝ) : ℂ)) = shiftedReflectionlessArgument u x := by
    simp only [shiftedReflectionlessArgument, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.ofReal_one]
    simp only [div_eq_mul_inv]
    ring
  rw [stripRescale, harg, shiftedReflectionlessPotential]
  simp only [div_eq_mul_inv]
  ring

/-- The zero-parameter translated profile for the limiting strip width and potential
rescales to the reflectionless potential for any cutoff parameter. -/
theorem stripRescale_translated_zero_eq_shiftedReflectionlessPotential (T : ℝ → ℝ) (u : ℝ) :
    stripRescale u (stripTranslatedPotential (fun _ z => 2 / Complex.cosh z ^ 2)
      stripWidth T 0 u) = shiftedReflectionlessPotential u := by
  rw [← stripRescale_limiting_eq_shiftedReflectionlessPotential]
  congr 1
  funext t
  simp only [stripTranslatedPotential, true_or, ite_true, stripWidth_zero,
    strip_slice_argument_eq]

end NLW
