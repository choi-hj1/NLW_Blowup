module

public import NLW.Oscillator.ComplexPulseMap
public import NLW.Oscillator.StripWidth

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The vertical pulse trace and its upper singularity -/

public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace NLW

private theorem cos_pos_of_mem_pulseVertical {t : ℝ} (ht : t ∈ Ico 0 (Real.pi / 2)) :
    0 < Real.cos t :=
  Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr Real.pi_div_two_pos).trans_le ht.1, ht.2⟩

private theorem exp_log_cosh_mul_I (a : ℝ) {t : ℝ} (ht : t ∈ Ico 0 (Real.pi / 2)) :
    Complex.exp ((a : ℂ) * Complex.log (Complex.cosh ((t : ℂ) * Complex.I))) =
      (↑(Real.cos t ^ a) : ℂ) := by
  have hcos := cos_pos_of_mem_pulseVertical ht
  rw [Complex.cosh_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_log hcos.le,
    Real.rpow_def_of_pos hcos, Complex.ofReal_exp, Complex.ofReal_mul, mul_comm]

/-- On the upward imaginary segment, the principal-branch integrand is the real
cosine power. -/
theorem complexPulseIntegrand_ofReal_mul_I (s : ℝ) {t : ℝ}
    (ht : t ∈ Ico 0 (Real.pi / 2)) :
    complexPulseIntegrand s ((t : ℂ) * Complex.I) = (↑(Real.cos t ^ (-2 * s)) : ℂ) := by
  simpa only [complexPulseIntegrand, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_ofNat] using exp_log_cosh_mul_I (-2 * s) ht

/-- The complex pulse map is purely imaginary on the upward imaginary segment,
with imaginary part given by the cosine-power integral. -/
theorem complexPulseMap_ofReal_mul_I (s : ℝ) {t : ℝ}
    (ht : t ∈ Ico 0 (Real.pi / 2)) :
    complexPulseMap s ((t : ℂ) * Complex.I) =
      Complex.I * (↑(∫ v in (0 : ℝ)..t, Real.cos v ^ (-2 * s)) : ℂ) := by
  rw [complexPulseMap, Complex.wedgeIntegral]
  simp only [Complex.zero_re, Complex.zero_im, Complex.mul_I_re, Complex.mul_I_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, Complex.ofReal_zero, zero_add,
    intervalIntegral.integral_same, smul_eq_mul]
  congr 1
  calc
    (∫ v in (0 : ℝ)..t, complexPulseIntegrand s ((v : ℂ) * Complex.I)) =
        ∫ v in (0 : ℝ)..t, (↑(Real.cos v ^ (-2 * s)) : ℂ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht.1]
      exact fun v hv => complexPulseIntegrand_ofReal_mul_I s ⟨hv.1, hv.2.trans_lt ht.2⟩
    _ = _ := Complex.ofRealLI.intervalIntegral_comp_comm _

/-- The imaginary part of the vertical pulse coordinate is strictly increasing
all the way up to the first zero of the hyperbolic cosine. -/
theorem strictMonoOn_im_complexPulseMap_ofReal_mul_I (s : ℝ) :
    StrictMonoOn (fun t : ℝ => (complexPulseMap s ((t : ℂ) * Complex.I)).im)
      (Ico 0 (Real.pi / 2)) := by
  intro a ha b hb hab
  change (complexPulseMap s ((a : ℂ) * Complex.I)).im <
    (complexPulseMap s ((b : ℂ) * Complex.I)).im
  rw [complexPulseMap_ofReal_mul_I s ha, complexPulseMap_ofReal_mul_I s hb]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, one_mul, zero_add]
  have hcont : ContinuousOn (fun v => Real.cos v ^ (-2 * s)) (Icc 0 b) :=
    Real.continuous_cos.continuousOn.rpow_const fun v hv =>
      Or.inl (cos_pos_of_mem_pulseVertical ⟨hv.1, hv.2.trans_lt hb.2⟩).ne'
  have habcont := hcont.mono (Icc_subset_Icc_left ha.1 : Icc a b ⊆ Icc 0 b)
  have h0acont := hcont.mono (Icc_subset_Icc_right hab.le : Icc 0 a ⊆ Icc 0 b)
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (h0acont.intervalIntegrable_of_Icc ha.1) (habcont.intervalIntegrable_of_Icc hab.le)
  have hpos : 0 < ∫ v in a..b, Real.cos v ^ (-2 * s) := by
    apply intervalIntegral.integral_pos hab habcont
    · exact fun v hv => Real.rpow_nonneg
        (cos_pos_of_mem_pulseVertical ⟨ha.1.trans hv.1.le, hv.2.trans_lt hb.2⟩).le _
    · exact ⟨a, ⟨le_rfl, hab.le⟩, Real.rpow_pos_of_pos (cos_pos_of_mem_pulseVertical ha) _⟩
  rw [← hadd]
  exact lt_add_of_pos_right _ hpos

/-- The upward imaginary trace lies strictly below the upper strip boundary in
the pulse coordinate when the width integral is finite. -/
theorem im_complexPulseMap_ofReal_mul_I_mem_Ico {s t : ℝ}
    (hs : 0 ≤ s) (hs' : s < 1 / 2) (ht : t ∈ Ico 0 (Real.pi / 2)) :
    (complexPulseMap s ((t : ℂ) * Complex.I)).im ∈ Ico 0 (stripWidth s) := by
  rw [complexPulseMap_ofReal_mul_I s ht]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, one_mul, zero_add]
  have hint := intervalIntegrable_stripWidth_integrand hs hs'
  have h0t := hint.mono_set (by
    rw [uIcc_of_le ht.1, uIcc_of_le Real.pi_div_two_pos.le]
    exact Icc_subset_Icc_right ht.2.le)
  have htp := hint.mono_set (by
    rw [uIcc_of_le ht.2.le, uIcc_of_le Real.pi_div_two_pos.le]
    exact Icc_subset_Icc_left ht.1)
  refine ⟨intervalIntegral.integral_nonneg ht.1 (fun v hv => Real.rpow_nonneg
    (cos_pos_of_mem_pulseVertical ⟨hv.1, hv.2.trans_lt ht.2⟩).le _), ?_⟩
  have htail : 0 < ∫ v in t..(Real.pi / 2), Real.cos v ^ (-2 * s) := by
    have hle := intervalIntegral.integral_mono_on_of_le_Ioo ht.2.le
      (intervalIntegrable_const (c := (1 : ℝ))) htp (fun v hv => by
        rw [← Real.rpow_zero (Real.cos v)]
        exact Real.rpow_le_rpow_of_exponent_ge
          (cos_pos_of_mem_pulseVertical ⟨ht.1.trans hv.1.le, hv.2⟩) (Real.cos_le_one _)
          (by linarith only [hs]))
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
    exact (sub_pos.mpr ht.2).trans_le hle
  rw [stripWidth, ← intervalIntegral.integral_add_adjacent_intervals h0t htp]
  exact lt_add_of_pos_right _ htail

/-- The upward imaginary trace tends to the point of height `stripWidth s`
through the imaginary segment below that height. -/
theorem tendsto_complexPulseMap_ofReal_mul_I {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1 / 2) :
    Tendsto (fun t : ℝ => complexPulseMap s ((t : ℂ) * Complex.I)) (𝓝[<] (Real.pi / 2))
      (𝓝[{z : ℂ | z.re = 0 ∧ z.im ∈ Ico 0 (stripWidth s)}]
        (Complex.I * (stripWidth s : ℂ))) := by
  have hevent : ∀ᶠ t in 𝓝[<] (Real.pi / 2), t ∈ Ico 0 (Real.pi / 2) :=
    Ico_mem_nhdsLT Real.pi_div_two_pos
  have hcont := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_stripWidth_integrand hs hs') (a := 0) left_mem_uIcc
  rw [uIcc_of_le Real.pi_div_two_pos.le] at hcont
  have hint : Tendsto (fun t : ℝ => ∫ v in (0 : ℝ)..t, Real.cos v ^ (-2 * s))
      (𝓝[<] (Real.pi / 2)) (𝓝 (stripWidth s)) := by
    rw [← nhdsWithin_Ico_eq_nhdsLT Real.pi_div_two_pos]
    exact (hcont _ ⟨Real.pi_div_two_pos.le, le_rfl⟩).tendsto.mono_left
      (nhdsWithin_mono _ Ico_subset_Icc_self)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · refine (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hint)).congr'
      (hevent.mono fun t ht => (complexPulseMap_ofReal_mul_I s ht).symm)
  · filter_upwards [hevent] with t ht
    exact ⟨by rw [complexPulseMap_ofReal_mul_I s ht]; simp [Complex.mul_re],
      im_complexPulseMap_ofReal_mul_I_mem_Ico hs hs' ht⟩

/-- Evaluation of the principal-branch potential formula on the upward imaginary
segment gives the real cosine power with the coefficient `2 * (1 - s)`. -/
theorem pulsePotential_trace_ofReal_mul_I (s : ℝ) {t : ℝ}
    (ht : t ∈ Ico 0 (Real.pi / 2)) :
    (2 * (1 - (s : ℂ))) *
        Complex.exp ((-2 + 4 * (s : ℂ)) * Complex.log (Complex.cosh ((t : ℂ) * Complex.I))) =
      (↑(2 * (1 - s) * Real.cos t ^ (-2 + 4 * s)) : ℂ) := by
  rw [show (-2 + 4 * (s : ℂ)) = ((-2 + 4 * s : ℝ) : ℂ) by push_cast; rfl,
    exp_log_cosh_mul_I (-2 + 4 * s) ht]
  push_cast
  rfl

/-- Along the vertical trace, the potential tends to positive infinity as the
imaginary input approaches the first zero of the hyperbolic cosine from below. -/
theorem tendsto_pulsePotential_vertical_atTop {s : ℝ} (hs : s < 1 / 2) :
    Tendsto (fun t : ℝ => 2 * (1 - s) * Real.cos t ^ (-2 + 4 * s))
      (𝓝[<] (Real.pi / 2)) atTop := by
  have hcos : Tendsto Real.cos (𝓝[<] (Real.pi / 2)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [Real.cos_pi_div_two] using
        (Real.continuous_cos.continuousAt (x := Real.pi / 2)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ico_mem_nhdsLT (a := (0 : ℝ)) Real.pi_div_two_pos] with _ ht
      exact cos_pos_of_mem_pulseVertical ht
  exact ((tendsto_rpow_neg_nhdsGT_zero (by linarith only [hs] : -2 + 4 * s < 0)).comp hcos)
    |>.const_mul_atTop (by linarith only [hs])

/-- Any function with the potential's actual vertical trace near the endpoint
fails to be continuous at the upper strip boundary. -/
theorem not_continuousAt_of_pulsePotential_vertical_trace {s : ℝ} (hs : 0 ≤ s)
    (hs' : s < 1 / 2) {W : ℂ → ℂ}
    (htrace : ∀ᶠ t : ℝ in 𝓝[<] (Real.pi / 2),
      W (complexPulseMap s ((t : ℂ) * Complex.I)) =
        (↑(2 * (1 - s) * Real.cos t ^ (-2 + 4 * s)) : ℂ)) :
    ¬ ContinuousAt W (Complex.I * (stripWidth s : ℂ)) := by
  intro hW
  have hpath := (tendsto_complexPulseMap_ofReal_mul_I hs hs').mono_right nhdsWithin_le_nhds
  have hfinite : Tendsto (fun t : ℝ => 2 * (1 - s) * Real.cos t ^ (-2 + 4 * s))
      (𝓝[<] (Real.pi / 2)) (𝓝 ((W (Complex.I * (stripWidth s : ℂ))).re)) :=
    (Complex.continuous_re.continuousAt.tendsto.comp (hW.tendsto.comp hpath)).congr'
      (htrace.mono fun t ht => by rw [Function.comp_apply, Function.comp_apply, ht, Complex.ofReal_re])
  exact not_tendsto_atTop_of_tendsto_nhds hfinite (tendsto_pulsePotential_vertical_atTop hs')

/-- For the paper's parameter range, a holomorphic continuation agreeing with the vertical potential
trace cannot extend across the upper strip endpoint. -/
theorem not_differentiableAt_of_pulsePotential_vertical_trace {s : ℝ} (hs : 0 ≤ s)
    (hs' : s ≤ 1 / 4) {W : ℂ → ℂ}
    (htrace : ∀ᶠ t : ℝ in 𝓝[<] (Real.pi / 2),
      W (complexPulseMap s ((t : ℂ) * Complex.I)) =
        (↑(2 * (1 - s) * Real.cos t ^ (-2 + 4 * s)) : ℂ)) :
    ¬ DifferentiableAt ℂ W (Complex.I * (stripWidth s : ℂ)) :=
  fun h => not_continuousAt_of_pulsePotential_vertical_trace hs
    (hs'.trans_lt (by norm_num)) htrace h.continuousAt

end NLW
