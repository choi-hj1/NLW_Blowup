module

public import NLW.Oscillator.PeriodicAnalytic
public import NLW.Oscillator.PhaseArgument
public import NLW.Oscillator.PulseHighTransfer
public import NLW.Oscillator.RationalMode
public import NLW.Oscillator.ShiftedReflectionless
public import NLW.Oscillator.StripRescaling
public import NLW.Oscillator.StripWidth

import NLW.Oscillator.ShiftedLower
import NLW.Oscillator.ShiftedPoint
import NLW.Oscillator.ShiftedUpper
import NLW.Oscillator.WidthAlgebra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Lower bounds on the actual oscillator amplitude at high phase centers -/

public section

open MeasureTheory Set

namespace NLW

/-- The two uniform shifted-strip estimates and the analytic strip data give
a lower bound for the actual pulse reflection at every sufficiently high
integer phase center. The thresholds depend only on the comparison constant
and its starting frequency. The factor multiplying the strip exponential is
`(π / 2) * exp (-8) * pulseExponent p`. -/
theorem exists_high_center_amplitude_lower_bound {C : ℝ} (hC : 0 < C) (u₀ : ℝ) :
    ∃ u₁ s₀ : ℝ, 1 ≤ u₁ ∧ u₀ ≤ u₁ ∧ 0 < s₀ ∧ s₀ ≤ 1 / 16 ∧
      ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ} {W : ℂ → ℂ}
        (hodd : Odd p) (hp : 1 < p) (hη : 0 < η)
        (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
        (hdP : ∀ t, HasDerivAt P (v t) t) (hdv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
        (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
        (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi)),
        let s := pulseExponent p
        let T := pulseEnd s
        let K := stripWidth s
        let hends := oscillator_zero_at_quarter_period_endpoints hodd hp hη hscale
          hdP hdv hP₀ hv₀ hleast
        let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hdP t).continuousAt
        let M := fun w => pulseHillTransfer w hp hη hPc hends.1 hends.2
        s ≤ s₀ →
        AnalyticOnNhd ℂ W (horizontalStrip K) →
        Function.Periodic W (↑(2 * T) : ℂ) →
        (∀ t : ℝ, |t| ≤ T → W (t : ℂ) = (truncatedScaledPotential p P η t : ℂ)) →
        (∀ y : ℝ, |y| < K → ‖W (-(T : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 2) →
        (∀ u : ℝ, u₀ ≤ u →
          let h := K - 1 / u
          let V := stripRescale u (fun t : ℝ =>
            if |t| ≤ T then W ((t : ℂ) + (h : ℂ) * Complex.I) else 0)
          (∫ x : ℝ, ‖shiftedReflectionlessPotential u x - rationalPotential x‖) ≤ C / u ∧
          (∫ x : ℝ, ‖(V x - shiftedReflectionlessPotential u x) / (s : ℂ) -
            3 * rationalPotential x‖) ≤ C * (s + 1 / u)) →
        ∀ {k : ℝ} {n : ℕ},
          let u := k / η
          u₁ ≤ u →
          k + phaseArgument (fun w => transferA w (M w)) u / Real.pi = n →
          (Real.pi / 2 * Real.exp (-8)) * s * Real.exp (-2 * (K / η) * k) ≤
            ‖transferB u (M u)‖ := by
  obtain ⟨uReflect, sReflect, huReflect, hsReflect, hreflect⟩ :=
    exists_cutoff_oscillator_solution_with_shifted_reflection hC
  refine ⟨max u₀ uReflect, min sReflect (1 / 16), huReflect.trans (le_max_right _ _), le_max_left _ _,
    lt_min hsReflect (by norm_num), min_le_right _ _, ?_⟩
  intro p P v η W hodd hp hη hscale hdP hdv hP₀ hv₀ hleast s T K hends hPc M
    hsmall hstrip hperiod htrace hvertical hest k n u hu hcenter
  have huReflect' : uReflect ≤ u := (le_max_right _ _).trans hu
  have hu₁ : 1 ≤ u := huReflect.trans huReflect'
  have hu_pos : 0 < u := zero_lt_one.trans_le hu₁
  have hs : 0 < s := by
    dsimp only [s, pulseExponent]
    positivity
  have hsmax : s ≤ 1 / 16 := hsmall.trans (min_le_right _ _)
  have hK : Real.pi / 2 ≤ K :=
    pi_div_two_le_stripWidth hs.le (hsmax.trans_lt (by norm_num))
  have hh : 0 < K - 1 / u := by
    have hpi := Real.sin_lt Real.pi_div_two_pos
    rw [Real.sin_pi_div_two] at hpi
    exact sub_pos.mpr ((div_le_self zero_le_one hu₁).trans_lt (hpi.trans_le hK))
  have hhK : K - 1 / u < K := sub_lt_self _ (one_div_pos.mpr hu_pos)
  have hT : T = Real.pi * η / 2 :=
    pulseEnd_eq_pi_mul_div_two hodd hp hη hscale hdP hdv hP₀ hv₀ hleast
  have hR : 0 ≤ u * T := by
    rw [hT]
    positivity
  let V := stripRescale u (stripTranslatedPotential (fun _ => W) stripWidth pulseEnd s u)
  have hV : V = stripRescale u (fun t : ℝ =>
      if |t| ≤ T then W ((t : ℂ) + ((K - 1 / u : ℝ) : ℂ) * Complex.I) else 0) := by
    unfold V
    congr 1
    funext t
    simp only [stripTranslatedPotential, hs.ne', false_or, T, K, mul_comm Complex.I]
  obtain ⟨herr₀, herr⟩ := hest u ((le_max_left _ _).trans hu)
  obtain ⟨g, dg, A, B, hdgc, hg, _, hmid, _, hleft, hright, _, _, _, _, _, _, hB⟩ :=
    hreflect (V := V) hs (hsmall.trans (min_le_left _ _)) huReflect' hR
      (continuousOn_stripRescale_translated hu_pos hstrip hh hhK)
      (fun _ hx => stripRescale_translated_eq_zero_of_notMem hs.ne' hu_pos hx)
      herr₀ (by rw [hV]; exact herr)
  have hreal (t : ℝ) (ht : t ∈ Icc (-T) T) :
      W (t : ℂ) = (oscillatorZeroPotential p P η t : ℂ) := by
    rw [htrace t (abs_le.mpr ht)]
    exact congrArg Complex.ofReal
      (truncatedScaledPotential_eqOn_oscillatorZeroPotential hp hη hends.1 hends.2 (by
        simpa only [hT] using ht))
  have hslice : EqOn V
      (fun x => W ((x : ℂ) / (u : ℂ) + ((K - 1 / u : ℝ) : ℂ) * Complex.I) / (u : ℂ) ^ 2)
      (Icc (-(u * T)) (u * T)) :=
    stripRescale_translated_eqOn hu_pos
  have hupper : ‖B‖ ≤ 2 * Real.exp (2 * u * (K - 1 / u) + 8) * ‖transferB u (M u)‖ :=
    norm_shifted_cutoff_reflection_le_pulse_transferB
      hodd hp hη hsmax hscale hdP hdv hP₀ hv₀ hleast hu₁ hcenter hstrip hperiod hreal
      (by simpa only [Complex.ofReal_neg] using hvertical) hdgc hg
      (fun x hx => by
        have hx' := hmid x hx
        rw [hslice (Ioo_subset_Icc_self hx)] at hx'
        exact hx')
      (hleft _ le_rfl) (hright _ le_rfl)
  have hlower : Real.pi * s / Real.exp 1 ^ 2 ≤ ‖B‖ := by
    rwa [← Real.exp_ofNat_mul, mul_one]
  have hbound : ‖B‖ ≤ Real.exp (2 * u * (K - 1 / u) + 4 * 2) * (2 * ‖transferB u (M u)‖) := by
    rw [show (4 : ℝ) * 2 = 8 by norm_num, ← mul_assoc,
      mul_comm (Real.exp (2 * u * (K - 1 / u) + 8)) 2]
    exact hupper
  simpa only [show (-4 : ℝ) * 2 = -8 by norm_num] using
    exp_lower_le_gap_amplitude_of_shifted_bound (K := K) (C := 2) hu_pos rfl hlower hbound

end NLW
