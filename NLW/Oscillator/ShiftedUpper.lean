module

public import NLW.Oscillator.HighScatter
public import NLW.Oscillator.PeriodicAnalytic
public import NLW.Oscillator.PhaseArgument
public import NLW.Oscillator.PulseHighTransfer
public import NLW.Oscillator.StripWidth

import NLW.Oscillator.BottomMismatch
import NLW.Oscillator.ContourBridge
import NLW.Oscillator.HillStability
import NLW.Oscillator.TailRadius
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # An upper bound for shifted reflection at oscillator phase centers -/

public section

open Complex Set

namespace NLW

/-- At an integer phase center of the actual pulse, the reflected coefficient
on the line of height `stripWidth s - 1 / u` is bounded by the real reflected
modulus times `2 * exp (2 * u * h + 8)`. The small-exponent range gives a
shift height below two. Periodicity matches the vertical sides,
and the real trace determines the bottom mismatch through the pulse transfer. -/
theorem norm_shifted_cutoff_reflection_le_pulse_transferB
    {p n : ℕ} {P v : ℝ → ℝ} {η k : ℝ} {V : ℂ → ℂ}
    {g dg : ℝ → ℂ} {A B : ℂ}
    (hodd : Odd p) (hp : 1 < p) (hη : 0 < η)
    (hsmall : pulseExponent p ≤ 1 / 16)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hdP : ∀ t, HasDerivAt P (v t) t) (hdv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
    (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi)) :
    let s := pulseExponent p
    let T := pulseEnd s
    let H := stripWidth s
    let u := k / η
    let h := H - 1 / u
    let hends := oscillator_zero_at_quarter_period_endpoints hodd hp hη hscale
      hdP hdv hP₀ hv₀ hleast
    let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hdP t).continuousAt
    let M := fun w => pulseHillTransfer w hp hη hPc hends.1 hends.2
    1 ≤ u →
    k + phaseArgument (fun w => transferA w (M w)) u / Real.pi = n →
    AnalyticOnNhd ℂ V (horizontalStrip H) →
    Function.Periodic V (↑(2 * T) : ℂ) →
    (∀ t ∈ Icc (-T) T, V (t : ℂ) = (oscillatorZeroPotential p P η t : ℂ)) →
    (∀ y : ℝ, |y| < H → ‖V (((-T : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ 2) →
    Continuous dg →
    (∀ x, HasDerivAt g (dg x) x) →
    (∀ x ∈ Ioo (-(u * T)) (u * T),
      HasDerivAt dg (-((1 + V ((x : ℂ) / (u : ℂ) + (h : ℂ) * I) / (u : ℂ) ^ 2) * g x)) x) →
    freeCoeffPair 1 g dg (-(u * T)) = (1, 0) →
    freeCoeffPair 1 g dg (u * T) = (A, B) →
    ‖B‖ ≤ 2 * Real.exp (2 * u * h + 8) * ‖transferB u (M u)‖ := by
  intro s T H u h hends hPc M hu hcenter hV hper hreal hbound hdg hg hcut hin hout
  have hu₀ : 0 < u := zero_lt_one.trans_le hu
  have hk : 0 < k := (div_pos_iff_of_pos_right hη).mp hu₀
  have hs : 0 ≤ s := by
    dsimp only [s, pulseExponent]
    positivity
  have hHlo : Real.pi / 2 ≤ H :=
    pi_div_two_le_stripWidth hs (by linarith only [hsmall])
  have hHhi : H < 2 := (stripWidth_tail_bounds hs hsmall).2.2
  have hInv : 1 / u ≤ 1 := div_le_self zero_le_one hu
  have hpi := Real.sin_lt Real.pi_div_two_pos
  rw [Real.sin_pi_div_two] at hpi
  have hh : 0 < h := sub_pos.mpr (hInv.trans_lt (hpi.trans_le hHlo))
  have hhH : h < H := sub_lt_self _ (one_div_pos.mpr hu₀)
  have hTscale : T = Real.pi * η / 2 :=
    pulseEnd_eq_pi_mul_div_two hodd hp hη hscale hdP hdv hP₀ hv₀ hleast
  have hT : 0 < T := hTscale.symm ▸ div_pos (mul_pos Real.pi_pos hη) zero_lt_two
  have hrect : (Icc (-T) T ×ℂ Icc 0 h) ⊆ horizontalStrip H := by
    intro z hz
    have hz' := (mem_reProdIm.mp hz).2
    change |z.im| < H
    rw [abs_of_nonneg hz'.1]
    exact hz'.2.trans_lt hhH
  have hmatch (y : ℝ) :
      V ((T : ℂ) + (y : ℂ) * I) = V (((-T : ℝ) : ℂ) + (y : ℂ) * I) := by
    have htranslate : ((-T : ℝ) : ℂ) + (y : ℂ) * I + (↑(2 * T) : ℂ) =
        (T : ℂ) + (y : ℂ) * I := by
      rw [two_mul, ofReal_add, ofReal_neg]
      abel
    simpa only [htranslate] using hper (((-T : ℝ) : ℂ) + (y : ℂ) * I)
  have hbound' (y : ℝ) (hy : y ∈ Icc 0 h) :
      ‖V (((-T : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ 2 :=
    hbound y (by
      rw [abs_of_nonneg hy.1]
      exact hy.2.trans_lt hhH)
  let hW := continuous_oscillatorZeroPotential (p := p) (η := η) hPc
  have htransfer (w : ℝ) : M w = hillTransfer w hW (-T) T := by
    change hillTransfer w
      (continuous_truncatedScaledPotential hodd hp hη hscale hdP hdv hP₀ hv₀ hleast)
      (-(Real.pi * η / 2)) (Real.pi * η / 2) = _
    rw [hTscale]
    exact hill_transfer_truncatedScaledPotential_eq_oscillatorZeroPotential
      hodd hp hη hscale hdP hdv hP₀ hv₀ hleast
  have hcenter' : k + phaseArgument (fun w => transferA w (hillTransfer w hW (-T) T))
      u / Real.pi = n := by
    simpa only [htransfer] using hcenter
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have href := norm_shifted_cutoff_reflection_le (C := 2) (n := n)
    (D := 2 * ‖transferB u (M u)‖) hT hh (hhH.le.trans hHhi.le) hu (hV.mono hrect)
    (fun y _ => hmatch y) hbound' hgc.continuousOn hdg.continuousOn
    (fun x hx => ⟨hg x, hcut x hx⟩) hin hout (fun Y _ hY => by
      rw [htransfer u]
      exact norm_oscillator_rectangle_bottom_sub_signed_state_le
        hodd hp hη hscale hdP hdv hP₀ hv₀ hleast hk hcenter' hreal hY)
  rw [show (4 : ℝ) * 2 = 8 by norm_num] at href
  simpa only [← mul_assoc, mul_comm (Real.exp (2 * u * h + 8)) 2] using href

end NLW
