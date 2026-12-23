module

public import NLW.Oscillator.RealTransfer
public import NLW.Oscillator.PulseTheorem

import NLW.Oscillator.RealGeneratorBounds
import NLW.Oscillator.LinearComparison
import NLW.Oscillator.PulseUniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparison of real oscillator solutions in regular coordinates

The comparison uses degree-two absolute moments of the potentials and of their
difference. The bounds are uniform in the common frequency, including zero.
-/

public section

open MeasureTheory Set

namespace NLW

/-- The degree-two weighted absolute moment of a potential on an interval. -/
@[expose] noncomputable def regularPotentialMoment (W : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ s in a..b, (1 + |s|) ^ 2 * |W s|

/-- The absolute moment is nonnegative when the interval endpoints are ordered. -/
theorem regularPotentialMoment_nonneg (W : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ regularPotentialMoment W a b :=
  intervalIntegral.integral_nonneg_of_forall hab fun s =>
    mul_nonneg (sq_nonneg (1 + |s|)) (abs_nonneg (W s))

private theorem continuousOn_regularCoords {X V : ℝ → ℝ} {S : Set ℝ} (u : ℝ)
    (h : ContinuousOn (fun s => (X s, V s)) S) :
    ContinuousOn (fun s => realTransferCoords u s (X s, V s)) S := by
  have hc : ContinuousOn (regularCos u) S :=
    (contDiff_regularCos.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hs : ContinuousOn (regularSin u) S :=
    (contDiff_regularSin.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  exact ((hc.mul h.fst).sub (hs.mul h.snd)).prodMk
    (((continuousOn_const.mul hs).mul h.fst).add (hc.mul h.snd))

private theorem continuousOn_realGenerator {W : ℝ → ℝ} {S : Set ℝ} (u : ℝ)
    (hW : ContinuousOn W S) :
    ContinuousOn (fun s => realTransferGenerator u s (W s)) S :=
  contDiff_realTransferGenerator.continuous.comp_continuousOn
    ((continuousOn_const.prodMk continuousOn_id).prodMk hW)

private theorem integral_norm_realGenerator_le {W : ℝ → ℝ} {u a b : ℝ}
    (hab : a ≤ b) (hW : ContinuousOn W (Icc a b)) :
    (∫ s in a..b, ‖realTransferGenerator u s (W s)‖) ≤ 2 * regularPotentialMoment W a b := by
  have hweight : Continuous (fun s : ℝ => (1 + |s|) ^ 2) :=
    (continuous_const.add continuous_abs).pow 2
  have hmajor : ContinuousOn (fun s => 2 * ((1 + |s|) ^ 2 * |W s|)) (Icc a b) :=
    continuousOn_const.mul (hweight.continuousOn.mul hW.abs)
  rw [regularPotentialMoment, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab
    ((continuousOn_realGenerator u hW).norm.intervalIntegrable_of_Icc hab)
    (hmajor.intervalIntegrable_of_Icc hab) fun s _ => ?_
  calc
    _ ≤ 2 * |W s| * (1 + |s|) ^ 2 := norm_realTransferGenerator_le u s (W s)
    _ = _ := by ring

/-- Two real oscillator solutions at the same frequency have regular-coordinate
difference bounded by their initial difference and the degree-two absolute moment
of the potential difference. The potentials and phase pairs are continuous on
the closed interval, and the equations are imposed in its interior. -/
theorem norm_sub_realTransferCoords_le {W Z X V Y U : ℝ → ℝ} {u a b : ℝ}
    (hW : ContinuousOn W (Icc a b)) (hZ : ContinuousOn Z (Icc a b))
    (hXV : ContinuousOn (fun s => (X s, V s)) (Icc a b))
    (hYU : ContinuousOn (fun s => (Y s, U s)) (Icc a b))
    (hX : ∀ s ∈ Ioo a b, HasDerivAt X (V s) s ∧
      HasDerivAt V (-((u ^ 2 + W s) * X s)) s)
    (hY : ∀ s ∈ Ioo a b, HasDerivAt Y (U s) s ∧
      HasDerivAt U (-((u ^ 2 + Z s) * Y s)) s) :
    ∀ t ∈ Icc a b,
      ‖realTransferCoords u t (X t, V t) - realTransferCoords u t (Y t, U t)‖ ≤
        (‖realTransferCoords u a (X a, V a) - realTransferCoords u a (Y a, U a)‖ +
          ‖realTransferCoords u a (Y a, U a)‖ * Real.exp (2 * regularPotentialMoment Z a b) *
            (2 * regularPotentialMoment (W - Z) a b)) *
          Real.exp (2 * regularPotentialMoment W a b) := by
  intro t ht
  have hab := ht.1.trans ht.2
  have h := norm_sub_le_mul_exp_integral_of_hasDerivAt_linear
    (continuousOn_regularCoords u hXV) (continuousOn_regularCoords u hYU)
    (continuousOn_realGenerator u hW) (continuousOn_realGenerator u hZ)
    (fun s hs => hasDerivAt_realTransferCoords (hX s hs).1 (hX s hs).2)
    (fun s hs => hasDerivAt_realTransferCoords (hY s hs).1 (hY s hs).2) t ht
  have hdiff :
      (∫ s in a..b, ‖realTransferGenerator u s (W s) - realTransferGenerator u s (Z s)‖) ≤
        2 * regularPotentialMoment (W - Z) a b := by
    simpa only [realTransferGenerator_sub, Pi.sub_apply] using
      (integral_norm_realGenerator_le (u := u) hab (hW.sub hZ))
  have hd₀ := intervalIntegral.integral_nonneg_of_forall (μ := volume) hab
    (fun s => norm_nonneg (realTransferGenerator u s (W s) - realTransferGenerator u s (Z s)))
  refine h.trans (mul_le_mul ?_ (Real.exp_le_exp.mpr (integral_norm_realGenerator_le hab hW))
    (Real.exp_pos _).le (add_nonneg (norm_nonneg _) (mul_nonneg (by positivity)
      (mul_nonneg zero_le_two (regularPotentialMoment_nonneg _ hab)))))
  apply add_le_add_right
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (integral_norm_realGenerator_le hab hZ))
      (norm_nonneg _))
    hdiff hd₀ (by positivity)

private theorem regularPotentialMoment_le_integral {W : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hW : Integrable (fun s : ℝ => (1 + |s|) ^ 2 * |W s|)) :
    regularPotentialMoment W a b ≤ ∫ s : ℝ, (1 + |s|) ^ 2 * |W s| := by
  rw [regularPotentialMoment, intervalIntegral.integral_of_le hab]
  exact setIntegral_le_integral hW
    (ae_of_all _ fun s => mul_nonneg (sq_nonneg _) (abs_nonneg _))

/-- The regular-coordinate comparison for the normalized truncated pulse and the
limiting pulse has a uniform constant. With common initial coordinates the
error is bounded by that constant times the initial norm divided by `p + 1`. -/
theorem exists_norm_sub_realTransferCoords_pulse_le :
    ∃ C > (0 : ℝ), ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ},
      Odd p → 3 ≤ p → 0 < η →
      η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1) →
      (∀ t, HasDerivAt P (v t) t) → (∀ t, HasDerivAt v (-(P t ^ p)) t) →
      0 < P 0 → v 0 = 0 →
      IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi) →
      ∀ {u a b : ℝ} {X V Y U : ℝ → ℝ},
        ContinuousOn (fun s => (X s, V s)) (Icc a b) →
        ContinuousOn (fun s => (Y s, U s)) (Icc a b) →
        (∀ s ∈ Ioo a b, HasDerivAt X (V s) s ∧
          HasDerivAt V (-((u ^ 2 + truncatedScaledPotential p P η s) * X s)) s) →
        (∀ s ∈ Ioo a b, HasDerivAt Y (U s) s ∧
          HasDerivAt U (-((u ^ 2 + 2 / Real.cosh s ^ 2) * Y s)) s) →
        ∀ t ∈ Icc a b,
          ‖realTransferCoords u t (X t, V t) - realTransferCoords u t (Y t, U t)‖ ≤
            C * (‖realTransferCoords u a (X a, V a) - realTransferCoords u a (Y a, U a)‖ +
              ‖realTransferCoords u a (Y a, U a)‖ / ((p : ℝ) + 1)) := by
  obtain ⟨M, hM, hpulse⟩ := exists_integral_weighted_abs_truncatedScaledPotential_le 2
  obtain ⟨N, _, hZint, hZbound, _⟩ := exists_integral_weighted_abs_limiting_pulse_le 2
  obtain ⟨D, hD, hdiff⟩ := exists_weighted_abs_pulse_difference_tail_and_interval_le 2
  let K := max 1 (Real.exp (2 * N) * (2 * D))
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨K * Real.exp (2 * M), mul_pos (zero_lt_one.trans_le hK) (Real.exp_pos _), ?_⟩
  intro p P v η hp hp₃ hη hscale hP hv hP₀ hv₀ hleast u a b X V Y U hXV hYU hX hY t ht
  have hab := ht.1.trans ht.2
  let W := truncatedScaledPotential p P η
  let Z : ℝ → ℝ := fun s => 2 / Real.cosh s ^ 2
  have hW : Continuous W := continuous_truncatedScaledPotential hp
    ((by decide : 1 < 3).trans_le hp₃) hη hscale hP hv hP₀ hv₀ hleast
  have hZ : Continuous Z := continuous_const.div (Real.continuous_cosh.pow 2)
    (fun s => pow_ne_zero 2 (Real.cosh_pos s).ne')
  obtain ⟨hWint, hWbound, _⟩ := hpulse hp hp₃ hη hscale hP hv hP₀ hv₀ hleast
  have hMW : regularPotentialMoment W a b ≤ M :=
    (regularPotentialMoment_le_integral hab hWint).trans hWbound
  have hMZ : regularPotentialMoment Z a b ≤ N :=
    (regularPotentialMoment_le_integral hab hZint).trans hZbound
  have hMD : regularPotentialMoment (W - Z) a b ≤ D * pulseExponent p :=
    ((hdiff hp hp₃ hη hscale hP hv hP₀ hv₀ hleast).2.2 a b hab).2
  let e := ‖realTransferCoords u a (X a, V a) - realTransferCoords u a (Y a, U a)‖
  let n := ‖realTransferCoords u a (Y a, U a)‖
  have he : 0 ≤ e := norm_nonneg _
  have hn : 0 ≤ n := norm_nonneg _
  have hs : 0 ≤ pulseExponent p := by unfold pulseExponent; positivity
  have hrate :
      n * Real.exp (2 * regularPotentialMoment Z a b) * (2 * regularPotentialMoment (W - Z) a b) ≤
        K * (n * pulseExponent p) := calc
    _ ≤ n * Real.exp (2 * N) * (2 * (D * pulseExponent p)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hMZ zero_le_two)) hn)
        (mul_le_mul_of_nonneg_left hMD zero_le_two)
        (mul_nonneg zero_le_two (regularPotentialMoment_nonneg _ hab)) (by positivity)
    _ = (Real.exp (2 * N) * (2 * D)) * (n * pulseExponent p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hn hs)
  calc
    _ ≤ (e + n * Real.exp (2 * regularPotentialMoment Z a b) *
        (2 * regularPotentialMoment (W - Z) a b)) *
        Real.exp (2 * regularPotentialMoment W a b) :=
      norm_sub_realTransferCoords_le hW.continuousOn hZ.continuousOn hXV hYU hX hY t ht
    _ ≤ (K * e + K * (n * pulseExponent p)) * Real.exp (2 * M) :=
      mul_le_mul (add_le_add (le_mul_of_one_le_left he hK) hrate)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hMW zero_le_two))
        (Real.exp_pos _).le
        (add_nonneg (mul_nonneg (zero_le_one.trans hK) he)
          (mul_nonneg (zero_le_one.trans hK) (mul_nonneg hn hs)))
    _ = _ := by rw [pulseExponent, mul_one_div]; change _ = (K * _) * (e + _); ring

end NLW
