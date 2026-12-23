module

public import NLW.Oscillator.Pulse
public import NLW.Oscillator.PulseProfile
public import NLW.Oscillator.StripWidth
public import NLW.Oscillator.VerticalTailFlow

import NLW.Oscillator.Energy
import NLW.Oscillator.PulseCompare
import NLW.Oscillator.QuarterPulse
import NLW.Oscillator.Zero
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Time disks for the real oscillator tail

The real pulse fixes the center value. The cosine chord bound and the power
bounds on the state disk give a uniform time radius above the strip height.
-/

public section

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

namespace NLW

private theorem pi_div_two_lt_seven_div_four : Real.pi / 2 < 7 / 4 := by
  have hsin := Real.sin_gt_sub_cube (x := 7 / 8) (by norm_num)
  norm_num at hsin
  have hs : (3 : ℝ) / 4 ≤ Real.sin (7 / 8) := by linarith only [hsin]
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) hs 2
  have hcos : Real.cos (7 / 4) < 0 := by
    rw [show (7 / 4 : ℝ) = 2 * (7 / 8) by norm_num, Real.cos_two_mul_eq_one_sub]
    norm_num at hsq
    linarith only [hsq]
  by_contra! h
  exact hcos.not_ge (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h⟩)

/-- Integrating the lower chord of cosine gives an explicit upper bound on the width. -/
theorem stripWidth_le_chord_integral {s : ℝ} (hs : 0 ≤ s) (hhalf : s < 1 / 2) :
    stripWidth s ≤ (Real.pi / 2) / (1 - 2 * s) := by
  have hp := Real.pi_div_two_pos
  have hexp : -1 < -2 * s := by linarith only [hhalf]
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hexp
  have hc := (hi.comp_mul_left (c := (Real.pi / 2)⁻¹)).symm.comp_sub_left (Real.pi / 2)
  have hc' : IntervalIntegrable (fun v => ((Real.pi / 2)⁻¹ * (Real.pi / 2 - v)) ^ (-2 * s))
      volume 0 (Real.pi / 2) := by
    simpa only [zero_div, one_div, inv_inv, sub_self, sub_zero] using hc
  unfold stripWidth
  calc
    (∫ v in (0 : ℝ)..(Real.pi / 2), Real.cos v ^ (-2 * s)) ≤
        ∫ v in (0 : ℝ)..(Real.pi / 2), ((Real.pi / 2)⁻¹ * (Real.pi / 2 - v)) ^ (-2 * s) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hp.le
        (intervalIntegrable_stripWidth_integrand hs hhalf) hc'
      intro v hv
      have hv' := (mem_Ioo.mp hv)
      have hpos := mul_pos (inv_pos.mpr hp) (sub_pos.mpr hv'.2)
      have hchord : (Real.pi / 2)⁻¹ * (Real.pi / 2 - v) ≤ Real.cos v := by
        rw [inv_div, ← Real.sin_pi_div_two_sub]
        exact Real.mul_le_sin (sub_nonneg.mpr hv'.2.le) (sub_le_self _ hv'.1.le)
      exact Real.rpow_le_rpow_of_nonpos hpos hchord (by linarith only [hs])
    _ = (Real.pi / 2) / (1 - 2 * s) := by
      rw [intervalIntegral.integral_comp_sub_left
        (f := fun x : ℝ => ((Real.pi / 2)⁻¹ * x) ^ (-2 * s)) (Real.pi / 2),
        sub_self, sub_zero]
      rw [intervalIntegral.integral_comp_mul_left (f := fun x : ℝ => x ^ (-2 * s))
        (inv_ne_zero hp.ne'), mul_zero, inv_mul_cancel₀ hp.ne', inv_inv, smul_eq_mul]
      rw [integral_rpow (Or.inl hexp), Real.one_rpow, Real.zero_rpow (by linarith only [hhalf]),
        sub_zero, mul_one_div]
      congr 1
      ring

/-- For the tail parameters, the width excess is between zero and `6 * s`
and the width lies strictly below the time radius two. -/
theorem stripWidth_tail_bounds {s : ℝ} (hs : 0 ≤ s) (hmax : s ≤ 1 / 16) :
    0 ≤ stripWidth s - Real.pi / 2 ∧
      stripWidth s - Real.pi / 2 ≤ 6 * s ∧ stripWidth s < 2 := by
  have hhalf : s < 1 / 2 := by linarith only [hmax]
  have hden : 0 < 1 - 2 * s := by linarith only [hhalf]
  have hden' : 7 / 8 ≤ 1 - 2 * s := by linarith only [hmax]
  have hpi := pi_div_two_lt_seven_div_four
  have hupper := stripWidth_le_chord_integral hs hhalf
  refine ⟨sub_nonneg.mpr (pi_div_two_le_stripWidth hs hhalf), ?_, ?_⟩
  · have hcoef : Real.pi ≤ 6 * (1 - 2 * s) := by linarith only [hpi, hden']
    have hprod := mul_le_mul_of_nonneg_right hcoef hs
    have hbound : (Real.pi / 2) / (1 - 2 * s) ≤ Real.pi / 2 + 6 * s := by
      apply (div_le_iff₀ hden).2
      linarith only [show (Real.pi / 2 + 6 * s) * (1 - 2 * s) =
        Real.pi / 2 - Real.pi * s + (6 * (1 - 2 * s)) * s by ring, hprod]
    exact sub_le_iff_le_add'.2 (hupper.trans hbound)
  · exact hupper.trans_lt ((div_lt_iff₀ hden).2 (by linarith only [hpi, hden']))

/-- The scaled real time obeys `s * t ≤ 1` up to and including the cutoff. -/
theorem mul_le_one_of_le_pulseEnd {s t : ℝ} (hs : 0 < s) (hmax : s ≤ 1 / 16)
    (ht : t ≤ pulseEnd s) : s * t ≤ 1 := by
  have hpow : (2 : ℝ) ^ (2 * s) ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show 2 * s ≤ 1 by linarith only [hmax])
  have htime : t ≤ 1 / s := by
    calc
      t ≤ (2 : ℝ) ^ (2 * s) / (2 * s) := ht.trans (pulseEnd_le_rpow_div hs)
      _ ≤ 2 / (2 * s) := div_le_div_of_nonneg_right hpow (by positivity)
      _ = 1 / s := by field_simp
  calc
    s * t ≤ s * (1 / s) := mul_le_mul_of_nonneg_left htime hs.le
    _ = 1 := by rw [mul_one_div, div_self hs.ne']

private theorem exp_neg_le_one_sub_half {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    Real.exp (-u) ≤ 1 - u / 2 := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos u)]
  have hprod := mul_le_mul_of_nonneg_left (Real.add_one_le_exp u)
    (show 0 ≤ 1 - u / 2 by linarith only [hu'])
  have hquad := mul_nonneg hu (sub_nonneg.mpr hu')
  nlinarith only [hprod, hquad]

/-- The actual normalized real oscillator pulse has exponentially small center
amplitude at positive tail times, including its first zero. -/
theorem norm_real_oscillator_tail_le_exp {p : ℕ} {P v : ℝ → ℝ} {η t : ℝ}
    (hp : 1 ≤ p) (hη : 0 < η)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hP : ∀ u, HasDerivAt P (v u) u) (hv : ∀ u, HasDerivAt v (-(P u ^ p)) u)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
    (ht : 64 ≤ t) (htend : t ≤ pulseEnd (pulseExponent p)) :
    ‖(↑(P (t / η) / P 0) : ℂ)‖ ≤ Real.exp (-(pulseExponent p * t)) := by
  let s := pulseExponent p
  have hs : 0 < s := by dsimp [s, pulseExponent]; positivity
  have ht₀ : 0 ≤ t := by linarith only [ht]
  rcases htend.eq_or_lt with hend | hlt
  · have hz := (oscillator_first_zero_at_pulseEnd hp hη hscale hP hv hP₀ hv₀).2.1
    rw [hend, hz, zero_div, Complex.ofReal_zero, norm_zero]
    exact (Real.exp_pos _).le
  · obtain ⟨x, hx, _⟩ := existsUnique_pulseMap_eq hs (by rwa [abs_of_nonneg ht₀])
    have hxt : t ≤ x := by
      have hx₀ : 0 ≤ x := by
        apply (strictMono_pulseMap s).le_iff_le.mp
        rwa [pulseMap_zero, hx]
      have habs := abs_pulseMap_le_abs hs x
      rwa [hx, abs_of_nonneg ht₀, abs_of_nonneg hx₀] at habs
    have hprofile := (oscillator_at_pulseMap hp hη hscale hP hv hP₀ hv₀ x).1
    rw [show t = pulseMap s x from hx.symm, hprofile, Complex.norm_real,
      Real.norm_of_nonneg (pulseProfile_pos p x).le, hx]
    have h2 : (2 : ℝ) ^ (2 * s) ≤ Real.exp (2 * s) := by
      rw [← one_mul (2 * s), Real.exp_mul, one_mul]
      apply Real.rpow_le_rpow (by norm_num) _ (by positivity)
      have h := Real.add_one_le_exp 1
      linarith only [h]
    calc
      pulseProfile p x ≤ (2 : ℝ) ^ (2 * s) * Real.exp (-2 * s * x) :=
        pulse_integrand_le_exp hs x
      _ ≤ Real.exp (2 * s) * Real.exp (-2 * s * x) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ ≤ Real.exp (-(s * t)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hlin : 0 ≤ 2 * x - t - 2 := by linarith only [ht, hxt]
        nlinarith only [mul_nonneg hs.le hlin]

/-- At reciprocal-degree scaling, the state radius has exponentially small
powers in degrees `d` through `d - 3`. -/
theorem tail_radius_pow_le_exp {d : ℕ} {s t : ℝ}
    (hd : 0 < d) (hs : s = (d : ℝ)⁻¹) (hmax : s ≤ 1 / 16)
    (ht : 0 ≤ t) (hst : s * t ≤ 1) {j : ℕ} (hj : j ≤ 3) :
    (1 - s * t / 4) ^ (d - j) ≤ Real.exp (-t / 8) := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hs₀ : 0 < s := hs ▸ inv_pos.mpr hd'
  have hsd : s * (d : ℝ) = 1 := by rw [hs, inv_mul_cancel₀ hd'.ne']
  have hdmax : (16 : ℝ) ≤ d := by
    have h := mul_le_mul_of_nonneg_right hmax hd'.le
    linarith only [h, hsd]
  have hdj : j ≤ d := hj.trans (by exact_mod_cast (show (3 : ℝ) ≤ d by linarith only [hdmax]))
  have hj' : (j : ℝ) ≤ 3 := by exact_mod_cast hj
  have hsj := mul_le_mul_of_nonneg_left hj' hs₀.le
  have hcoeff : 1 / 2 ≤ s * ((d - j : ℕ) : ℝ) := by
    rw [Nat.cast_sub hdj, mul_sub, hsd]
    linarith only [hmax, hsj]
  calc
    (1 - s * t / 4) ^ (d - j) ≤ Real.exp (-(s * t / 4)) ^ (d - j) :=
      pow_le_pow_left₀ (by linarith only [hst]) (Real.one_sub_le_exp_neg _) _
    _ = Real.exp (((d - j : ℕ) : ℝ) * -(s * t / 4)) := by rw [Real.exp_natCast_mul]
    _ ≤ Real.exp (-t / 8) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_right hcoeff ht]

private theorem tail_exp_lt_quarter {t : ℝ} (ht : 64 ≤ t) :
    Real.exp (-t / 8) < 1 / 4 := by
  have h := Real.add_one_le_exp (t / 8)
  rw [show -t / 8 = -(t / 8) by ring, Real.exp_neg,
    inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
  linarith only [h, ht]

/-- The pulse bound leaves at least `8 * s` of room in the state disk, and
the Picard smallness hypotheses hold for time radius two. -/
theorem tail_radius_flow_bounds {d : ℕ} {s t : ℝ} {a : ℂ}
    (hd : 0 < d) (hs : s = (d : ℝ)⁻¹) (hmax : s ≤ 1 / 16)
    (ht : 64 ≤ t) (htend : t ≤ pulseEnd s) (ha : ‖a‖ ≤ Real.exp (-(s * t))) :
    let r : ℝ := 1 - s * t / 4
    0 ≤ r ∧ r < 1 ∧ r ^ d ≤ 1 / 2 ∧ ‖a‖ + 8 * s ≤ r ∧ 2 * r ^ (d - 1) < 1 / 2 := by
  dsimp only
  have hs₀ : 0 < s := hs ▸ inv_pos.mpr (Nat.cast_pos.mpr hd)
  have ht₀ : 0 < t := by linarith only [ht]
  have hst := mul_le_one_of_le_pulseEnd hs₀ hmax htend
  have hdecay (j : ℕ) (hj : j ≤ 3) :=
    tail_radius_pow_le_exp hd hs hmax ht₀.le hst hj
  have hquarter := tail_exp_lt_quarter ht
  have ha' := ha.trans (exp_neg_le_one_sub_half (mul_nonneg hs₀.le ht₀.le) hst)
  have hroom : 8 * s ≤ s * t / 4 := by
    calc
      8 * s = s * 32 / 4 := by ring
      _ ≤ s * t / 4 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [ht]) hs₀.le) (by norm_num)
  refine ⟨by linarith only [hst], sub_lt_self _ (div_pos (mul_pos hs₀ ht₀) (by norm_num)),
    ?_, by linarith only [ha', hroom], ?_⟩
  · have h := hdecay 0 (by decide)
    rw [Nat.sub_zero] at h
    linarith only [h, hquarter]
  · have h := hdecay 1 (by decide)
    linarith only [h, hquarter]

private theorem real_pulse_hasDerivAt_tailRhs_of_velocity_neg
    {p : ℕ} {P v : ℝ → ℝ} {η u : ℝ}
    (hp : 1 ≤ p) (hη : 0 < η)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hP : ∀ x, HasDerivAt P (v x) x) (hv : ∀ x, HasDerivAt v (-(P x ^ p)) x)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0) (hvu : v (u / η) < 0) :
    HasDerivAt (fun x : ℝ => (↑(P (x / η) / P 0) : ℂ))
      (verticalTailRhs (p + 1) (pulseExponent p) (↑(P (u / η) / P 0) : ℂ)) u := by
  let s := pulseExponent p
  let a := P (u / η) / P 0
  let b := v (u / η) / (η * P 0)
  have hk : (p : ℝ) + 1 ≠ 0 := by positivity
  have hs : 0 < s := by dsimp [s, pulseExponent]; positivity
  have hcoef : (2 : ℝ) / ((p : ℝ) + 1) = 2 * s := by
    change _ = 2 * pulseExponent p
    rw [pulseExponent, mul_one_div]
  have hpow : P 0 ^ (p + 1) = P 0 ^ (p - 1) * P 0 ^ 2 := by
    rw [← pow_add, show p - 1 + 2 = p + 1 by omega]
  have hscale' : η ^ 2 = P 0 ^ (p - 1) / (2 * s) := by
    rw [← hcoef, hscale]
    field_simp
  have hprod : (η * P 0) ^ 2 * (2 * s) ^ 2 = (2 * s) * P 0 ^ (p + 1) := by
    rw [mul_pow, hpow, hscale']
    field_simp [hs.ne']
  have he := oscillatorEnergy_conserved hP hv 0 (u / η)
  rw [oscillatorEnergy, oscillatorEnergy, hv₀, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add,
    hcoef] at he
  have hpow' : P 0 ^ (p + 1) * a ^ (p + 1) = P (u / η) ^ (p + 1) := by
    change _ * (P (u / η) / P 0) ^ (p + 1) = _
    rw [← mul_pow, ← mul_div_assoc, mul_div_cancel_left₀ _ hP₀.ne']
  have hb_sq : b ^ 2 = (2 * s) ^ 2 * (1 - a ^ (p + 1)) := by
    change (v (u / η) / (η * P 0)) ^ 2 = _
    rw [div_pow, div_eq_iff (pow_ne_zero _ (mul_ne_zero hη.ne' hP₀.ne'))]
    calc
      v (u / η) ^ 2 = 2 * s * (P 0 ^ (p + 1) - P (u / η) ^ (p + 1)) := by
        linarith only [he, show 2 * s * (P 0 ^ (p + 1) - P (u / η) ^ (p + 1)) =
          2 * s * P 0 ^ (p + 1) - 2 * s * P (u / η) ^ (p + 1) by ring]
      _ = (2 * s) ^ 2 * (1 - a ^ (p + 1)) * (η * P 0) ^ 2 := by
        rw [← hpow']
        calc
          _ = ((2 * s) * P 0 ^ (p + 1)) * (1 - a ^ (p + 1)) := by ring
          _ = _ := by rw [← hprod]; ring
  have hbase : 0 ≤ 1 - a ^ (p + 1) := by
    exact nonneg_of_mul_nonneg_right (hb_sq ▸ sq_nonneg b) (sq_pos_of_pos (by positivity))
  have hb : b = -2 * s * Real.sqrt (1 - a ^ (p + 1)) := by
    have hneg : b < 0 := div_neg_of_neg_of_pos hvu (mul_pos hη hP₀)
    have hother : -2 * s * Real.sqrt (1 - a ^ (p + 1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith only [hs]) (Real.sqrt_nonneg _)
    have heq : b ^ 2 = (-2 * s * Real.sqrt (1 - a ^ (p + 1))) ^ 2 := by
      calc
        b ^ 2 = (2 * s) ^ 2 * (1 - a ^ (p + 1)) := hb_sq
        _ = (-2 * s) ^ 2 * Real.sqrt (1 - a ^ (p + 1)) ^ 2 := by
          rw [Real.sq_sqrt hbase]
          ring
        _ = _ := (mul_pow _ _ _).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h
    · exact h
    · linarith only [h, hneg, hother]
  have hrhs : verticalTailRhs (p + 1) s (a : ℂ) = (b : ℂ) := by
    rw [hb, Real.sqrt_eq_rpow, Complex.ofReal_mul, Complex.ofReal_cpow hbase,
      verticalTailRhs]
    push_cast
    norm_num
  have htime : HasDerivAt (fun x : ℝ => x / η) (1 / η) u :=
    (hasDerivAt_id' u).div_const η
  have h := (((hP (u / η)).comp u htime).div_const (P 0)).ofReal_comp
  have h' : HasDerivAt (fun x : ℝ => (↑(P (x / η) / P 0) : ℂ)) (b : ℂ) u := by
    simpa only [Function.comp_apply, mul_one_div, div_div, b] using h
  rw [hrhs]
  exact h'

/-- Near any time on the decreasing quarter after the pulse center, including the
first zero, the normalized real oscillator solves the principal-root tail equation. -/
theorem eventually_hasDerivAt_real_pulse_tail
    {p : ℕ} {P v : ℝ → ℝ} {η t : ℝ}
    (hp : 1 ≤ p) (hη : 0 < η)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hP : ∀ x, HasDerivAt P (v x) x) (hv : ∀ x, HasDerivAt v (-(P x ^ p)) x)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0) (ht : 0 < t) (htend : t ≤ pulseEnd (pulseExponent p)) :
    ∀ᶠ u in 𝓝 t, HasDerivAt (fun x : ℝ => (↑(P (x / η) / P 0) : ℂ))
      (verticalTailRhs (p + 1) (pulseExponent p) (↑(P (u / η) / P 0) : ℂ)) u := by
  obtain ⟨hend, _, hpos⟩ := oscillator_first_zero_at_pulseEnd hp hη hscale hP hv hP₀ hv₀
  have hanti := oscillator_velocity_strictAntiOn hv
    (fun u (hu : u ∈ Ioo 0 (pulseEnd (pulseExponent p) / η)) => hpos u ⟨hu.1.le, hu.2⟩)
  have htime : t / η ∈ Icc 0 (pulseEnd (pulseExponent p) / η) :=
    ⟨(div_pos ht hη).le, div_le_div_of_nonneg_right htend hη.le⟩
  have hvneg := hanti (show (0 : ℝ) ∈ Icc 0 (pulseEnd (pulseExponent p) / η) from
    ⟨le_rfl, hend.le⟩) htime (div_pos ht hη)
  rw [hv₀] at hvneg
  have htcont : ContinuousAt (fun u : ℝ => u / η) t := continuousAt_id.div_const η
  have hc : ContinuousAt (fun u => v (u / η)) t :=
    (hv (t / η)).continuousAt.comp' (f := fun u : ℝ => u / η) htcont
  filter_upwards [hc.eventually (eventually_lt_nhds hvneg)] with u hneg
  exact real_pulse_hasDerivAt_tailRhs_of_velocity_neg hp hη hscale hP hv hP₀ hv₀ hneg

/-- At each positive real tail time, the normalized pulse value generates a
holomorphic solution on the time disk of radius two. The disk contains the
full segment up to height `stripWidth s`. The solution agrees locally on
the real axis with the normalized pulse. Throughout the closed disk the
indicated power of the state and the Hill potential decay exponentially. -/
theorem exists_oscillator_tail_disk {p : ℕ} {P v : ℝ → ℝ} {η t : ℝ}
    (hp : 1 ≤ p) (hη : 0 < η)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hP : ∀ u, HasDerivAt P (v u) u) (hv : ∀ u, HasDerivAt v (-(P u ^ p)) u)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
    (hmax : pulseExponent p ≤ 1 / 16)
    (ht : 64 ≤ t) (htend : t ≤ pulseEnd (pulseExponent p)) :
    let s := pulseExponent p
    ∃ R : ℂ → ℂ, ContinuousOn R (closedBall (t : ℂ) 2) ∧
      R (t : ℂ) = (↑(P (t / η) / P 0) : ℂ) ∧
      (∀ z ∈ ball (t : ℂ) 2, HasDerivAt R (verticalTailRhs (p + 1) s (R z)) z) ∧
      (∀ᶠ u : ℝ in 𝓝 t, R (u : ℂ) = (↑(P (u / η) / P 0) : ℂ)) ∧
      (∀ y ∈ Icc 0 (stripWidth s), (t : ℂ) + (y : ℂ) * Complex.I ∈ ball (t : ℂ) 2) ∧
      ∀ z ∈ closedBall (t : ℂ) 2,
        ‖R z‖ ≤ 1 - s * t / 4 ∧
        ‖R z - R (t : ℂ)‖ ≤ 3 * s * ‖z - (t : ℂ)‖ ∧
        ‖R z‖ ^ (p + 1 - 2) ≤ Real.exp (-t / 8) ∧
        ‖(2 * (1 - (s : ℂ))) * R z ^ (p + 1 - 2)‖ ≤ 2 * Real.exp (-t / 8) := by
  dsimp only
  let s := pulseExponent p
  have hd : 0 < p + 1 := Nat.succ_pos p
  have hs : s = ((p + 1 : ℕ) : ℝ)⁻¹ := by
    change pulseExponent p = _
    rw [pulseExponent, Nat.cast_add, Nat.cast_one, one_div]
  change s ≤ 1 / 16 at hmax
  change t ≤ pulseEnd s at htend
  have hs₀ : 0 < s := hs ▸ inv_pos.mpr (Nat.cast_pos.mpr hd)
  have ha := norm_real_oscillator_tail_le_exp hp hη hscale hP hv hP₀ hv₀ ht htend
  obtain ⟨hr, hr₁, hrd, hroom, hsmall⟩ := tail_radius_flow_bounds hd hs hmax ht htend ha
  obtain ⟨Q, hQc, hQ₀, hQ', hQr, hQdisp⟩ :=
    exists_vertical_tail_flow (z₀ := (↑(P (t / η) / P 0) : ℂ)) hd hs (show (0 : ℝ) < 2 by norm_num) hr₁ hrd
      (by linarith only [hroom]) hsmall
  refine ⟨fun z => Q (z - (t : ℂ)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply hQc.comp (continuous_id.sub continuous_const).continuousOn
    intro z hz
    change z - (t : ℂ) ∈ closedBall (0 : ℂ) 2
    rwa [mem_closedBall, dist_zero_right, ← dist_eq_norm, ← mem_closedBall]
  · simpa only [sub_self] using hQ₀
  · intro z hz
    have hz' : z - (t : ℂ) ∈ ball (0 : ℂ) 2 := by
      rwa [mem_ball, dist_zero_right, ← dist_eq_norm, ← mem_ball]
    change HasDerivAt (fun w : ℂ => Q (w - (t : ℂ)))
      (verticalTailRhs (p + 1) s (Q (z - (t : ℂ)))) z
    exact (hQ' _ hz').comp_sub_const z (t : ℂ)
  · let f (u : ℝ) := (↑(P (u / η) / P 0) : ℂ)
    let r := 1 - s * t / 4
    have hfmem : ∀ᶠ u in 𝓝 t, f u ∈ ball (0 : ℂ) r := by
      have htcont : ContinuousAt (fun u : ℝ => u / η) t := continuousAt_id.div_const η
      have hscaled := (hP (t / η)).continuousAt.comp' (f := fun u : ℝ => u / η) htcont
      have hc : ContinuousAt f t :=
        Complex.continuous_ofReal.continuousAt.comp (hscaled.div_const (P 0))
      apply hc.eventually (isOpen_ball.mem_nhds ?_)
      rw [mem_ball, dist_zero_right]
      change ‖(↑(P (t / η) / P 0) : ℂ)‖ < 1 - s * t / 4
      linarith only [hroom, hs₀]
    have hf' := eventually_hasDerivAt_real_pulse_tail hp hη hscale hP hv hP₀ hv₀
      (show 0 < t by linarith only [ht]) htend
    have hnear : ∀ᶠ u in 𝓝 t, u ∈ ball t 2 ∧
        HasDerivAt f (verticalTailRhs (p + 1) s (f u)) u ∧
        f u ∈ ball (0 : ℂ) r := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 2)),
        hf', hfmem] with u hu hu' huf
      exact ⟨hu, hu', huf⟩
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hnear
    have hinterval : Ioo (t - ε) (t + ε) = ball t ε := by
      ext u
      rw [mem_ball, Real.dist_eq, abs_lt, mem_Ioo]
      constructor <;> intro hu <;> constructor <;> linarith only [hu.1, hu.2]
    have hL := lipschitzOnWith_verticalTailRhs hd hs hr hr₁ hrd
    have heq := ODE_solution_unique_of_mem_Ioo
      (v := fun _ => verticalTailRhs (p + 1) s)
      (s := fun _ => closedBall (0 : ℂ) r)
      (g := f) (f := fun u : ℝ => Q ((u : ℂ) - (t : ℂ)))
      (fun _ _ => hL)
      (show t ∈ Ioo (t - ε) (t + ε) by rw [hinterval]; exact mem_ball_self hε)
      (fun u hu => by
        have hu' := (hsub (hinterval ▸ hu)).1
        have huc : (u : ℂ) - (t : ℂ) ∈ ball (0 : ℂ) 2 := by
          rwa [mem_ball, dist_zero_right, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs, ← Real.dist_eq, ← mem_ball]
        have h := (hQ' _ huc).comp_sub_const (u : ℂ) (t : ℂ)
        exact ⟨h.comp_ofReal, hQr (ball_subset_closedBall huc)⟩)
      (fun u hu => ⟨(hsub (hinterval ▸ hu)).2.1,
        ball_subset_closedBall (hsub (hinterval ▸ hu)).2.2⟩)
      (by simpa only [sub_self] using hQ₀)
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hε)] with u hu
    exact heq (show u ∈ Ioo (t - ε) (t + ε) by rwa [hinterval])
  · intro y hy
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hy.1]
    exact hy.2.trans_lt (stripWidth_tail_bounds hs₀.le hmax).2.2
  · intro z hz
    have hz' : z - (t : ℂ) ∈ closedBall (0 : ℂ) 2 := by
      rwa [mem_closedBall, dist_zero_right, ← dist_eq_norm, ← mem_closedBall]
    have hstate := hQr hz'
    rw [mem_closedBall, dist_zero_right] at hstate
    have hpow := (pow_le_pow_left₀ (norm_nonneg _) hstate (p + 1 - 2)).trans
      (tail_radius_pow_le_exp hd hs hmax (by linarith only [ht])
        (mul_le_one_of_le_pulseEnd hs₀ hmax htend) (j := 2) (by decide))
    have hcoeff : ‖(2 : ℂ) * (1 - (s : ℂ))‖ ≤ 2 := by
      have hsone : s ≤ 1 := hmax.trans (by norm_num)
      rw [norm_mul, Complex.norm_ofNat, show (1 - (s : ℂ)) = ((1 - s : ℝ) : ℂ) by simp,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hsone)]
      exact mul_le_of_le_one_right (by norm_num) (sub_le_self _ hs₀.le)
    refine ⟨hstate, ?_, hpow, ?_⟩
    · simpa only [sub_self] using (hQdisp _ hz').1
    · rw [norm_mul, norm_pow]
      exact mul_le_mul hcoeff hpow (pow_nonneg (norm_nonneg _) _) (by norm_num)

end NLW
