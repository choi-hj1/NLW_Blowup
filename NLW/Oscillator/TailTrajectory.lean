module

public import NLW.Oscillator.TailRadius
public import NLW.Oscillator.TailComparisonCurve

import NLW.Oscillator.QuarterPulse
import NLW.Oscillator.TailGronwall
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparison along a vertical oscillator tail

The real pulse determines the initial value for the principal-root equation.
On the tail state disk, the residual of the comparison curve controls the
amplitudes and the corresponding powers in the Hill potential.
-/

public section

open Filter Metric Set
open scoped NNReal Topology

namespace NLW

private theorem pulseExponent_eq_inv_succ (p : ℕ) :
    pulseExponent p = ((p + 1 : ℕ) : ℝ)⁻¹ := by
  rw [pulseExponent, Nat.cast_add, Nat.cast_one, one_div]

private theorem pulseExponent_le_of_tail_time {s t : ℝ}
    (hs : 0 ≤ s) (ht : 64 ≤ t) (hsmall : 4 * s * t ≤ 1) : s ≤ 1 / 16 := by
  nlinarith only [mul_nonneg hs (sub_nonneg.mpr ht), hsmall]

private theorem dist_tail_vertical_point (t y : ℝ) :
    dist ((t : ℂ) + (y : ℂ) * Complex.I) (t : ℂ) = |y| := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

/-- A local solution of the principal-root tail equation anchored at the actual
real pulse obeys the amplitude and Hill-potential comparison bounds throughout
the vertical segment. Its state radius is the one provided by the tail disk
construction. -/
theorem oscillator_tail_trajectory_comparison
    {p : ℕ} {P v : ℝ → ℝ} {R : ℂ → ℂ} {η t : ℝ}
    (hp : 1 ≤ p) (hη : 0 < η)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hP : ∀ u, HasDerivAt P (v u) u) (hv : ∀ u, HasDerivAt v (-(P u ^ p)) u)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
    (ht : 64 ≤ t) (htend : t ≤ pulseEnd (pulseExponent p))
    (hsmall : 4 * pulseExponent p * t ≤ 1)
    (hR₀ : R (t : ℂ) = (↑(P (t / η) / P 0) : ℂ))
    (hR' : ∀ z ∈ ball (t : ℂ) 2,
      HasDerivAt R (verticalTailRhs (p + 1) (pulseExponent p) (R z)) z)
    (hRr : ∀ z ∈ closedBall (t : ℂ) 2, ‖R z‖ ≤ 1 - pulseExponent p * t / 4)
    {y : ℝ} (hy : y ∈ Icc 0 (stripWidth (pulseExponent p))) :
    let s := pulseExponent p
    let z := (t : ℂ) + (y : ℂ) * Complex.I
    ‖R z - tailComparisonCurve s t y‖ ≤ 144 * s ^ 2 * (1 + t) ^ 2 ∧
      ‖(2 * (1 - (s : ℂ))) * R z ^ (p + 1 - 2) -
        (2 * (1 - (s : ℂ))) * tailComparisonCurve s t y ^ (p + 1 - 2)‖ ≤
        288 * s * (1 + t) ^ 2 * Real.exp (-t / 8) := by
  dsimp only
  let s := pulseExponent p
  let d := p + 1
  let r := 1 - s * t / 4
  let H := stripWidth s
  let line (u : ℝ) := (t : ℂ) + (u : ℂ) * Complex.I
  let A := tailComparisonCurve s t
  let F (w : ℂ) := Complex.I * verticalTailRhs d s w
  have hd : 0 < d := Nat.succ_pos p
  have hs : s = (d : ℝ)⁻¹ := pulseExponent_eq_inv_succ p
  have hs₀ : 0 < s := hs ▸ inv_pos.mpr (Nat.cast_pos.mpr hd)
  have ht₀ : 0 < t := by linarith only [ht]
  have hmax : s ≤ 1 / 16 := pulseExponent_le_of_tail_time hs₀.le ht hsmall
  have hst : s * t ≤ 1 := by linarith only [hsmall]
  have hH : H < 2 := (stripWidth_tail_bounds hs₀.le hmax).2.2
  have hline_mem {u : ℝ} (hu : u ∈ Icc 0 H) : line u ∈ ball (t : ℂ) 2 := by
    change dist ((t : ℂ) + (u : ℂ) * Complex.I) (t : ℂ) < 2
    rw [dist_tail_vertical_point, abs_of_nonneg hu.1]
    exact hu.2.trans_lt hH
  have habs {u : ℝ} (hu : u ∈ Icc 0 H) : |u| ≤ 2 := by
    rw [abs_of_nonneg hu.1]
    exact hu.2.trans hH.le
  have ha := norm_real_oscillator_tail_le_exp hp hη hscale hP hv hP₀ hv₀ ht htend
  obtain ⟨hr, hr₁, hrd, _, hLsmall⟩ := tail_radius_flow_bounds hd hs hmax ht htend ha
  let L : ℝ≥0 := ⟨2 * r ^ (d - 1), mul_nonneg (by norm_num) (pow_nonneg hr _)⟩
  have hL₁ : L ≤ 1 := by
    change 2 * r ^ (d - 1) ≤ 1
    linarith only [hLsmall]
  have hL : LipschitzOnWith L F (closedBall (0 : ℂ) r) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro w hw w' hw'
    have h := (lipschitzOnWith_verticalTailRhs hd hs hr hr₁ hrd).dist_le_mul w hw w' hw'
    simp only [F, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_I, one_mul]
    simpa only [dist_eq_norm] using h
  have hRline (u : ℝ) (hu : u ∈ Icc 0 H) :
      HasDerivAt (fun q => R (line q)) (F (R (line u))) u := by
    have hline : HasDerivAt (fun w : ℂ => (t : ℂ) + w * Complex.I) Complex.I (u : ℂ) := by
      simpa only [id, one_mul] using
        (((hasDerivAt_id (u : ℂ)).mul_const Complex.I).const_add (t : ℂ))
    simpa only [Function.comp_apply, F, line, mul_comm] using
      (((hR' _ (hline_mem hu)).comp (u : ℂ) hline).comp_ofReal)
  have hAline (u : ℝ) (hu : u ∈ Icc 0 H) :
      HasDerivAt A (deriv A u) u := by
    have h := hasDerivAt_tailComparisonCurve (s := s) ht₀ (habs hu)
    rw [h.deriv]
    exact h
  have hRnorm {u : ℝ} (hu : u ∈ Icc 0 H) : ‖R (line u)‖ ≤ r :=
    hRr _ (ball_subset_closedBall (hline_mem hu))
  have hAnorm (u : ℝ) : ‖A u‖ ≤ r := norm_tailComparisonCurve_le_radius hs₀.le ht hst
  have hinitial : ‖R (line 0) - A 0‖ ≤ 8 * s ^ 2 * t ^ 2 := by
    have hhalf : t < 1 / (2 * s) := by
      apply (lt_div_iff₀ (mul_pos zero_lt_two hs₀)).mpr
      nlinarith only [hsmall]
    have htime : |t| < pulseEnd s := by
      rw [abs_of_pos ht₀]
      exact hhalf.trans_le (inv_two_mul_le_pulseEnd hs₀)
    obtain ⟨x, hx, _⟩ := existsUnique_pulseMap_eq hs₀ htime
    have hprofile := (oscillator_at_pulseMap hp hη hscale hP hv hP₀ hv₀ x).1
    rw [hx] at hprofile
    simp only [line, A, tailComparisonCurve, tailComparisonLog, Complex.ofReal_zero,
      zero_mul, add_zero]
    rw [hR₀, hprofile]
    exact norm_pulse_amplitude_sub_exp_log_cosh_le hs₀ ht hsmall hx.symm
  have htraj : ‖R (line y) - A y‖ ≤ 144 * s ^ 2 * (1 + t) ^ 2 := by
    apply norm_tail_trajectory_sub_le (K := L) (F := F) (D := closedBall (0 : ℂ) r)
      (R := fun u => R (line u)) (A := A) (A' := deriv A) (s := s) (t := t) (H := H)
      (by linarith only [ht]) hH.le hL hL₁
    · exact fun u hu => (hRline u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hAline u hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [mem_closedBall, dist_zero_right]
      exact hRnorm ⟨hu.1, hu.2.le⟩
    · intro u _
      rw [mem_closedBall, dist_zero_right]
      exact hAnorm u
    · exact fun u hu => (hRline u ⟨hu.1, hu.2.le⟩).hasDerivWithinAt
    · exact fun u hu => (hAline u ⟨hu.1, hu.2.le⟩).hasDerivWithinAt
    · exact fun u hu => norm_tailComparisonCurve_residual_le hd hs ht (habs ⟨hu.1, hu.2.le⟩)
    · exact hinitial
    · exact hy
  refine ⟨htraj, ?_⟩
  change ‖(2 * (1 - (s : ℂ))) * R (line y) ^ (d - 2) -
    (2 * (1 - (s : ℂ))) * A y ^ (d - 2)‖ ≤ _
  have hcoef : ‖(2 * (1 - (s : ℂ)))‖ ≤ 2 := by
    rw [norm_mul, Complex.norm_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_of_nonneg (by linarith only [hmax])]
    linarith only [hs₀]
  have hdecay : r ^ (d - 2 - 1) ≤ Real.exp (-t / 8) := by
    rw [Nat.sub_sub]
    exact tail_radius_pow_le_exp hd hs hmax ht₀.le hst (by decide)
  have hdegree : ((d - 2 : ℕ) : ℝ) * s ≤ 1 := by
    have hle : ((d - 2 : ℕ) : ℝ) ≤ d := Nat.cast_le.mpr (Nat.sub_le d 2)
    have hmul : (d : ℝ) * s = 1 := by
      rw [hs, mul_inv_cancel₀ (Nat.cast_pos.mpr hd).ne']
    exact (mul_le_mul_of_nonneg_right hle hs₀.le).trans_eq hmul
  rw [← mul_sub, norm_mul]
  calc
    _ ≤ 2 * (((d - 2 : ℕ) : ℝ) * r ^ (d - 2 - 1) * ‖R (line y) - A y‖) :=
      mul_le_mul hcoef (norm_complex_pow_sub_pow_le_of_norm_le (hRnorm hy) (hAnorm y) (d - 2))
        (norm_nonneg _) (by norm_num)
    _ ≤ 2 * (((d - 2 : ℕ) : ℝ) * Real.exp (-t / 8) * (144 * s ^ 2 * (1 + t) ^ 2)) := by
      gcongr
    _ = (((d - 2 : ℕ) : ℝ) * s) * (288 * s * (1 + t) ^ 2 * Real.exp (-t / 8)) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hdegree

/-- The holomorphic tail disk of the actual oscillator has both comparison bounds
throughout the full vertical segment. The extension agrees locally on the real
axis with the normalized oscillator. -/
theorem exists_oscillator_tail_disk_with_comparison
    {p : ℕ} {P v : ℝ → ℝ} {η t : ℝ}
    (hp : 1 ≤ p) (hη : 0 < η)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hP : ∀ u, HasDerivAt P (v u) u) (hv : ∀ u, HasDerivAt v (-(P u ^ p)) u)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
    (ht : 64 ≤ t) (htend : t ≤ pulseEnd (pulseExponent p))
    (hsmall : 4 * pulseExponent p * t ≤ 1) :
    let s := pulseExponent p
    ∃ R : ℂ → ℂ, ContinuousOn R (closedBall (t : ℂ) 2) ∧
      R (t : ℂ) = (↑(P (t / η) / P 0) : ℂ) ∧
      (∀ z ∈ ball (t : ℂ) 2, HasDerivAt R (verticalTailRhs (p + 1) s (R z)) z) ∧
      (∀ᶠ u : ℝ in 𝓝 t, R (u : ℂ) = (↑(P (u / η) / P 0) : ℂ)) ∧
      (∀ z ∈ closedBall (t : ℂ) 2, ‖R z‖ ≤ 1 - s * t / 4) ∧
      ∀ y ∈ Icc 0 (stripWidth s),
        let z := (t : ℂ) + (y : ℂ) * Complex.I
        ‖R z - tailComparisonCurve s t y‖ ≤ 144 * s ^ 2 * (1 + t) ^ 2 ∧
          ‖(2 * (1 - (s : ℂ))) * R z ^ (p + 1 - 2) -
            (2 * (1 - (s : ℂ))) * tailComparisonCurve s t y ^ (p + 1 - 2)‖ ≤
            288 * s * (1 + t) ^ 2 * Real.exp (-t / 8) := by
  have hs : 0 ≤ pulseExponent p := by rw [pulseExponent]; positivity
  have hmax := pulseExponent_le_of_tail_time hs ht hsmall
  obtain ⟨R, hRc, hR₀, hR', hreal, _, hball⟩ :=
    exists_oscillator_tail_disk hp hη hscale hP hv hP₀ hv₀ hmax ht htend
  have hRr := fun z hz => (hball z hz).1
  exact ⟨R, hRc, hR₀, hR', hreal, hRr, fun _ hy =>
    oscillator_tail_trajectory_comparison hp hη hscale hP hv hP₀ hv₀ ht htend hsmall
      hR₀ hR' hRr hy⟩

end NLW
