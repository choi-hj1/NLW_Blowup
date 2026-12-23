module

public import NLW.Oscillator.TailRadius
public import Mathlib.Analysis.Analytic.Basic

import NLW.Oscillator.TailLimiting
import NLW.Oscillator.TailTrajectory
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Analytic disks and translated comparison on the oscillator tail

The local analytic continuation of the scaled potential gives the comparison
on each vertical segment. Past the pulse endpoint the zero extension is
compared directly with the translated limiting potential.
-/

public section

open Filter Metric Set
open scoped Topology

namespace NLW

private theorem norm_tail_limiting_potential_le_exp {t y : ℝ} (ht : 64 ≤ t) :
    ‖(2 : ℂ) / Complex.cosh ((t : ℂ) + (y : ℂ) * Complex.I) ^ 2‖ ≤
      2 * Real.exp (-t / 8) :=
  (norm_tail_limiting_potential_le ht).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [ht])) (by norm_num))

private theorem four_le_tail_weight {s t : ℝ} (hs : 0 ≤ s)
    (hlarge : 1 ≤ 4 * s * t) : 4 ≤ 800 * s * (1 + t) ^ 2 := by
  have ht' : 4 * t ≤ (1 + t) ^ 2 := by nlinarith only [sq_nonneg (t - 1)]
  have hw : 1 ≤ s * (1 + t) ^ 2 := by
    nlinarith only [hlarge, mul_le_mul_of_nonneg_left ht' hs]
  nlinarith only [hw]

/-- For every real center from `64` through the pulse endpoint, the scaled
Hill potential has an analytic extension on the disk of radius two. Its real
germ is the scaled potential, and the disk contains the full vertical segment
where the translated comparison holds. The closed disk also has the crude
exponential bound on the potential. -/
theorem exists_oscillator_tail_potential_disk
    {p : ℕ} {P v : ℝ → ℝ} {η t : ℝ}
    (hp : 1 ≤ p) (hη : 0 < η)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hP : ∀ u, HasDerivAt P (v u) u) (hv : ∀ u, HasDerivAt v (-(P u ^ p)) u)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
    (hmax : pulseExponent p ≤ 1 / 16)
    (ht : 64 ≤ t) (htend : t ≤ pulseEnd (pulseExponent p)) :
    let s := pulseExponent p
    ∃ W : ℂ → ℂ, AnalyticOnNhd ℂ W (ball (t : ℂ) 2) ∧
      (∀ᶠ u : ℝ in 𝓝 t, W (u : ℂ) = (((p : ℝ) * P (u / η) ^ (p - 1) / η ^ 2 : ℝ) : ℂ)) ∧
      (∀ z ∈ closedBall (t : ℂ) 2, ‖W z‖ ≤ 2 * Real.exp (-t / 8)) ∧
      ∀ y ∈ Icc 0 (stripWidth s),
        let z := (t : ℂ) + (y : ℂ) * Complex.I
        z ∈ ball (t : ℂ) 2 ∧
          ‖W z - 2 / Complex.cosh
            ((t : ℂ) + ((y - (stripWidth s - Real.pi / 2) : ℝ) : ℂ) * Complex.I) ^ 2‖ ≤
            800 * s * (1 + t) ^ 2 * Real.exp (-t / 8) := by
  dsimp only
  let s := pulseExponent p
  have hs : s = ((p + 1 : ℕ) : ℝ)⁻¹ := by
    change pulseExponent p = _
    rw [pulseExponent, Nat.cast_add, Nat.cast_one, one_div]
  have hs₀ : 0 ≤ s := by rw [hs]; positivity
  obtain ⟨R, _, hR₀, hR', hreal, hline, hbounds⟩ :=
    exists_oscillator_tail_disk hp hη hscale hP hv hP₀ hv₀ hmax ht htend
  let W (z : ℂ) := (2 * (1 - (s : ℂ))) * R z ^ (p + 1 - 2)
  have hW (z : ℂ) (hz : z ∈ closedBall (t : ℂ) 2) :
      ‖W z‖ ≤ 2 * Real.exp (-t / 8) := (hbounds z hz).2.2.2
  refine ⟨W, ?_, ?_, hW, ?_⟩
  · apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    intro z hz
    exact (((hR' z hz).pow _).const_mul _).differentiableAt.differentiableWithinAt
  · have hcoef : (p : ℝ) * P 0 ^ (p - 1) / η ^ 2 = 2 * (1 - s) := by
      change _ = 2 * (1 - pulseExponent p)
      apply (div_eq_iff (pow_ne_zero 2 hη.ne')).2
      have hd : (p : ℝ) + 1 ≠ 0 := by positivity
      rw [hscale, pulseExponent]
      field_simp [hd]
      ring
    have hdegree : p + 1 - 2 = p - 1 := by omega
    filter_upwards [hreal] with u hu
    dsimp only [W]
    rw [hu, hdegree]
    have heq : 2 * (1 - s) * (P (u / η) / P 0) ^ (p - 1) =
        (p : ℝ) * P (u / η) ^ (p - 1) / η ^ 2 := by
      rw [div_pow, ← hcoef]
      field_simp [pow_ne_zero _ hP₀.ne', hη.ne']
    exact_mod_cast heq
  · intro y hy
    refine ⟨hline y hy, ?_⟩
    by_cases hsmall : 4 * s * t ≤ 1
    · have htraj := (oscillator_tail_trajectory_comparison hp hη hscale hP hv hP₀ hv₀
          ht htend hsmall hR₀ hR' (fun z hz => (hbounds z hz).1) hy).2
      have hlimit := norm_tail_comparison_potential_sub_shift_le
        (d := p + 1) (by omega) hs hmax ht hy.1
        (hy.2.trans (stripWidth_tail_bounds hs₀ hmax).2.2.le)
      refine (norm_sub_le_norm_sub_add_norm_sub _
        ((2 * (1 - (s : ℂ))) * tailComparisonCurve s t y ^ (p + 1 - 2)) _).trans ?_
      calc
        _ ≤ 288 * s * (1 + t) ^ 2 * Real.exp (-t / 8) +
            s * (1 + t) ^ 2 * Real.exp (-t / 8) := add_le_add htraj hlimit
        _ = 289 * (s * (1 + t) ^ 2 * Real.exp (-t / 8)) := by ring
        _ ≤ 800 * s * (1 + t) ^ 2 * Real.exp (-t / 8) := by
          rw [show 800 * s * (1 + t) ^ 2 * Real.exp (-t / 8) =
            800 * (s * (1 + t) ^ 2 * Real.exp (-t / 8)) by ring]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    · calc
        _ ≤ ‖W ((t : ℂ) + (y : ℂ) * Complex.I)‖ +
            ‖(2 : ℂ) / Complex.cosh
              ((t : ℂ) + ((y - (stripWidth s - Real.pi / 2) : ℝ) : ℂ) * Complex.I) ^ 2‖ :=
          norm_sub_le _ _
        _ ≤ 2 * Real.exp (-t / 8) + 2 * Real.exp (-t / 8) :=
          add_le_add (hW _ (ball_subset_closedBall (hline y hy)))
            (norm_tail_limiting_potential_le_exp ht)
        _ = 4 * Real.exp (-t / 8) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (four_le_tail_weight hs₀ (lt_of_not_ge hsmall).le) (Real.exp_pos _).le

/-- Beyond the pulse endpoint the truncated value is zero. Its difference
from the translated limiting potential has the same tail envelope at every
height. -/
theorem norm_zero_sub_shifted_limiting_potential_le_of_pulseEnd_lt
    {s t y : ℝ} (hs : 0 < s) (ht : 64 ≤ t) (hend : pulseEnd s < t) :
    ‖(0 : ℂ) - 2 / Complex.cosh
      ((t : ℂ) + ((y - (stripWidth s - Real.pi / 2) : ℝ) : ℂ) * Complex.I) ^ 2‖ ≤
        800 * s * (1 + t) ^ 2 * Real.exp (-t / 8) := by
  have hst := (div_lt_iff₀ (mul_pos zero_lt_two hs)).mp
    ((inv_two_mul_le_pulseEnd hs).trans_lt hend)
  have hweight := four_le_tail_weight hs.le (t := t) (by nlinarith only [hst])
  rw [zero_sub, norm_neg]
  exact (norm_tail_limiting_potential_le_exp ht).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hweight]) (Real.exp_pos _).le)

end NLW
