module

public import NLW.Oscillator.PulseGlobal
public import Mathlib.Analysis.ODE.Gronwall

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Quantitative comparison of oscillator tail trajectories -/

public section

open Metric Set
open scoped NNReal

namespace NLW

/-- For two complex trajectories in a common state set, the tail initial error and residual
give a uniform comparison bound up to height two. -/
theorem norm_tail_trajectory_sub_le {F : ℂ → ℂ} {D : Set ℂ} {K : ℝ≥0}
    {R A A' : ℝ → ℂ} {s t H : ℝ} (ht : 1 ≤ t) (hH : H ≤ 2)
    (hF : LipschitzOnWith K F D) (hK : K ≤ 1)
    (hR : ContinuousOn R (Icc 0 H)) (hA : ContinuousOn A (Icc 0 H))
    (hRD : MapsTo R (Ico 0 H) D) (hAD : MapsTo A (Ico 0 H) D)
    (hR' : ∀ y ∈ Ico 0 H, HasDerivWithinAt R (F (R y)) (Ici y) y)
    (hA' : ∀ y ∈ Ico 0 H, HasDerivWithinAt A (A' y) (Ici y) y)
    (hε : ∀ y ∈ Ico 0 H, ‖A' y - F (A y)‖ ≤ 8 * s ^ 2 * (t + 3))
    (h₀ : ‖R 0 - A 0‖ ≤ 8 * s ^ 2 * t ^ 2)
    {y : ℝ} (hy : y ∈ Icc 0 H) :
    ‖R y - A y‖ ≤ 144 * s ^ 2 * (1 + t) ^ 2 := by
  have hK' : (K : ℝ) ≤ 1 := by exact_mod_cast hK
  have hderiv (z : ℝ) (hz : z ∈ Ico 0 H) :
      ‖F (R z) - A' z‖ ≤ 1 * ‖R z - A z‖ + 8 * s ^ 2 * (t + 3) := by
    have hdist := hF.dist_le_mul (R z) (hRD hz) (A z) (hAD hz)
    simp only [dist_eq_norm] at hdist
    have hlip := hdist.trans (mul_le_mul_of_nonneg_right hK' (norm_nonneg (R z - A z)))
    have hres : ‖F (A z) - A' z‖ ≤ 8 * s ^ 2 * (t + 3) := by
      rw [norm_sub_rev]
      exact hε z hz
    have htri := dist_triangle (F (R z)) (F (A z)) (A' z)
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at htri
    exact htri.trans (add_le_add hlip hres)
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (hR.fun_sub hA)
    (fun z hz => (hR' z hz).sub (hA' z hz)) h₀ hderiv y hy
  simp only [sub_zero, gronwallBound_of_K_ne_0 one_ne_zero, one_mul, div_one] at hg
  have he₁ : Real.exp 1 ≤ 3 := by
    simpa only [show (2 + 1 : ℝ) = 3 by norm_num,
      show (2 - 1 : ℝ) = 1 by norm_num, div_one] using
      (Real.exp_le_two_add_div_two_sub (x := 1) (by norm_num) (by norm_num))
  have he₂ : Real.exp 2 ≤ 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, ← pow_two]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le he₁ 2).trans_eq (by norm_num)
  have he := (Real.exp_le_exp.mpr (hy.2.trans hH)).trans he₂
  have hε₀ : 0 ≤ 8 * s ^ 2 * (t + 3) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg s)) (by linarith only [ht])
  have hδ₀ : 0 ≤ 8 * s ^ 2 * t ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg s)) (sq_nonneg t)
  have hpoly : 8 * t ^ 2 * 9 + 8 * (t + 3) * 8 ≤ 144 * (1 + t) ^ 2 := by
    nlinarith only [ht, sq_nonneg t]
  calc
    ‖R y - A y‖ ≤ _ := hg
    _ ≤ 8 * s ^ 2 * t ^ 2 * 9 + 8 * s ^ 2 * (t + 3) * 8 :=
      add_le_add (mul_le_mul_of_nonneg_left he hδ₀)
        (mul_le_mul_of_nonneg_left (by linarith only [he]) hε₀)
    _ = s ^ 2 * (8 * t ^ 2 * 9 + 8 * (t + 3) * 8) := by ring
    _ ≤ s ^ 2 * (144 * (1 + t) ^ 2) := mul_le_mul_of_nonneg_left hpoly (sq_nonneg s)
    _ = _ := by ring

/-- The real pulse amplitude changes by at most twice the pulse parameter times the
coordinate displacement. -/
theorem abs_pulse_amplitude_sub_le {s x t : ℝ} (hs : 0 ≤ s) :
    |Real.cosh x ^ (-2 * s) - Real.cosh t ^ (-2 * s)| ≤ 2 * s * |x - t| := by
  have hderiv (v : ℝ) :
      HasDerivAt (fun u => Real.exp ((-2 * s) * Real.log (Real.cosh u)))
        (Real.exp ((-2 * s) * Real.log (Real.cosh v)) * ((-2 * s) * Real.tanh v)) v := by
    have hlog := (Real.hasDerivAt_cosh v).log (Real.cosh_pos v).ne'
    rw [← Real.tanh_eq_sinh_div_cosh] at hlog
    exact (hlog.const_mul (-2 * s)).exp
  have hbound (v : ℝ) :
      ‖Real.exp ((-2 * s) * Real.log (Real.cosh v)) * ((-2 * s) * Real.tanh v)‖ ≤ 2 * s := by
    have he : Real.exp ((-2 * s) * Real.log (Real.cosh v)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hs])
          (Real.log_nonneg (Real.one_le_cosh v)))
    have hscale : 0 ≤ 2 * s := mul_nonneg (by norm_num) hs
    have habs : |-2 * s| = 2 * s := by
      rw [neg_mul, abs_neg, abs_of_nonneg hscale]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), habs]
    calc
      _ ≤ 1 * (2 * s * 1) := mul_le_mul he
        (mul_le_mul_of_nonneg_left (Real.abs_tanh_lt_one v).le hscale)
        (mul_nonneg hscale (abs_nonneg _)) zero_le_one
      _ = 2 * s := by ring
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v _ => (hderiv v).hasDerivWithinAt) (fun v _ => hbound v)
    (mem_univ t) (mem_univ x)
  simpa only [Real.norm_eq_abs, Real.rpow_def_of_pos (Real.cosh_pos _), mul_comm] using h

/-- At the real pulse time, the pulse amplitude and the comparison exponential at height zero
obey the quadratic initial error bound. -/
theorem norm_pulse_amplitude_sub_exp_log_cosh_le {s t x : ℝ}
    (hs : 0 < s) (ht : 64 ≤ t) (hsmall : 4 * s * t ≤ 1) (htx : t = pulseMap s x) :
    ‖((Real.cosh x ^ (-2 * s) : ℝ) : ℂ) -
      Complex.exp ((-2 * (s : ℂ)) * Complex.log (Complex.cosh (t : ℂ)))‖ ≤
      8 * s ^ 2 * t ^ 2 := by
  have hx : 0 ≤ x := by
    apply (strictMono_pulseMap s).le_iff_le.mp
    rw [pulseMap_zero, ← htx]
    linarith only [ht]
  have hxt : |x - t| ≤ 4 * s * t ^ 2 := by
    rw [htx]
    exact abs_sub_pulseMap_le_of_four_mul_le_one hs hx (htx ▸ hsmall)
  have hA : Complex.exp ((-2 * (s : ℂ)) * Complex.log (Complex.cosh (t : ℂ))) =
      ((Real.cosh t ^ (-2 * s) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cosh, ← Complex.ofReal_log (Real.cosh_pos t).le,
      Real.rpow_def_of_pos (Real.cosh_pos t), Complex.ofReal_exp, Complex.ofReal_mul]
    push_cast
    exact congrArg Complex.exp (mul_comm _ _)
  rw [hA, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ 2 * s * |x - t| := abs_pulse_amplitude_sub_le hs.le
    _ ≤ 2 * s * (4 * s * t ^ 2) := mul_le_mul_of_nonneg_left hxt (by linarith only [hs])
    _ = _ := by ring

/-- Raising two points in a complex disk to a natural power is Lipschitz with the
radius-dependent factor given by the derivative of that power. -/
theorem norm_complex_pow_sub_pow_le_of_norm_le {z w : ℂ} {r : ℝ}
    (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) (n : ℕ) :
    ‖z ^ n - w ^ n‖ ≤ (n : ℝ) * r ^ (n - 1) * ‖z - w‖ := by
  have hmem {u : ℂ} : u ∈ closedBall (0 : ℂ) r ↔ ‖u‖ ≤ r := by
    rw [mem_closedBall, dist_zero_right]
  apply (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hasDerivAt_pow n u).hasDerivWithinAt) _ (hmem.mpr hw) (hmem.mpr hz)
  intro u hu
  rw [norm_mul, Complex.norm_natCast, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) (hmem.mp hu) _)
    (Nat.cast_nonneg n)

end NLW
