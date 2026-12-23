module

public import NLW.Angular.SmoothHeat
public import NLW.Angular.KernelRotation

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rotation derivatives of the smooth spherical heat series -/

public section

open scoped ContDiff

namespace NLW

/-- At every nonnegative heat time, differentiating along a plane rotation
commutes with the Legendre heat series of smooth ambient data. -/
theorem hasDerivAt_smoothHeat_rotPlane (r : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (i j : Fin 3) (hij : i ≠ j) (x : UnitSphere) (s : ℝ) :
    HasDerivAt (fun y => smoothHeat r t f (sphereMap (rotPlane i j hij y) x))
      (smoothHeat r t (angularDerivative i j f) (sphereMap (rotPlane i j hij s) x)) s := by
  let w (l : ℕ) := (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen r l) * t)
  let F (l : ℕ) (y : ℝ) :=
    w l * zonalIntegral (legendre l) f (sphereMap (rotPlane i j hij y) x : Space)
  let D (l : ℕ) (y : ℝ) :=
    w l * zonalIntegral (legendre l) (angularDerivative i j f)
      (sphereMap (rotPlane i j hij y) x : Space)
  have hD (l : ℕ) (y : ℝ) : HasDerivAt (F l) (D l y) y :=
    (hasDerivAt_zonalIntegral_rotPlane (contDiff_legendre l).continuous hf
      i j hij (x : Space) y).const_mul (w l)
  obtain ⟨C, _, hC⟩ :=
    exists_bound_zonalIntegral_legendre_mul_pow (contDiff_angular_derivative hf i j) 3
  have hsum : Summable (fun l : ℕ => ((1 + (l : ℝ)) ^ 2)⁻¹) := by
    have h := (Real.summable_nat_pow_inv (p := 2)).2 (by norm_num)
    have hshift := h.comp_injective Nat.succ_injective
    change Summable (fun l : ℕ => ((l.succ : ℝ) ^ 2)⁻¹) at hshift
    simpa only [Nat.cast_succ, add_comm (1 : ℝ)] using hshift
  have hbound (l : ℕ) (y : ℝ) : ‖D l y‖ ≤ 2 * C * ((1 + (l : ℝ)) ^ 2)⁻¹ := by
    have hw : |w l| ≤ 2 * (1 + (l : ℝ)) := by
      have h := abs_zonalHeat_weighted_le_at_start (r := r) ht 0 0 l
      simp only [pow_zero, mul_one, mul_zero, Real.exp_zero] at h
      exact h.trans (by linarith)
    dsimp only [D]
    rw [Real.norm_eq_abs, abs_mul]
    apply (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc
      _ = 2 * (|zonalIntegral (legendre l) (angularDerivative i j f)
          (sphereMap (rotPlane i j hij y) x : Space)| * (1 + (l : ℝ)) ^ 3) := by ring
      _ ≤ 2 * C := mul_le_mul_of_nonneg_left (hC l _) zero_le_two
  have hF : Summable (fun l => F l s) :=
    summable_smoothHeat r ht hf (sphereMap (rotPlane i j hij s) x)
  exact hasDerivAt_tsum (hsum.mul_left _) hD hbound hF s

end NLW
