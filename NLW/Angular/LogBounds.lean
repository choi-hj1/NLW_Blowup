module

public import NLW.Angular.LogCoefficient
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Real logarithmic Taylor bounds for the inward expansion

The finite Taylor remainder for the centered logarithmic expression is
controlled by its exact geometric derivative tail.
-/

public section

open Finset
open scoped BigOperators

namespace NLW

/-- The degree-`N` Taylor remainder of `z - log (1 + z)` at zero. -/
@[expose] noncomputable def logTaylorRemainder (N : ℕ) (z : ℝ) : ℝ :=
  z - Real.log (1 + z) - ∑ l ∈ Ico 2 (N + 1), (-1 : ℝ) ^ l * z ^ l / (l : ℝ)

private theorem cauchyPowCoeff_linear (a : ℝ) (l n : ℕ) :
    cauchyPowCoeff (fun j => if j = 1 then a else 0) l n =
      if n = l then a ^ l else 0 := by
  induction l generalizing n with
  | zero => simp only [cauchyPowCoeff_zero, pow_zero]
  | succ l ih =>
    rw [cauchyPowCoeff_succ]
    cases n with
    | zero => simp
    | succ n =>
      rw [sum_eq_single_of_mem 1 (mem_range.mpr (by omega))]
      · simp only [ite_true, Nat.succ_sub_one, ih, Nat.succ.injEq]
        split <;> simp only [pow_succ', mul_zero]
      · intro j _ hj
        rw [ite_eq_right hj, zero_mul]

/-- For a perturbation linear in the expansion parameter, the finite Taylor polynomial
is the sum of the corresponding coefficients from `logCoeff`. -/
theorem sum_logCoeff_linear (κ a : ℝ) (N : ℕ) :
    (∑ l ∈ Ico 2 (N + 1), logCoeff κ (fun j => if j = 1 then a else 0) l) =
      ∑ l ∈ Ico 2 (N + 1), (-1 : ℝ) ^ l * (κ * a) ^ l / (l : ℝ) := by
  apply sum_congr rfl
  intro l hl
  have hl₂ := (mem_Ico.mp hl).1
  have hscale : (fun j : ℕ => κ * (if j = 1 then a else 0)) =
      fun j => if j = 1 then κ * a else 0 := by
    funext j
    simp only [mul_ite, mul_zero]
  rw [logCoeff, hscale, sum_eq_single_of_mem l (mem_Ico.mpr ⟨hl₂, Nat.lt_succ_self l⟩)]
  · rw [cauchyPowCoeff_linear, ite_eq_left rfl]
    change ((((-1 : ℚ) ^ l / (l : ℚ)) : ℚ) : ℝ) * (κ * a) ^ l = _
    rw [Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]
    ring
  · intro j _ hj
    rw [cauchyPowCoeff_linear, ite_eq_right hj.symm, mul_zero]

/-- The Taylor remainder vanishes at the center. -/
@[simp] theorem logTaylorRemainder_zero (N : ℕ) : logTaylorRemainder N 0 = 0 := by
  have hsum : (∑ l ∈ Ico 2 (N + 1), (-1 : ℝ) ^ l * (0 : ℝ) ^ l / (l : ℝ)) = 0 := by
    apply sum_eq_zero
    intro l hl
    have hl₂ := (mem_Ico.mp hl).1
    rw [zero_pow (by omega), mul_zero, zero_div]
  rw [logTaylorRemainder, hsum, add_zero, Real.log_one, sub_zero, sub_zero]

/-- The derivative of the degree-`N` remainder is the exact geometric tail
`-(-z)^N / (1 + z)`, wherever `1 + z` is nonzero. -/
theorem hasDerivAt_logTaylorRemainder {N : ℕ} (hN : 1 ≤ N) {z : ℝ} (hz : 1 + z ≠ 0) :
    HasDerivAt (logTaylorRemainder N) (-(-z) ^ N / (1 + z)) z := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hN
  clear hN
  induction n with
  | zero =>
    have hlog := ((hasDerivAt_id' z).const_add 1).log hz
    have hfun : logTaylorRemainder 1 = fun x => x - Real.log (1 + x) := by
      funext x
      simp [logTaylorRemainder]
    rw [hfun]
    convert (hasDerivAt_id' z).sub hlog using 1
    dsimp
    rw [pow_one]
    field_simp
    ring
  | succ n ih =>
    have hfun : logTaylorRemainder ((1 + n) + 1) = fun x =>
        logTaylorRemainder (1 + n) x -
          (-1 : ℝ) ^ ((1 + n) + 1) * x ^ ((1 + n) + 1) / (((1 + n) + 1 : ℕ) : ℝ) := by
      funext x
      simp only [logTaylorRemainder, sum_Ico_succ_top (by omega : 2 ≤ (1 + n) + 1)]
      ring
    have hterm := (((hasDerivAt_pow ((1 + n) + 1) z).const_mul
      ((-1 : ℝ) ^ ((1 + n) + 1))).div_const (((1 + n) + 1 : ℕ) : ℝ))
    have hcast : (((1 + n) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    change HasDerivAt (logTaylorRemainder ((1 + n) + 1))
      (-(-z) ^ ((1 + n) + 1) / (1 + z)) z
    rw [hfun]
    convert ih.sub hterm using 1
    rw [Nat.add_sub_cancel]
    simp only [pow_succ (-z), pow_succ (-1 : ℝ)]
    field_simp
    ring

/-- On the closed half-unit interval, the absolute value of the derivative tail is
at most `2 * |z|^N`. -/
theorem abs_deriv_logTaylorRemainder_le {N : ℕ} (hN : 1 ≤ N) {z : ℝ}
    (hz : |z| ≤ 1 / 2) : |deriv (logTaylorRemainder N) z| ≤ 2 * |z| ^ N := by
  have hden : (1 / 2 : ℝ) ≤ 1 + z := by linarith [(abs_le.mp hz).1]
  have hpos : 0 < 1 + z := by linarith
  rw [(hasDerivAt_logTaylorRemainder hN hpos.ne').deriv, abs_div, abs_neg, abs_pow,
    abs_neg, abs_of_pos hpos]
  apply (div_le_iff₀ hpos).mpr
  calc
    |z| ^ N = (2 * |z| ^ N) * (1 / 2) := by ring
    _ ≤ (2 * |z| ^ N) * (1 + z) := mul_le_mul_of_nonneg_left hden (by positivity)

/-- For `|z| ≤ 1/2`, the finite Taylor remainder through degree `N ≥ 1` is bounded
by `2 * |z|^(N+1)`. -/
theorem abs_logTaylorRemainder_le {N : ℕ} (hN : 1 ≤ N) {z : ℝ} (hz : |z| ≤ 1 / 2) :
    |logTaylorRemainder N z| ≤ 2 * |z| ^ (N + 1) := by
  have hdiff : ∀ x ∈ Set.Icc (-|z|) |z|, DifferentiableAt ℝ (logTaylorRemainder N) x := by
    intro x hx
    have hx' : |x| ≤ |z| := abs_le.mpr hx
    have hpos : 0 < 1 + x := by linarith [(abs_le.mp (hx'.trans hz)).1]
    exact (hasDerivAt_logTaylorRemainder hN hpos.ne').differentiableAt
  have hbound : ∀ x ∈ Set.Icc (-|z|) |z|, ‖deriv (logTaylorRemainder N) x‖ ≤ 2 * |z| ^ N := by
    intro x hx
    have hx' : |x| ≤ |z| := abs_le.mpr hx
    rw [Real.norm_eq_abs]
    exact (abs_deriv_logTaylorRemainder_le hN (hx'.trans hz)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx' _) (by norm_num))
  have hzero : (0 : ℝ) ∈ Set.Icc (-|z|) |z| := abs_le.mp (by rw [abs_zero]; exact abs_nonneg z)
  have hmem : z ∈ Set.Icc (-|z|) |z| := abs_le.mp le_rfl
  have h := (convex_Icc (-|z|) |z|).norm_image_sub_le_of_norm_deriv_le hdiff hbound hzero hmem
  simpa only [logTaylorRemainder_zero, sub_zero, Real.norm_eq_abs, pow_succ, mul_assoc] using h

/-- Centering at the stationary velocity `R = 1 / κ` gives the exact logarithmic
identity for positive `κ` and `R`. -/
theorem centered_velocity_log_eq {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) :
    κ * R - Real.log R - 1 - Real.log κ =
      κ * (R - 1 / κ) - Real.log (1 + κ * (R - 1 / κ)) := by
  have hcenter : κ * (R - 1 / κ) = κ * R - 1 := by
    field_simp [hκ.ne']
  rw [hcenter, show 1 + (κ * R - 1) = κ * R by ring, Real.log_mul hκ.ne' hR.ne']
  ring

/-- The finite centered velocity expansion has a remainder bounded by the next
power of the scaled velocity perturbation. -/
theorem abs_centered_velocity_log_sub_sum_le {N : ℕ} (hN : 1 ≤ N) {κ R : ℝ}
    (hκ : 0 < κ) (hsmall : |κ * (R - 1 / κ)| ≤ 1 / 2) :
    |κ * R - Real.log R - 1 - Real.log κ -
        ∑ l ∈ Ico 2 (N + 1), (-1 : ℝ) ^ l * (κ * (R - 1 / κ)) ^ l / (l : ℝ)| ≤
      2 * |κ * (R - 1 / κ)| ^ (N + 1) := by
  have hcenter : κ * (R - 1 / κ) = κ * R - 1 := by
    field_simp [hκ.ne']
  have hprod : 0 < κ * R := by linarith [(abs_le.mp hsmall).1, hcenter]
  have hR : 0 < R := pos_of_mul_pos_right hprod hκ.le
  rw [centered_velocity_log_eq hκ hR]
  exact abs_logTaylorRemainder_le hN hsmall

end NLW
