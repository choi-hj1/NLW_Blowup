module

public import NLW.Angular.ZonalBound

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Decay of compactly supported zonal spectral kernels -/

public section

open scoped ContDiff

namespace NLW

private theorem decay_of_weighted_bound {t b M C : ℝ} (ht : 0 ≤ t) (hb₀ : 0 ≤ b)
    (hM : 0 ≤ M) (hC : 1 ≤ C) (hb : b ≤ M) (hw : 1 ≤ t → t ^ 2 * b ≤ C * M) :
    b ≤ 4 * C * M / (1 + t) ^ 2 := by
  apply (le_div_iff₀ (pow_pos (add_pos_of_pos_of_nonneg zero_lt_one ht) _)).mpr
  by_cases h : t ≤ 1
  · have hsq : (1 + t) ^ 2 ≤ 4 := by
      simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
        pow_le_pow_left₀ (add_nonneg zero_le_one ht) (show 1 + t ≤ 2 by linarith) 2
    calc
      _ ≤ M * 4 := mul_le_mul hb hsq (sq_nonneg _) hM
      _ = 4 * (1 * M) := by ring
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC hM) (by norm_num)
  · have hlarge := (le_of_not_ge h)
    have hsq : (1 + t) ^ 2 ≤ (2 * t) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg zero_le_one ht) (by linarith only [hlarge]) 2
    calc
      _ ≤ b * (2 * t) ^ 2 := mul_le_mul_of_nonneg_left hsq hb₀
      _ = 4 * (t ^ 2 * b) := by ring
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hw hlarge) (by norm_num)

/-- Two small coefficient differences give quadratic decay in
`1 + L²(1-x)` for the kernel and for its tangential derivative. -/
theorem compact_zonal_kernel_bounds {L : ℕ} {a : ℕ → ℝ} {A x : ℝ}
    (hL : 1 ≤ L) (ha : ∀ j, |a j| ≤ A) (hsupport : ∀ j ≥ L, a j = 0)
    (hDiff : ∀ j, |(zonalDifference^[2]) a j| ≤ A / (L : ℝ) ^ 4) (hx : |x| ≤ 1) :
    |zonalSum L a x| ≤ 252 * (L : ℝ) ^ 2 * A / (1 + (L : ℝ) ^ 2 * (1 - x)) ^ 2 ∧
      Real.sqrt (1 - x ^ 2) * |deriv (zonalSum L a) x| ≤
        252 * (L : ℝ) ^ 3 * A / (1 + (L : ℝ) ^ 2 * (1 - x)) ^ 2 := by
  let l : ℝ := L
  let s := 1 - x
  let t := l ^ 2 * s
  let root := Real.sqrt (1 - x ^ 2)
  let f := zonalSum L a
  let g := fun y => (1 - y) ^ 2 * f y
  let b := |f x|
  let V := root * |deriv f x|
  have hl : 1 ≤ l := by
    change (1 : ℝ) ≤ (L : ℝ)
    exact_mod_cast hL
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hA : 0 ≤ A := (abs_nonneg _).trans (ha 0)
  have hs : 0 ≤ s := sub_nonneg.mpr (abs_le.mp hx).2
  have ht : 0 ≤ t := mul_nonneg (sq_nonneg _) hs
  have hroot : 0 ≤ root := Real.sqrt_nonneg _
  have hb₀ : 0 ≤ b := abs_nonneg _
  have hV₀ : 0 ≤ V := mul_nonneg hroot (abs_nonneg _)
  have hb : b ≤ l ^ 2 * A := abs_zonalSum_le (fun j _ => ha j) hx
  have hV : V ≤ l ^ 3 * A := sqrt_mul_abs_deriv_zonalSum_le (fun j _ => ha j) hx
  obtain ⟨hb₂, hV₂⟩ := one_sub_pow_mul_zonalSum_bounds hsupport (fun j _ => hDiff j) hx
  simp only [Nat.cast_add, Nat.cast_ofNat] at hb₂ hV₂
  change |s ^ 2 * f x| ≤ (l + 2) ^ 2 * (A / l ^ 4) at hb₂
  change root * |deriv g x| ≤ (l + 2) ^ 3 * (A / l ^ 4) at hV₂
  have hdiff_nonneg : 0 ≤ A / l ^ 4 := div_nonneg hA (pow_nonneg hl₀.le _)
  have hL2 : l + 2 ≤ 3 * l := by linarith only [hl]
  have hclear (k : ℕ) : l ^ 4 * ((3 * l) ^ k * (A / l ^ 4)) = (3 * l) ^ k * A := by
    rw [mul_left_comm, mul_div_cancel₀ _ (pow_ne_zero _ hl₀.ne')]
  have hb₂' : l ^ 4 * (s ^ 2 * b) ≤ 9 * l ^ 2 * A := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)] at hb₂
    calc
      _ ≤ l ^ 4 * ((l + 2) ^ 2 * (A / l ^ 4)) :=
        mul_le_mul_of_nonneg_left hb₂ (pow_nonneg hl₀.le _)
      _ ≤ l ^ 4 * ((3 * l) ^ 2 * (A / l ^ 4)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith only [hl]) hL2 2) hdiff_nonneg)
        (pow_nonneg hl₀.le _)
      _ = _ := by rw [hclear]; ring
  have hV₂' : l ^ 4 * (root * |deriv g x|) ≤ 27 * l ^ 3 * A := by
    calc
      _ ≤ l ^ 4 * ((l + 2) ^ 3 * (A / l ^ 4)) :=
        mul_le_mul_of_nonneg_left hV₂ (pow_nonneg hl₀.le _)
      _ ≤ l ^ 4 * ((3 * l) ^ 3 * (A / l ^ 4)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith only [hl]) hL2 3) hdiff_nonneg)
        (pow_nonneg hl₀.le _)
      _ = _ := by rw [hclear]; ring
  have hfd : HasDerivAt f (deriv f x) x := by
    apply DifferentiableAt.hasDerivAt
    have hf : ContDiff ℝ ∞ f :=
      ContDiff.sum fun j _ => contDiff_const.mul (contDiff_legendre j)
    exact hf.differentiable (by simp) x
  have hgd : deriv g x = -(2 * s) * f x + s ^ 2 * deriv f x := by
    have hsD : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id' x).const_sub 1
    have h := ((hsD.fun_pow 2).fun_mul hfd).deriv
    simpa only [g, s, Nat.cast_ofNat, Nat.reduceSub, pow_one, id_eq, mul_neg_one, neg_mul] using h
  have hVw (hlarge : 1 ≤ t) : t ^ 2 * V ≤ 63 * (l ^ 3 * A) := by
    have hrs : root ≤ 2 * l * s := by
      apply (sq_le_sq₀ hroot (mul_nonneg (mul_nonneg zero_le_two hl₀.le) hs)).mp
      have hls : s ≤ l ^ 2 * s ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right hlarge hs
        dsimp only [t] at hm
        nlinarith only [hm]
      calc
        root ^ 2 = s * (1 + x) := by
          change (Real.sqrt (1 - x ^ 2)) ^ 2 = _
          rw [Real.sq_sqrt (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr hx))]
          dsimp only [s]
          ring
        _ ≤ 2 * s := by
          rw [mul_comm 2]
          exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp hx).2]) hs
        _ ≤ _ := by nlinarith only [hls, hs]
    have hprod : |s ^ 2 * deriv f x| ≤ |deriv g x| + 2 * s * b := by
      rw [show s ^ 2 * deriv f x = deriv g x + 2 * s * f x by rw [hgd]; ring]
      calc
        _ ≤ |deriv g x| + |2 * s * f x| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_of_nonneg (mul_nonneg zero_le_two hs)]
    have hExtra : l ^ 4 * (root * (2 * s * b)) ≤ 36 * l ^ 3 * A := by
      calc
        _ ≤ l ^ 4 * ((2 * l * s) * (2 * s * b)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hrs (mul_nonneg (mul_nonneg zero_le_two hs) hb₀))
          (pow_nonneg hl₀.le _)
        _ = (4 * l) * (l ^ 4 * (s ^ 2 * b)) := by ring
        _ ≤ (4 * l) * (9 * l ^ 2 * A) :=
          mul_le_mul_of_nonneg_left hb₂' (mul_nonneg (by norm_num) hl₀.le)
        _ = _ := by ring
    calc
      t ^ 2 * V = l ^ 4 * (root * |s ^ 2 * deriv f x|) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        dsimp only [t, V]
        ring
      _ ≤ l ^ 4 * (root * (|deriv g x| + 2 * s * b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod hroot) (pow_nonneg hl₀.le _)
      _ = l ^ 4 * (root * |deriv g x|) + l ^ 4 * (root * (2 * s * b)) := by ring
      _ ≤ 27 * l ^ 3 * A + 36 * l ^ 3 * A := add_le_add hV₂' hExtra
      _ = _ := by ring
  have hbw : t ^ 2 * b ≤ 63 * (l ^ 2 * A) := by
    rw [show t ^ 2 * b = l ^ 4 * (s ^ 2 * b) by dsimp only [t]; ring]
    exact hb₂'.trans (by nlinarith only [mul_nonneg (sq_nonneg l) hA])
  have hval := decay_of_weighted_bound ht hb₀ (mul_nonneg (sq_nonneg l) hA)
    (by norm_num : (1 : ℝ) ≤ 63) hb (fun _ => hbw)
  have hder := decay_of_weighted_bound ht hV₀ (mul_nonneg (pow_nonneg hl₀.le _) hA)
    (by norm_num : (1 : ℝ) ≤ 63) hV hVw
  have hBoth := And.intro hval hder
  change b ≤ 252 * l ^ 2 * A / (1 + t) ^ 2 ∧ V ≤ 252 * l ^ 3 * A / (1 + t) ^ 2
  simpa only [show (4 : ℝ) * 63 = 252 by norm_num, ← mul_assoc] using hBoth

end NLW
