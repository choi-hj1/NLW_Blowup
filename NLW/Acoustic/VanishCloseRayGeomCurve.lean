module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # First derivatives of the ray coefficients along a curve

The two expansions (7.17), `C = 1 / (2 R) + O(α)` and the one of `b`, each with one derivative. The
coefficients `b = 2 - 2 w R / H`, `C = β w² / H`, `U = (w β / H) V` of (7.10) are followed along a
curve on which the slow derivative `g` of the profile, its radial coefficient `R`, its angular
gradient `V` and `κ` are differentiable. All constants are numerical powers of one bound `P`.

* `ray_coefficients_curve`: the three coefficients.
-/

public section

open InnerProductSpace

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The angular factor `β = (1 - lam)² / (1 - lam κ)²` along a curve. -/
private theorem ray_beta_curve {lam P S t κ' : ℝ} {κ : ℝ → ℝ} (hl : 0 < lam) (hP : 1 ≤ P)
    (hs : 100 * (lam * P) ≤ 1) (hκ : |κ t| ≤ P) (hκ' : |κ'| ≤ S) (dκ : HasDerivAt κ κ' t) :
    ∃ β', HasDerivAt (fun s ↦ (1 - lam) ^ 2 / (1 - lam * κ s) ^ 2) β' t ∧
      |β'| ≤ 3 * lam * S ∧ |(1 - lam) ^ 2 / (1 - lam * κ t) ^ 2 - 1| ≤ 5 * lam * P := by
  have hS : 0 ≤ S := (abs_nonneg _).trans hκ'
  have hlk : |lam * κ t| ≤ lam * P := by
    rw [abs_mul, abs_of_pos hl]
    exact mul_le_mul_of_nonneg_left hκ hl.le
  obtain ⟨h₁, h₂⟩ := abs_le.mp hlk
  have hl₁ : lam ≤ lam * P := le_mul_of_one_le_right hl.le hP
  set d := 1 - lam * κ t with hd
  have hd₁ : 99 / 100 ≤ d := by linarith only [hd, h₂, hs]
  have hd₂ : d ≤ 101 / 100 := by linarith only [hd, h₁, hs]
  have hd₀ : 0 < d := by linarith only [hd₁]
  have hm₀ : 0 ≤ 1 - lam := by linarith only [hl₁, hs]
  have hm₁ : (1 - lam) ^ 2 ≤ 1 := pow_le_one₀ hm₀ (by linarith only [hl])
  have dd : HasDerivAt (fun s ↦ 1 - lam * κ s) (-(lam * κ')) t :=
    HasDerivAt.const_sub 1 (dκ.const_mul lam)
  have h := (hasDerivAt_const t ((1 - lam) ^ 2)).fun_div (dd.fun_pow 2) (pow_ne_zero 2 hd₀.ne')
  refine ⟨_, h, ?_, ?_⟩
  · have e : (0 * (1 - lam * κ t) ^ 2 - (1 - lam) ^ 2 *
        (((2 : ℕ) : ℝ) * (1 - lam * κ t) ^ (2 - 1) * -(lam * κ'))) / ((1 - lam * κ t) ^ 2) ^ 2 =
          (1 - lam) ^ 2 * (2 / d ^ 3) * (lam * κ') := by
      rw [← hd]
      field_simp
      norm_num
      ring
    rw [e, abs_mul, abs_mul lam, abs_of_pos hl,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) (by positivity))]
    have h3 : 2 / d ^ 3 ≤ 3 := by
      rw [div_le_iff₀ (by positivity)]
      have := pow_le_pow_left₀ (by norm_num) hd₁ 3
      norm_num at this
      linarith only [this]
    calc (1 - lam) ^ 2 * (2 / d ^ 3) * (lam * |κ'|) ≤ 1 * 3 * (lam * S) := by gcongr
      _ = 3 * lam * S := by ring
  · have e : (1 - lam) ^ 2 / d ^ 2 - 1 = lam * (κ t - 1) * ((1 - lam + d) / d ^ 2) := by
      have : κ t = (1 - d) / lam := by
        rw [hd]
        field_simp
        ring
      rw [this]
      field_simp
      ring
    have h4 : (1 - lam + d) / d ^ 2 ≤ 5 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have := pow_le_pow_left₀ (by norm_num) hd₁ 2
      norm_num at this
      linarith only [this, hd₂, hl]
    have h5 : |κ t - 1| ≤ 2 * P := by
      obtain ⟨h₆, h₇⟩ := abs_le.mp hκ
      exact abs_le.mpr ⟨by linarith only [h₆, hP], by linarith only [h₇, hP]⟩
    rw [e, abs_mul, abs_mul lam, abs_of_pos hl,
      abs_of_nonneg (div_nonneg (add_nonneg hm₀ hd₀.le) (sq_nonneg d))]
    calc lam * |κ t - 1| * ((1 - lam + d) / d ^ 2) ≤ lam * (2 * P) * (5 / 2) := by gcongr
      _ = 5 * lam * P := by ring

/-- The correction `q = (κ R + β ‖V‖² / R) / 2` of the numerator `H = 2 R (1 - α q)`. -/
private theorem ray_numerator_curve {P S t R' κ' β' : ℝ} {R κ β : ℝ → ℝ} {V : ℝ → E} {V' : E}
    (hP : 1 ≤ P) (hR : 1 / P ≤ R t) (hR₁ : R t ≤ P) (hκ : |κ t| ≤ P) (hV : ‖V t‖ ≤ P)
    (hβ₀ : 0 ≤ β t) (hβ : β t ≤ 2) (hR' : |R'| ≤ S) (hκ' : |κ'| ≤ S) (hV' : ‖V'‖ ≤ S)
    (hβ' : |β'| ≤ 3 * S) (dR : HasDerivAt R R' t) (dκ : HasDerivAt κ κ' t)
    (dV : HasDerivAt V V' t) (dβ : HasDerivAt β β' t) :
    ∃ q', HasDerivAt (fun s ↦ (κ s * R s + β s * ‖V s‖ ^ 2 / R s) / 2) q' t ∧
      |q'| ≤ 6 * P ^ 4 * S ∧ |(κ t * R t + β t * ‖V t‖ ^ 2 / R t) / 2| ≤ 2 * P ^ 3 := by
  have hP₀ : 0 < P := one_pos.trans_le hP
  have hS : 0 ≤ S := (abs_nonneg _).trans hR'
  have hR₀ : 0 < R t := (div_pos one_pos hP₀).trans_le hR
  have hRi : (R t)⁻¹ ≤ P := by
    rw [one_div] at hR
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hP₀) hR
  have hRi₀ : 0 ≤ (R t)⁻¹ := (inv_pos.mpr hR₀).le
  have hN : ‖V t‖ ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hV 2
  have h := HasDerivAt.div_const (HasDerivAt.fun_add (dκ.fun_mul dR)
    ((dβ.fun_mul dV.norm_sq).fun_div dR hR₀.ne')) 2
  have hin : |⟪V t, V'⟫_ℝ| ≤ P * S := (abs_real_inner_le_norm _ _).trans (by gcongr)
  refine ⟨_, h, ?_, ?_⟩
  · have e : (κ' * R t + κ t * R' + ((β' * ‖V t‖ ^ 2 + β t * (2 * ⟪V t, V'⟫_ℝ)) * R t -
        β t * ‖V t‖ ^ 2 * R') / R t ^ 2) / 2 =
          (κ' * R t + κ t * R' + β' * ‖V t‖ ^ 2 * (R t)⁻¹ + β t * (2 * ⟪V t, V'⟫_ℝ) * (R t)⁻¹ -
            β t * ‖V t‖ ^ 2 * R' * (R t)⁻¹ ^ 2) / 2 := by
      field_simp
      ring
    rw [e, abs_div, abs_two]
    have a₁ : |κ' * R t| ≤ S * P := by
      rw [abs_mul, abs_of_pos hR₀]
      gcongr
    have a₂ : |κ t * R'| ≤ P * S := by
      rw [abs_mul]
      gcongr
    have a₃ : |β' * ‖V t‖ ^ 2 * (R t)⁻¹| ≤ 3 * S * P ^ 2 * P := by
      rw [abs_mul, abs_mul, abs_of_nonneg hRi₀, abs_of_nonneg (sq_nonneg ‖V t‖)]
      gcongr
    have a₄ : |β t * (2 * ⟪V t, V'⟫_ℝ) * (R t)⁻¹| ≤ 2 * (2 * (P * S)) * P := by
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg hRi₀, abs_of_nonneg hβ₀]
      gcongr
    have a₅ : |β t * ‖V t‖ ^ 2 * R' * (R t)⁻¹ ^ 2| ≤ 2 * P ^ 2 * S * P ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hβ₀, abs_of_nonneg (sq_nonneg ‖V t‖),
        abs_of_nonneg (sq_nonneg (R t)⁻¹)]
      gcongr
    have hsum := (abs_sub _ (β t * ‖V t‖ ^ 2 * R' * (R t)⁻¹ ^ 2)).trans (add_le_add_left
      ((abs_add_le _ (β t * (2 * ⟪V t, V'⟫_ℝ) * (R t)⁻¹)).trans (add_le_add_left
        ((abs_add_le _ (β' * ‖V t‖ ^ 2 * (R t)⁻¹)).trans (add_le_add_left
          (abs_add_le (κ' * R t) (κ t * R')) _)) _)) _)
    have p₁ : P * S ≤ P ^ 4 * S := by
      gcongr
      exact le_self_pow₀ hP (by norm_num)
    have p₂ : P ^ 2 * S ≤ P ^ 4 * S := by
      gcongr
      norm_num
    have p₃ : P ^ 3 * S ≤ P ^ 4 * S := by
      gcongr
      norm_num
    rw [div_le_iff₀ two_pos]
    have p₄ : 0 ≤ P ^ 4 * S := by positivity
    linarith only [hsum, a₁, a₂, a₃, a₄, a₅, p₁, p₂, p₃, p₄,
      show S * P = P * S by ring, show 3 * S * P ^ 2 * P = 3 * (P ^ 3 * S) by ring,
      show 2 * (2 * (P * S)) * P = 4 * (P ^ 2 * S) by ring,
      show 2 * P ^ 2 * S * P ^ 2 = 2 * (P ^ 4 * S) by ring]
  · rw [abs_div, abs_two, div_le_iff₀ two_pos]
    have a₁ : |κ t * R t| ≤ P * P := by
      rw [abs_mul, abs_of_pos hR₀]
      gcongr
    have a₂ : |β t * ‖V t‖ ^ 2 / R t| ≤ 2 * P ^ 2 * P := by
      rw [div_eq_mul_inv, abs_mul, abs_mul, abs_of_nonneg hRi₀, abs_of_nonneg hβ₀,
        abs_of_nonneg (sq_nonneg ‖V t‖)]
      gcongr
    have p₂ : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP (by norm_num)
    have p₃ : 0 ≤ P ^ 3 := by positivity
    linarith only [abs_add_le (κ t * R t) (β t * ‖V t‖ ^ 2 / R t), a₁, a₂, p₂, p₃,
      show P * P = P ^ 2 by ring, show 2 * P ^ 2 * P = 2 * P ^ 3 by ring]

/-- A quotient `x / h` of two factors close to one. -/
private theorem ray_quotient_curve {t x' h' X X' : ℝ} {x h : ℝ → ℝ}
    (hh : 1 / 2 ≤ h t) (hx : |x t| ≤ 2) (hx' : |x'| ≤ X) (hh' : |h'| ≤ X')
    (dx : HasDerivAt x x' t) (dh : HasDerivAt h h' t) :
    ∃ y', HasDerivAt (fun s ↦ x s / h s) y' t ∧ |y'| ≤ 2 * X + 8 * X' ∧
      |x t / h t| ≤ 4 ∧ |x t / h t - 1| ≤ 2 * |x t - h t| := by
  have hh₀ : 0 < h t := by linarith only [hh]
  have hi : (h t)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hh₀ two_pos, ← one_div]
    exact hh
  have hi₀ : 0 ≤ (h t)⁻¹ := (inv_pos.mpr hh₀).le
  have hX : 0 ≤ X := (abs_nonneg _).trans hx'
  have hX' : 0 ≤ X' := (abs_nonneg _).trans hh'
  refine ⟨_, dx.fun_div dh hh₀.ne', ?_, ?_, ?_⟩
  · have e : (x' * h t - x t * h') / h t ^ 2 = x' * (h t)⁻¹ - x t * h' * (h t)⁻¹ ^ 2 := by
      field_simp
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hi₀, abs_of_nonneg (sq_nonneg (h t)⁻¹)]
    calc |x'| * (h t)⁻¹ + |x t| * |h'| * (h t)⁻¹ ^ 2 ≤ X * 2 + 2 * X' * 2 ^ 2 := by gcongr
      _ = 2 * X + 8 * X' := by ring
  · rw [div_eq_mul_inv, abs_mul, abs_of_nonneg hi₀]
    calc |x t| * (h t)⁻¹ ≤ 2 * 2 := by gcongr
      _ = 4 := by norm_num
  · have e : x t / h t - 1 = (x t - h t) * (h t)⁻¹ := by field_simp
    rw [e, abs_mul, abs_of_nonneg hi₀, mul_comm]
    gcongr

/-- The factors `β w²` and `w β` close to one. -/
private theorem ray_product_curve {α P S t β' w' : ℝ} {β w : ℝ → ℝ} (hα : 0 < α) (hP : 1 ≤ P)
    (hs : 100 * (α * P) ≤ 1) (hβ : |β t - 1| ≤ 5 * α * P) (hw : |w t - 1| ≤ α * P)
    (hβ' : |β'| ≤ 3 * α * S) (hw' : |w'| ≤ α * S)
    (dβ : HasDerivAt β β' t) (dw : HasDerivAt w w' t) :
    (∃ x', HasDerivAt (fun s ↦ β s * w s ^ 2) x' t ∧ |x'| ≤ 7 * α * S ∧
      |β t * w t ^ 2| ≤ 2 ∧ |β t * w t ^ 2 - 1| ≤ 8 * α * P) ∧
    ∃ x', HasDerivAt (fun s ↦ w s * β s) x' t ∧ |x'| ≤ 7 * α * S ∧
      |w t * β t| ≤ 2 ∧ |w t * β t - 1| ≤ 8 * α * P := by
  have hαP : 0 ≤ α * P := by positivity
  have hαS : 0 ≤ α * S := (abs_nonneg _).trans hw'
  have hS : 0 ≤ S := (mul_nonneg_iff_of_pos_left hα).mp hαS
  obtain ⟨b₁, b₂⟩ := abs_le.mp hβ
  obtain ⟨w₁, w₂⟩ := abs_le.mp hw
  have b₃ : β t ≤ 11 / 10 := by linarith only [b₂, hs]
  have b₄ : 9 / 10 ≤ β t := by linarith only [b₁, hs]
  have w₃ : w t ≤ 101 / 100 := by linarith only [w₂, hs]
  have w₄ : 9 / 10 ≤ w t := by linarith only [w₁, hs]
  have b₅ : |β t| ≤ 11 / 10 := by rw [abs_of_nonneg (by linarith only [b₄])]; exact b₃
  have w₅ : |w t| ≤ 101 / 100 := by rw [abs_of_nonneg (by linarith only [w₄])]; exact w₃
  have e₁ : |β t * w t ^ 2 - 1| ≤ 8 * α * P := by
    have e : β t * w t ^ 2 - 1 = (β t - 1) * w t ^ 2 + (w t - 1) * (w t + 1) := by ring
    have w₆ : w t + 1 ≤ 201 / 100 := by linarith only [w₃]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (w t)),
      abs_of_nonneg (show 0 ≤ w t + 1 by linarith only [w₄])]
    calc |β t - 1| * w t ^ 2 + |w t - 1| * (w t + 1) ≤
        5 * α * P * (101 / 100) ^ 2 + α * P * (201 / 100) := by gcongr
      _ ≤ 8 * α * P := by linarith only [hαP]
  have e₂ : |w t * β t - 1| ≤ 8 * α * P := by
    have e : w t * β t - 1 = (β t - 1) * w t + (w t - 1) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    calc |β t - 1| * |w t| + |w t - 1| ≤ 5 * α * P * (101 / 100) + α * P := by gcongr
      _ ≤ 8 * α * P := by linarith only [hαP]
  refine ⟨⟨_, dβ.fun_mul (dw.fun_pow 2), ?_, ?_, e₁⟩, ⟨_, dw.fun_mul dβ, ?_, ?_, e₂⟩⟩
  · refine (abs_add_le _ _).trans ?_
    have e : ((2 : ℕ) : ℝ) * w t ^ (2 - 1) * w' = 2 * w t * w' := by norm_num
    rw [e, abs_mul, abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg (w t)),
      ← sq_abs (w t)]
    calc |β'| * |w t| ^ 2 + |β t| * (2 * |w t| * |w'|) ≤
        3 * α * S * (101 / 100) ^ 2 + 11 / 10 * (2 * (101 / 100) * (α * S)) := by gcongr
      _ ≤ 7 * α * S := by linarith only [hαS]
  · obtain ⟨h₁, h₂⟩ := abs_le.mp e₁
    exact abs_le.mpr ⟨by linarith only [h₁, hs], by linarith only [h₂, hs]⟩
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc |w'| * |β t| + |w t| * |β'| ≤ α * S * (11 / 10) + 101 / 100 * (3 * α * S) := by gcongr
      _ ≤ 7 * α * S := by linarith only [hαS]
  · obtain ⟨h₁, h₂⟩ := abs_le.mp e₂
    exact abs_le.mpr ⟨by linarith only [h₁, hs], by linarith only [h₂, hs]⟩

/-- Moving a quotient by a factor into the factors. -/
private theorem ray_scale_eq {α β w κ R N h : ℝ} (hR : R ≠ 0) (hh : h ≠ 0)
    (hH : 2 * R - α * κ * R ^ 2 - α * β * N = 2 * R * h) :
    2 - 2 * w * R / (2 * R - α * κ * R ^ 2 - α * β * N) = 2 - w / h ∧
      β * w ^ 2 / (2 * R - α * κ * R ^ 2 - α * β * N) = β * w ^ 2 / h / (2 * R) ∧
      w * β / (2 * R - α * κ * R ^ 2 - α * β * N) = w * β / h / (2 * R) := by
  rw [hH]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- The expansions of the three coefficients of (7.10) with one derivative along a curve (7.17). The
numbers `P` and `S` bound the values and the derivatives of `g`, `R`, `V`, `κ`; the smallness is on
`α P⁶` and `lam = α L ≤ α`. -/
theorem ray_coefficients_curve {α lam P S t g' R' κ' : ℝ} {g R κ : ℝ → ℝ} {V : ℝ → E} {V' : E}
    (hα : 0 < α) (hl : 0 < lam) (hlα : lam ≤ α) (hP : 1 ≤ P) (hs : 100 * (α * P ^ 6) ≤ 1)
    (hg : |g t| ≤ P) (hR : 1 / P ≤ R t) (hR₁ : R t ≤ P) (hκ : |κ t| ≤ P) (hV : ‖V t‖ ≤ P)
    (hg' : |g'| ≤ S) (hR' : |R'| ≤ S) (hκ' : |κ'| ≤ S) (hV' : ‖V'‖ ≤ S)
    (dg : HasDerivAt g g' t) (dR : HasDerivAt R R' t) (dκ : HasDerivAt κ κ' t)
    (dV : HasDerivAt V V' t) :
    let β := fun s ↦ (1 - lam) ^ 2 / (1 - lam * κ s) ^ 2
    let w := fun s ↦ 1 + α * g s
    let H := fun s ↦ 2 * R s - α * κ s * R s ^ 2 - α * β s * ‖V s‖ ^ 2
    let b := fun s ↦ 2 - 2 * w s * R s / H s
    let C := fun s ↦ β s * w s ^ 2 / H s
    let U := fun s ↦ (w s * β s / H s) • V s
    0 < H t ∧ |b t - 1| ≤ 10 * α * P ^ 3 ∧ |C t - 1 / (2 * R t)| ≤ 40 * α * P ^ 4 ∧
      ‖U t‖ ≤ 2 * P * ‖V t‖ ∧
      ∃ (b' C' : ℝ) (U' : E), HasDerivAt b b' t ∧ HasDerivAt C C' t ∧ HasDerivAt U U' t ∧
        |b'| ≤ 60 * α * P ^ 4 * S ∧ |C' + R' / (2 * R t ^ 2)| ≤ 200 * α * P ^ 5 * S ∧
        ‖U'‖ ≤ 10 * P ^ 3 * S := by
  intro β w H b C U
  have hP₀ : 0 < P := one_pos.trans_le hP
  have hS : 0 ≤ S := (abs_nonneg _).trans hR'
  have hR₀ : 0 < R t := (div_pos one_pos hP₀).trans_le hR
  have hRi : (R t)⁻¹ ≤ P := by
    rw [one_div] at hR
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hP₀) hR
  have hRi₀ : 0 ≤ (R t)⁻¹ := (inv_pos.mpr hR₀).le
  have pow (n : ℕ) (hn : n ≤ 6) : α * P ^ n ≤ α * P ^ 6 := by gcongr
  have p₁ : α * P ≤ α * P ^ 6 := by simpa only [pow_one] using pow 1 (by norm_num)
  have p₃ : α * P ^ 3 ≤ α * P ^ 6 := pow 3 (by norm_num)
  have p₁₃ : α * P ≤ α * P ^ 3 := by gcongr; exact le_self_pow₀ hP (by norm_num)
  have p₀₄ : α * S ≤ α * P ^ 4 * S := by
    gcongr
    exact le_mul_of_one_le_right hα.le (one_le_pow₀ hP)
  obtain ⟨β', dβ, hβ', hβ₁⟩ := ray_beta_curve hl hP
    (by linarith only [mul_le_mul_of_nonneg_right hlα hP₀.le, p₁, hs]) hκ hκ' dκ
  have hβ'S : |β'| ≤ 3 * α * S := hβ'.trans (by gcongr)
  have hβα : |β t - 1| ≤ 5 * α * P := hβ₁.trans (by gcongr)
  have hα₁ : α ≤ 1 := by
    linarith only [pow 0 (by norm_num), hs, show α * P ^ 0 = α by rw [pow_zero, mul_one]]
  obtain ⟨b₁, b₂⟩ := abs_le.mp hβα
  obtain ⟨q', dq, hq', hq⟩ := ray_numerator_curve hP hR hR₁ hκ hV
    (β := β) (by linarith only [b₁, p₁, hs]) (by linarith only [b₂, p₁, hs]) hR' hκ' hV'
    (hβ'S.trans (by
      calc 3 * α * S ≤ 3 * 1 * S := by gcongr
        _ = 3 * S := by ring)) dR dκ dV dβ
  let h := fun s ↦ 1 - α * ((κ s * R s + β s * ‖V s‖ ^ 2 / R s) / 2)
  have dh : HasDerivAt h (-(α * q')) t := (dq.const_mul α).const_sub 1
  have hh₁ : |h t - 1| ≤ 2 * (α * P ^ 3) := by
    have e : h t - 1 = -(α * ((κ t * R t + β t * ‖V t‖ ^ 2 / R t) / 2)) := by
      change 1 - _ - 1 = _
      ring
    rw [e, abs_neg, abs_mul, abs_of_pos hα]
    linarith only [mul_le_mul_of_nonneg_left hq hα.le]
  have hh' : |-(α * q')| ≤ 6 * (α * P ^ 4 * S) := by
    rw [abs_neg, abs_mul, abs_of_pos hα]
    linarith only [mul_le_mul_of_nonneg_left hq' hα.le]
  obtain ⟨h₁, h₂⟩ := abs_le.mp hh₁
  have hh₀ : 1 / 2 ≤ h t := by linarith only [h₁, p₃, hs]
  have dw : HasDerivAt w (α * g') t := (dg.const_mul α).const_add 1
  have hw₁ : |w t - 1| ≤ α * P := by
    have e : w t - 1 = α * g t := by
      change 1 + _ - 1 = _
      ring
    rw [e, abs_mul, abs_of_pos hα]
    gcongr
  have hw' : |α * g'| ≤ α * S := by
    rw [abs_mul, abs_of_pos hα]
    gcongr
  obtain ⟨⟨x', dx, hx', hx₂, hx₁⟩, y', dy, hy', hy₂, hy₁⟩ := ray_product_curve hα hP
    (by linarith only [p₁, hs]) hβα hw₁ hβ'S hw' dβ dw
  obtain ⟨w₁, w₂⟩ := abs_le.mp hw₁
  obtain ⟨u₁, du₁, hu₁, -, hv₁⟩ := ray_quotient_curve hh₀
    (abs_le.mpr ⟨by linarith only [w₁, p₁, hs], by linarith only [w₂, p₁, hs]⟩) hw' hh' dw dh
  obtain ⟨u₂, du₂, hu₂, -, hv₂⟩ := ray_quotient_curve hh₀ hx₂ hx' hh' dx dh
  obtain ⟨u₃, du₃, hu₃, hz₃, -⟩ := ray_quotient_curve hh₀ hy₂ hy' hh' dy dh
  have hHh (s : ℝ) (hRs : R s ≠ 0) : H s = 2 * R s * h s := by
    change 2 * R s - α * κ s * R s ^ 2 - α * β s * ‖V s‖ ^ 2 =
      2 * R s * (1 - α * ((κ s * R s + β s * ‖V s‖ ^ 2 / R s) / 2))
    field_simp
    ring
  have hH : 0 < H t := by
    rw [hHh t hR₀.ne']
    exact mul_pos (mul_pos two_pos hR₀) (by linarith only [hh₀])
  have near : ∀ᶠ s in nhds t, b s = 2 - w s / h s ∧ C s = β s * w s ^ 2 / h s / (2 * R s) ∧
      U s = (w s * β s / h s / (2 * R s)) • V s := by
    filter_upwards [dR.continuousAt.eventually_ne hR₀.ne',
      dh.continuousAt.eventually_ne (by linarith only [hh₀] : h t ≠ 0)] with s h₁ h₂
    obtain ⟨e₁, e₂, e₃⟩ := ray_scale_eq (w := w s) h₁ h₂ (hHh s h₁)
    exact ⟨e₁, e₂, congrArg (· • V s) e₃⟩
  obtain ⟨n₁, n₂, n₃⟩ := near.self_of_nhds
  have d2 : HasDerivAt (fun s ↦ 2 * R s) (2 * R') t := dR.const_mul 2
  have h2 : 2 * R t ≠ 0 := (mul_pos two_pos hR₀).ne'
  have dC := (du₂.fun_div d2 h2).congr_of_eventuallyEq (near.mono fun _ h ↦ h.2.1)
  have dU := ((du₃.fun_div d2 h2).fun_smul dV).congr_of_eventuallyEq (near.mono fun _ h ↦ h.2.2)
  have db := (du₁.const_sub 2).congr_of_eventuallyEq (near.mono fun _ h ↦ h.1)
  have c₁ : |β t * w t ^ 2 / h t - 1| ≤ 20 * (α * P ^ 3) := by
    refine hv₂.trans ?_
    have := abs_sub_le (β t * w t ^ 2) 1 (h t)
    rw [abs_sub_comm 1 (h t)] at this
    linarith only [this, hx₁, hh₁, p₁₃]
  refine ⟨hH, ?_, ?_, ?_, _, _, _, db, dC, dU, ?_, ?_, ?_⟩
  · rw [n₁, show 2 - w t / h t - 1 = -(w t / h t - 1) by ring, abs_neg]
    refine hv₁.trans ?_
    have := abs_sub_le (w t) 1 (h t)
    rw [abs_sub_comm 1 (h t)] at this
    have p₀ : 0 ≤ α * P ^ 3 := by positivity
    linarith only [this, hw₁, hh₁, p₁₃, p₀]
  · have e : C t - 1 / (2 * R t) = (β t * w t ^ 2 / h t - 1) * (R t)⁻¹ / 2 := by
      rw [n₂]
      field_simp
    rw [e, abs_div, abs_mul, abs_two, abs_of_nonneg hRi₀]
    calc |β t * w t ^ 2 / h t - 1| * (R t)⁻¹ / 2 ≤ 20 * (α * P ^ 3) * P / 2 := by gcongr
      _ ≤ 40 * α * P ^ 4 := by
        have : 0 ≤ α * P ^ 4 := by positivity
        linarith only [this, show 20 * (α * P ^ 3) * P / 2 = 10 * (α * P ^ 4) by ring]
  · rw [n₃, norm_smul, Real.norm_eq_abs, div_eq_mul_inv, abs_mul, mul_inv, abs_mul,
      abs_of_nonneg hRi₀, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    calc |w t * β t / h t| * (2⁻¹ * (R t)⁻¹) * ‖V t‖ ≤ 4 * (2⁻¹ * P) * ‖V t‖ := by gcongr
      _ = 2 * P * ‖V t‖ := by ring
  · rw [abs_neg]
    have p₀ : 0 ≤ α * P ^ 4 * S := by positivity
    linarith only [hu₁, p₀₄, p₀]
  · have e : (u₂ * (2 * R t) - β t * w t ^ 2 / h t * (2 * R')) / (2 * R t) ^ 2 +
        R' / (2 * R t ^ 2) =
          u₂ * (R t)⁻¹ / 2 - (β t * w t ^ 2 / h t - 1) * R' * (R t)⁻¹ ^ 2 / 2 := by
      field_simp
      ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_div, abs_two, abs_mul, abs_mul, abs_mul, abs_of_nonneg hRi₀,
      abs_of_nonneg (sq_nonneg (R t)⁻¹)]
    have h₅ : |u₂| ≤ 62 * (α * P ^ 4 * S) := by linarith only [hu₂, p₀₄]
    have p₅ : 0 ≤ α * P ^ 5 * S := by positivity
    calc |u₂| * (R t)⁻¹ / 2 + |β t * w t ^ 2 / h t - 1| * |R'| * (R t)⁻¹ ^ 2 / 2 ≤
        62 * (α * P ^ 4 * S) * P / 2 + 20 * (α * P ^ 3) * S * P ^ 2 / 2 := by gcongr
      _ = 41 * (α * P ^ 5 * S) := by ring
      _ ≤ 200 * α * P ^ 5 * S := by linarith only [p₅]
  · have e : (u₃ * (2 * R t) - w t * β t / h t * (2 * R')) / (2 * R t) ^ 2 =
          u₃ * (R t)⁻¹ / 2 - w t * β t / h t * R' * (R t)⁻¹ ^ 2 / 2 := by
      field_simp
    have h₅ : |u₃| ≤ 62 * (α * P ^ 4 * S) := by linarith only [hu₃, p₀₄]
    have h₆ : |(u₃ * (2 * R t) - w t * β t / h t * (2 * R')) / (2 * R t) ^ 2| ≤
        31 * (α * P ^ 5 * S) + 2 * (S * P ^ 2) := by
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_div, abs_two, abs_mul, abs_mul, abs_mul, abs_of_nonneg hRi₀,
        abs_of_nonneg (sq_nonneg (R t)⁻¹)]
      calc |u₃| * (R t)⁻¹ / 2 + |w t * β t / h t| * |R'| * (R t)⁻¹ ^ 2 / 2 ≤
          62 * (α * P ^ 4 * S) * P / 2 + 4 * S * P ^ 2 / 2 := by gcongr
        _ = 31 * (α * P ^ 5 * S) + 2 * (S * P ^ 2) := by ring
    have h₇ : |w t * β t / h t / (2 * R t)| ≤ 2 * P := by
      rw [div_eq_mul_inv, abs_mul, mul_inv, abs_mul, abs_of_nonneg hRi₀,
        abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
      calc |w t * β t / h t| * (2⁻¹ * (R t)⁻¹) ≤ 4 * (2⁻¹ * P) := by gcongr
        _ = 2 * P := by ring
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have p₆ : α * P ^ 6 * S ≤ S / 100 := by
      have := mul_le_mul_of_nonneg_right hs hS
      linarith only [this]
    have q₁ : S ≤ P ^ 3 * S := le_mul_of_one_le_left hS (one_le_pow₀ hP)
    have q₂ : P * S ≤ P ^ 3 * S := by gcongr; exact le_self_pow₀ hP (by norm_num)
    calc |w t * β t / h t / (2 * R t)| * ‖V'‖ +
          |(u₃ * (2 * R t) - w t * β t / h t * (2 * R')) / (2 * R t) ^ 2| * ‖V t‖ ≤
        2 * P * S + (31 * (α * P ^ 5 * S) + 2 * (S * P ^ 2)) * P := by gcongr
      _ = 2 * (P * S) + 31 * (α * P ^ 6 * S) + 2 * (P ^ 3 * S) := by ring
      _ ≤ 10 * P ^ 3 * S := by linarith only [p₆, q₁, q₂, hS]

end NLW
