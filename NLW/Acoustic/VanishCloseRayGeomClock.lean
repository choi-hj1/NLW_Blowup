module

public import NLW.Acoustic.VanishCloseRayGeomCurve
import all NLW.Acoustic.VanishCloseRayGeomCurve

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficient `b` to the second order

(7.17) and Section 7.7: along a curve of `(a, κ, y)`, the coefficient `b = 2 - 2 w R / H` is `1 - α
(G_a + κ R / 2)` up to `O(α ‖∇G‖²) + O(α²)`, and its derivative is the derivative of this expression
up to `O(α ‖∇G‖)` and `O(α²)`. The first-order bounds of `ray_coefficients_curve` do not suffice for
(7.30) and (7.33), where the terms of order `α` cancel or are divided by `α`.

* `ray_clock_curve`: the expansion along a curve.
-/

public section

open scoped InnerProductSpace

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quotient `N = β ‖V‖² / R` and its derivative, small with the bound `v₀` of `‖V‖`. -/
private theorem ray_angular_curve {P S t v₀ R' β' : ℝ} {R β : ℝ → ℝ} {V : ℝ → E} {V' : E}
    (hP : 1 ≤ P) (hR : 1 / P ≤ R t) (hv₀ : 0 ≤ v₀) (hv₁ : v₀ ≤ 1) (hV : ‖V t‖ ≤ v₀)
    (hβ₀ : 0 ≤ β t) (hβ : β t ≤ 2) (hR' : |R'| ≤ S) (hV' : ‖V'‖ ≤ S)
    (hβ' : |β'| ≤ 3 * S) (dR : HasDerivAt R R' t)
    (dV : HasDerivAt V V' t) (dβ : HasDerivAt β β' t) :
    ∃ N', HasDerivAt (fun s ↦ β s * ‖V s‖ ^ 2 / R s) N' t ∧ |N'| ≤ 9 * P ^ 2 * v₀ * S ∧
      0 ≤ β t * ‖V t‖ ^ 2 / R t ∧ β t * ‖V t‖ ^ 2 / R t ≤ 2 * P * v₀ ^ 2 := by
  have hP₀ : 0 < P := one_pos.trans_le hP
  have hS : 0 ≤ S := (abs_nonneg _).trans hR'
  have hR₀ : 0 < R t := (div_pos one_pos hP₀).trans_le hR
  have hRi : (R t)⁻¹ ≤ P := by
    rw [one_div] at hR
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hP₀) hR
  have hRi₀ : 0 ≤ (R t)⁻¹ := (inv_pos.mpr hR₀).le
  have hN : ‖V t‖ ^ 2 ≤ v₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hV 2
  have hv₂ : v₀ ^ 2 ≤ v₀ := pow_le_of_le_one hv₀ hv₁ two_ne_zero
  have hin : |⟪V t, V'⟫_ℝ| ≤ v₀ * S := (abs_real_inner_le_norm _ _).trans (by gcongr)
  refine ⟨_, (dβ.fun_mul dV.norm_sq).fun_div dR hR₀.ne', ?_, by positivity, ?_⟩
  · have e : ((β' * ‖V t‖ ^ 2 + β t * (2 * ⟪V t, V'⟫_ℝ)) * R t - β t * ‖V t‖ ^ 2 * R') / R t ^ 2 =
          β' * ‖V t‖ ^ 2 * (R t)⁻¹ + β t * (2 * ⟪V t, V'⟫_ℝ) * (R t)⁻¹ -
            β t * ‖V t‖ ^ 2 * R' * (R t)⁻¹ ^ 2 := by
      field_simp
    rw [e]
    have a₃ : |β' * ‖V t‖ ^ 2 * (R t)⁻¹| ≤ 3 * S * v₀ * P := by
      rw [abs_mul, abs_mul, abs_of_nonneg hRi₀, abs_of_nonneg (sq_nonneg ‖V t‖)]
      gcongr
      exact hN.trans hv₂
    have a₄ : |β t * (2 * ⟪V t, V'⟫_ℝ) * (R t)⁻¹| ≤ 2 * (2 * (v₀ * S)) * P := by
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg hRi₀, abs_of_nonneg hβ₀]
      gcongr
    have a₅ : |β t * ‖V t‖ ^ 2 * R' * (R t)⁻¹ ^ 2| ≤ 2 * v₀ * S * P ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hβ₀, abs_of_nonneg (sq_nonneg ‖V t‖),
        abs_of_nonneg (sq_nonneg (R t)⁻¹)]
      gcongr
      exact hN.trans hv₂
    have hPP : v₀ * S * P ≤ v₀ * S * P ^ 2 := by
      gcongr
      exact le_self_pow₀ hP two_ne_zero
    have hsum := (abs_sub _ (β t * ‖V t‖ ^ 2 * R' * (R t)⁻¹ ^ 2)).trans (add_le_add_left
      (abs_add_le (β' * ‖V t‖ ^ 2 * (R t)⁻¹) (β t * (2 * ⟪V t, V'⟫_ℝ) * (R t)⁻¹)) _)
    linarith only [hsum, a₃, a₄, a₅, hPP]
  · rw [div_eq_mul_inv]
    calc β t * ‖V t‖ ^ 2 * (R t)⁻¹ ≤ 2 * v₀ ^ 2 * P := by gcongr
      _ = _ := by ring

/-- **(7.17) along a curve**, with one derivative. The setting is that of `ray_coefficients_curve`;
the additional number `v₀ ≤ 1` bounds the angular gradient `V`. -/
theorem ray_clock_curve {α lam P S t v₀ g' R' κ' : ℝ} {g R κ : ℝ → ℝ} {V : ℝ → E} {V' : E}
    (hα : 0 < α) (hl : 0 < lam) (hlα : lam ≤ α) (hP : 1 ≤ P) (hs : 100 * (α * P ^ 6) ≤ 1)
    (hg : |g t| ≤ P) (hR : 1 / P ≤ R t) (hR₁ : R t ≤ P) (hκ : |κ t| ≤ P)
    (hv₀ : 0 ≤ v₀) (hv₁ : v₀ ≤ 1) (hV : ‖V t‖ ≤ v₀)
    (hg' : |g'| ≤ S) (hR' : |R'| ≤ S) (hκ' : |κ'| ≤ S) (hV' : ‖V'‖ ≤ S)
    (dg : HasDerivAt g g' t) (dR : HasDerivAt R R' t) (dκ : HasDerivAt κ κ' t)
    (dV : HasDerivAt V V' t) :
    let β := fun s ↦ (1 - lam) ^ 2 / (1 - lam * κ s) ^ 2
    let w := fun s ↦ 1 + α * g s
    let H := fun s ↦ 2 * R s - α * κ s * R s ^ 2 - α * β s * ‖V s‖ ^ 2
    let b := fun s ↦ 2 - 2 * w s * R s / H s
    |b t - 1 + α * (g t + κ t * R t / 2)| ≤ α * P * v₀ ^ 2 + 12 * α ^ 2 * P ^ 6 ∧
      ∃ b', HasDerivAt b b' t ∧ |b' + α * (g' + (κ' * R t + κ t * R') / 2)| ≤
        5 * α * P ^ 2 * v₀ * S + 160 * α ^ 2 * P ^ 7 * S := by
  intro β w H b
  have hP₀ : 0 < P := one_pos.trans_le hP
  have hS : 0 ≤ S := (abs_nonneg _).trans hR'
  have hR₀ : 0 < R t := (div_pos one_pos hP₀).trans_le hR
  have pow (n : ℕ) (hn : n ≤ 6) : α * P ^ n ≤ α * P ^ 6 := by gcongr
  have p₁ : α * P ≤ α * P ^ 6 := by simpa only [pow_one] using pow 1 (by norm_num)
  have p₃ : α * P ^ 3 ≤ α * P ^ 6 := pow 3 (by norm_num)
  have hα₁ : α ≤ 1 := by
    linarith only [pow 0 (by norm_num), hs, show α * P ^ 0 = α by rw [pow_zero, mul_one]]
  obtain ⟨β', dβ, hβ', hβ₁⟩ := ray_beta_curve hl hP
    (by linarith only [mul_le_mul_of_nonneg_right hlα hP₀.le, p₁, hs]) hκ hκ' dκ
  have hβ'S : |β'| ≤ 3 * S := by
    refine hβ'.trans ?_
    calc 3 * lam * S ≤ 3 * 1 * S := by gcongr; exact hlα.trans hα₁
      _ = 3 * S := by ring
  have hβα : |β t - 1| ≤ 5 * α * P := hβ₁.trans (by gcongr)
  obtain ⟨b₁, b₂⟩ := abs_le.mp hβα
  have hβ₀ : 0 ≤ β t := by linarith only [b₁, p₁, hs]
  have hβ₂ : β t ≤ 2 := by linarith only [b₂, p₁, hs]
  obtain ⟨N', dN, hN', hN₀, hN₁⟩ := ray_angular_curve hP hR hv₀ hv₁ hV hβ₀ hβ₂ hR' hV' hβ'S dR dV dβ
  set N := fun s ↦ β s * ‖V s‖ ^ 2 / R s with hNdef
  change 0 ≤ N t at hN₀
  change N t ≤ _ at hN₁
  let m := fun s ↦ (κ s * R s + N s) / 2
  let m' := ((κ' * R t + κ t * R') + N') / 2
  have dm : HasDerivAt m m' t := ((dκ.fun_mul dR).fun_add dN).div_const 2
  have hκR : |κ t * R t| ≤ P ^ 2 := by
    rw [abs_mul, abs_of_pos hR₀, pow_two]
    gcongr
  have hv₂ : v₀ ^ 2 ≤ 1 := pow_le_one₀ hv₀ hv₁
  have hPP : P ≤ P ^ 2 := le_self_pow₀ hP two_ne_zero
  have hP₂ : 1 ≤ P ^ 2 := one_le_pow₀ hP
  have hN₂ : N t ≤ 2 * P ^ 2 := by
    refine hN₁.trans ?_
    calc 2 * P * v₀ ^ 2 ≤ 2 * P ^ 2 * 1 := by gcongr
      _ = _ := mul_one _
  have hm : |m t| ≤ 3 / 2 * P ^ 2 := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp hκR
    change |(κ t * R t + N t) / 2| ≤ _
    exact abs_le.mpr ⟨by linarith only [h₁, hN₀, hP₂], by linarith only [h₂, hN₂]⟩
  have hd' : |κ' * R t + κ t * R'| ≤ 2 * P * S := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hR₀]
    calc |κ'| * R t + |κ t| * |R'| ≤ S * P + P * S := by gcongr
      _ = _ := by ring
  have hm' : |m'| ≤ 6 * P ^ 2 * S := by
    have h₁ : |N'| ≤ 9 * P ^ 2 * S := by
      refine hN'.trans ?_
      calc 9 * P ^ 2 * v₀ * S ≤ 9 * P ^ 2 * 1 * S := by gcongr
        _ = _ := by ring
    have h₂ := abs_add_le (κ' * R t + κ t * R') N'
    have h₃ : P * S ≤ P ^ 2 * S := by gcongr
    change |((κ' * R t + κ t * R') + N') / 2| ≤ _
    rw [abs_div, abs_two]
    have h₄ : 0 ≤ P ^ 2 * S := by positivity
    linarith only [h₁, h₂, h₃, h₄, hd']
  let h := fun s ↦ 1 - α * m s
  have dh : HasDerivAt h (-(α * m')) t := (dm.const_mul α).const_sub 1
  have p₂₃ : α * P ^ 2 ≤ α * P ^ 3 := by gcongr; norm_num
  have hαm : |α * m t| ≤ 1 / 50 := by
    rw [abs_mul, abs_of_pos hα]
    have := mul_le_mul_of_nonneg_left hm hα.le
    linarith only [this, p₂₃, p₃, hs]
  obtain ⟨m₁, m₂⟩ := abs_le.mp hαm
  have hh₀ : 49 / 50 ≤ h t := by
    change _ ≤ 1 - α * m t
    linarith only [m₂]
  have hhp : 0 < h t := by linarith only [hh₀]
  have hi₀ : 0 ≤ (h t)⁻¹ := (inv_pos.mpr hhp).le
  have hi : (h t)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hhp two_pos]
    linarith only [hh₀]
  have dw : HasDerivAt w (α * g') t := (dg.const_mul α).const_add 1
  have near : ∀ᶠ s in nhds t, b s = 2 - w s / h s := by
    filter_upwards [dR.continuousAt.eventually_ne hR₀.ne',
      dh.continuousAt.eventually_ne hhp.ne'] with s h₁ h₂
    have hHh : 2 * R s - α * κ s * R s ^ 2 - α * β s * ‖V s‖ ^ 2 = 2 * R s * h s := by
      change _ = 2 * R s * (1 - α * ((κ s * R s + β s * ‖V s‖ ^ 2 / R s) / 2))
      field_simp
      ring
    exact (ray_scale_eq (w := w s) h₁ h₂ hHh).1
  refine ⟨?_, _, ((dw.fun_div dh hhp.ne').const_sub 2).congr_of_eventuallyEq near, ?_⟩
  · have e : b t - 1 + α * (g t + κ t * R t / 2) =
        -(α * (N t / 2)) - α ^ 2 * m t * (g t + m t) * (h t)⁻¹ := by
      rw [near.self_of_nhds]
      have hdef : h t = 1 - α * m t := rfl
      have hm₂ : m t = (κ t * R t + N t) / 2 := rfl
      have e₁ : κ t * R t / 2 = m t - N t / 2 := by rw [hm₂]; ring
      rw [e₁]
      change 2 - (1 + α * g t) / h t - 1 + _ = _
      field_simp
      rw [hdef]
      ring
    rw [e]
    have h₁ : |α ^ 2 * m t * (g t + m t) * (h t)⁻¹| ≤ 12 * α ^ 2 * P ^ 6 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hi₀, abs_of_nonneg (sq_nonneg α)]
      have h₂ : |g t + m t| ≤ 5 / 2 * P ^ 2 := by
        have := abs_add_le (g t) (m t)
        linarith only [this, hg, hm, hPP]
      have h₃ : P ^ 4 ≤ P ^ 6 := by gcongr <;> norm_num
      have h₄ := mul_le_mul_of_nonneg_left h₃ (sq_nonneg α)
      calc α ^ 2 * |m t| * |g t + m t| * (h t)⁻¹ ≤
          α ^ 2 * (3 / 2 * P ^ 2) * (5 / 2 * P ^ 2) * 2 := by gcongr
        _ = 15 / 2 * (α ^ 2 * P ^ 4) := by ring
        _ ≤ 12 * α ^ 2 * P ^ 6 := by
          have : 0 ≤ α ^ 2 * P ^ 6 := by positivity
          linarith only [h₄, this]
    have h₂ : |-(α * (N t / 2))| ≤ α * P * v₀ ^ 2 := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      have := mul_le_mul_of_nonneg_left hN₁ hα.le
      linarith only [this]
    have h₃ := abs_sub (-(α * (N t / 2))) (α ^ 2 * m t * (g t + m t) * (h t)⁻¹)
    linarith only [h₁, h₂, h₃]
  · have e : -((α * g' * h t - w t * -(α * m')) / h t ^ 2) +
        α * (g' + (κ' * R t + κ t * R') / 2) =
          -(α * (N' / 2)) - α ^ 2 * (g' * m t * (h t)⁻¹ +
            m' * (g t + 2 * m t - α * m t ^ 2) * (h t)⁻¹ ^ 2) := by
      have hdef : h t = 1 - α * m t := rfl
      have e₁ : (κ' * R t + κ t * R') / 2 = m' - N' / 2 := by
        change _ = ((κ' * R t + κ t * R') + N') / 2 - N' / 2
        ring
      rw [e₁]
      change -((α * g' * h t - (1 + α * g t) * -(α * m')) / h t ^ 2) + _ = _
      field_simp
      rw [hdef]
      ring
    rw [e]
    have h₁ : |-(α * (N' / 2))| ≤ 5 * α * P ^ 2 * v₀ * S := by
      rw [abs_neg, abs_mul, abs_div, abs_two, abs_of_pos hα]
      have := mul_le_mul_of_nonneg_left hN' hα.le
      have h₂ : 0 ≤ α * (P ^ 2 * v₀ * S) := by positivity
      linarith only [this, h₂]
    have h₂ : |g' * m t * (h t)⁻¹| ≤ 3 * P ^ 2 * S := by
      rw [abs_mul, abs_mul, abs_of_nonneg hi₀]
      calc |g'| * |m t| * (h t)⁻¹ ≤ S * (3 / 2 * P ^ 2) * 2 := by gcongr
        _ = _ := by ring
    have h₃ : |g t + 2 * m t - α * m t ^ 2| ≤ 5 * P ^ 2 := by
      have h₄ : |α * m t ^ 2| ≤ 1 / 50 * (3 / 2 * P ^ 2) := by
        rw [show α * m t ^ 2 = α * m t * m t by ring, abs_mul]
        gcongr
      have h₅ := abs_sub (g t + 2 * m t) (α * m t ^ 2)
      have h₆ := abs_add_le (g t) (2 * m t)
      rw [abs_mul, abs_two] at h₆
      linarith only [h₄, h₅, h₆, hg, hm, hPP, hP₂]
    have h₄ : |m' * (g t + 2 * m t - α * m t ^ 2) * (h t)⁻¹ ^ 2| ≤ 120 * P ^ 4 * S := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (h t)⁻¹)]
      calc |m'| * |g t + 2 * m t - α * m t ^ 2| * (h t)⁻¹ ^ 2 ≤
          6 * P ^ 2 * S * (5 * P ^ 2) * 2 ^ 2 := by gcongr
        _ = _ := by ring
    have h₅ : P ^ 2 * S ≤ P ^ 7 * S := by gcongr; norm_num
    have h₆ : P ^ 4 * S ≤ P ^ 7 * S := by gcongr; norm_num
    have h₇ : |α ^ 2 * (g' * m t * (h t)⁻¹ + m' * (g t + 2 * m t - α * m t ^ 2) * (h t)⁻¹ ^ 2)| ≤
        160 * α ^ 2 * P ^ 7 * S := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg α)]
      have h₈ := (abs_add_le (g' * m t * (h t)⁻¹)
        (m' * (g t + 2 * m t - α * m t ^ 2) * (h t)⁻¹ ^ 2)).trans (add_le_add h₂ h₄)
      have h₉ : 0 ≤ P ^ 7 * S := by positivity
      calc _ ≤ α ^ 2 * (160 * (P ^ 7 * S)) :=
            mul_le_mul_of_nonneg_left (by linarith only [h₈, h₅, h₆, h₉]) (sq_nonneg α)
        _ = _ := by ring
    have h₈ := abs_sub (-(α * (N' / 2))) (α ^ 2 * (g' * m t * (h t)⁻¹ +
      m' * (g t + 2 * m t - α * m t ^ 2) * (h t)⁻¹ ^ 2))
    linarith only [h₁, h₇, h₈]

end NLW
