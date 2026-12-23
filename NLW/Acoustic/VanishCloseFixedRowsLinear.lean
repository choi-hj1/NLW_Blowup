module

public import NLW.Acoustic.VanishCloseFixedRowsPairing

import NLW.Scalar.LevelAdjointNormComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Multipliers next to a localized symbol

Lemma 8.8. In the rows a localized symbol acts on fields which carry a multiplier of the frequency:
the bracket `H Λ`, the cutoff `Π₁`, a component of the frequency. A symbol localized at `⟨ξ⟩ ≥ c₁ /
H` sees the multiplier at its own frequency, with an error of size `H`, provided the transition of
the cutoff lies well below `c₁`.

* `FixedRowsAmp.op_sub`, `fixedRows_op_const_mul`: linearity of the action.
* `fixedRows_kernel_sub`: comparison of two actions with multipliers on one common input.
* `fixedRows_mid_bracket`, `fixedRows_mid_cutoff`, `fixedRows_mid_inverse`,
  `fixedRows_mid_direction`: the multipliers at the two frequencies.
-/

public section

noncomputable section

open Function MeasureTheory

namespace NLW

local notation "J" => japaneseBracket
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)
local notation "σ₁" => (fun t : ℝ ↦ Real.smoothTransition (t - 1))
local notation "R[" H "]" => fun x : Space ↦ carrierR H (adjointAngularFrequency x)

namespace FixedRowsAmp

variable {q : Space → Space → ℂ} {C : ℝ}

theorem op_add (hq : FixedRowsAmp C q) {f g : Space → ℂ} (hf : Measurable f) (hg : Measurable g)
    {a b : ℝ} (ha : FixedRowsLe f a) (hb : FixedRowsLe g b) :
    weylFourierOp volume q (fun x ↦ f x + g x) =ᵐ[volume]
      fun x ↦ weylFourierOp volume q f x + weylFourierOp volume q g x := by
  filter_upwards [(hq.op_le hf ha).1, (hq.op_le hg hb).1] with x h₁ h₂
  refine Eq.trans ?_ (integral_add h₁ h₂)
  exact integral_congr_ae (.of_forall fun z ↦ mul_add _ _ _)

theorem op_sub (hq : FixedRowsAmp C q) {f g : Space → ℂ} (hf : Measurable f) (hg : Measurable g)
    {a b : ℝ} (ha : FixedRowsLe f a) (hb : FixedRowsLe g b) :
    weylFourierOp volume q (fun x ↦ f x - g x) =ᵐ[volume]
      fun x ↦ weylFourierOp volume q f x - weylFourierOp volume q g x := by
  filter_upwards [(hq.op_le hf ha).1, (hq.op_le hg hb).1] with x h₁ h₂
  refine Eq.trans ?_ (integral_sub h₁ h₂)
  exact integral_congr_ae (.of_forall fun z ↦ mul_sub _ _ _)

theorem op_sum (hq : FixedRowsAmp C q) {ι : Type*} (s : Finset ι) {F : ι → Space → ℂ} {A : ι → ℝ}
    (hF : ∀ i, Measurable (F i)) (hA : ∀ i, FixedRowsLe (F i) (A i)) :
    weylFourierOp volume q (fun x ↦ ∑ i ∈ s, F i x) =ᵐ[volume]
      fun x ↦ ∑ i ∈ s, weylFourierOp volume q (F i) x := by
  have h : ∀ᵐ x, ∀ i ∈ s, Integrable fun z ↦ q z (x - (1 / 2 : ℝ) • z) * F i (x - z) :=
    (Finset.eventually_all s).mpr fun i _ ↦ (hq.op_le (hF i) (hA i)).1
  filter_upwards [h] with x hx
  refine Eq.trans ?_ (integral_finsetSum s hx)
  exact integral_congr_ae (.of_forall fun z ↦ Finset.mul_sum _ _ _)

end FixedRowsAmp

theorem fixedRows_op_const_mul (q : Space → Space → ℂ) (c : ℂ) (f : Space → ℂ) (x : Space) :
    weylFourierOp volume q (fun x ↦ c * f x) x = c * weylFourierOp volume q f x := by
  unfold weylFourierOp
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun z ↦ mul_left_comm _ _ _)

/-- Two actions on multiples of one common input `F`, whose kernels differ by a small kernel. -/
theorem fixedRows_kernel_sub {q r : Space → Space → ℂ} {C D : ℝ} (hq : FixedRowsAmp C q)
    (hr : FixedRowsAmp D r) {F f g : Space → ℂ} {m n : Space → ℂ} (hf : ∀ x, f x = m x * F x)
    (hg : ∀ x, g x = n x * F x) (hfm : Measurable f) (hgm : Measurable g) {a b c d : ℝ}
    (ha : FixedRowsLe f a) (hb : FixedRowsLe g b) (hF : FixedRowsLe F d) (hc : 0 ≤ c)
    (h : ∀ z ξ, ‖q z ξ * m (ξ - (1 / 2 : ℝ) • z) - r z ξ * n (ξ - (1 / 2 : ℝ) • z)‖ ≤
      c * (J z ^ (4 : ℕ))⁻¹) :
    FixedRowsLe (fun x ↦ weylFourierOp volume q f x - weylFourierOp volume r g x)
      (fixedRowsMass * c * d) := by
  have hmid (x z : Space) : x - (1 / 2 : ℝ) • z - (1 / 2 : ℝ) • z = x - z := by module
  obtain ⟨h₁, -⟩ := hq.op_le hfm ha
  obtain ⟨h₂, -⟩ := hr.op_le hgm hb
  have hK : Measurable (uncurry fun x z : Space ↦
      q z (x - (1 / 2 : ℝ) • z) * f (x - z) - r z (x - (1 / 2 : ℝ) • z) * g (x - z)) :=
    (hq.measurable_kernel hfm).sub (hr.measurable_kernel hgm)
  refine (fixedRows_kernel hK hF hc fun x z ↦ ?_).2.congr ?_
  · rw [hf, hg, ← mul_assoc, ← mul_assoc, ← sub_mul, norm_mul, ← hmid x z]
    exact mul_le_mul_of_nonneg_right (h z _) (norm_nonneg _)
  · filter_upwards [h₁, h₂] with x hx₁ hx₂
    exact integral_sub hx₁ hx₂

section Mid

variable {H η c₁ : ℝ}

theorem fixedRows_bracket_le_two_pi (x : Space) : Λ x ≤ 2 * Real.pi * J x := by
  have hπ := Real.two_pi_pos
  rw [scalarBracketFrequency, Real.sqrt_le_left (mul_nonneg hπ.le (japaneseBracket_pos x).le),
    mul_pow (2 * Real.pi), japaneseBracket, Real.sq_sqrt (by positivity), mul_add, mul_one]
  have : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ (by linarith [Real.two_le_pi])
  linarith

/-- The bracket at the two frequencies of a shift. -/
theorem fixedRows_mid_bracket (hH : 0 ≤ H) (ξ z : Space) :
    |H * Λ (ξ - (1 / 2 : ℝ) • z) - H * Λ ξ| ≤ Real.pi * H * J z := by
  have h := abs_fixedRows_bracket_sub_le (ξ - (1 / 2 : ℝ) • z) ξ
  have e : ξ - (1 / 2 : ℝ) • z - ξ = -((1 / 2 : ℝ) • z) := by module
  rw [e, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num)] at h
  rw [← mul_sub, abs_mul, abs_of_nonneg hH]
  calc
    _ ≤ H * (2 * Real.pi * (1 / 2 * ‖z‖)) := mul_le_mul_of_nonneg_left h hH
    _ = Real.pi * H * ‖z‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_le_japaneseBracket z) (mul_nonneg Real.pi_pos.le hH)

theorem fixedRows_cutoff_mem (H η : ℝ) (x : Space) :
    0 ≤ carrierP σ₁ (H / η) x ∧ carrierP σ₁ (H / η) x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem fixedRows_cutoff_ne_zero (hη : 0 < η) {x : Space} (h : carrierP σ₁ (H / η) x ≠ 0) :
    η ≤ H * J x := by
  by_contra hx
  rw [not_le] at hx
  refine h (Real.smoothTransition.zero_of_nonpos ?_)
  have : H / η * J x < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hη]
    exact hx
  linarith

theorem fixedRows_cutoff_ne_one (hη : 0 < η) {x : Space} (h : carrierP σ₁ (H / η) x ≠ 1) :
    H * J x ≤ 2 * η := by
  by_contra hx
  rw [not_le] at hx
  refine h (Real.smoothTransition.one_of_one_le ?_)
  have : 2 < H / η * J x := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hη]
    exact hx
  linarith

/-- If the cutoff is not one at the input frequency, the shift is large. -/
theorem fixedRows_mid_cutoff (hH : 0 ≤ H) (hη : 0 < η) (hc₁ : 4 * η ≤ c₁) {ξ z : Space}
    (hξ : c₁ ≤ H * J ξ) (h : carrierP σ₁ (H / η) (ξ - (1 / 2 : ℝ) • z) ≠ 1) :
    1 ≤ 2 / c₁ * (H * J z) := by
  have hc : 0 < c₁ := by linarith
  have h₁ := fixedRows_cutoff_ne_one hη h
  have h₂ := japaneseBracket_add_le (ξ - (1 / 2 : ℝ) • z) ((1 / 2 : ℝ) • z)
  rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg (by norm_num)] at h₂
  have h₃ : J ξ ≤ J (ξ - (1 / 2 : ℝ) • z) + J z := by
    linarith [norm_le_japaneseBracket z, norm_nonneg z]
  have h₄ := mul_le_mul_of_nonneg_left h₃ hH
  rw [mul_add] at h₄
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

/-- The cutoff is controlled by the saturated weight. -/
theorem fixedRows_cutoff_le_carrierR (hH : 0 ≤ H) (hη : 0 < η) (hη₁ : η ≤ 1) (x : Space) :
    carrierP σ₁ (H / η) x ≤ 2 / η * R[H] x := by
  have hR := fixedRows_carrierR_nonneg hH x
  by_cases h : carrierP σ₁ (H / η) x = 0
  · rw [h]
    positivity
  have h₁ := fixedRows_cutoff_ne_zero hη h
  have h₂ : η ≤ H * Λ x := h₁.trans
    (mul_le_mul_of_nonneg_left (japaneseBracket_le_scalarBracketFrequency x) hH)
  refine (fixedRows_cutoff_mem H η x).2.trans ?_
  have hs : 0 < Real.sqrt (1 + (H * Λ x) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have e : R[H] x = H * Λ x / Real.sqrt (1 + (H * Λ x) ^ 2) := by
    change carrierR H _ = _
    rw [carrierR, carrierQ, ← fixedRows_bracket_eq, mul_div_assoc]
  have hs₁ : Real.sqrt (1 + (H * Λ x) ^ 2) ≤ 1 + H * Λ x := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  rw [e, ← mul_div_assoc, le_div_iff₀ hs, one_mul, div_mul_eq_mul_div, le_div_iff₀ hη]
  nlinarith

/-- At a low input frequency the cutoff and the bracket are bounded. -/
theorem fixedRows_low_bracket (hH : 0 ≤ H) (hη : 0 < η) (hη₁ : η ≤ 1) {x : Space}
    (h : carrierP σ₁ (H / η) x ≠ 1) : H * Λ x ≤ 4 * Real.pi := by
  have h₁ := fixedRows_cutoff_ne_one hη h
  calc
    _ ≤ H * (2 * Real.pi * J x) := mul_le_mul_of_nonneg_left (fixedRows_bracket_le_two_pi x) hH
    _ = 2 * Real.pi * (H * J x) := by ring
    _ ≤ 2 * Real.pi * 2 := mul_le_mul_of_nonneg_left (by linarith) Real.two_pi_pos.le
    _ = _ := by ring

/-- The reciprocal bracket behind the cutoff at the two frequencies of a shift. -/
theorem fixedRows_mid_inverse (hH : 0 ≤ H) (hη : 0 < η) (hc₁ : 4 * η ≤ c₁) {ξ z : Space}
    (hξ : c₁ ≤ H * J ξ) :
    |carrierP σ₁ (H / η) (ξ - (1 / 2 : ℝ) • z) * (H * Λ (ξ - (1 / 2 : ℝ) • z))⁻¹ - (H * Λ ξ)⁻¹| ≤
      (Real.pi / (η * c₁) + 2 / (η * c₁)) * (H * J z) := by
  have hc : 0 < c₁ := by linarith
  have hz := japaneseBracket_pos z
  have hHz : 0 ≤ H * J z := mul_nonneg hH hz.le
  have hΛ : c₁ ≤ H * Λ ξ := hξ.trans
    (mul_le_mul_of_nonneg_left (japaneseBracket_le_scalarBracketFrequency ξ) hH)
  have hΛ₀ : 0 < H * Λ ξ := hc.trans_le hΛ
  have hπ := Real.pi_pos
  by_cases h : carrierP σ₁ (H / η) (ξ - (1 / 2 : ℝ) • z) = 1
  · have h₀ := fixedRows_cutoff_ne_zero hη (h.trans_ne one_ne_zero)
    have hζ : η ≤ H * Λ (ξ - (1 / 2 : ℝ) • z) := h₀.trans
      (mul_le_mul_of_nonneg_left (japaneseBracket_le_scalarBracketFrequency _) hH)
    have hζ₀ : 0 < H * Λ (ξ - (1 / 2 : ℝ) • z) := hη.trans_le hζ
    have hm := fixedRows_mid_bracket hH ξ z
    rw [abs_sub_comm] at hm
    rw [h, one_mul, inv_sub_inv hζ₀.ne' hΛ₀.ne', abs_div, abs_of_pos (mul_pos hζ₀ hΛ₀)]
    calc
      _ ≤ Real.pi * H * J z / (η * c₁) :=
        div_le_div₀ (by positivity) hm (by positivity) (mul_le_mul hζ hΛ hc.le hζ₀.le)
      _ = Real.pi / (η * c₁) * (H * J z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hHz
  · have h₁ := fixedRows_mid_cutoff hH hη hc₁ hξ h
    have hP := fixedRows_cutoff_mem H η (ξ - (1 / 2 : ℝ) • z)
    have h₂ : carrierP σ₁ (H / η) (ξ - (1 / 2 : ℝ) • z) * (H * Λ (ξ - (1 / 2 : ℝ) • z))⁻¹ ≤ η⁻¹ := by
      by_cases h₀ : carrierP σ₁ (H / η) (ξ - (1 / 2 : ℝ) • z) = 0
      · rw [h₀, zero_mul]
        positivity
      · have hζ : η ≤ H * Λ (ξ - (1 / 2 : ℝ) • z) := (fixedRows_cutoff_ne_zero hη h₀).trans
          (mul_le_mul_of_nonneg_left (japaneseBracket_le_scalarBracketFrequency _) hH)
        exact (mul_le_mul hP.2 (inv_anti₀ hη hζ) (inv_nonneg.mpr (hη.le.trans hζ))
          zero_le_one).trans_eq (one_mul _)
    have h₃ : (H * Λ ξ)⁻¹ ≤ η⁻¹ := inv_anti₀ hη (by linarith)
    have h₄ : |carrierP σ₁ (H / η) (ξ - (1 / 2 : ℝ) • z) * (H * Λ (ξ - (1 / 2 : ℝ) • z))⁻¹ -
        (H * Λ ξ)⁻¹| ≤ η⁻¹ := by
      rw [abs_le]
      constructor
      · linarith [mul_nonneg hP.1 (inv_nonneg.mpr (mul_nonneg hH (fixedRows_bracket_pos
          (ξ - (1 / 2 : ℝ) • z)).le))]
      · linarith [inv_nonneg.mpr hΛ₀.le]
    calc
      _ ≤ η⁻¹ * (2 / c₁ * (H * J z)) := h₄.trans (le_mul_of_one_le_right (by positivity) h₁)
      _ = 2 / (η * c₁) * (H * J z) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hHz

theorem fixedRows_coordinate_le (x : Space) (i : Fin 3) : |2 * Real.pi * x i| ≤ Λ x := by
  rw [abs_mul, abs_of_pos Real.two_pi_pos]
  exact (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) Real.two_pi_pos.le).trans
    (fixedRows_two_pi_norm_le x)

/-- The components of the frequency over the bracket at the two frequencies of a shift. -/
theorem fixedRows_mid_direction (hH : 0 ≤ H) (hc : 0 < c₁) {ξ z : Space} (hξ : c₁ ≤ H * J ξ)
    (i : Fin 3) :
    |2 * Real.pi * (ξ - (1 / 2 : ℝ) • z) i / Λ (ξ - (1 / 2 : ℝ) • z) - 2 * Real.pi * ξ i / Λ ξ| ≤
      2 * Real.pi / c₁ * (H * J z) := by
  have hΛ : c₁ ≤ H * Λ ξ := hξ.trans
    (mul_le_mul_of_nonneg_left (japaneseBracket_le_scalarBracketFrequency ξ) hH)
  have hξ₀ := fixedRows_bracket_pos ξ
  have hζ₀ := fixedRows_bracket_pos (ξ - (1 / 2 : ℝ) • z)
  have hπ := Real.pi_pos
  have hz := norm_le_japaneseBracket z
  have h₁ := abs_fixedRows_bracket_sub_le ξ (ξ - (1 / 2 : ℝ) • z)
  rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg (by norm_num)] at h₁
  have h₂ : |2 * Real.pi * (ξ - (1 / 2 : ℝ) • z) i - 2 * Real.pi * ξ i| ≤ Real.pi * ‖z‖ := by
    have e : 2 * Real.pi * (ξ - (1 / 2 : ℝ) • z) i - 2 * Real.pi * ξ i = -(Real.pi * z i) := by
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [e, abs_neg, abs_mul, abs_of_pos hπ]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le z i) hπ.le
  have h₃ := fixedRows_coordinate_le (ξ - (1 / 2 : ℝ) • z) i
  have e : 2 * Real.pi * (ξ - (1 / 2 : ℝ) • z) i / Λ (ξ - (1 / 2 : ℝ) • z) -
      2 * Real.pi * ξ i / Λ ξ =
      (2 * Real.pi * (ξ - (1 / 2 : ℝ) • z) i / Λ (ξ - (1 / 2 : ℝ) • z) *
        (Λ ξ - Λ (ξ - (1 / 2 : ℝ) • z)) +
        (2 * Real.pi * (ξ - (1 / 2 : ℝ) • z) i - 2 * Real.pi * ξ i)) / Λ ξ := by
    field_simp
    ring
  have h₄ : |2 * Real.pi * (ξ - (1 / 2 : ℝ) • z) i / Λ (ξ - (1 / 2 : ℝ) • z)| ≤ 1 := by
    rw [abs_div, abs_of_pos hζ₀, div_le_one hζ₀]
    exact h₃
  rw [e, abs_div, abs_of_pos hξ₀, div_le_iff₀ hξ₀]
  calc
    _ ≤ 1 * (2 * Real.pi * (1 / 2 * ‖z‖)) + Real.pi * ‖z‖ := by
      refine (abs_add_le _ _).trans (add_le_add ?_ h₂)
      rw [abs_mul]
      exact mul_le_mul h₄ h₁ (abs_nonneg _) zero_le_one
    _ = 2 * Real.pi * ‖z‖ := by ring
    _ ≤ 2 * Real.pi * J z := mul_le_mul_of_nonneg_left hz Real.two_pi_pos.le
    _ ≤ 2 * Real.pi * J z * (H * Λ ξ / c₁) := le_mul_of_one_le_right
      (mul_nonneg Real.two_pi_pos.le (japaneseBracket_pos z).le) ((one_le_div hc).mpr hΛ)
    _ = _ := by ring

end Mid

end NLW
