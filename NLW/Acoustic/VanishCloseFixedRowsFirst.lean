module

public import NLW.Acoustic.VanishCloseFixedRowsLinear

import NLW.Scalar.LevelAdjointNormComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first row on a fixed time slice

Lemma 8.8. The first component of the positive system is `Op(λ_b) w`. On a time slice its rate,
multiplied by the scale `H`, is `H Λ (Y - K u)`, where `u` and `Y` are the Fourier transforms of `w`
and of `D w`, and `K` is the drift. A localized symbol applied to this rate is, up to an error of
size `H` in `L²`, the localized symbol multiplied by the frequency and applied to the second
component `Π₁ D w`, minus `H` times the drift of the first component.

* `exists_fixedRows_first_line`: this statement, with a constant which depends only on the bounds of
  the amplitudes, on the level of the cutoff and on the localization radii `c₁`, `c₂`. The relation
  between the two localized symbols and the bounds on `u` and `Y` are hypotheses.
-/

public section

noncomputable section

open Function MeasureTheory

namespace NLW

local notation "J" => japaneseBracket
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)
local notation "σ₁" => (fun t : ℝ ↦ Real.smoothTransition (t - 1))
local notation "R[" H "]" => fun x : Space ↦ carrierR H (adjointAngularFrequency x)

theorem fixedRows_carrierR_pos {H : ℝ} (hH : 0 < H) (x : Space) : 0 < R[H] x :=
  mul_pos hH (carrierQ_pos_le_bracket H _).1

theorem measurable_fixedRows_cutoff (H η : ℝ) :
    Measurable (carrierP σ₁ (H / η) : Space → ℝ) := by
  have hσ : Measurable σ₁ :=
    (Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const)).measurable
  exact hσ.comp (measurable_fixedRows_japaneseBracket.const_mul _)

/-- The kernel of the first row, before and after the localization. -/
theorem fixedRows_first_kernel {η C C₁ c₁ c₂ H : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) (hc₁ : 4 * η ≤ c₁)
    (hC₁ : 0 ≤ C₁) (hH : 0 < H) {q r : Space → Space → ℂ} (hq : FixedRowsSym C H c₁ c₂ q)
    (h : ∀ z ξ, ‖q z ξ * ((H * Λ ξ : ℝ) : ℂ) - r z ξ‖ ≤ C₁ * H * (J z ^ (8 : ℕ))⁻¹) (z ξ : Space) :
    ‖q z ξ * ((H * Λ (ξ - (1 / 2 : ℝ) • z) : ℝ) : ℂ) -
        r z ξ * (carrierP σ₁ (H / η) (ξ - (1 / 2 : ℝ) • z) : ℂ)‖ ≤
      (C * (1 + 4 * Real.pi) * (2 / c₁) + C * Real.pi * (2 / η) + C₁ * (2 / η)) * H *
        (J z ^ (4 : ℕ))⁻¹ * R[H] (ξ - (1 / 2 : ℝ) • z) := by
  have hc : 0 < c₁ := by linarith
  have hC := hq.nonneg
  have hπ := Real.pi_pos
  have hz := japaneseBracket_pos z
  have hz₁ := one_le_japaneseBracket z
  have hw := fixedRows_inv_nonneg z 8
  have hP := fixedRows_cutoff_mem H η (ξ - (1 / 2 : ℝ) • z)
  have hPR := fixedRows_cutoff_le_carrierR hH.le hη hη₁ (ξ - (1 / 2 : ℝ) • z)
  have hR := fixedRows_carrierR_nonneg hH.le (ξ - (1 / 2 : ℝ) • z)
  have hm := fixedRows_mid_bracket hH.le ξ z
  have hlow (h₁ : carrierP σ₁ (H / η) (ξ - (1 / 2 : ℝ) • z) ≠ 1) :=
    fixedRows_le_carrierR hH.le (ξ - (1 / 2 : ℝ) • z) (fixedRows_low_bracket hH.le hη hη₁ h₁)
  have hmid (h₀ : q z ξ ≠ 0) (h₁ : carrierP σ₁ (H / η) (ξ - (1 / 2 : ℝ) • z) ≠ 1) :=
    fixedRows_mid_cutoff hH.le hη hc₁ (hq.support z ξ h₀).1 h₁
  have hq₀ := hq.norm_le z ξ
  have hd := h z ξ
  have hw₁ := fixedRows_weight_le (z := z) (k := 1) (by norm_num)
  have hw₀ := fixedRows_weight_le (z := z) (k := 0) (by norm_num)
  rw [pow_one] at hw₁
  rw [pow_zero, one_mul] at hw₀
  have hΛ : 0 ≤ H * Λ (ξ - (1 / 2 : ℝ) • z) := mul_nonneg hH.le (fixedRows_bracket_pos _).le
  dsimp only at hPR hR hlow ⊢
  generalize carrierR H (adjointAngularFrequency (ξ - (1 / 2 : ℝ) • z)) = ρ at *
  generalize carrierP σ₁ (H / η) (ξ - (1 / 2 : ℝ) • z) = p at *
  generalize H * Λ (ξ - (1 / 2 : ℝ) • z) = l at *
  generalize H * Λ ξ = l₀ at *
  generalize q z ξ = a at *
  generalize r z ξ = b at *
  have e : a * (l : ℂ) - b * (p : ℂ) =
      a * ((l * (1 - p) : ℝ) : ℂ) + a * (((l - l₀) * p : ℝ) : ℂ) + (a * (l₀ : ℂ) - b) * (p : ℂ) := by
    push_cast
    ring
  have h₁ : ‖a * ((l * (1 - p) : ℝ) : ℂ)‖ ≤
      C * (1 + 4 * Real.pi) * (2 / c₁) * H * (J z ^ (4 : ℕ))⁻¹ * ρ := by
    by_cases ha : a = 0
    · rw [ha, zero_mul, norm_zero]
      positivity
    by_cases hp : p = 1
    · rw [hp, sub_self, mul_zero, Complex.ofReal_zero, mul_zero, norm_zero]
      positivity
    have h₂ := hlow hp
    have h₃ := hmid ha hp
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hΛ (sub_nonneg.mpr hP.2))]
    calc
      _ ≤ C * (J z ^ (8 : ℕ))⁻¹ * ((1 + 4 * Real.pi) * ρ * 1) :=
        mul_le_mul hq₀ (mul_le_mul h₂ (sub_le_self 1 hP.1) (sub_nonneg.mpr hP.2) (by positivity))
          (mul_nonneg hΛ (sub_nonneg.mpr hP.2)) (mul_nonneg hC hw)
      _ ≤ C * (J z ^ (8 : ℕ))⁻¹ * ((1 + 4 * Real.pi) * ρ * (2 / c₁ * (H * J z))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ (by positivity)) (by positivity)
      _ = C * (1 + 4 * Real.pi) * (2 / c₁) * H * (J z * (J z ^ (8 : ℕ))⁻¹) * ρ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw₁ (by positivity)) hR
  have h₂ : ‖a * (((l - l₀) * p : ℝ) : ℂ)‖ ≤
      C * Real.pi * (2 / η) * H * (J z ^ (4 : ℕ))⁻¹ * ρ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hP.1]
    calc
      _ ≤ C * (J z ^ (8 : ℕ))⁻¹ * (Real.pi * H * J z * (2 / η * ρ)) :=
        mul_le_mul hq₀ (mul_le_mul hm hPR hP.1 (by positivity)) (mul_nonneg (abs_nonneg _) hP.1)
          (mul_nonneg hC hw)
      _ = C * Real.pi * (2 / η) * H * (J z * (J z ^ (8 : ℕ))⁻¹) * ρ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw₁ (by positivity)) hR
  have h₃ : ‖(a * (l₀ : ℂ) - b) * (p : ℂ)‖ ≤ C₁ * (2 / η) * H * (J z ^ (4 : ℕ))⁻¹ * ρ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hP.1]
    calc
      _ ≤ C₁ * H * (J z ^ (8 : ℕ))⁻¹ * (2 / η * ρ) :=
        mul_le_mul hd hPR hP.1 (by positivity)
      _ = C₁ * (2 / η) * H * (J z ^ (8 : ℕ))⁻¹ * ρ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw₀ (by positivity)) hR
  rw [e]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂))
    h₃)).trans_eq ?_
  ring

/-- Lemma 8.8: the first row on a time slice. -/
theorem exists_fixedRows_first_line {η C C₁ D c₁ : ℝ} (c₂ : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hc₁ : 4 * η ≤ c₁) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {H : ℝ}, 0 < H → H ≤ 1 → ∀ {q r k : Space → Space → ℂ},
      FixedRowsSym C H c₁ c₂ q → FixedRowsAmp C r → FixedRowsDrift D k →
      (∀ z ξ, ‖q z ξ * ((H * Λ ξ : ℝ) : ℂ) - r z ξ‖ ≤ C₁ * H * (J z ^ (8 : ℕ))⁻¹) →
      ∀ {u Y : Space → ℂ}, Measurable u → Measurable Y → ∀ {B a₁ a₂ : ℝ},
        (∀ x, J x ^ 4 * ‖(Λ x : ℂ) * u x‖ ≤ B) → (∀ x, J x ^ 4 * ‖Y x‖ ≤ B) →
        FixedRowsLe (fun x ↦ (Λ x : ℂ) * u x) a₁ → FixedRowsLe (fun x ↦ (R[H] x : ℂ) * Y x) a₂ →
        FixedRowsLe (fun x ↦
          weylFourierOp volume q
              (fun y ↦ ((H * Λ y : ℝ) : ℂ) * (Y y - weylFourierOp volume k u y)) x -
            weylFourierOp volume r (fun y ↦ (carrierP σ₁ (H / η) y : ℂ) * Y y) x +
            (H : ℂ) * weylFourierOp volume q (weylFourierOp volume k fun y ↦ (Λ y : ℂ) * u y) x)
          (K * H * (a₁ + a₂)) := by
  have hc : 0 < c₁ := by linarith
  have hπ := Real.pi_pos
  have hM := fixedRowsMass_nonneg
  let K₁ := C * (1 + 4 * Real.pi) * (2 / c₁) + C * Real.pi * (2 / η) + C₁ * (2 / η)
  have hK₁ : 0 ≤ K₁ := by positivity
  let K₂ := fixedRowsMass * C * (fixedRowsMass * (4 * Real.pi * D))
  have hK₂ : 0 ≤ K₂ := by positivity
  refine ⟨fixedRowsMass * K₁ + K₂, by positivity, ?_⟩
  intro H hH hH₁ q r k hq hr hk hd u Y hu hY B a₁ a₂ hBu hBY ha₁ ha₂
  have hJc : Measurable fun x : Space ↦ (J x : ℂ) :=
    Complex.measurable_ofReal.comp measurable_fixedRows_japaneseBracket
  have hΛm : Measurable fun x : Space ↦ (Λ x : ℂ) :=
    Complex.measurable_ofReal.comp measurable_fixedRows_bracket
  have hPm : Measurable fun x : Space ↦ (carrierP σ₁ (H / η) x : ℂ) :=
    Complex.measurable_ofReal.comp (measurable_fixedRows_cutoff H η)
  have hu₁ : Measurable fun x ↦ (Λ x : ℂ) * u x := hΛm.mul hu
  have hΛ₁ (x : Space) : 1 ≤ Λ x :=
    (one_le_japaneseBracket x).trans (japaneseBracket_le_scalarBracketFrequency x)
  have hB (x : Space) : J x * ‖(Λ x : ℂ) * u x‖ ≤ B := by
    refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans (hBu x)
    simpa only [pow_one] using
      pow_le_pow_right₀ (one_le_japaneseBracket x) (show 1 ≤ 4 by norm_num)
  have hB' (x : Space) : J x * ‖u x‖ ≤ B := by
    refine (mul_le_mul_of_nonneg_left ?_ (japaneseBracket_pos x).le).trans (hB x)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fixedRows_bracket_pos x).le]
    exact le_mul_of_one_le_left (norm_nonneg _) (hΛ₁ x)
  -- the fields
  obtain ⟨b₁, hb₁⟩ := exists_fixedRowsLe_bracket hu₁ hBu
  obtain ⟨b₂, hb₂⟩ := exists_fixedRowsLe_bracket hY hBY
  let T : Space → ℂ := weylFourierOp volume k fun y ↦ (Λ y : ℂ) * u y
  have hTm : Measurable T := measurable_fixedRows_op hk.measurable hu₁
  have hT := hk.op_le hu₁ hb₁
  let E (x : Space) : ℂ := (Λ x : ℂ) * weylFourierOp volume k u x - T x
  have hEm : Measurable E := (hΛm.mul (measurable_fixedRows_op hk.measurable hu)).sub hTm
  have hE : FixedRowsLe E (fixedRowsMass * (4 * Real.pi * D) * a₁) :=
    hk.bracket_commutator hu hB' hB ha₁
  let G (x : Space) : ℂ := ((H * Λ x : ℝ) : ℂ) * Y x
  have hGm : Measurable G := (Complex.measurable_ofReal.comp
    (measurable_fixedRows_bracket.const_mul H)).mul hY
  have hG : FixedRowsLe G (2 * Real.pi * b₂) := by
    refine hb₂.of_norm_le hGm.aestronglyMeasurable Real.two_pi_pos.le fun x ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hH.le (fixedRows_bracket_pos x).le),
      Real.norm_of_nonneg (japaneseBracket_pos x).le, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact (mul_le_of_le_one_left (fixedRows_bracket_pos x).le hH₁).trans
      (fixedRows_bracket_le_two_pi x)
  let S (x : Space) : ℂ := (carrierP σ₁ (H / η) x : ℂ) * Y x
  have hSm : Measurable S := hPm.mul hY
  have hS : FixedRowsLe S (2 / η * a₂) := by
    refine ha₂.of_norm_le hSm.aestronglyMeasurable (by positivity) fun x ↦ ?_
    dsimp only [S]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (fixedRows_cutoff_mem H η x).1,
      Real.norm_of_nonneg (fixedRows_carrierR_nonneg hH.le x), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (fixedRows_cutoff_le_carrierR hH.le hη hη₁ x) (norm_nonneg _)
  -- the localized symbols on the second component
  have h₁ : FixedRowsLe (fun x ↦ weylFourierOp volume q G x - weylFourierOp volume r S x)
      (fixedRowsMass * (K₁ * H) * a₂) := by
    refine fixedRows_kernel_sub hq.toFixedRowsAmp hr (F := fun x ↦ (R[H] x : ℂ) * Y x)
      (m := fun x ↦ ((H * Λ x : ℝ) : ℂ) * (R[H] x : ℂ)⁻¹)
      (n := fun x ↦ (carrierP σ₁ (H / η) x : ℂ) * (R[H] x : ℂ)⁻¹) (fun x ↦ ?_) (fun x ↦ ?_) hGm
      hSm hG hS ha₂ (by positivity) fun z ξ ↦ ?_
    · have := Complex.ofReal_ne_zero.mpr (fixedRows_carrierR_pos hH x).ne'
      dsimp only [G] at this ⊢
      field_simp
    · have := Complex.ofReal_ne_zero.mpr (fixedRows_carrierR_pos hH x).ne'
      dsimp only [S] at this ⊢
      field_simp
    · have hR := fixedRows_carrierR_pos hH (ξ - (1 / 2 : ℝ) • z)
      have h := fixedRows_first_kernel hη hη₁ hc₁ hC₁ hH hq hd z ξ
      dsimp only at hR h ⊢
      rw [← mul_assoc, ← mul_assoc, ← sub_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hR.le, ← div_eq_mul_inv, div_le_iff₀ hR]
      exact h
  have h₂ := ((hq.op_le hEm hE).2).const_mul (H : ℂ)
  have ha₁₀ := ha₁.nonneg
  have ha₂₀ := ha₂.nonneg
  have hbound : fixedRowsMass * (K₁ * H) * a₂ +
      ‖(H : ℂ)‖ * (fixedRowsMass * C * (fixedRowsMass * (4 * Real.pi * D) * a₁)) ≤
      (fixedRowsMass * K₁ + K₂) * H * (a₁ + a₂) := by
    rw [Complex.norm_real, Real.norm_of_nonneg hH.le]
    have p₁ : 0 ≤ fixedRowsMass * K₁ * H * a₁ := by positivity
    have p₂ : 0 ≤ K₂ * H * a₂ := by positivity
    calc
      _ = fixedRowsMass * K₁ * H * a₂ + K₂ * H * a₁ := by
        simp only [K₂]
        ring
      _ ≤ fixedRowsMass * K₁ * H * a₂ + K₂ * H * a₁ +
          (fixedRowsMass * K₁ * H * a₁ + K₂ * H * a₂) := le_add_of_nonneg_right (add_nonneg p₁ p₂)
      _ = _ := by ring
  -- the decomposition
  have hTE : FixedRowsLe (fun x ↦ T x + E x) _ := hT.add hE
  have hHTE := hTE.const_mul (H : ℂ)
  have s₁ := hq.op_sub hGm ((hTm.add hEm).const_mul (H : ℂ)) hG hHTE
  have s₂ := hq.op_add hTm hEm hT hE
  refine ((h₁.sub h₂).mono hbound).congr ?_
  filter_upwards [s₁, s₂] with x h₁ h₂
  have e : (fun y ↦ ((H * Λ y : ℝ) : ℂ) * (Y y - weylFourierOp volume k u y)) =
      fun y ↦ G y - (H : ℂ) * (T y + E y) := by
    funext y
    simp only [G, E]
    push_cast
    ring
  have h₃ : weylFourierOp volume q (fun y ↦ G y - (H : ℂ) * (T y + E y)) x =
      weylFourierOp volume q G x -
        (H : ℂ) * (weylFourierOp volume q T x + weylFourierOp volume q E x) := by
    refine h₁.trans ?_
    rw [← h₂]
    exact congrArg (weylFourierOp volume q G x - ·) (fixedRows_op_const_mul q _ _ x)
  rw [e, h₃]
  ring

end NLW
