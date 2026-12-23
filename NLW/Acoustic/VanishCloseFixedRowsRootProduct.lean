module

public import NLW.Acoustic.VanishCloseFixedRowsCommutator
public import NLW.Acoustic.VanishCloseFixedRowsRelations

import NLW.Scalar.LevelAdjointNormComparison
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Product of a localized symbol with a symbol of order zero

Appendix B.4, (B.19): the product of the quantization of a symbol localized at frequencies `⟨ξ⟩ ∼ 1
/ H` with the quantization of a symbol of order zero is the quantization of the product symbol up to
an error of size `H`. The derivative of the second symbol gains one power of the bracket, which is
of size `H` on the support of the first one.

* `FixedRowsSym.norm_kernel_order_zero_le`: the difference of the kernels.
* `FixedRowsSym.op_order_zero`: the product rule.
-/

public section

noncomputable section

open Function MeasureTheory

namespace NLW

local notation "J" => japaneseBracket
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)

namespace FixedRowsSym

variable {q p : Space → Space → ℂ} {C D H c₁ c₂ : ℝ}

/-- The product of the kernels, compared with the kernel at the common midpoint. -/
theorem norm_kernel_order_zero_le (hq : FixedRowsSym C H c₁ c₂ q) (hH : 0 ≤ H) (hc : 0 < c₁)
    (hp : FixedRowsAmp D p)
    (hpl : ∀ z ξ η, ‖p z ξ - p z η‖ ≤ D * (‖ξ - η‖ * (Λ η)⁻¹) * (J z ^ (8 : ℕ))⁻¹) (x z w : Space) :
    ‖q z (x - (1 / 2 : ℝ) • z) * p w (x - z - (1 / 2 : ℝ) • w) -
        q z (x - (1 / 2 : ℝ) • (z + w)) * p w (x - (1 / 2 : ℝ) • (z + w))‖ ≤
      C * D * (1 + 1 / c₁) * H * (J z ^ (4 : ℕ))⁻¹ * (J w ^ (4 : ℕ))⁻¹ := by
  have hC := hq.nonneg
  have hD := hp.nonneg
  have hz8 := fixedRows_inv_nonneg z 8
  have hw8 := fixedRows_inv_nonneg w 8
  have hhalf (y : Space) : ‖(1 / 2 : ℝ) • y‖ ≤ J y := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_le_japaneseBracket y, norm_nonneg y]
  let m := x - (1 / 2 : ℝ) • (z + w)
  have h₁ : ‖(q z (x - (1 / 2 : ℝ) • z) - q z m) * p w (x - z - (1 / 2 : ℝ) • w)‖ ≤
      C * D * H * ((J z ^ (4 : ℕ))⁻¹ * (J w ^ (4 : ℕ))⁻¹) := by
    have h := hq.lipschitz z (x - (1 / 2 : ℝ) • z) m
    rw [show x - (1 / 2 : ℝ) • z - m = (1 / 2 : ℝ) • w by simp only [m]; module] at h
    rw [norm_mul]
    calc
      _ ≤ C * H * J w * (J z ^ (8 : ℕ))⁻¹ * (D * (J w ^ (8 : ℕ))⁻¹) :=
        mul_le_mul (h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hhalf w)
          (mul_nonneg hC hH)) hz8)) (hp.norm_le _ _) (norm_nonneg _)
          (mul_nonneg (mul_nonneg (mul_nonneg hC hH) (japaneseBracket_pos w).le) hz8)
      _ = C * D * H * ((J z ^ 0 * (J z ^ (8 : ℕ))⁻¹) * (J w ^ 1 * (J w ^ (8 : ℕ))⁻¹)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (fixedRows_weight_le (by norm_num))
        (fixedRows_weight_le (by norm_num)) (mul_nonneg (pow_nonneg (japaneseBracket_pos w).le _) hw8)
        (fixedRows_inv_nonneg z 4)) (mul_nonneg (mul_nonneg hC hD) hH)
  have h₂ : ‖q z m * (p w (x - z - (1 / 2 : ℝ) • w) - p w m)‖ ≤
      C * D * (1 / c₁) * H * ((J z ^ (4 : ℕ))⁻¹ * (J w ^ (4 : ℕ))⁻¹) := by
    by_cases h0 : q z m = 0
    · rw [h0, zero_mul, norm_zero]
      have := fixedRows_inv_nonneg z 4
      have := fixedRows_inv_nonneg w 4
      positivity
    have hm : (Λ m)⁻¹ ≤ 1 / c₁ * H := by
      have h₃ := (hq.support z m h0).1.trans
        (mul_le_mul_of_nonneg_left (japaneseBracket_le_scalarBracketFrequency m) hH)
      rw [inv_le_iff_one_le_mul₀ (fixedRows_bracket_pos m), mul_assoc, one_div, inv_mul_eq_div,
        one_le_div hc]
      exact h₃
    have h := hpl w (x - z - (1 / 2 : ℝ) • w) m
    rw [show x - z - (1 / 2 : ℝ) • w - m = -((1 / 2 : ℝ) • z) by simp only [m]; module, norm_neg] at h
    rw [norm_mul]
    have hΛ := inv_nonneg.mpr (fixedRows_bracket_pos m).le
    calc
      _ ≤ C * (J z ^ (8 : ℕ))⁻¹ * (D * (J z * (1 / c₁ * H)) * (J w ^ (8 : ℕ))⁻¹) :=
        mul_le_mul (hq.norm_le _ _) (h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul (hhalf z) hm hΛ (japaneseBracket_pos z).le) hD) hw8)) (norm_nonneg _)
          (mul_nonneg hC hz8)
      _ = C * D * (1 / c₁) * H * ((J z ^ 1 * (J z ^ (8 : ℕ))⁻¹) * (J w ^ 0 * (J w ^ (8 : ℕ))⁻¹)) := by
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (fixedRows_weight_le (by norm_num))
        (fixedRows_weight_le (by norm_num)) (mul_nonneg (pow_nonneg (japaneseBracket_pos w).le _) hw8)
        (fixedRows_inv_nonneg z 4)) (by positivity)
  calc
    _ = ‖(q z (x - (1 / 2 : ℝ) • z) - q z m) * p w (x - z - (1 / 2 : ℝ) • w) +
        q z m * (p w (x - z - (1 / 2 : ℝ) • w) - p w m)‖ := by
      congr 1
      ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h₁ h₂)
    _ = _ := by ring

section Kernels

variable {f : Space → ℂ} {B a : ℝ}

/-- The kernel of the product of two operators. -/
private def productKernel (q p : Space → Space → ℂ) (f : Space → ℂ) (x z w : Space) : ℂ :=
  q z (x - (1 / 2 : ℝ) • z) * (p w (x - z - (1 / 2 : ℝ) • w) * f (x - z - w))

/-- The kernel at the common midpoint. -/
private def productKernel' (q p : Space → Space → ℂ) (f : Space → ℂ) (x z w : Space) : ℂ :=
  q z (x - (1 / 2 : ℝ) • (z + w)) * p w (x - (1 / 2 : ℝ) • (z + w)) * f (x - (z + w))

private theorem measurable_productKernel (hq : FixedRowsAmp C q) (hp : FixedRowsAmp D p)
    (hf : Measurable f) :
    (Measurable fun y : (Space × Space) × Space ↦ productKernel q p f y.1.1 y.1.2 y.2) ∧
      Measurable fun y : (Space × Space) × Space ↦ productKernel' q p f y.1.1 y.1.2 y.2 := by
  have h₁ : Measurable fun y : (Space × Space) × Space ↦ (y.1.2, y.1.1 - (1 / 2 : ℝ) • y.1.2) := by
    fun_prop
  have h₂ : Measurable fun y : (Space × Space) × Space ↦
    (y.2, y.1.1 - y.1.2 - (1 / 2 : ℝ) • y.2) := by fun_prop
  have h₃ : Measurable fun y : (Space × Space) × Space ↦ y.1.1 - y.1.2 - y.2 := by fun_prop
  have h₄ : Measurable fun y : (Space × Space) × Space ↦
    (y.1.2, y.1.1 - (1 / 2 : ℝ) • (y.1.2 + y.2)) := by fun_prop
  have h₅ : Measurable fun y : (Space × Space) × Space ↦
    (y.2, y.1.1 - (1 / 2 : ℝ) • (y.1.2 + y.2)) := by fun_prop
  have h₆ : Measurable fun y : (Space × Space) × Space ↦ y.1.1 - (y.1.2 + y.2) := by fun_prop
  exact ⟨(hq.measurable.comp h₁).mul ((hp.measurable.comp h₂).mul (hf.comp h₃)),
    ((hq.measurable.comp h₄).mul (hp.measurable.comp h₅)).mul (hf.comp h₆)⟩

private theorem integrable_productKernel (hq : FixedRowsAmp C q) (hp : FixedRowsAmp D p)
    (hf : Measurable f) (hB : ∀ x, ‖f x‖ ≤ B) (x : Space) :
    Integrable (fun y : Space × Space ↦ productKernel q p f x y.1 y.2)
        ((volume : Measure Space).prod volume) ∧
      Integrable (fun y : Space × Space ↦ productKernel' q p f x y.1 y.2)
        ((volume : Measure Space).prod volume) := by
  obtain ⟨hm₁, hm₂⟩ := measurable_productKernel hq hp hf
  have hC := hq.nonneg
  have hD := hp.nonneg
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have h4 {r : Space → Space → ℂ} {E : ℝ} (hr : FixedRowsAmp E r) (z ξ : Space) :
      ‖r z ξ‖ ≤ E * (J z ^ (4 : ℕ))⁻¹ := by
    refine (hr.norm_le z ξ).trans (mul_le_mul_of_nonneg_left ?_ hr.nonneg)
    simpa only [pow_zero, one_mul] using fixedRows_weight_le (z := z) (k := 0) (by norm_num)
  have hbase : Integrable (fun y : Space × Space ↦
      C * (J y.1 ^ (4 : ℕ))⁻¹ * (D * (J y.2 ^ (4 : ℕ))⁻¹) * B)
      ((volume : Measure Space).prod volume) :=
    ((integrable_fixedRows_weight.const_mul C).mul_prod
      (integrable_fixedRows_weight.const_mul D)).mul_const B
  have hx : Measurable fun y : Space × Space ↦ ((x, y.1), y.2) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  constructor
  · refine hbase.mono' (hm₁.comp hx).aestronglyMeasurable (.of_forall fun y ↦ ?_)
    rw [productKernel, ← mul_assoc, norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (h4 hq _ _) (h4 hp _ _) (norm_nonneg _)
      (mul_nonneg hC (fixedRows_inv_nonneg _ 4))) (hB _) (norm_nonneg _)
      (mul_nonneg (mul_nonneg hC (fixedRows_inv_nonneg _ 4)) (mul_nonneg hD (fixedRows_inv_nonneg _ 4)))
  · refine hbase.mono' (hm₂.comp hx).aestronglyMeasurable (.of_forall fun y ↦ ?_)
    rw [productKernel', norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (h4 hq _ _) (h4 hp _ _) (norm_nonneg _)
      (mul_nonneg hC (fixedRows_inv_nonneg _ 4))) (hB _) (norm_nonneg _)
      (mul_nonneg (mul_nonneg hC (fixedRows_inv_nonneg _ 4)) (mul_nonneg hD (fixedRows_inv_nonneg _ 4)))

/-- Appendix B.4, (B.19): the product rule for a localized symbol and a symbol of order zero.
-/
theorem op_order_zero (hq : FixedRowsSym C H c₁ c₂ q) (hH : 0 ≤ H) (hc : 0 < c₁)
    (hp : FixedRowsAmp D p)
    (hpl : ∀ z ξ η, ‖p z ξ - p z η‖ ≤ D * (‖ξ - η‖ * (Λ η)⁻¹) * (J z ^ (8 : ℕ))⁻¹)
    (hfm : Measurable f) (hB : ∀ x, ‖f x‖ ≤ B) (hf : FixedRowsLe f a) :
    FixedRowsLe (fun x ↦ weylFourierOp volume q (weylFourierOp volume p f) x -
      weylPairIntegral volume volume (fun w ξ ↦ q w.1 ξ * p w.2 ξ) f x)
      (fixedRowsMass * (C * D * (1 + 1 / c₁) * H) * (fixedRowsMass * a)) := by
  obtain ⟨hm₁, hm₂⟩ := measurable_productKernel hq.toFixedRowsAmp hp hfm
  have hi := integrable_productKernel hq.toFixedRowsAmp hp hfm hB
  have hC := hq.nonneg
  have hD := hp.nonneg
  refine (fixedRows_double_kernel (K := fun x z w ↦ productKernel q p f x z w -
    productKernel' q p f x z w) (hm₁.sub hm₂) hfm hB hf (by positivity)
    fun x z w ↦ ?_).congr (.of_forall fun x ↦ ?_)
  · have e : productKernel q p f x z w - productKernel' q p f x z w =
        (q z (x - (1 / 2 : ℝ) • z) * p w (x - z - (1 / 2 : ℝ) • w) -
          q z (x - (1 / 2 : ℝ) • (z + w)) * p w (x - (1 / 2 : ℝ) • (z + w))) * f (x - z - w) := by
      rw [productKernel, productKernel', sub_sub x z w]
      ring
    rw [e, norm_mul]
    exact mul_le_mul_of_nonneg_right (hq.norm_kernel_order_zero_le hH hc hp hpl x z w) (norm_nonneg _)
  · have e₁ : weylFourierOp volume q (weylFourierOp volume p f) x =
        ∫ z, ∫ w, productKernel q p f x z w := by
      unfold weylFourierOp
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only [productKernel]
      rw [← integral_const_mul]
    have e₂ : weylPairIntegral volume volume (fun w ξ ↦ q w.1 ξ * p w.2 ξ) f x =
        ∫ z, ∫ w, productKernel' q p f x z w := (integral_prod _ (hi x).2)
    dsimp only
    rw [e₁, e₂, ← integral_sub (hi x).1.integral_prod_left (hi x).2.integral_prod_left]
    refine integral_congr_ae ?_
    filter_upwards [(hi x).1.prod_right_ae, (hi x).2.prod_right_ae] with z h₁ h₂
    exact integral_sub h₁ h₂

end Kernels

end FixedRowsSym

end NLW
