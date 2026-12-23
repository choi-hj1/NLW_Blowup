module

public import NLW.Acoustic.VanishCloseFixedRowsDrift

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Commutator of a localized symbol with the drift

Appendix B.4, (B.19): a symbol localized at frequencies `⟨ξ⟩ ≤ c₂ / H`, whose amplitude is Lipschitz
in the frequency with constant of size `H`, has a bounded commutator with the drift, uniformly in
`H`. This is the product rule with one derivative on each factor.

* `FixedRowsSym`: the localized amplitudes.
* `fixedRows_double_kernel`: the shift estimate for kernels with two shifts.
* `FixedRowsSym.commutator_le`: the commutator bound.
-/

public section

noncomputable section

open Function MeasureTheory

namespace NLW

local notation "J" => japaneseBracket

/-- An amplitude localized at frequencies with `c₁ ≤ H ⟨ξ⟩ ≤ c₂`, with decay `⟨z⟩⁻⁸` in the shift and
Lipschitz in the frequency with constant `C H`. -/
structure FixedRowsSym (C H c₁ c₂ : ℝ) (q : Space → Space → ℂ) : Prop extends FixedRowsAmp C q where
  lipschitz : ∀ z ξ η, ‖q z ξ - q z η‖ ≤ C * H * ‖ξ - η‖ * (J z ^ (8 : ℕ))⁻¹
  support : ∀ z ξ, q z ξ ≠ 0 → c₁ ≤ H * J ξ ∧ H * J ξ ≤ c₂

theorem fixedRows_inv_nonneg (z : Space) (k : ℕ) : 0 ≤ (J z ^ k)⁻¹ :=
  inv_nonneg.mpr (pow_nonneg (japaneseBracket_pos z).le _)

theorem measurable_fixedRows_japaneseBracket : Measurable (J : Space → ℝ) :=
  lipschitzWith_japaneseBracket.continuous.measurable

/-- The majorant of the shift integral. -/
theorem fixedRows_majorant {f : Space → ℂ} (hfm : Measurable f) {a : ℝ} (hf : FixedRowsLe f a) :
    FixedRowsLe (fun x ↦ ((∫ z, (J z ^ (4 : ℕ))⁻¹ * ‖f (x - z)‖ : ℝ) : ℂ)) (fixedRowsMass * a) := by
  have hm : Measurable (uncurry fun x z : Space ↦ (((J z ^ (4 : ℕ))⁻¹ * ‖f (x - z)‖ : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp
      ((((measurable_fixedRows_japaneseBracket.comp measurable_snd).pow_const 4).inv).mul
        (hfm.comp (measurable_fst.sub measurable_snd)).norm)
  have h := (fixedRows_kernel hm hf zero_le_one fun x z ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (fixedRows_inv_nonneg z 4) (norm_nonneg _)), one_mul]).2
  rw [mul_one] at h
  refine h.congr (.of_forall fun x ↦ ?_)
  exact integral_ofReal

theorem fixedRows_majorant_norm (f : Space → ℂ) (x : Space) :
    ‖((∫ z, (J z ^ (4 : ℕ))⁻¹ * ‖f (x - z)‖ : ℝ) : ℂ)‖ = ∫ z, (J z ^ (4 : ℕ))⁻¹ * ‖f (x - z)‖ := by
  rw [Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun z ↦
    mul_nonneg (fixedRows_inv_nonneg z 4) (norm_nonneg _))]

theorem integrable_fixedRows_majorant {f : Space → ℂ} (hfm : Measurable f) {B : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) (x : Space) :
    Integrable fun w ↦ (J w ^ (4 : ℕ))⁻¹ * ‖f (x - w)‖ := by
  refine (integrable_fixedRows_weight.mul_const B).mono'
    ((measurable_fixedRows_japaneseBracket.pow_const 4).inv.mul
      (hfm.comp (measurable_const.sub measurable_id)).norm).aestronglyMeasurable
    (.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (fixedRows_inv_nonneg w 4) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (hB _) (fixedRows_inv_nonneg w 4)

/-- The shift estimate for a kernel with two shifts. -/
theorem fixedRows_double_kernel {K : Space → Space → Space → ℂ} {f : Space → ℂ} {c a B : ℝ}
    (hK : Measurable fun y : (Space × Space) × Space ↦ K y.1.1 y.1.2 y.2) (hfm : Measurable f)
    (hB : ∀ x, ‖f x‖ ≤ B) (hf : FixedRowsLe f a) (hc : 0 ≤ c)
    (hdom : ∀ x z w, ‖K x z w‖ ≤ c * (J z ^ (4 : ℕ))⁻¹ * (J w ^ (4 : ℕ))⁻¹ * ‖f (x - z - w)‖) :
    FixedRowsLe (fun x ↦ ∫ z, ∫ w, K x z w) (fixedRowsMass * c * (fixedRowsMass * a)) := by
  have hKm : Measurable (uncurry fun x z : Space ↦ ∫ w, K x z w) :=
    (hK.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Space))).measurable
  refine (fixedRows_kernel hKm (fixedRows_majorant hfm hf) hc fun x z ↦ ?_).2
  rw [fixedRows_majorant_norm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_fixedRows_majorant hfm hB (x - z)).const_mul _)
    (.of_forall fun w ↦ (hdom x z w).trans_eq ?_)
  ring

namespace FixedRowsSym

variable {q k : Space → Space → ℂ} {C H c₁ c₂ D : ℝ}

/-- The two products of the kernels of a localized symbol and of the drift differ by a kernel which
decays in both shifts, uniformly in the scale. -/
theorem norm_kernel_commutator_le (hq : FixedRowsSym C H c₁ c₂ q) (hk : FixedRowsDrift D k)
    (hH : 0 ≤ H) (hH₁ : H ≤ 1) (hc₂ : 0 ≤ c₂) (x z w : Space) :
    ‖q z (x - (1 / 2 : ℝ) • z) * k w (x - z - (1 / 2 : ℝ) • w) -
        k w (x - (1 / 2 : ℝ) • w) * q z (x - w - (1 / 2 : ℝ) • z)‖ ≤
      C * D * (c₂ + 3) * (J z ^ (4 : ℕ))⁻¹ * (J w ^ (4 : ℕ))⁻¹ := by
  have hC := hq.nonneg
  have hD := hk.nonneg
  have hz := japaneseBracket_pos z
  have hw := japaneseBracket_pos w
  have hz₁ := one_le_japaneseBracket z
  have hw₁ := one_le_japaneseBracket w
  have hzn := norm_le_japaneseBracket z
  have hwn := norm_le_japaneseBracket w
  have hz8 := fixedRows_inv_nonneg z 8
  have hw8 := fixedRows_inv_nonneg w 8
  have h₁ : ‖q z (x - (1 / 2 : ℝ) • z) *
      (k w (x - z - (1 / 2 : ℝ) • w) - k w (x - (1 / 2 : ℝ) • w))‖ ≤
        C * D * ((J z ^ (4 : ℕ))⁻¹ * (J w ^ (4 : ℕ))⁻¹) := by
    have hd : x - z - (1 / 2 : ℝ) • w - (x - (1 / 2 : ℝ) • w) = -z := by module
    have h := hk.lipschitz w (x - z - (1 / 2 : ℝ) • w) (x - (1 / 2 : ℝ) • w)
    rw [hd, norm_neg] at h
    rw [norm_mul]
    calc
      _ ≤ C * (J z ^ (8 : ℕ))⁻¹ * (D * J z * (J w ^ (8 : ℕ))⁻¹) :=
        mul_le_mul (hq.norm_le _ _) (h.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hzn hD) hw8)) (norm_nonneg _) (mul_nonneg hC hz8)
      _ = C * D * ((J z ^ 1 * (J z ^ (8 : ℕ))⁻¹) * (J w ^ 0 * (J w ^ (8 : ℕ))⁻¹)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (fixedRows_weight_le (by norm_num))
        (fixedRows_weight_le (by norm_num)) (by positivity) (fixedRows_inv_nonneg z 4))
        (mul_nonneg hC hD)
  have h₂ : ‖k w (x - (1 / 2 : ℝ) • w) *
      (q z (x - (1 / 2 : ℝ) • z) - q z (x - w - (1 / 2 : ℝ) • z))‖ ≤
        C * D * (c₂ + 2) * ((J z ^ (4 : ℕ))⁻¹ * (J w ^ (4 : ℕ))⁻¹) := by
    by_cases h0 : q z (x - (1 / 2 : ℝ) • z) = 0 ∧ q z (x - w - (1 / 2 : ℝ) • z) = 0
    · rw [h0.1, h0.2, sub_zero, mul_zero, norm_zero]
      exact mul_nonneg (by positivity)
        (mul_nonneg (fixedRows_inv_nonneg z 4) (fixedRows_inv_nonneg w 4))
    have hlow : H * J (x - (1 / 2 : ℝ) • w) ≤ (c₂ + 2) * (J z * J w) := by
      have hhalf (y : Space) : ‖(1 / 2 : ℝ) • y‖ ≤ J y := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith [norm_le_japaneseBracket y, norm_nonneg y]
      have hzw : (1 : ℝ) ≤ J z * J w := one_le_mul_of_one_le_of_one_le hz₁ hw₁
      have hzl : J z ≤ J z * J w := le_mul_of_one_le_right hz.le hw₁
      have hwl : J w ≤ J z * J w := le_mul_of_one_le_left hw.le hz₁
      have hstep (y v : Space) (hy : H * J y ≤ c₂) (hv : ‖v‖ ≤ J z + J w)
          (he : x - (1 / 2 : ℝ) • w = y + v) :
          H * J (x - (1 / 2 : ℝ) • w) ≤ (c₂ + 2) * (J z * J w) := by
        rw [he]
        calc
          _ ≤ H * (J y + ‖v‖) := mul_le_mul_of_nonneg_left (japaneseBracket_add_le _ _) hH
          _ ≤ c₂ + 1 * (J z + J w) := by
            rw [mul_add]
            exact add_le_add hy (mul_le_mul hH₁ hv (norm_nonneg _) zero_le_one)
          _ ≤ c₂ * (J z * J w) + (J z * J w + J z * J w) := by
            rw [one_mul]
            exact add_le_add (le_mul_of_one_le_right hc₂ hzw) (add_le_add hzl hwl)
          _ = _ := by ring
      by_cases h1 : q z (x - (1 / 2 : ℝ) • z) = 0
      · have h2 : q z (x - w - (1 / 2 : ℝ) • z) ≠ 0 := fun h ↦ h0 ⟨h1, h⟩
        refine hstep _ ((1 / 2 : ℝ) • w + (1 / 2 : ℝ) • z) (hq.support _ _ h2).2 ?_ (by module)
        exact (norm_add_le _ _).trans ((add_le_add (hhalf w) (hhalf z)).trans_eq (add_comm _ _))
      · refine hstep _ ((1 / 2 : ℝ) • z - (1 / 2 : ℝ) • w) (hq.support _ _ h1).2 ?_ (by module)
        exact (norm_sub_le _ _).trans (add_le_add (hhalf z) (hhalf w))
    have hd : x - (1 / 2 : ℝ) • z - (x - w - (1 / 2 : ℝ) • z) = w := by module
    have h := hq.lipschitz z (x - (1 / 2 : ℝ) • z) (x - w - (1 / 2 : ℝ) • z)
    rw [hd] at h
    rw [norm_mul]
    calc
      _ ≤ D * J (x - (1 / 2 : ℝ) • w) * (J w ^ (8 : ℕ))⁻¹ * (C * H * J w * (J z ^ (8 : ℕ))⁻¹) :=
        mul_le_mul (hk.norm_le _ _) (h.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hwn (mul_nonneg hC hH)) hz8)) (norm_nonneg _)
          (mul_nonneg (mul_nonneg hD (japaneseBracket_pos _).le) hw8)
      _ = C * D * J w * ((J z ^ (8 : ℕ))⁻¹ * (J w ^ (8 : ℕ))⁻¹) * (H * J (x - (1 / 2 : ℝ) • w)) := by
        ring
      _ ≤ C * D * J w * ((J z ^ (8 : ℕ))⁻¹ * (J w ^ (8 : ℕ))⁻¹) * ((c₂ + 2) * (J z * J w)) :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
      _ = C * D * (c₂ + 2) * ((J z ^ 1 * (J z ^ (8 : ℕ))⁻¹) * (J w ^ 2 * (J w ^ (8 : ℕ))⁻¹)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (fixedRows_weight_le (by norm_num))
        (fixedRows_weight_le (by norm_num)) (by positivity) (fixedRows_inv_nonneg z 4))
        (by positivity)
  calc
    _ = ‖q z (x - (1 / 2 : ℝ) • z) *
          (k w (x - z - (1 / 2 : ℝ) • w) - k w (x - (1 / 2 : ℝ) • w)) +
        k w (x - (1 / 2 : ℝ) • w) *
          (q z (x - (1 / 2 : ℝ) • z) - q z (x - w - (1 / 2 : ℝ) • z))‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h₁ h₂)
    _ = _ := by ring

/-- Appendix B.4, (B.19): the commutator of a localized symbol with the drift is bounded, uniformly
in the scale. -/
theorem commutator_le (hq : FixedRowsSym C H c₁ c₂ q) (hk : FixedRowsDrift D k) (hH : 0 ≤ H)
    (hH₁ : H ≤ 1) (hc₂ : 0 ≤ c₂) {f : Space → ℂ} (hfm : Measurable f) {B a : ℝ}
    (hB : ∀ x, J x * ‖f x‖ ≤ B) (hf : FixedRowsLe f a) :
    FixedRowsLe (fun x ↦ weylFourierOp volume q (weylFourierOp volume k f) x -
      weylFourierOp volume k (weylFourierOp volume q f) x)
      (fixedRowsMass * (C * D * (c₂ + 3)) * (fixedRowsMass * a)) := by
  have hC := hq.nonneg
  have hD := hk.nonneg
  have hB₀ : 0 ≤ B := (mul_nonneg (japaneseBracket_pos 0).le (norm_nonneg _)).trans (hB 0)
  have hB' (x : Space) : ‖f x‖ ≤ B :=
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_japaneseBracket x)).trans (hB x)
  let K₁ (x z w : Space) : ℂ :=
    q z (x - (1 / 2 : ℝ) • z) * (k w (x - z - (1 / 2 : ℝ) • w) * f (x - z - w))
  let K₂ (x z w : Space) : ℂ :=
    k w (x - (1 / 2 : ℝ) • w) * (q z (x - w - (1 / 2 : ℝ) • z) * f (x - w - z))
  have hm₁ : Measurable fun y : (Space × Space) × Space ↦ K₁ y.1.1 y.1.2 y.2 := by
    have h₁ : Measurable fun y : (Space × Space) × Space ↦
      (y.1.2, y.1.1 - (1 / 2 : ℝ) • y.1.2) := by fun_prop
    have h₂ : Measurable fun y : (Space × Space) × Space ↦
      (y.2, y.1.1 - y.1.2 - (1 / 2 : ℝ) • y.2) := by fun_prop
    have h₃ : Measurable fun y : (Space × Space) × Space ↦ y.1.1 - y.1.2 - y.2 := by fun_prop
    exact (hq.measurable.comp h₁).mul ((hk.measurable.comp h₂).mul (hfm.comp h₃))
  have hm₂ : Measurable fun y : (Space × Space) × Space ↦ K₂ y.1.1 y.1.2 y.2 := by
    have h₁ : Measurable fun y : (Space × Space) × Space ↦
      (y.2, y.1.1 - (1 / 2 : ℝ) • y.2) := by fun_prop
    have h₂ : Measurable fun y : (Space × Space) × Space ↦
      (y.1.2, y.1.1 - y.2 - (1 / 2 : ℝ) • y.1.2) := by fun_prop
    have h₃ : Measurable fun y : (Space × Space) × Space ↦ y.1.1 - y.2 - y.1.2 := by fun_prop
    exact (hk.measurable.comp h₁).mul ((hq.measurable.comp h₂).mul (hfm.comp h₃))
  have hbase : Integrable (fun y : Space × Space ↦ (J y.1 ^ (4 : ℕ))⁻¹ * (J y.2 ^ (4 : ℕ))⁻¹)
      ((volume : Measure Space).prod volume) :=
    integrable_fixedRows_weight.mul_prod integrable_fixedRows_weight
  have hq4 (z ξ : Space) : ‖q z ξ‖ ≤ C * (J z ^ (4 : ℕ))⁻¹ := (hq.norm_le z ξ).trans
    (mul_le_mul_of_nonneg_left (by
      simpa only [pow_zero, one_mul] using fixedRows_weight_le (z := z) (k := 0) (by norm_num)) hC)
  have hkf (x w : Space) : ‖k w (x - (1 / 2 : ℝ) • w) * f (x - w)‖ ≤
      2 * D * (J w ^ (4 : ℕ))⁻¹ * B := by
    have h := fixedRows_weight_le (z := w) (k := 1) (by norm_num)
    rw [pow_one] at h
    exact (hk.norm_kernel_le x w).trans (mul_le_mul (mul_le_mul_of_nonneg_left h (by positivity))
      (hB _) (mul_nonneg (japaneseBracket_pos _).le (norm_nonneg _))
      (mul_nonneg (by positivity) (fixedRows_inv_nonneg w 4)))
  have hi₁ (x : Space) : Integrable (fun y : Space × Space ↦ K₁ x y.1 y.2)
      ((volume : Measure Space).prod volume) := by
    refine (hbase.const_mul (C * (2 * D * B))).mono' (hm₁.comp ((measurable_const.prodMk
      measurable_fst).prodMk measurable_snd)).aestronglyMeasurable (.of_forall fun y ↦ ?_)
    change ‖q y.1 _ * _‖ ≤ _
    rw [norm_mul]
    refine (mul_le_mul (hq4 _ _) (hkf _ _) (norm_nonneg _)
      (mul_nonneg hC (fixedRows_inv_nonneg _ 4))).trans_eq ?_
    ring
  have hi₂ (x : Space) : Integrable (fun y : Space × Space ↦ K₂ x y.1 y.2)
      ((volume : Measure Space).prod volume) := by
    refine (hbase.const_mul (D * (2 * J x) * (C * B))).mono' (hm₂.comp ((measurable_const.prodMk
      measurable_fst).prodMk measurable_snd)).aestronglyMeasurable (.of_forall fun y ↦ ?_)
    have h := fixedRows_weight_le (z := y.2) (k := 1) (by norm_num)
    rw [pow_one] at h
    have hy := japaneseBracket_pos y.2
    have hx := japaneseBracket_pos x
    have hmid : J (x - (1 / 2 : ℝ) • y.2) ≤ 2 * J x * J y.2 := by
      have h₁ := japaneseBracket_add_le x (-((1 / 2 : ℝ) • y.2))
      rw [← sub_eq_add_neg, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num)] at h₁
      have h₂ := one_le_japaneseBracket x
      have h₃ := one_le_japaneseBracket y.2
      nlinarith [norm_le_japaneseBracket y.2, norm_nonneg y.2,
        mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₃)]
    change ‖k y.2 _ * (q y.1 _ * f _)‖ ≤ _
    rw [norm_mul, norm_mul]
    calc
      _ ≤ D * (2 * J x * J y.2) * (J y.2 ^ (8 : ℕ))⁻¹ * (C * (J y.1 ^ (4 : ℕ))⁻¹ * B) :=
        mul_le_mul ((hk.norm_le _ _).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmid hD) (fixedRows_inv_nonneg _ 8)))
          (mul_le_mul (hq4 _ _) (hB' _) (norm_nonneg _) (mul_nonneg hC (fixedRows_inv_nonneg _ 4)))
          (by positivity) (mul_nonneg (by positivity) (fixedRows_inv_nonneg _ 8))
      _ = D * (2 * J x) * (C * B) * ((J y.1 ^ (4 : ℕ))⁻¹ * (J y.2 * (J y.2 ^ (8 : ℕ))⁻¹)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (fixedRows_inv_nonneg _ 4))
        (by positivity)
  have hdom (x z w : Space) : ‖K₁ x z w - K₂ x z w‖ ≤ C * D * (c₂ + 3) * (J z ^ (4 : ℕ))⁻¹ *
      (J w ^ (4 : ℕ))⁻¹ * ‖f (x - z - w)‖ := by
    have e : K₁ x z w - K₂ x z w = (q z (x - (1 / 2 : ℝ) • z) * k w (x - z - (1 / 2 : ℝ) • w) -
        k w (x - (1 / 2 : ℝ) • w) * q z (x - w - (1 / 2 : ℝ) • z)) * f (x - z - w) := by
      simp only [K₁, K₂]
      rw [sub_right_comm x w z]
      ring
    rw [e, norm_mul]
    exact mul_le_mul_of_nonneg_right (hq.norm_kernel_commutator_le hk hH hH₁ hc₂ x z w)
      (norm_nonneg _)
  refine (fixedRows_double_kernel (K := fun x z w ↦ K₁ x z w - K₂ x z w) (hm₁.sub hm₂) hfm hB' hf
    (by positivity) hdom).congr (.of_forall fun x ↦ ?_)
  have e₁ : weylFourierOp volume q (weylFourierOp volume k f) x = ∫ z, ∫ w, K₁ x z w := by
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    exact (integral_const_mul (q z (x - (1 / 2 : ℝ) • z)) _).symm
  have e₂ : weylFourierOp volume k (weylFourierOp volume q f) x = ∫ z, ∫ w, K₂ x z w := by
    refine Eq.trans ?_ (integral_integral_swap (hi₂ x)).symm
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    exact (integral_const_mul (k w (x - (1 / 2 : ℝ) • w)) _).symm
  dsimp only
  rw [e₁, e₂, ← integral_sub (hi₁ x).integral_prod_left (hi₂ x).integral_prod_left]
  refine integral_congr_ae ?_
  filter_upwards [(hi₁ x).prod_right_ae, (hi₂ x).prod_right_ae] with z h₁ h₂
  exact integral_sub h₁ h₂

end FixedRowsSym

end NLW
