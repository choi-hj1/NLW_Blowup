module

public import NLW.Acoustic.VanishCloseFixedRowsKernel
public import NLW.Scalar.WeylPairOrder

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two product rules on fixed time slices

Appendix B.4, (B.19): the Weyl product rule, in the two cases which occur in the rows of the
positive system. In the first one the right factor is a multiplier of the frequency, in the second
one it is the multiplication by a function of the position. In both cases the quantization of the
product symbol is compared directly with the product of the operators. The second uses only one
derivative of the left symbol; the first assumes closeness of the amplitudes and uses none.

* `FixedRowsAmp.op_multiplier`: the product with a multiplier.
* `FixedRowsAmp.op_potential`: the product with a function of the position.
-/

public section

noncomputable section

open Function MeasureTheory

namespace NLW

local notation "J" => japaneseBracket

namespace FixedRowsAmp

variable {q r : Space → Space → ℂ} {C D : ℝ}

/-- Appendix B.4: if the amplitude `r z ξ` is close to `q z ξ m(ξ - z / 2)`, the action of `r` is
close to the action of `q` after the multiplier `m`. -/
theorem op_multiplier (hq : FixedRowsAmp C q) (hr : FixedRowsAmp D r) {m f g : Space → ℂ}
    (hg : ∀ x, g x = m x * f x) (hfm : Measurable f) (hgm : Measurable g) {a b c : ℝ}
    (hf : FixedRowsLe f a) (hgb : FixedRowsLe g b) (hc : 0 ≤ c)
    (h : ∀ z ξ, ‖q z ξ * m (ξ - (1 / 2 : ℝ) • z) - r z ξ‖ ≤ c * (J z ^ (4 : ℕ))⁻¹) :
    FixedRowsLe (fun x ↦ weylFourierOp volume q g x - weylFourierOp volume r f x)
      (fixedRowsMass * c * a) := by
  have hmid (x z : Space) : x - (1 / 2 : ℝ) • z - (1 / 2 : ℝ) • z = x - z := by module
  obtain ⟨h₁, -⟩ := hq.op_le hgm hgb
  obtain ⟨h₂, -⟩ := hr.op_le hfm hf
  have hK : Measurable (uncurry fun x z : Space ↦
      q z (x - (1 / 2 : ℝ) • z) * g (x - z) - r z (x - (1 / 2 : ℝ) • z) * f (x - z)) :=
    (hq.measurable_kernel hgm).sub (hr.measurable_kernel hfm)
  refine (fixedRows_kernel hK hf hc fun x z ↦ ?_).2.congr ?_
  · rw [hg, ← mul_assoc, ← sub_mul, norm_mul, ← hmid x z]
    exact mul_le_mul_of_nonneg_right (h z _) (norm_nonneg _)
  · filter_upwards [h₁, h₂] with x hx₁ hx₂
    exact integral_sub hx₁ hx₂

/-- Appendix B.4: the product of a quantized symbol whose amplitude is Lipschitz in the frequency,
with constant `ℓ`, and of the multiplication by a function of the position with Fourier transform
`p`. -/
theorem op_potential (hq : FixedRowsAmp C q) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hlip : ∀ z ξ η, ‖q z ξ - q z η‖ ≤ ℓ * ‖ξ - η‖ * (J z ^ (8 : ℕ))⁻¹) {p : Space → ℂ}
    (hp : FixedRowsAmp D fun z _ ↦ p z) {f : Space → ℂ} (hfm : Measurable f) {B a : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) (hf : FixedRowsLe f a) :
    FixedRowsLe (fun x ↦ weylFourierOp volume q (weylFourierOp volume (fun z _ ↦ p z) f) x -
      weylPairIntegral volume volume (fun w ξ ↦ q w.1 ξ * p w.2) f x)
      (fixedRowsMass * ℓ * (fixedRowsMass * D * a)) := by
  have hJ : Measurable (J : Space → ℝ) := lipschitzWith_japaneseBracket.continuous.measurable
  have hw₀ (z : Space) (k : ℕ) : 0 ≤ (J z ^ k)⁻¹ := inv_nonneg.mpr (pow_nonneg (japaneseBracket_pos z).le _)
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hpm : Measurable p := hp.measurable.comp (measurable_id.prodMk (measurable_const (a := (0 : Space))))
  have hwi : Integrable fun z : Space ↦ (J z ^ (8 : ℕ))⁻¹ := by
    refine integrable_fixedRows_weight.mono' (hJ.pow_const 8).inv.aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (hw₀ z 8)]
    simpa only [pow_zero, one_mul] using fixedRows_weight_le (z := z) (k := 0) (by norm_num)
  -- the majorant of the inner integral
  let G (x : Space) : ℂ := ∫ z, ((D * (J z ^ (4 : ℕ))⁻¹ * ‖f (x - z)‖ : ℝ) : ℂ)
  have hGm : Measurable (uncurry fun x z : Space ↦ ((D * (J z ^ (4 : ℕ))⁻¹ * ‖f (x - z)‖ : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp ((((hJ.comp measurable_snd).pow_const 4).inv.const_mul D).mul
      (hfm.comp (measurable_fst.sub measurable_snd)).norm)
  have hG : FixedRowsLe G (fixedRowsMass * D * a) := by
    refine (fixedRows_kernel hGm hf hp.nonneg fun x z ↦ ?_).2
    rw [Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg hp.nonneg (hw₀ z 4)) (norm_nonneg _))]
  have hGn (x : Space) : ‖G x‖ = ∫ z, D * (J z ^ (4 : ℕ))⁻¹ * ‖f (x - z)‖ := by
    rw [show G x = ((∫ z, D * (J z ^ (4 : ℕ))⁻¹ * ‖f (x - z)‖ : ℝ) : ℂ) from integral_ofReal,
      Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun z ↦
        mul_nonneg (mul_nonneg hp.nonneg (hw₀ z 4)) (norm_nonneg _))]
  -- the kernels
  let K₁ (x z w : Space) : ℂ := q z (x - (1 / 2 : ℝ) • z) * p w * f (x - z - w)
  let K₂ (x z w : Space) : ℂ := q z (x - (1 / 2 : ℝ) • (z + w)) * p w * f (x - z - w)
  have hm₁ : Measurable fun y : (Space × Space) × Space ↦ K₁ y.1.1 y.1.2 y.2 := by
    have h₁ : Measurable fun y : (Space × Space) × Space ↦
      (y.1.2, y.1.1 - (1 / 2 : ℝ) • y.1.2) := by fun_prop
    have h₂ : Measurable fun y : (Space × Space) × Space ↦ y.1.1 - y.1.2 - y.2 := by fun_prop
    exact ((hq.measurable.comp h₁).mul (hpm.comp measurable_snd)).mul (hfm.comp h₂)
  have hm₂ : Measurable fun y : (Space × Space) × Space ↦ K₂ y.1.1 y.1.2 y.2 := by
    have h₁ : Measurable fun y : (Space × Space) × Space ↦
      (y.1.2, y.1.1 - (1 / 2 : ℝ) • (y.1.2 + y.2)) := by fun_prop
    have h₂ : Measurable fun y : (Space × Space) × Space ↦ y.1.1 - y.1.2 - y.2 := by fun_prop
    exact ((hq.measurable.comp h₁).mul (hpm.comp measurable_snd)).mul (hfm.comp h₂)
  have hbase : Integrable (fun y : Space × Space ↦
      C * (J y.1 ^ (8 : ℕ))⁻¹ * (D * (J y.2 ^ (8 : ℕ))⁻¹) * B)
      ((volume : Measure Space).prod volume) :=
    ((hwi.const_mul C).mul_prod (hwi.const_mul D)).mul_const B
  have hle (z w ξ x : Space) : ‖q z ξ * p w * f x‖ ≤
      C * (J z ^ (8 : ℕ))⁻¹ * (D * (J w ^ (8 : ℕ))⁻¹) * B := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (hq.norm_le _ _) (hp.norm_le w 0) (norm_nonneg _)
      (mul_nonneg hq.nonneg (hw₀ z 8))) (hB _) (norm_nonneg _)
      (mul_nonneg (mul_nonneg hq.nonneg (hw₀ z 8)) (mul_nonneg hp.nonneg (hw₀ w 8)))
  have hi₁ (x : Space) : Integrable (fun y : Space × Space ↦ K₁ x y.1 y.2)
      ((volume : Measure Space).prod volume) :=
    hbase.mono' (hm₁.comp ((measurable_const.prodMk measurable_fst).prodMk
      measurable_snd)).aestronglyMeasurable (.of_forall fun y ↦ hle _ _ _ _)
  have hi₂ (x : Space) : Integrable (fun y : Space × Space ↦ K₂ x y.1 y.2)
      ((volume : Measure Space).prod volume) :=
    hbase.mono' (hm₂.comp ((measurable_const.prodMk measurable_fst).prodMk
      measurable_snd)).aestronglyMeasurable (.of_forall fun y ↦ hle _ _ _ _)
  let K (x z : Space) : ℂ := ∫ w, (K₁ x z w - K₂ x z w)
  have hKm : Measurable (uncurry K) :=
    ((hm₁.sub hm₂).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Space))).measurable
  have hdom (x z : Space) : ‖K x z‖ ≤ ℓ * (J z ^ (4 : ℕ))⁻¹ * ‖G (x - z)‖ := by
    have hmaj : Integrable fun w ↦ D * (J w ^ (4 : ℕ))⁻¹ * ‖f (x - z - w)‖ := by
      refine ((integrable_fixedRows_weight.const_mul D).mul_const B).mono'
        (((hJ.pow_const 4).inv.const_mul D).mul
          (hfm.comp (measurable_const.sub measurable_id)).norm).aestronglyMeasurable
        (.of_forall fun w ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hp.nonneg (hw₀ w 4)) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hB _) (mul_nonneg hp.nonneg (hw₀ w 4))
    rw [hGn, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hmaj.const_mul _) (.of_forall fun w ↦ ?_)
    have hd : x - (1 / 2 : ℝ) • z - (x - (1 / 2 : ℝ) • (z + w)) = (1 / 2 : ℝ) • w := by module
    have hn : ‖q z (x - (1 / 2 : ℝ) • z) - q z (x - (1 / 2 : ℝ) • (z + w))‖ ≤
        ℓ * J w * (J z ^ (4 : ℕ))⁻¹ := by
      refine (hlip _ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left ?_ hℓ) ?_ (hw₀ z 8)
        (mul_nonneg hℓ (japaneseBracket_pos w).le))
      · rw [hd, norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith [norm_le_japaneseBracket w, norm_nonneg w]
      · simpa only [pow_zero, one_mul] using fixedRows_weight_le (z := z) (k := 0) (by norm_num)
    have hpw : J w * ‖p w‖ ≤ D * (J w ^ (4 : ℕ))⁻¹ := by
      refine (mul_le_mul_of_nonneg_left (hp.norm_le w 0) (japaneseBracket_pos w).le).trans ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ hp.nonneg
      simpa only [pow_one] using fixedRows_weight_le (z := w) (k := 1) (by norm_num)
    simp only [K₁, K₂]
    rw [← sub_mul, ← sub_mul, norm_mul, norm_mul]
    calc
      _ ≤ ℓ * J w * (J z ^ (4 : ℕ))⁻¹ * ‖p w‖ * ‖f (x - z - w)‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (norm_nonneg _)) (norm_nonneg _)
      _ = ℓ * (J z ^ (4 : ℕ))⁻¹ * (J w * ‖p w‖ * ‖f (x - z - w)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpw (norm_nonneg _))
        (mul_nonneg hℓ (hw₀ z 4))
  refine (fixedRows_kernel hKm hG hℓ hdom).2.congr (.of_forall fun x ↦ ?_)
  have e₁ : weylFourierOp volume q (weylFourierOp volume (fun z _ ↦ p z) f) x =
      ∫ z, ∫ w, K₁ x z w := by
    unfold weylFourierOp
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only [K₁]
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun w ↦ (mul_assoc _ _ _).symm)
  have e₂ : weylPairIntegral volume volume (fun w ξ ↦ q w.1 ξ * p w.2) f x =
      ∫ z, ∫ w, K₂ x z w := by
    rw [← integral_prod _ (hi₂ x)]
    unfold weylPairIntegral
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [K₂]
    rw [sub_sub]
  dsimp only
  rw [e₁, e₂, ← integral_sub (hi₁ x).integral_prod_left (hi₂ x).integral_prod_left]
  refine integral_congr_ae ?_
  filter_upwards [(hi₁ x).prod_right_ae, (hi₂ x).prod_right_ae] with z h₁ h₂
  exact integral_sub h₁ h₂

end FixedRowsAmp

end NLW
