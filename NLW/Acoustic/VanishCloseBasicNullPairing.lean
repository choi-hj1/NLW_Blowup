module

public import NLW.Acoustic.VanishCloseSymbolsSupport

import all NLW.Acoustic.VanishClosePositiveCutoff
import all NLW.Scalar.WeylSmoothJetApproximation
import all NLW.Scalar.WeylLpExtraction
import NLW.Scalar.WeylLimitPositivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Quadratic forms of Weyl amplitudes on square integrable fields

Appendix B.5: the limit measures are defined by quadratic forms of Weyl operators of order zero. For
an amplitude with an integrable envelope in the shift, the form is bounded by the squared norm,
satisfies the parallelogram identity, and is continuous.

* `basicNullForm`: the quadratic form.
* `basicNullForm_le`, `basicNullForm_parallelogram`, `basicNullForm_sub_le`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))

/-- The quadratic form of a Weyl amplitude. -/
@[expose] def basicNullForm (a : ℝ × Space × Space → ℂ) (u : ST → ℂ) : ℝ :=
  (∫ x, timeWeylShiftIntegral volume a u x * conj (u x) ∂MST).re

private theorem integral_four {f g p q : ST → ℂ} (hf : Integrable f MST) (hg : Integrable g MST)
    (hp : Integrable p MST) (hq : Integrable q MST) (c d : ℂ) :
    ∫ x, (f x + c * g x) + (c * p x + d * q x) ∂MST =
      ((∫ x, f x ∂MST) + c * ∫ x, g x ∂MST) + (c * (∫ x, p x ∂MST) + d * ∫ x, q x ∂MST) := by
  have h₁ : Integrable (fun x ↦ f x + c * g x) MST := hf.add (hg.const_mul c)
  have h₂ : Integrable (fun x ↦ c * p x + d * q x) MST := (hp.const_mul c).add (hq.const_mul d)
  rw [integral_add h₁ h₂, integral_add hf (hg.const_mul c), integral_add (hp.const_mul c) (hq.const_mul d),
    integral_const_mul, integral_const_mul, integral_const_mul]

variable {a : ℝ × Space × Space → ℂ} {W : Space → ℝ} (ha : Measurable a) (hW : Integrable W)
  (hb : ∀ t z ξ, ‖a (t, z, ξ)‖ ≤ W z)

include ha hW hb

private theorem operator_facts {u : ST → ℂ} (hu : Measurable u) (hu₂ : MemLp u 2 MST) :
    MemLp (timeWeylShiftIntegral volume a u) 2 MST ∧
      lpNorm (timeWeylShiftIntegral volume a u) 2 MST ≤ (∫ z, ‖W z‖) * lpNorm u 2 MST := by
  have h := memLp_timeWeylShiftIntegral (τ := (volume : Measure ℝ)) (ν := (volume : Measure Space))
    (A := fun z ↦ ‖W z‖) 0 0 ha hu
    (.of_forall fun s ↦ .of_forall fun z ξ ↦ by
      simpa only [Real.rpow_zero, mul_one, Real.norm_eq_abs] using (hb s z ξ).trans (le_abs_self (W z)))
    (by simpa only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one] using hW.norm)
    (C := ∫ z, ‖W z‖) (integral_nonneg fun z ↦ norm_nonneg (W z)) (by simp)
    (by simpa only [spatialFourierWeight_zero] using hu₂)
  simpa only [sub_zero, spatialFourierWeight_zero] using h

private theorem operator_add {u v : ST → ℂ} (hu : Measurable u) (hu₂ : MemLp u 2 MST) (hv : Measurable v)
    (hv₂ : MemLp v 2 MST) (c : ℂ) : ∀ᵐ x ∂MST, timeWeylShiftIntegral volume a (fun x ↦ u x + c * v x) x =
      timeWeylShiftIntegral volume a u x + c * timeWeylShiftIntegral volume a v x := by
  filter_upwards [ae_integrable_timeWeylShiftKernel (τ := (volume : Measure ℝ)) ha hu hu₂ hW hb,
    ae_integrable_timeWeylShiftKernel (τ := (volume : Measure ℝ)) ha hv hv₂ hW hb] with x h₁ h₂
  simp only [timeWeylShiftIntegral, weylShiftIntegral, mul_add, mul_left_comm (_ : ℂ) c]
  rw [integral_add h₁ (h₂.const_mul c), integral_const_mul]

/-- The form is bounded by the squared norm. -/
theorem basicNullForm_le {u : ST → ℂ} (hu : Measurable u) (hu₂ : MemLp u 2 MST) :
    |basicNullForm a u| ≤ (∫ z, ‖W z‖) * lpNorm u 2 MST ^ 2 := by
  obtain ⟨h₁, h₂⟩ := operator_facts ha hW hb hu hu₂
  refine (abs_re_integral_mul_conj_le h₁ hu₂).trans ?_
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₂ lpNorm_nonneg

private theorem form_expand {u v : ST → ℂ} (hu : Measurable u) (hu₂ : MemLp u 2 MST) (hv : Measurable v)
    (hv₂ : MemLp v 2 MST) (c : ℝ) : basicNullForm a (fun x ↦ u x + (c : ℂ) * v x) = basicNullForm a u +
      c * ((∫ x, timeWeylShiftIntegral volume a u x * conj (v x) ∂MST).re +
        (∫ x, timeWeylShiftIntegral volume a v x * conj (u x) ∂MST).re) + c ^ 2 * basicNullForm a v := by
  obtain ⟨hTu, -⟩ := operator_facts ha hW hb hu hu₂
  obtain ⟨hTv, -⟩ := operator_facts ha hW hb hv hv₂
  have hconj {w : ST → ℂ} (hw : MemLp w 2 MST) : MemLp (fun x ↦ conj (w x)) 2 MST :=
    hw.mono (Complex.continuous_conj.comp_aestronglyMeasurable hw.aestronglyMeasurable)
      (.of_forall fun x ↦ (Complex.norm_conj (w x)).le)
  have hint {f w : ST → ℂ} (hf : MemLp f 2 MST) (hw : MemLp w 2 MST) :
      Integrable (fun x ↦ f x * conj (w x)) MST := hf.integrable_mul (hconj hw)
  have he : ∫ x, timeWeylShiftIntegral volume a (fun x ↦ u x + (c : ℂ) * v x) x *
        conj (u x + (c : ℂ) * v x) ∂MST =
      ∫ x, (timeWeylShiftIntegral volume a u x * conj (u x) +
        (c : ℂ) * (timeWeylShiftIntegral volume a u x * conj (v x))) +
          ((c : ℂ) * (timeWeylShiftIntegral volume a v x * conj (u x)) +
            (c : ℂ) ^ 2 * (timeWeylShiftIntegral volume a v x * conj (v x))) ∂MST := by
    refine integral_congr_ae ?_
    filter_upwards [operator_add ha hW hb hu hu₂ hv hv₂ (c : ℂ)] with x hx
    rw [hx, map_add, map_mul, Complex.conj_ofReal]
    ring
  unfold basicNullForm
  rw [he, integral_four (hint hTu hu₂) (hint hTu hv₂) (hint hTv hu₂) (hint hTv hv₂), ← Complex.ofReal_pow]
  simp only [Complex.add_re, Complex.re_ofReal_mul]
  ring

/-- The parallelogram identity. -/
theorem basicNullForm_parallelogram {u v : ST → ℂ} (hu : Measurable u) (hu₂ : MemLp u 2 MST) (hv : Measurable v)
    (hv₂ : MemLp v 2 MST) : basicNullForm a (fun x ↦ u x + v x) + basicNullForm a (fun x ↦ u x - v x) =
      2 * basicNullForm a u + 2 * basicNullForm a v := by
  have h₁ := form_expand ha hW hb hu hu₂ hv hv₂ 1
  have h₂ := form_expand ha hW hb hu hu₂ hv hv₂ (-1)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at h₁ h₂
  linarith only [h₁, h₂]

/-- A small change of the field changes the form by little. -/
theorem basicNullForm_sub_le {u v : ST → ℂ} (hu : Measurable u) (hu₂ : MemLp u 2 MST) (hv : Measurable v)
    (hv₂ : MemLp v 2 MST) : |basicNullForm a (fun x ↦ u x + v x) - basicNullForm a u| ≤
      (∫ z, ‖W z‖) * (2 * lpNorm u 2 MST * lpNorm v 2 MST + lpNorm v 2 MST ^ 2) := by
  have h₁ := form_expand ha hW hb hu hu₂ hv hv₂ 1
  simp only [Complex.ofReal_one, one_mul, one_pow] at h₁
  obtain ⟨hTu, hTun⟩ := operator_facts ha hW hb hu hu₂
  obtain ⟨hTv, hTvn⟩ := operator_facts ha hW hb hv hv₂
  have h₂ := (abs_re_integral_mul_conj_le hTu hv₂).trans (mul_le_mul_of_nonneg_right hTun lpNorm_nonneg)
  have h₃ := (abs_re_integral_mul_conj_le hTv hu₂).trans (mul_le_mul_of_nonneg_right hTvn lpNorm_nonneg)
  have h₄ := basicNullForm_le ha hW hb hv hv₂
  rw [h₁]
  rw [abs_le] at h₂ h₃ h₄ ⊢
  constructor <;> linarith only [h₂.1, h₃.1, h₄.1, h₂.2, h₃.2, h₄.2]

end NLW
