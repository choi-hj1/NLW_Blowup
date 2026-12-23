module

public import NLW.Statement
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Ring

/-! # Weighted binary convolution on Euclidean space

A maximum bound on the output weight splits the convolution estimate into
two terms, each with a weight on one input.
-/

public section

namespace NLW

open MeasureTheory
open scoped Convolution

/-- Real convolution on `Space` with respect to Euclidean volume. -/
@[expose] noncomputable def realConvolution (f g : Space → ℝ) : Space → ℝ :=
  fun x => ∫ y, f y * g (x - y)

private theorem realConvolution_eq (f g : Space → ℝ) :
    realConvolution f g =
      f ⋆[ContinuousLinearMap.mul ℝ ℝ, (volume : Measure Space)] g := by
  funext x
  exact convolution_mul.symm

/-- Real convolution is commutative by the substitution `y ↦ x - y`. -/
theorem realConvolution_comm (f g : Space → ℝ) :
    realConvolution f g = realConvolution g f := by
  funext x
  rw [realConvolution_eq f g, convolution_mul_swap]
  exact integral_congr_ae (ae_of_all _ fun y => mul_comm (f (x - y)) (g y))

/-- Two integrable inputs have an integrable convolution integrand at almost every output. -/
theorem ae_integrable_realConvolution_integrand {f g : Space → ℝ}
    (hf : Integrable f) (hg : Integrable g) :
    ∀ᵐ x : Space, Integrable (fun y => f y * g (x - y)) :=
  hf.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hg

/-- Real convolution maps two integrable inputs to an integrable function. -/
theorem integrable_realConvolution {f g : Space → ℝ}
    (hf : Integrable f) (hg : Integrable g) :
    Integrable (realConvolution f g) := by
  rw [realConvolution_eq]
  exact hf.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hg

/-- The integral of real convolution is the product of the input integrals. -/
theorem integral_realConvolution {f g : Space → ℝ}
    (hf : Integrable f) (hg : Integrable g) :
    ∫ x, realConvolution f g x = (∫ x, f x) * (∫ x, g x) := by
  simp_rw [realConvolution_eq]
  exact integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hf hg

/-- The convolution of two almost everywhere nonnegative functions is nonnegative. -/
theorem realConvolution_nonneg {f g : Space → ℝ}
    (hf : ∀ᵐ y : Space, 0 ≤ f y) (hg : ∀ᵐ y : Space, 0 ≤ g y) (x : Space) :
    0 ≤ realConvolution f g x := by
  have hg_sub : ∀ᵐ y : Space, 0 ≤ g (x - y) :=
    (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hg
  apply integral_nonneg_of_ae
  filter_upwards [hf, hg_sub] with y hfy hgy
  exact mul_nonneg hfy hgy

/-- For nonnegative integrable inputs, the convolution has the product of their integrals
as its integral of the norm. -/
theorem integral_norm_realConvolution_of_nonneg {f g : Space → ℝ}
    (hf : Integrable f) (hg : Integrable g)
    (hf_nonneg : ∀ᵐ y : Space, 0 ≤ f y) (hg_nonneg : ∀ᵐ y : Space, 0 ≤ g y) :
    ∫ x, ‖realConvolution f g x‖ = (∫ x, f x) * (∫ x, g x) := by
  calc
    ∫ x, ‖realConvolution f g x‖ = ∫ x, realConvolution f g x :=
      integral_congr_ae (ae_of_all _ fun x =>
        Real.norm_of_nonneg (realConvolution_nonneg hf_nonneg hg_nonneg x))
    _ = (∫ x, f x) * (∫ x, g x) := integral_realConvolution hf hg

/-- If the output weight is bounded by the maximum of the two input weights,
then the weighted convolution is almost everywhere bounded by the sum with
the corresponding weight on each input. The two weighted integrands are
assumed integrable at almost every output. -/
theorem weight_mul_realConvolution_le {f g A B C : Space → ℝ}
    (hf : Integrable f) (hg : Integrable g)
    (hf_nonneg : ∀ᵐ y : Space, 0 ≤ f y) (hg_nonneg : ∀ᵐ y : Space, 0 ≤ g y)
    (_hA_meas : Measurable A) (_hB_meas : Measurable B) (_hC_meas : Measurable C)
    (_hA : ∀ x, 0 ≤ A x) (hB : ∀ y, 0 ≤ B y) (hC : ∀ y, 0 ≤ C y)
    (hmax : ∀ y z, A (y + z) ≤ max (B y) (C z))
    (hleft : ∀ᵐ x : Space, Integrable (fun y => (B y * f y) * g (x - y)))
    (hright : ∀ᵐ x : Space, Integrable (fun y => f y * (C (x - y) * g (x - y)))) :
    ∀ᵐ x : Space, A x * realConvolution f g x ≤
      realConvolution (fun y => B y * f y) g x +
        realConvolution f (fun y => C y * g y) x := by
  filter_upwards [ae_integrable_realConvolution_integrand hf hg, hleft, hright]
    with x hx hx_left hx_right
  unfold realConvolution
  rw [← integral_const_mul, ← integral_add hx_left hx_right]
  apply integral_mono_ae (hx.const_mul (A x)) (hx_left.add hx_right)
  have hg_sub : ∀ᵐ y : Space, 0 ≤ g (x - y) :=
    (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hg_nonneg
  filter_upwards [hf_nonneg, hg_sub] with y hfy hgy
  have hweight : A x ≤ max (B y) (C (x - y)) := by
    simpa only [add_comm y (x - y), sub_add_cancel] using hmax y (x - y)
  have hsum : max (B y) (C (x - y)) ≤ B y + C (x - y) :=
    max_le (le_add_of_nonneg_right (hC _)) (le_add_of_nonneg_left (hB _))
  calc
    A x * (f y * g (x - y)) ≤ (B y + C (x - y)) * (f y * g (x - y)) :=
      mul_le_mul_of_nonneg_right (hweight.trans hsum) (mul_nonneg hfy hgy)
    _ = (B y * f y) * g (x - y) + f y * (C (x - y) * g (x - y)) := by ring

end NLW
