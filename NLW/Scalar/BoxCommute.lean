module

public import NLW.Scalar.BoxMollifier
public import NLW.Scalar.BoxWeak

import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Coordinate derivatives of mollifications

A translated and reflected kernel is a test function for the global weak derivative.
Testing with this kernel transfers classical derivatives of a mollification to the
weak derivatives of its input.
-/

public section

namespace NLW

open Function MeasureTheory Set
open scoped ContDiff Convolution

variable {ρ u v : (Fin 4 → ℝ) → ℝ} {i : Fin 4}

/-- The coordinate derivative of a convolution can be placed on its smooth kernel. -/
theorem boxPartial_convolution_kernel (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hu : LocallyIntegrable u volume) :
    boxPartial i (ρ ⋆ u) = boxPartial i ρ ⋆ u := by
  funext x
  rw [box_convolution_apply, boxPartial,
    fderiv_box_convolution (hρ.of_le (by simp)) hc hu]
  rfl

/-- A global weak coordinate derivative becomes a classical coordinate derivative
after convolution with a smooth compactly supported kernel. -/
theorem HasWeakPartialOn.boxPartial_convolution (h : HasWeakPartialOn univ i u v)
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) :
    boxPartial i (ρ ⋆ u) = ρ ⋆ v := by
  rw [boxPartial_convolution_kernel hρ hc (locallyIntegrableOn_univ.mp h.locallyIntegrableOn)]
  funext x
  have hsmooth : ContDiff ℝ ∞ (fun y ↦ ρ (x - y)) :=
    hρ.comp (contDiff_const.sub contDiff_id)
  have hsupp : HasCompactSupport (fun y ↦ ρ (x - y)) :=
    hc.comp_homeomorph (Homeomorph.subLeft x)
  have hpartial (y : Fin 4 → ℝ) :
      boxPartial i (fun z ↦ ρ (x - z)) y = -boxPartial i ρ (x - y) := by
    have hd := (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
    have hcomp := ((hρ.differentiable (by simp) (x - y)).hasFDerivAt).comp y hd
    change fderiv ℝ (ρ ∘ (x - ·)) y (Pi.single i 1) = _
    rw [hcomp.fderiv]
    change fderiv ℝ ρ (x - y) (-(Pi.single i 1)) = -fderiv ℝ ρ (x - y) (Pi.single i 1)
    exact map_neg _ _
  have ht := h.test hsmooth hsupp (subset_univ _)
  simp_rw [hpartial, mul_neg, integral_neg] at ht
  rw [convolution_lsmul_swap, convolution_lsmul_swap]
  simp only [smul_eq_mul, mul_comm _ (u _), mul_comm _ (v _)]
  exact neg_inj.mp ht

/-- Coordinate differentiation in a finite word, with the head acting outermost. -/
@[expose] noncomputable def boxPartialWord :
    List (Fin 4) → ((Fin 4 → ℝ) → ℝ) → ((Fin 4 → ℝ) → ℝ)
  | [], f => f
  | i :: w, f => boxPartial i (boxPartialWord w f)

/-- The weak derivative family need only provide the successive derivatives along
the suffixes of the chosen word. After mollification these agree pointwise with
the corresponding iterated classical derivative. -/
theorem boxPartialWord_convolution_eq_of_weak (w : List (Fin 4))
    (f : List (Fin 4) → (Fin 4 → ℝ) → ℝ)
    (h : ∀ i s, List.IsSuffix (i :: s) w → HasWeakPartialOn univ i (f s) (f (i :: s)))
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) :
    boxPartialWord w (ρ ⋆ f []) = ρ ⋆ f w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have hs : List.IsSuffix w (i :: w) := ⟨[i], rfl⟩
    have he := ih (fun j s hj ↦ h j s (hj.trans hs))
    change boxPartial i (boxPartialWord w (ρ ⋆ f [])) = _
    rw [he]
    exact (h i w ⟨[], rfl⟩).boxPartial_convolution hρ hc

/-- Every finite coordinate derivative of a smooth kernel is smooth. -/
theorem contDiff_boxPartialWord (w : List (Fin 4)) (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (boxPartialWord w ρ) := by
  induction w with
  | nil => exact hρ
  | cons i w ih =>
    exact (ih.contDiff_fderiv_apply (m := ∞) (by simp)).comp
      (contDiff_id.prodMk contDiff_const)

/-- Every finite coordinate derivative of a compactly supported kernel has compact support. -/
theorem hasCompactSupport_boxPartialWord (w : List (Fin 4)) (hc : HasCompactSupport ρ) :
    HasCompactSupport (boxPartialWord w ρ) := by
  induction w with
  | nil => exact hc
  | cons i w ih => exact hasCompactSupport_boxPartial ih i

/-- All the derivatives in a finite coordinate word can instead be placed on the
smooth kernel, with only local integrability of the input. -/
theorem boxPartialWord_convolution_kernel (w : List (Fin 4)) (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) (hu : LocallyIntegrable u volume) :
    boxPartialWord w (ρ ⋆ u) = boxPartialWord w ρ ⋆ u := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change boxPartial i (boxPartialWord w (ρ ⋆ u)) = _
    rw [ih]
    exact boxPartial_convolution_kernel (contDiff_boxPartialWord w hρ)
      (hasCompactSupport_boxPartialWord w hc) hu

private theorem box_convolution_sub (hρ : Continuous ρ) (hc : HasCompactSupport ρ)
    (he : LocallyIntegrable (u - v) volume) (hv : LocallyIntegrable v volume) :
    ρ ⋆ u - ρ ⋆ v = ρ ⋆ (u - v) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hadd := (hc.convolutionExists_left L hρ he).distrib_add
    (hc.convolutionExists_left L hρ hv)
  rw [sub_add_cancel] at hadd
  exact (eq_sub_iff_add_eq.mpr hadd.symm).symm

/-- A uniform bound on the differentiated kernel transfers an integrable input
error to a pointwise bound on the derivative error of the mollifications. -/
theorem norm_boxPartialWord_convolution_sub_le (w : List (Fin 4)) (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) (hu : LocallyIntegrable u volume)
    (hv : LocallyIntegrable v volume) (he : Integrable (u - v) volume) {C : ℝ}
    (hC : ∀ y, ‖boxPartialWord w ρ y‖ ≤ C) (x : Fin 4 → ℝ) :
    ‖boxPartialWord w (ρ ⋆ u) x - boxPartialWord w (ρ ⋆ v) x‖ ≤
      C * ∫ y, ‖u y - v y‖ := by
  rw [boxPartialWord_convolution_kernel w hρ hc hu,
    boxPartialWord_convolution_kernel w hρ hc hv,
    ← Pi.sub_apply, box_convolution_sub (contDiff_boxPartialWord w hρ).continuous
      (hasCompactSupport_boxPartialWord w hc) he.locallyIntegrable hv,
    convolution_lsmul_swap]
  calc
    _ ≤ ∫ y, C * ‖(u - v) y‖ :=
      norm_integral_le_of_norm_le (he.norm.const_mul C) (.of_forall fun y ↦ by
        rw [smul_eq_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right (hC (x - y)) (norm_nonneg _))
    _ = _ := by rw [integral_const_mul]; rfl

/-- For probability kernels, the integral norm of the difference of the
mollified coordinate derivatives is bounded by the integral norm of the
corresponding weak derivative error. -/
theorem integral_norm_boxPartialWord_convolution_sub_le_of_weak
    (w : List (Fin 4)) (f g : List (Fin 4) → (Fin 4 → ℝ) → ℝ)
    (hf : ∀ i s, List.IsSuffix (i :: s) w → HasWeakPartialOn univ i (f s) (f (i :: s)))
    (hg : ∀ i s, List.IsSuffix (i :: s) w → HasWeakPartialOn univ i (g s) (g (i :: s)))
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (hn : ∀ x, 0 ≤ ρ x)
    (hm : (∫ x, ρ x) = 1) (he : Integrable (f w - g w) volume)
    (hgw : LocallyIntegrable (g w) volume) :
    (∫ x, ‖boxPartialWord w (ρ ⋆ f []) x - boxPartialWord w (ρ ⋆ g []) x‖) ≤
      ∫ x, ‖f w x - g w x‖ := by
  rw [boxPartialWord_convolution_eq_of_weak w f hf hρ hc,
    boxPartialWord_convolution_eq_of_weak w g hg hρ hc]
  change (∫ x, ‖(ρ ⋆ f w - ρ ⋆ g w) x‖) ≤ _
  rw [box_convolution_sub hρ.continuous hc he.locallyIntegrable hgw]
  exact integral_norm_box_convolution_le hn hm he

end NLW
