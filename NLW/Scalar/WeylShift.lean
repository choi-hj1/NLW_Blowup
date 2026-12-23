module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # First-order Weyl expansion for two Fourier shifts

The two Fourier amplitudes are functions of frequency. They are evaluated at signed
displacements from a common midpoint, with a quadratic remainder controlled along
the two segments.
-/

public section

namespace NLW

open Set

private theorem hasDerivAt_along_segment {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : Differentiable ℝ g) (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ g (x + s • v)) (fderiv ℝ g (x + t • v) v) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  exact (hg (x + t • v)).hasFDerivAt.comp_hasDerivAt t hline

/-- A first Fréchet derivative bound on a straight segment controls the increment. -/
theorem norm_sub_le_of_segment_fderiv_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : Differentiable ℝ g) (x v : E) {M : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ g (x + t • v)‖ ≤ M) :
    ‖g (x + v) - g x‖ ≤ M * ‖v‖ := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ ↦ (hasDerivAt_along_segment hg x v t).hasDerivWithinAt)
    (C := M * ‖v‖) (fun t ht ↦
      (ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right (hM t (Ico_subset_Icc_self ht)) (norm_nonneg v)))
  simpa only [one_smul, zero_smul, add_zero] using h

/-- First-order segment Taylor estimate with the factor one half and an operator-norm bound
on the second Fréchet derivative. -/
theorem norm_sub_fderiv_le_of_segment_second_fderiv_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : ContDiff ℝ 2 g) (x v : E) {M : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ (fderiv ℝ g) (x + t • v)‖ ≤ M) :
    ‖g (x + v) - g x - fderiv ℝ g x v‖ ≤ M * ‖v‖ ^ 2 / 2 := by
  have hg' : Differentiable ℝ (fderiv ℝ g) :=
    (contDiff_one_iff_fderiv.mp (contDiff_succ_iff_fderiv.mp hg).2.2).1
  have hvar (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖fderiv ℝ g (x + t • v) - fderiv ℝ g x‖ ≤ M * ‖v‖ * t := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s (_ : s ∈ Icc (0 : ℝ) t) ↦
        (hasDerivAt_along_segment hg' x v s).hasDerivWithinAt)
      (C := M * ‖v‖) (fun s hs ↦
        (ContinuousLinearMap.le_opNorm _ v).trans
          (mul_le_mul_of_nonneg_right (hM s ⟨hs.1, hs.2.le.trans ht.2⟩) (norm_nonneg v)))
      t (right_mem_Icc.2 ht.1)
    simpa only [zero_smul, add_zero, sub_zero] using h
  let r (t : ℝ) := g (x + t • v) - g x - t • fderiv ℝ g x v
  have hr (t : ℝ) :
      HasDerivAt r ((fderiv ℝ g (x + t • v) - fderiv ℝ g x) v) t := by
    change HasDerivAt r (fderiv ℝ g (x + t • v) v - fderiv ℝ g x v) t
    have hr_eq : r = (fun s : ℝ ↦ g (x + s • v) - g x) - (fun s : ℝ ↦ s • fderiv ℝ g x v) := by
      funext s
      simp only [r, Pi.sub_apply]
    rw [hr_eq]
    simpa only [one_smul] using
      ((hasDerivAt_along_segment (hg.differentiable (by norm_num)) x v t).sub_const (g x)).sub
        ((hasDerivAt_id' t).smul_const (fderiv ℝ g x v))
  have hquadratic (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ M * ‖v‖ ^ 2 * s ^ 2 / 2) (M * ‖v‖ ^ 2 * t) t := by
    convert (((hasDerivAt_id' t).pow 2).const_mul (M * ‖v‖ ^ 2)).div_const 2 using 1
    ring
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (a := 0) (b := 1) (fun t _ ↦ (hr t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hr t).hasDerivWithinAt)
    (by simp [r]) hquadratic
    (fun t ht ↦
      calc
        ‖(fderiv ℝ g (x + t • v) - fderiv ℝ g x) v‖ ≤
            ‖fderiv ℝ g (x + t • v) - fderiv ℝ g x‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * ‖v‖ * t * ‖v‖ :=
          mul_le_mul_of_nonneg_right (hvar t (Ico_subset_Icc_self ht)) (norm_nonneg v)
        _ = M * ‖v‖ ^ 2 * t := by ring)
    (right_mem_Icc.2 zero_le_one)
  simpa only [r, one_smul, one_pow, mul_one] using h

variable {ι : Type*}

/-- The linear midpoint correction for scalar amplitudes of shifts `z` and `z'`. -/
@[expose] noncomputable def weylShiftCorrection (q f : EuclideanSpace ℝ ι → ℂ)
    (ξ z z' : EuclideanSpace ℝ ι) : ℂ :=
  (1 / 2 : ℝ) • (fderiv ℝ q ξ z' * f ξ - q ξ * fderiv ℝ f ξ z)

/-- Swapping both scalar amplitudes and their Fourier shifts reverses the correction. -/
theorem weyl_shift_correction_swap (q f : EuclideanSpace ℝ ι → ℂ)
    (ξ z z' : EuclideanSpace ℝ ι) :
    weylShiftCorrection f q ξ z' z = -weylShiftCorrection q f ξ z z' := by
  rw [weylShiftCorrection, weylShiftCorrection, ← smul_neg]
  congr 1
  ring

/-- With spatial derivatives contributing `I` times their shifts, the correction has
coefficient `1 / (2 * I)` for the bracket in the order `∂ξ q · ∂y f - ∂y q · ∂ξ f`. -/
theorem weyl_shift_correction_eq_fourier_bracket (q f : EuclideanSpace ℝ ι → ℂ)
    (ξ z z' : EuclideanSpace ℝ ι) :
    weylShiftCorrection q f ξ z z' =
      (fderiv ℝ q ξ z' * (Complex.I * f ξ) - (Complex.I * q ξ) * fderiv ℝ f ξ z) /
        (2 * Complex.I) := by
  rw [weylShiftCorrection, Complex.real_smul]
  push_cast
  field_simp [Complex.I_ne_zero]

/-- The shifted product has constant term `q ξ * f ξ` and linear term
`weylShiftCorrection q f ξ z z'`. The pure quadratic terms use the second-derivative
bounds `Q₂` and `F₂` on the two segments. The mixed term uses `Q₁` and `F₁`. -/
theorem norm_weyl_shift_remainder_le [Fintype ι]
    {q f : EuclideanSpace ℝ ι → ℂ} (hq : ContDiff ℝ 2 q) (hf : ContDiff ℝ 2 f)
    (ξ z z' : EuclideanSpace ℝ ι) {Q₁ Q₂ F₁ F₂ : ℝ}
    (hq₁ : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ q (ξ + t • ((1 / 2 : ℝ) • z'))‖ ≤ Q₁)
    (hq₂ : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ q) (ξ + t • ((1 / 2 : ℝ) • z'))‖ ≤ Q₂)
    (hf₁ : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ f (ξ + t • (-(1 / 2 : ℝ) • z))‖ ≤ F₁)
    (hf₂ : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ f) (ξ + t • (-(1 / 2 : ℝ) • z))‖ ≤ F₂) :
    ‖q (ξ + (1 / 2 : ℝ) • z') * f (ξ + (-(1 / 2 : ℝ)) • z) -
        q ξ * f ξ - weylShiftCorrection q f ξ z z'‖ ≤
      (Q₂ * ‖z'‖ ^ 2 * ‖f ξ‖ + ‖q ξ‖ * F₂ * ‖z‖ ^ 2) / 8 +
        Q₁ * F₁ * ‖z'‖ * ‖z‖ / 4 := by
  let u := (1 / 2 : ℝ) • z'
  let v := (-(1 / 2 : ℝ)) • z
  have hqu := norm_sub_fderiv_le_of_segment_second_fderiv_bound hq ξ u hq₂
  have hfv := norm_sub_fderiv_le_of_segment_second_fderiv_bound hf ξ v hf₂
  have hqinc := norm_sub_le_of_segment_fderiv_bound (hq.differentiable (by norm_num)) ξ u hq₁
  have hfinc := norm_sub_le_of_segment_fderiv_bound (hf.differentiable (by norm_num)) ξ v hf₁
  have hc : weylShiftCorrection q f ξ z z' =
      fderiv ℝ q ξ u * f ξ + q ξ * fderiv ℝ f ξ v := by
    simp only [weylShiftCorrection, u, v, map_smul, Complex.real_smul, Complex.ofReal_neg]
    ring
  change ‖q (ξ + u) * f (ξ + v) - q ξ * f ξ - weylShiftCorrection q f ξ z z'‖ ≤ _
  rw [hc, show q (ξ + u) * f (ξ + v) - q ξ * f ξ -
      (fderiv ℝ q ξ u * f ξ + q ξ * fderiv ℝ f ξ v) =
        (q (ξ + u) - q ξ - fderiv ℝ q ξ u) * f ξ +
          q ξ * (f (ξ + v) - f ξ - fderiv ℝ f ξ v) +
          (q (ξ + u) - q ξ) * (f (ξ + v) - f ξ) by ring]
  calc
    _ ≤ ‖(q (ξ + u) - q ξ - fderiv ℝ q ξ u) * f ξ‖ +
          ‖q ξ * (f (ξ + v) - f ξ - fderiv ℝ f ξ v)‖ +
          ‖(q (ξ + u) - q ξ) * (f (ξ + v) - f ξ)‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ (Q₂ * ‖u‖ ^ 2 / 2) * ‖f ξ‖ + ‖q ξ‖ * (F₂ * ‖v‖ ^ 2 / 2) +
          (Q₁ * ‖u‖) * (F₁ * ‖v‖) := by
      simp only [norm_mul]
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_right hqu (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hfv (norm_nonneg _)))
        (mul_le_mul hqinc hfinc (norm_nonneg _)
          ((norm_nonneg _).trans hqinc))
    _ = _ := by
      simp only [u, v, norm_smul, norm_neg, Real.norm_eq_abs]
      rw [abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
      ring

end NLW
