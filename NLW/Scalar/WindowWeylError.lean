module

public import NLW.Scalar.WindowChoice
public import NLW.Scalar.WindowOverlap
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

import NLW.Scalar.WindowCompression
import NLW.Scalar.WindowFreeze
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Pointwise window compression error for the Weyl kernel

The symbol input is its spatial Fourier density, with the common Fourier
normalization omitted from both kernels.
-/

public section

namespace NLW

open MeasureTheory

/-- The normalized compression kernel at output frequency `ξ` and input frequency `η`. -/
@[expose] noncomputable def windowCompressionKernel
    (q : Space → Space → ℂ) (H : ℝ) (ξ η : Space) : ℂ :=
  ((Real.sqrt H) ^ (3 : ℕ))⁻¹ •
    (∫ z : Space, (windowChoice ((Real.sqrt H)⁻¹ • (H • ξ - z)) *
      windowChoice ((Real.sqrt H)⁻¹ • (H • η - z))) • q (ξ - η) z)

/-- The overlap constant is the unit-ball volume times the squared Lipschitz
bound of the normalized tent. -/
@[expose] noncomputable def windowWeylErrorConstant : ℝ :=
  volume.real (Metric.closedBall (0 : Space) 1) * ‖windowTentL2Norm⁻¹‖ ^ 2

private theorem windowChoice_support_subset_closedBall :
    Function.support windowChoice ⊆ Metric.closedBall (0 : Space) 1 :=
  (subset_tsupport windowChoice).trans windowChoice_tsupport_subset_closedBall

/-- At positive scale the compression kernel equals the centered overlap integral. -/
theorem window_compression_kernel_eq_midpoint (q : Space → Space → ℂ) {H : ℝ}
    (hH : 0 < H) (ξ η : Space) :
    windowCompressionKernel q H ξ η =
      ∫ t : Space, windowOverlap windowChoice ((Real.sqrt H / 2) • (ξ - η)) t •
        q (ξ - η) ((H / 2) • (ξ + η) + Real.sqrt H • t) := by
  have hscale : H / (2 * Real.sqrt H) = Real.sqrt H / 2 := by
    field_simp [(Real.sqrt_pos.2 hH).ne']
    exact (Real.sq_sqrt hH.le).symm
  simpa only [windowCompressionKernel, windowOverlap, hscale] using
    integral_window_compression_eq_midpoint windowChoice windowChoice_even (q (ξ - η))
      ξ η H (Real.sqrt_pos.2 hH)

/-- The pointwise compression error is quadratic in the window separation and
in the displacement about the midpoint. The bounds and derivatives are in the
second argument of the symbol, at the selected frequency difference. -/
theorem norm_window_compression_kernel_sub_le {q : Space → Space → ℂ} {H : ℝ}
    (hH : 0 < H) (ξ η : Space) {A B : Space → ℝ}
    (hq : Differentiable ℝ (q (ξ - η)))
    (hq₂ : Differentiable ℝ (fderiv ℝ (q (ξ - η))))
    (hA : ∀ z, ‖q (ξ - η) z‖ ≤ A (ξ - η))
    (hB : ∀ z, ‖fderiv ℝ (fderiv ℝ (q (ξ - η))) z‖ ≤ B (ξ - η)) :
    ‖windowCompressionKernel q H ξ η - q (ξ - η) ((H / 2) • (ξ + η))‖ ≤
      H * (windowWeylErrorConstant * ‖ξ - η‖ ^ 2 * A (ξ - η) + B (ξ - η)) := by
  let r : Space := (Real.sqrt H / 2) • (ξ - η)
  let m : Space := (H / 2) • (ξ + η)
  have hWindow := windowChoice_lipschitz.continuous
  have hMass₀ : 0 ≤ 1 - (∫ t, windowOverlap windowChoice r t) :=
    sub_nonneg.mpr (integral_windowOverlap_le_one hWindow
      windowChoice_support_subset_closedBall windowChoice_sq_integral r)
  have hMass : 1 - (∫ t, windowOverlap windowChoice r t) ≤
      H * (windowWeylErrorConstant * ‖ξ - η‖ ^ 2) := by
    refine (one_sub_integral_windowOverlap_le windowChoice_lipschitz
      windowChoice_support_subset_closedBall windowChoice_sq_integral r).trans_eq ?_
    have hr : ‖r‖ ^ 2 = H * ‖ξ - η‖ ^ 2 / 4 := by
      dsimp only [r]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (by norm_num)),
        mul_pow, div_pow, Real.sq_sqrt hH.le]
      ring
    rw [hr, windowWeylErrorConstant, coe_nnNorm]
    ring
  rw [window_compression_kernel_eq_midpoint q hH, norm_sub_rev]
  calc
    _ ≤ (H * (windowWeylErrorConstant * ‖ξ - η‖ ^ 2)) * A (ξ - η) +
        B (ξ - η) * (Real.sqrt H) ^ 2 :=
      norm_sub_window_integral_le (continuous_windowOverlap hWindow r)
        (windowOverlap_even windowChoice_even r) (windowOverlap_nonneg windowChoice_nonneg r)
        (support_windowOverlap_subset windowChoice_support_subset_closedBall r)
        hq hq₂ m (Real.sqrt H) hA hB hMass₀ hMass
    _ = _ := by
      rw [Real.sq_sqrt hH.le]
      ring

private theorem window_midpoint_diag (H : ℝ) (ξ : Space) :
    (H / 2) • (ξ + ξ) = H • ξ := by
  rw [← two_smul ℝ ξ, smul_smul, div_mul_cancel₀ H (by norm_num)]

/-- For a spatially constant symbol, the two windows at a single Fourier frequency
give a normalized square weight centered at `H • ξ`. -/
theorem integral_window_compression_spatial_constant_eq_midpoint
    (p : Space → ℂ) {H : ℝ} (hH : 0 < H) (ξ : Space) :
    ((Real.sqrt H) ^ (3 : ℕ))⁻¹ •
        (∫ z : Space, windowChoice ((Real.sqrt H)⁻¹ • (H • ξ - z)) ^ 2 • p z) =
      ∫ t : Space, windowChoice t ^ 2 • p (H • ξ + Real.sqrt H • t) := by
  simpa only [windowCompressionKernel, windowOverlap, sub_self, smul_zero, add_zero,
    sub_zero, ← pow_two, window_midpoint_diag] using
    window_compression_kernel_eq_midpoint (fun _ ↦ p) hH ξ ξ

/-- The compressed multiplier of a bounded spatially constant symbol differs
from the Weyl multiplier by at most the scale times the second-derivative bound. -/
theorem norm_window_compression_spatial_constant_sub_le {p : Space → ℂ} {H : ℝ}
    (hH : 0 < H) (ξ : Space) {A B : ℝ}
    (hp : Differentiable ℝ p) (hp₂ : Differentiable ℝ (fderiv ℝ p))
    (hA : ∀ z, ‖p z‖ ≤ A) (hB : ∀ z, ‖fderiv ℝ (fderiv ℝ p) z‖ ≤ B) :
    ‖((Real.sqrt H) ^ (3 : ℕ))⁻¹ •
        (∫ z : Space, windowChoice ((Real.sqrt H)⁻¹ • (H • ξ - z)) ^ 2 • p z) -
        p (H • ξ)‖ ≤ H * B := by
  simpa only [windowCompressionKernel, ← pow_two, window_midpoint_diag, sub_self, norm_zero, zero_pow
    (by norm_num : (2 : ℕ) ≠ 0), mul_zero, zero_mul, zero_add] using
    norm_window_compression_kernel_sub_le (q := fun _ ↦ p) hH ξ ξ
      (A := fun _ ↦ A) (B := fun _ ↦ B) hp hp₂ hA hB

end NLW
