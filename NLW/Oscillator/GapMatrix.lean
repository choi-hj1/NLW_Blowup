module

public import NLW.Oscillator.GapDerivative
public import NLW.Oscillator.GapForm
public import NLW.Oscillator.GapInterpolation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The interpolated gap matrix

The signed swap and its pullback are joined by a smooth cutoff with affine
corrections. The endpoint plateaus give the twisted seam, and scalar evaluation
on a fixed vector transfers the interpolation estimate to the matrix derivative.
-/

public section

open Filter
open WithLp
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

namespace NLW

/-- The moving gap form with affine slope parameter `h / 40`. -/
@[expose] noncomputable def gapMatrix (σ h : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 - gapInterpolationCutoff t) •
      (signedSwap σ + (h / 40 * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) +
    gapInterpolationCutoff t •
      gapPullback M (signedSwap σ + (h / 40 * (t - Real.pi)) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ))

/-- Each matrix entry is an instance of the scalar interpolation. -/
theorem gap_matrix_apply (σ h : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (t : ℝ) (i j : Fin 2) :
    gapMatrix σ h M t i j =
      gapInterpolation gapInterpolationCutoff (signedSwap σ i j)
        (gapPullback M (signedSwap σ) i j) ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
        (gapPullback M 1 i j) (h / 40) t := by
  simp only [gapMatrix, gapInterpolation, gapPullback, mul_add, add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-- The interpolated gap matrix is smooth on the real line. -/
theorem contDiff_gapMatrix (σ h : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ContDiff ℝ ∞ (gapMatrix σ h M) := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  simp only [gap_matrix_apply]
  exact contDiff_gapInterpolation contDiff_gapInterpolationCutoff _ _ _ _ _

/-- The interpolated gap matrix is symmetric at every time. -/
theorem isSymm_gapMatrix (σ h : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    (gapMatrix σ h M t).IsSymm := by
  have hswap : (signedSwap σ).IsSymm := by
    refine Matrix.IsSymm.ext ?_
    simp only [Fin.forall_fin_two]
    exact ⟨⟨trivial, rfl⟩, ⟨rfl, trivial⟩⟩
  have haffine (c : ℝ) :
      (signedSwap σ + c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsSymm :=
    hswap.add (Matrix.isSymm_one.smul c)
  have hpull (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.IsSymm) :
      (gapPullback M B).IsSymm := by
    change (Mᵀ * B * M)ᵀ = Mᵀ * B * M
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hB.eq, Matrix.mul_assoc]
  exact ((haffine _).smul _).add ((hpull _ (haffine _)).smul _)

/-- The twisted shift holds throughout the overlap of the two endpoint plateaus. -/
theorem gap_matrix_seam {t : ℝ} (ht₀ : -(Real.pi / 4) ≤ t) (ht₁ : t ≤ Real.pi / 4)
    (σ h : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    gapMatrix σ h M (t + Real.pi) = Mᵀ * gapMatrix σ h M t * M := by
  have hshift : 3 * Real.pi / 4 ≤ t + Real.pi := by linarith only [ht₀]
  simp only [gapMatrix, gapInterpolationCutoff_eq_zero ht₁,
    gapInterpolationCutoff_eq_one hshift, sub_self, sub_zero, zero_smul, one_smul,
    zero_add, add_zero, add_sub_cancel_right, gapPullback]

/-- The twisted shift holds on a neighborhood of zero. -/
theorem gap_matrix_eventuallyEq_seam (σ h : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (fun t => gapMatrix σ h M (t + Real.pi))
      =ᶠ[𝓝 (0 : ℝ)] fun t => Mᵀ * gapMatrix σ h M t * M := by
  have hquarter : 0 < Real.pi / 4 := by linarith only [Real.pi_pos]
  filter_upwards [Ioo_mem_nhds (neg_neg_of_pos hquarter) hquarter] with t ht
  exact gap_matrix_seam ht.1.le ht.2.le σ h M

private theorem dotProduct_self_fin_two (x : Fin 2 → ℝ) :
    x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2 := by
  simp only [dotProduct, Fin.sum_univ_two, pow_two]

/-- Evaluation of the moving form on a fixed vector gives the scalar interpolation
with the original and transformed squared Euclidean norms. -/
theorem gap_matrix_quadratic (σ h : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 2 → ℝ) (t : ℝ) :
    x ⬝ᵥ (gapMatrix σ h M t *ᵥ x) =
      gapInterpolation gapInterpolationCutoff (x ⬝ᵥ (signedSwap σ *ᵥ x))
        ((M *ᵥ x) ⬝ᵥ (signedSwap σ *ᵥ (M *ᵥ x)))
        (x 0 ^ 2 + x 1 ^ 2) ((M *ᵥ x) 0 ^ 2 + (M *ᵥ x) 1 ^ 2) (h / 40) t := by
  simp only [gapMatrix, gapInterpolation, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, gap_pullback_quadratic, Matrix.one_mulVec,
    dotProduct_self_fin_two, smul_eq_mul]

private theorem hasDerivAt_gap_quadratic {R : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {R' : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ} (hR : HasDerivAt R R' t)
    (x : Fin 2 → ℝ) :
    HasDerivAt (fun u => x ⬝ᵥ (R u *ᵥ x)) (x ⬝ᵥ (R' *ᵥ x)) t := by
  have hentry (i j : Fin 2) : HasDerivAt (fun u => R u i j) (R' i j) t :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hR i) j
  simp only [Matrix.mulVec_apply_eq_sum, dotProduct]
  exact HasDerivAt.fun_sum fun i _ =>
    (HasDerivAt.fun_sum fun j _ => (hentry i j).mul_const (x j)).const_mul (x i)

/-- A form gap of size `h / 2` and squared Euclidean norm bounds with factors
`1/4` and `4` give a derivative gap of size `h / 160` on the closed period. -/
theorem deriv_gap_matrix_quadratic_lower_bound {σ h t : ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hh : 0 < h) (ht₀ : 0 ≤ t) (htπ : t ≤ Real.pi)
    (x : Fin 2 → ℝ)
    (hgap : h / 2 * (x 0 ^ 2 + x 1 ^ 2) ≤ x ⬝ᵥ (gapForm σ M *ᵥ x))
    (hlo : (x 0 ^ 2 + x 1 ^ 2) / 4 ≤ (M *ᵥ x) 0 ^ 2 + (M *ᵥ x) 1 ^ 2)
    (hhi : (M *ᵥ x) 0 ^ 2 + (M *ᵥ x) 1 ^ 2 ≤ 4 * (x 0 ^ 2 + x 1 ^ 2)) :
    h / 160 * (x 0 ^ 2 + x 1 ^ 2) ≤ x ⬝ᵥ (deriv (gapMatrix σ h M) t *ᵥ x) := by
  have hR : DifferentiableAt ℝ (gapMatrix σ h M) t :=
    (contDiff_gapMatrix σ h M).differentiable (by simp) t
  have hderiv := (hasDerivAt_gap_quadratic hR.hasDerivAt x).deriv
  simp only [gap_matrix_quadratic] at hderiv
  have hgap' :
      h * (x 0 ^ 2 + x 1 ^ 2) / 2 ≤
        (M *ᵥ x) ⬝ᵥ (signedSwap σ *ᵥ (M *ᵥ x)) - x ⬝ᵥ (signedSwap σ *ᵥ x) := by
    rw [← gap_pullback_quadratic]
    rw [div_mul_eq_mul_div, gapForm, Matrix.sub_mulVec, dotProduct_sub] at hgap
    exact hgap
  have hbound := gapInterpolationCutoff_deriv_lower_bound ht₀ htπ hlo hhi hgap'
    (show 0 < h / 40 by linarith only [hh]) rfl
  rw [hderiv] at hbound
  calc
    h / 160 * (x 0 ^ 2 + x 1 ^ 2) = (h / 40) * (x 0 ^ 2 + x 1 ^ 2) / 4 := by ring
    _ ≤ _ := hbound

/-- The derivative bound in Euclidean norm notation, for use with pullback estimates. -/
theorem deriv_gap_matrix_quadratic_lower_bound_norm {σ h t : ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hh : 0 < h) (ht₀ : 0 ≤ t) (htπ : t ≤ Real.pi)
    (x : Fin 2 → ℝ)
    (hgap : h / 2 * ‖toLp 2 x‖ ^ 2 ≤ x ⬝ᵥ (gapForm σ M *ᵥ x))
    (hlo : ‖toLp 2 x‖ ^ 2 / 4 ≤ ‖toLp 2 (M *ᵥ x)‖ ^ 2)
    (hhi : ‖toLp 2 (M *ᵥ x)‖ ^ 2 ≤ 4 * ‖toLp 2 x‖ ^ 2) :
    h / 160 * ‖toLp 2 x‖ ^ 2 ≤ x ⬝ᵥ (deriv (gapMatrix σ h M) t *ᵥ x) := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hgap hlo hhi ⊢
  exact deriv_gap_matrix_quadratic_lower_bound hh ht₀ htπ x hgap hlo hhi

end NLW
