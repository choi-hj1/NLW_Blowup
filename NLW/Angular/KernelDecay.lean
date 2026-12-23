module

public import NLW.Statement
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Off-diagonal bounds for inverse Fourier kernels of compactly supported symbols -/

public section

namespace NLW

open MeasureTheory
open scoped ContDiff FourierTransform InnerProductSpace

/-- The pure order-`n` derivative in the frequency coordinate `i`. -/
@[expose] noncomputable def kernelCoordinateDeriv (n : ℕ) (i : Fin 3)
    (a : Space → ℂ) : Space → ℂ :=
  fun ξ ↦ iteratedFDeriv ℝ n a ξ (fun _ ↦ EuclideanSpace.single i (1 : ℝ))

private theorem integrable_iteratedFDeriv_of_hasCompactSupport {a : Space → ℂ}
    {n : ℕ∞ω} (ha : ContDiff ℝ n a) (hs : HasCompactSupport a) {j : ℕ} (hj : j ≤ n) :
    Integrable (iteratedFDeriv ℝ j a) :=
  (ha.continuous_iteratedFDeriv hj).integrable_of_hasCompactSupport (hs.iteratedFDeriv j)

/-- Each pure frequency derivative through the regularity order of a compactly supported
symbol is absolutely integrable. -/
theorem integrable_kernelCoordinateDeriv {a : Space → ℂ} {n : ℕ}
    (ha : ContDiff ℝ n a) (hs : HasCompactSupport a) (i : Fin 3) :
    Integrable (kernelCoordinateDeriv n i a) := by
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ Space) ℂ
    (fun _ ↦ EuclideanSpace.single i (1 : ℝ))).integrable_comp
    (integrable_iteratedFDeriv_of_hasCompactSupport ha hs le_rfl)

/-- Pure frequency differentiation multiplies the inverse Fourier kernel by the corresponding
power of the spatial coordinate, with the exact norm factor for Mathlib's normalization. -/
theorem norm_fourierInv_kernelCoordinateDeriv {a : Space → ℂ} {n : ℕ}
    (ha : ContDiff ℝ n a) (hs : HasCompactSupport a) (i : Fin 3) (x : Space) :
    ‖𝓕⁻ (kernelCoordinateDeriv n i a) x‖ =
      (2 * Real.pi * |x i|) ^ n * ‖𝓕⁻ a x‖ := by
  have h (j : ℕ) (hj : j ≤ (n : ℕ∞)) : Integrable (iteratedFDeriv ℝ j a) :=
    integrable_iteratedFDeriv_of_hasCompactSupport ha hs (by exact_mod_cast hj)
  have heq := Real.fourier_iteratedFDeriv (N := (n : ℕ∞)) ha h (n := n) le_rfl
  let v : Fin n → Space := fun _ ↦ EuclideanSpace.single i (1 : ℝ)
  have hi : inner ℝ (-x) (EuclideanSpace.single i (1 : ℝ)) = -(x i) := by
    rw [inner_neg_left, EuclideanSpace.inner_single_right]
    simp
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg]
  change ‖𝓕 (fun ξ ↦ iteratedFDeriv ℝ n a ξ v) (-x)‖ = _
  rw [← Real.fourier_continuousMultilinearMap_apply (m := v) (h n le_rfl), heq]
  have hL (j : Fin n) : (-innerSL ℝ) (-x) (v j) = x i := by
    change -inner ℝ (-x) (EuclideanSpace.single i (1 : ℝ)) = x i
    rw [hi, neg_neg]
  simp only [VectorFourier.fourierPowSMulRight_apply, hL, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, norm_smul, norm_neg, norm_pow, Complex.norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, mul_pow, mul_assoc]

private theorem exists_coord_norm_le_two_mul (x : Space) :
    ∃ i : Fin 3, ‖x‖ ≤ 2 * |x i| := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : Fin 3 ↦ |x i|)
  have hmax (j : Fin 3) : |x j| ≤ |x i| :=
    hi ▸ Finset.le_sup' (fun j : Fin 3 ↦ |x j|) (Finset.mem_univ j)
  refine ⟨i, ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg x) (by positivity), EuclideanSpace.real_norm_sq_eq]
  calc
    ∑ j : Fin 3, x j ^ 2 ≤ ∑ _j : Fin 3, |x i| ^ 2 := Finset.sum_le_sum fun j _ ↦ by
      rw [← sq_abs (x j)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hmax j) _
    _ ≤ _ := by simp; nlinarith only [sq_nonneg (x i), sq_abs (x i)]

/-- A common absolute integral bound for the three pure order-`n` derivatives controls the
weighted kernel everywhere. The constant is independent of the support of the symbol. -/
theorem pow_mul_norm_fourierInv_le_of_kernelCoordinateDeriv {a : Space → ℂ} {n : ℕ}
    (ha : ContDiff ℝ n a) (hs : HasCompactSupport a) {M : ℝ}
    (hM : ∀ i, (∫ ξ, ‖kernelCoordinateDeriv n i a ξ‖) ≤ M) (x : Space) :
    (Real.pi * ‖x‖) ^ n * ‖𝓕⁻ a x‖ ≤ M := by
  obtain ⟨i, hi⟩ := exists_coord_norm_le_two_mul x
  have hcoord : Real.pi * ‖x‖ ≤ 2 * Real.pi * |x i| := by
    calc
      _ ≤ Real.pi * (2 * |x i|) := mul_le_mul_of_nonneg_left hi Real.pi_pos.le
      _ = _ := by ring
  calc
    _ ≤ (2 * Real.pi * |x i|) ^ n * ‖𝓕⁻ a x‖ :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg Real.pi_pos.le (norm_nonneg _)) hcoord _) (norm_nonneg _)
    _ = ‖𝓕⁻ (kernelCoordinateDeriv n i a) x‖ :=
      (norm_fourierInv_kernelCoordinateDeriv ha hs i x).symm
    _ ≤ ∫ ξ, ‖kernelCoordinateDeriv n i a ξ‖ := by
      rw [Real.fourierInv_eq_fourier_neg]
      exact Real.norm_fourier_le_integral_norm _ _
    _ ≤ M := hM i

/-- Away from the origin, the inverse Fourier kernel decays as the inverse `n`th power
of distance, uniformly under a common integral bound on the pure symbol derivatives. -/
theorem norm_fourierInv_le_of_kernelCoordinateDeriv {a : Space → ℂ} {n : ℕ}
    (ha : ContDiff ℝ n a) (hs : HasCompactSupport a) {M : ℝ}
    (hM : ∀ i, (∫ ξ, ‖kernelCoordinateDeriv n i a ξ‖) ≤ M) {x : Space} (hx : x ≠ 0) :
    ‖𝓕⁻ a x‖ ≤ M / (Real.pi * ‖x‖) ^ n := by
  apply (le_div_iff₀ (pow_pos (mul_pos Real.pi_pos (norm_pos_iff.mpr hx)) _)).2
  rw [mul_comm]
  exact pow_mul_norm_fourierInv_le_of_kernelCoordinateDeriv ha hs hM x

/-- Multiplication by the polynomial for differentiating the inverse Fourier kernel in the
directions `v`, including the factor from the Fourier normalization. -/
@[expose] noncomputable def kernelDerivativeSymbol {k : ℕ} (v : Fin k → Space)
    (a : Space → ℂ) : Space → ℂ :=
  fun ξ ↦ (∏ j, (2 * (Real.pi : ℂ) * Complex.I) * (inner ℝ ξ (v j) : ℂ)) * a ξ

private theorem fourierPowSMulRight_neg_inner_apply {a : Space → ℂ} {k : ℕ}
    (v : Fin k → Space) (ξ : Space) :
    VectorFourier.fourierPowSMulRight (-innerSL ℝ) a ξ k v = kernelDerivativeSymbol v a ξ := by
  have hp :
      (∏ j : Fin k, (-(2 * (Real.pi : ℂ) * Complex.I)) * (↑(-inner ℝ ξ (v j)) : ℂ)) =
        ∏ j, (2 * (Real.pi : ℂ) * Complex.I) * (inner ℝ ξ (v j) : ℂ) := by
    apply Finset.prod_congr rfl
    intro j _
    rw [Complex.ofReal_neg, neg_mul_neg]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
  have hL (j : Fin k) : (-innerSL ℝ) ξ (v j) = -inner ℝ ξ (v j) := rfl
  simp only [VectorFourier.fourierPowSMulRight_apply, hL,
    Complex.real_smul, smul_eq_mul, Complex.ofReal_prod, ← mul_assoc, hp,
    kernelDerivativeSymbol]

/-- Every fixed kernel derivative is the inverse Fourier transform of the corresponding
polynomial multiple of the symbol. Compact support and continuity ensure all required moments. -/
theorem iteratedFDeriv_fourierInv_apply_eq {a : Space → ℂ}
    (ha : Continuous a) (hs : HasCompactSupport a) {k : ℕ} (v : Fin k → Space) (x : Space) :
    iteratedFDeriv ℝ k (𝓕⁻ a) x v = 𝓕⁻ (kernelDerivativeSymbol v a) x := by
  let L : Space →L[ℝ] Space →L[ℝ] ℝ := -innerSL ℝ
  have hm (j : ℕ) : Integrable (fun ξ : Space ↦ ‖ξ‖ ^ j * ‖a ξ‖) :=
    ((continuous_norm.pow j).mul ha.norm).integrable_of_hasCompactSupport hs.norm.mul_left
  have hi := VectorFourier.integrable_fourierPowSMulRight L (hm k) ha.aestronglyMeasurable
  have hd := VectorFourier.iteratedFDeriv_fourierIntegral (N := (k : ℕ∞)) L
    (fun j _ ↦ hm j) ha.aestronglyMeasurable (n := k) le_rfl
  change iteratedFDeriv ℝ k
      (VectorFourier.fourierIntegral Real.fourierChar volume L.toLinearMap₁₂ a) x v =
    VectorFourier.fourierIntegral Real.fourierChar volume L.toLinearMap₁₂
      (kernelDerivativeSymbol v a) x
  rw [hd, Real.fourierIntegral_continuousMultilinearMap_apply' hi]
  congr 1
  funext ξ
  exact fourierPowSMulRight_neg_inner_apply v ξ

/-- Compactly supported symbols retain their regularity after multiplication by the
polynomial for any fixed derivative of the kernel. -/
theorem contDiff_kernelDerivativeSymbol {a : Space → ℂ} {n : ℕ∞ω} (ha : ContDiff ℝ n a)
    {k : ℕ} (v : Fin k → Space) : ContDiff ℝ n (kernelDerivativeSymbol v a) := by
  rw [show kernelDerivativeSymbol v a =
    (fun ξ ↦ VectorFourier.fourierPowSMulRight (-innerSL ℝ) a ξ k v) from
    funext fun ξ ↦ (fourierPowSMulRight_neg_inner_apply v ξ).symm]
  exact (ContinuousMultilinearMap.apply ℝ _ _ v).contDiff.comp
    (ha.fourierPowSMulRight (-innerSL ℝ) k)

/-- The polynomial factor for a fixed kernel derivative preserves compact support. -/
theorem hasCompactSupport_kernelDerivativeSymbol {a : Space → ℂ} (hs : HasCompactSupport a)
    {k : ℕ} (v : Fin k → Space) : HasCompactSupport (kernelDerivativeSymbol v a) :=
  hs.mul_left

/-- A fixed derivative of the inverse Fourier kernel has the same off-diagonal bound, using the
absolute integrals of the pure derivatives of the polynomially modified symbol. -/
theorem norm_iteratedFDeriv_fourierInv_le_of_kernelCoordinateDeriv
    {a : Space → ℂ} {n k : ℕ} (v : Fin k → Space) (ha : ContDiff ℝ n a)
    (hs : HasCompactSupport a) {M : ℝ}
    (hM : ∀ i, (∫ ξ, ‖kernelCoordinateDeriv n i (kernelDerivativeSymbol v a) ξ‖) ≤ M)
    {x : Space} (hx : x ≠ 0) :
    ‖iteratedFDeriv ℝ k (𝓕⁻ a) x v‖ ≤ M / (Real.pi * ‖x‖) ^ n := by
  rw [iteratedFDeriv_fourierInv_apply_eq ha.continuous hs]
  exact norm_fourierInv_le_of_kernelCoordinateDeriv (contDiff_kernelDerivativeSymbol ha v)
    (hasCompactSupport_kernelDerivativeSymbol hs v) hM hx

end NLW
