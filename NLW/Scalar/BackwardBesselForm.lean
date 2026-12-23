module

public import NLW.Scalar.BackwardBesselDeriv
public import NLW.Scalar.BackwardBesselDual
public import NLW.Scalar.BackwardBesselTime

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Symmetric spatial forms in Bessel coordinates

Plancherel identifies the form built from weighted Fourier multipliers with
the pointwise elliptic energy of the physical gradients.
-/

public section

open Filter MeasureTheory FourierTransform
open scoped ENNReal FourierTransform SchwartzMap

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)

private noncomputable def backwardBesselFormKernel (a : 𝓢(Space, ℂ)) : L² →L[ℂ] L² :=
  backwardBesselProduct 0 a a.continuous.aestronglyMeasurable
    (integrable_backwardBesselMoment_of_seminorm 0 a)

/-- At order zero a constant plus a Schwartz Fourier kernel acts by scalar
multiplication plus convolution. -/
noncomputable def backwardBesselFormCoeff (c : ℝ) (a : 𝓢(Space, ℂ)) : L² →L[ℂ] L² :=
  (c : ℂ) • ContinuousLinearMap.id ℂ L² + backwardBesselFormKernel a

private theorem backwardBesselReconstruct_zero_eq (u : L²) :
    backwardBesselReconstruct 0 u = ((𝓕⁻ u : L²) : 𝓢'(Space, ℂ)) := by
  simpa only [TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply] using
    besselPotential_backwardBesselReconstruct 0 u

private theorem injective_L2_toTemperedDistribution :
    Function.Injective fun u : L² ↦ (u : 𝓢'(Space, ℂ)) := by
  have h : Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2) :=
    LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  exact h

private theorem fourierInv_backwardBesselFormKernel_ae (a : 𝓢(Space, ℂ)) (u : L²) :
    ⇑(𝓕⁻ (backwardBesselFormKernel a u) : L²) =ᵐ[volume]
      fun x ↦ (𝓕⁻ a : 𝓢(Space, ℂ)) x * (𝓕⁻ u : L²) x := by
  let b : 𝓢(Space, ℂ) := 𝓕⁻ a
  have hb : MemLp b ∞ (volume : Measure Space) := b.memLp_top
  have heq : (𝓕⁻ (backwardBesselFormKernel a u) : L²) = hb.toLp _ • (𝓕⁻ u : L²) := by
    apply injective_L2_toTemperedDistribution
    change ((𝓕⁻ (backwardBesselFormKernel a u) : L²) : 𝓢'(Space, ℂ)) =
      ((hb.toLp _ • (𝓕⁻ u : L²) : L²) : 𝓢'(Space, ℂ))
    rw [Lp.toTemperedDistribution_smul_eq b.hasTemperateGrowth hb, ← backwardBesselReconstruct_zero_eq,
      ← backwardBesselReconstruct_zero_eq]
    unfold backwardBesselFormKernel
    simpa only [Int.cast_zero] using backwardBesselReconstruct_product 0 a
      a.continuous.aestronglyMeasurable (integrable_backwardBesselMoment_of_seminorm 0 a) u
  rw [heq]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (hb.toLp _) (𝓕⁻ u : L²), hb.coeFn_toLp]
    with x hx hb'
  exact hx.trans (congrArg (fun z : ℂ ↦ z * (𝓕⁻ u : L²) x) hb')

/-- Plancherel coordinates turn the coefficient convolution into pointwise physical
multiplication by the constant plus the inverse Fourier kernel. -/
theorem fourierInv_backwardBesselFormCoeff_ae (c : ℝ) (a : 𝓢(Space, ℂ)) (u : L²) :
    ⇑(𝓕⁻ (backwardBesselFormCoeff c a u) : L²) =ᵐ[volume]
      fun x ↦ ((c : ℂ) + (𝓕⁻ a : 𝓢(Space, ℂ)) x) * (𝓕⁻ u : L²) x := by
  have heq : (𝓕⁻ (backwardBesselFormCoeff c a u) : L²) =
      (c : ℂ) • (𝓕⁻ u : L²) + 𝓕⁻ (backwardBesselFormKernel a u) := by
    change fourierInvCLM ℂ L² ((c : ℂ) • u + backwardBesselFormKernel a u) = _
    rw [map_add, map_smul]
    rfl
  rw [heq]
  filter_upwards [Lp.coeFn_add ((c : ℂ) • (𝓕⁻ u : L²))
      (𝓕⁻ (backwardBesselFormKernel a u)),
    Lp.coeFn_smul (c : ℂ) (𝓕⁻ u : L²),
    fourierInv_backwardBesselFormKernel_ae a u] with x hadd hsmul hmul
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hmul, add_mul, smul_eq_mul]

/-- The real spatial form at Sobolev order one with constant and Schwartz
Fourier parts of a matrix coefficient. -/
@[expose] noncomputable def backwardBesselForm (c : Fin 3 → Fin 3 → ℝ)
    (a : Fin 3 → Fin 3 → 𝓢(Space, ℂ)) (u v : L²) : ℝ :=
  ∑ i, ∑ j, (inner ℂ (backwardBesselDeriv i u)
    (backwardBesselFormCoeff (c i j) (a i j) (backwardBesselDeriv j v))).re

private theorem inner_fourierInv_eq (u v : L²) :
    inner ℂ (𝓕⁻ u : L²) (𝓕⁻ v : L²) = inner ℂ u v := by
  simpa only [fourier_fourierInv_eq] using (Lp.inner_fourier_eq (𝓕⁻ u : L²) (𝓕⁻ v : L²)).symm

private theorem form_integrable_entry (c : ℝ) (a : 𝓢(Space, ℂ))
    (b : Space → ℝ) (hb : ∀ x, (b x : ℂ) = (c : ℂ) + (𝓕⁻ a : 𝓢(Space, ℂ)) x)
    (u v : L²) :
    Integrable (fun x ↦ b x * (((𝓕⁻ u : L²) x).re * ((𝓕⁻ v : L²) x).re +
      ((𝓕⁻ u : L²) x).im * ((𝓕⁻ v : L²) x).im)) := by
  refine ((L2.integrable_inner (𝕜 := ℂ) (𝓕⁻ u : L²)
    (𝓕⁻ (backwardBesselFormCoeff c a v) : L²)).re).congr ?_
  filter_upwards [fourierInv_backwardBesselFormCoeff_ae c a v] with x hx
  rw [RCLike.inner_apply, hx, ← hb x]
  change ((((b x : ℂ) * (𝓕⁻ v : L²) x) * (starRingEnd ℂ) ((𝓕⁻ u : L²) x))).re = _
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring

private theorem form_inner_entry (c : ℝ) (a : 𝓢(Space, ℂ))
    (b : Space → ℝ) (hb : ∀ x, (b x : ℂ) = (c : ℂ) + (𝓕⁻ a : 𝓢(Space, ℂ)) x)
    (u v : L²) :
    (inner ℂ u (backwardBesselFormCoeff c a v)).re =
      ∫ x, b x * (((𝓕⁻ u : L²) x).re * ((𝓕⁻ v : L²) x).re +
        ((𝓕⁻ u : L²) x).im * ((𝓕⁻ v : L²) x).im) := by
  rw [← inner_fourierInv_eq u, L2.inner_def]
  change RCLike.re (∫ x, inner ℂ ((𝓕⁻ u : L²) x)
      ((𝓕⁻ (backwardBesselFormCoeff c a v) : L²) x)) = _
  rw [← integral_re
    (L2.integrable_inner (𝕜 := ℂ) (𝓕⁻ u : L²) (𝓕⁻ (backwardBesselFormCoeff c a v) : L²))]
  apply integral_congr_ae
  filter_upwards [fourierInv_backwardBesselFormCoeff_ae c a v] with x hx
  rw [RCLike.inner_apply, hx, ← hb x]
  change ((((b x : ℂ) * (𝓕⁻ v : L²) x) * (starRingEnd ℂ) ((𝓕⁻ u : L²) x))).re = _
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- The Fourier-coordinate form is the integral of the real scalar product of the
physical gradients contracted with the real coefficient matrix. -/
theorem backwardBesselForm_eq_integral {c : Fin 3 → Fin 3 → ℝ}
    {a : Fin 3 → Fin 3 → 𝓢(Space, ℂ)} {b : Space → Fin 3 → Fin 3 → ℝ}
    (hb : ∀ x i j, (b x i j : ℂ) = (c i j : ℂ) + (𝓕⁻ (a i j) : 𝓢(Space, ℂ)) x)
    (u v : L²) :
    backwardBesselForm c a u v =
      ∫ x, ∑ i, ∑ j, b x i j *
        (((𝓕⁻ (backwardBesselDeriv i u) : L²) x).re * ((𝓕⁻ (backwardBesselDeriv j v) : L²) x).re +
         ((𝓕⁻ (backwardBesselDeriv i u) : L²) x).im * ((𝓕⁻ (backwardBesselDeriv j v) : L²) x).im) := by
  have hi (i j : Fin 3) := form_integrable_entry (c i j) (a i j) (fun x ↦ b x i j)
    (fun x ↦ hb x i j) (backwardBesselDeriv i u) (backwardBesselDeriv j v)
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hi i j))]
  unfold backwardBesselForm
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ (fun j _ ↦ hi i j)]
  exact Finset.sum_congr rfl fun j _ ↦ form_inner_entry (c i j) (a i j)
    (fun x ↦ b x i j) (fun x ↦ hb x i j) (backwardBesselDeriv i u) (backwardBesselDeriv j v)

/-- Pointwise symmetry of the real physical coefficient gives symmetry of the
spatial form. -/
theorem backwardBesselForm_symm {c : Fin 3 → Fin 3 → ℝ}
    {a : Fin 3 → Fin 3 → 𝓢(Space, ℂ)} {b : Space → Fin 3 → Fin 3 → ℝ}
    (hb : ∀ x i j, (b x i j : ℂ) = (c i j : ℂ) + (𝓕⁻ (a i j) : 𝓢(Space, ℂ)) x)
    (hsymm : ∀ x i j, b x i j = b x j i) (u v : L²) :
    backwardBesselForm c a u v = backwardBesselForm c a v u := by
  rw [backwardBesselForm_eq_integral hb u v, backwardBesselForm_eq_integral hb v u]
  apply integral_congr_ae
  refine .of_forall fun x ↦ ?_
  dsimp only
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hsymm x i j]
  ring

private theorem integrable_norm_sq_L2 (u : L²) :
    Integrable (fun x ↦ ‖u x‖ ^ 2) := by
  simpa only [inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℂ) u u).re

private theorem integral_norm_sq_L2 (u : L²) :
    (∫ x, ‖u x‖ ^ 2) = ‖u‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) u, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) u u)]
  simp only [inner_self_eq_norm_sq]

private theorem norm_fourierInv_L2 (u : L²) : ‖(𝓕⁻ u : L²)‖ = ‖u‖ := by
  simpa only [fourier_fourierInv_eq] using (Lp.norm_fourier_eq (𝓕⁻ u : L²)).symm

/-- Pointwise ellipticity on real vectors controls the full complex physical
gradient by applying the same inequality to its real and imaginary parts. -/
theorem mul_sum_norm_sq_backwardBesselDeriv_le_form {c : Fin 3 → Fin 3 → ℝ}
    {a : Fin 3 → Fin 3 → 𝓢(Space, ℂ)} {b : Space → Fin 3 → Fin 3 → ℝ} {ell : ℝ}
    (hb : ∀ x i j, (b x i j : ℂ) = (c i j : ℂ) + (𝓕⁻ (a i j) : 𝓢(Space, ℂ)) x)
    (hell : ∀ x (z : Fin 3 → ℝ), ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, b x i j * (z i * z j))
    (u : L²) :
    ell * (∑ i, ‖backwardBesselDeriv i u‖ ^ 2) ≤ backwardBesselForm c a u u := by
  let g : Fin 3 → L² := fun i ↦ 𝓕⁻ (backwardBesselDeriv i u)
  have hi (i : Fin 3) := integrable_norm_sq_L2 (g i)
  have hj (i j : Fin 3) := form_integrable_entry (c i j) (a i j) (fun x ↦ b x i j)
    (fun x ↦ hb x i j) (backwardBesselDeriv i u) (backwardBesselDeriv j u)
  have hl : (∫ x, ell * (∑ i, ‖g i x‖ ^ 2)) =
      ell * (∑ i, ‖backwardBesselDeriv i u‖ ^ 2) := by
    rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ hi i)]
    simp only [integral_norm_sq_L2, g, norm_fourierInv_L2]
  rw [← hl, backwardBesselForm_eq_integral hb]
  apply integral_mono
    ((integrable_finsetSum _ (fun i _ ↦ hi i)).const_mul ell)
    (integrable_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hj i j)))
  intro x
  change ell * (∑ i, ‖g i x‖ ^ 2) ≤
    ∑ i, ∑ j, b x i j * ((g i x).re * (g j x).re + (g i x).im * (g j x).im)
  simp only [Complex.sq_norm, Complex.normSq_apply, Finset.sum_add_distrib, mul_add]
  simpa only [pow_two] using
    add_le_add (hell x (fun i ↦ (g i x).re)) (hell x (fun i ↦ (g i x).im))

/-- A real pointwise nonnegative coefficient gives a nonnegative spatial form. -/
theorem backwardBesselForm_nonneg {c : Fin 3 → Fin 3 → ℝ}
    {a : Fin 3 → Fin 3 → 𝓢(Space, ℂ)} {b : Space → Fin 3 → Fin 3 → ℝ}
    (hb : ∀ x i j, (b x i j : ℂ) = (c i j : ℂ) + (𝓕⁻ (a i j) : 𝓢(Space, ℂ)) x)
    (hnonneg : ∀ x (z : Fin 3 → ℝ), 0 ≤ ∑ i, ∑ j, b x i j * (z i * z j)) (u : L²) :
    0 ≤ backwardBesselForm c a u u := by
  simpa only [zero_mul] using mul_sum_norm_sq_backwardBesselDeriv_le_form hb
    (ell := 0) (fun x z ↦ by simpa only [zero_mul] using hnonneg x z) u

private theorem sum_norm_sq_backwardBesselDerivSymbol (ξ : Space) :
    (∑ i, ‖backwardBesselDerivSymbol i ξ‖ ^ 2) +
      (2 * Real.pi) ^ 2 * (japaneseBracket ξ ^ (-1 : ℤ)) ^ 2 = (2 * Real.pi) ^ 2 := by
  have hb : 0 < japaneseBracket ξ := japaneseBracket_pos ξ
  have hnorm : (∑ i, (ξ i) ^ 2) = ‖ξ‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 ↦ ℝ) ξ).symm
  have hsq : japaneseBracket ξ ^ 2 = 1 + ‖ξ‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hterm (i : Fin 3) : ‖backwardBesselDerivSymbol i ξ‖ ^ 2 =
      (2 * Real.pi) ^ 2 * ((ξ i) ^ 2 / japaneseBracket ξ ^ 2) := by
    simp only [backwardBesselDerivSymbol, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Complex.norm_two, Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le, mul_pow, sq_abs, div_pow]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_div, hnorm]
  rw [zpow_neg_one, ← mul_add, inv_pow, ← one_div, ← add_div]
  rw [add_comm (‖ξ‖ ^ 2), ← hsq, div_self (pow_ne_zero _ hb.ne'), mul_one]

/-- The coordinate gradient and the order-lowering map obey the exact
Fourier identity at order one, including the Fourier normalization factor. -/
theorem sum_norm_sq_backwardBesselDeriv (u : L²) :
    (∑ i, ‖backwardBesselDeriv i u‖ ^ 2) +
      (2 * Real.pi) ^ 2 * ‖backwardBesselLower 1 u‖ ^ 2 =
      (2 * Real.pi) ^ 2 * ‖u‖ ^ 2 := by
  have hi (i : Fin 3) := integrable_norm_sq_L2 (backwardBesselDeriv i u)
  have hl := integrable_norm_sq_L2 (backwardBesselLower 1 u)
  simp_rw [← integral_norm_sq_L2, ← integral_finsetSum _ (fun i _ ↦ hi i), ← integral_const_mul]
  rw [← integral_add (integrable_finsetSum _ (fun i _ ↦ hi i)) (hl.const_mul _)]
  apply integral_congr_ae
  have hd := (Finset.eventually_all (Finset.univ : Finset (Fin 3))).mpr
    (fun i _ ↦ backwardBesselDeriv_ae i u)
  filter_upwards [hd, backwardBesselLower_ae 1 u] with x hx hlow
  change (∑ i, ‖backwardBesselDeriv i u x‖ ^ 2) +
    (2 * Real.pi) ^ 2 * ‖backwardBesselLower 1 u x‖ ^ 2 =
    (2 * Real.pi) ^ 2 * ‖u x‖ ^ 2
  have hsum : (∑ i, ‖backwardBesselDeriv i u x‖ ^ 2) =
      (∑ i, ‖backwardBesselDerivSymbol i x‖ ^ 2) * ‖u x‖ ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi' ↦ by rw [hx i hi', norm_mul, mul_pow]
  simp only [Nat.cast_one] at hlow
  rw [hsum, hlow, norm_smul, Real.norm_of_nonneg (zpow_nonneg (japaneseBracket_pos x).le _),
    mul_pow (japaneseBracket x ^ (-(1 : ℤ))) ‖u x‖]
  change _ + (2 * Real.pi) ^ 2 * ((japaneseBracket x ^ (-1 : ℤ)) ^ 2 * ‖u x‖ ^ 2) = _
  rw [← mul_assoc, ← add_mul, sum_norm_sq_backwardBesselDerivSymbol]

/-- The order-lowered mass and elliptic spatial form control the full order-one
Fourier-coordinate norm. -/
theorem backwardBesselForm_coercive {c : Fin 3 → Fin 3 → ℝ}
    {a : Fin 3 → Fin 3 → 𝓢(Space, ℂ)} {b : Space → Fin 3 → Fin 3 → ℝ} {ell : ℝ}
    (hb : ∀ x i j, (b x i j : ℂ) = (c i j : ℂ) + (𝓕⁻ (a i j) : 𝓢(Space, ℂ)) x)
    (hell : ∀ x (z : Fin 3 → ℝ), ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, b x i j * (z i * z j))
    (u : L²) :
    min 1 (ell * (2 * Real.pi) ^ 2) * ‖u‖ ^ 2 ≤
      ‖backwardBesselLower 1 u‖ ^ 2 + backwardBesselForm c a u u := by
  have hd := sum_norm_sq_backwardBesselDeriv u
  have he := mul_sum_norm_sq_backwardBesselDeriv_le_form hb hell u
  have hlow : ‖backwardBesselLower 1 u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have h := (backwardBesselLower 1).le_opNorm u
    rw [← one_mul ‖u‖]
    exact pow_le_pow_left₀ (norm_nonneg _) (h.trans
      (mul_le_mul_of_nonneg_right (norm_backwardBesselLower_le 1) (norm_nonneg _))) 2
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left 1 (ell * (2 * Real.pi) ^ 2))
    (sq_nonneg ‖backwardBesselLower 1 u‖)
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right 1 (ell * (2 * Real.pi) ^ 2))
    (sub_nonneg.mpr hlow)
  have he' : ell * ((2 * Real.pi) ^ 2 * (‖u‖ ^ 2 - ‖backwardBesselLower 1 u‖ ^ 2)) ≤
      backwardBesselForm c a u u := by
    have heq : (2 * Real.pi) ^ 2 * (‖u‖ ^ 2 - ‖backwardBesselLower 1 u‖ ^ 2) =
        ∑ i, ‖backwardBesselDeriv i u‖ ^ 2 := by
      rw [mul_sub, ← hd, add_sub_cancel_right]
    rwa [heq]
  nlinarith only [h₁, h₂, he']

/-- The spatial form as a real bilinear map on order-one Fourier coordinates. -/
@[expose] noncomputable def backwardBesselFormBilinear (c : Fin 3 → Fin 3 → ℝ)
    (a : Fin 3 → Fin 3 → 𝓢(Space, ℂ)) : L² →ₗ[ℝ] L² →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (backwardBesselForm c a)
    (fun u v w ↦ by
      simp only [backwardBesselForm, map_add, inner_add_left, Complex.add_re, Finset.sum_add_distrib])
    (fun r u v ↦ by
      simp only [backwardBesselForm, ← algebraMap_smul ℂ r u, RCLike.algebraMap_eq_ofReal,
        map_smul, inner_smul_real_left, Complex.smul_re, Finset.smul_sum])
    (fun u v w ↦ by
      simp only [backwardBesselForm, map_add, inner_add_right, Complex.add_re, Finset.sum_add_distrib])
    (fun r u v ↦ by
      simp only [backwardBesselForm, ← algebraMap_smul ℂ r v, RCLike.algebraMap_eq_ofReal,
        map_smul, inner_smul_real_right, Complex.smul_re, Finset.smul_sum])

/-- Evaluating the real bilinear map gives the derivative–multiplier form. -/
@[simp] theorem backwardBesselFormBilinear_apply (c : Fin 3 → Fin 3 → ℝ)
    (a : Fin 3 → Fin 3 → 𝓢(Space, ℂ)) (u v : L²) :
    backwardBesselFormBilinear c a u v = backwardBesselForm c a u v := by
  unfold backwardBesselFormBilinear
  rfl

end NLW
