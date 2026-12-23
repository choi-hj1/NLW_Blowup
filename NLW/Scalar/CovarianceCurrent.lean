module

public import NLW.Oscillator.SmallChange

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds for the covariance current

The cutoff virial moment controls the velocity contribution to the localized
Hill current through pointwise quadratic-form inequalities.
-/

public section

namespace NLW

open scoped ComplexConjugate Matrix

/-- The matrix tested in the cutoff virial moment. Here `d` is the cutoff derivative. -/
@[expose] noncomputable def covarianceVirialMatrix (k V χ d : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![(-(χ ^ 2 * (1 + V / k ^ 2)) : ℝ), (χ * d / k : ℝ);
     (χ * d / k : ℝ), (χ ^ 2 : ℝ)]

private def quad (A : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) : ℝ :=
  ((fun i => conj (z i)) ⬝ᵥ (A *ᵥ z)).re

private theorem quad_add (A B : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) :
    quad (A + B) z = quad A z + quad B z := by
  simp only [quad, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

private theorem quad_sub (A B : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) :
    quad (A - B) z = quad A z - quad B z := by
  simp only [quad, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]

private theorem quad_smul (r : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) :
    quad (r • A) z = r * quad A z := by
  simp only [quad, Matrix.smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul]

private theorem quad_position (z : Fin 2 → ℂ) :
    quad (Matrix.diagonal ![(1 : ℂ), 0]) z = Complex.normSq (z 0) := by
  simp [quad, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.normSq_apply]

private theorem quad_virial (k V χ d : ℝ) (z : Fin 2 → ℂ) :
    quad (covarianceVirialMatrix k V χ d) z =
      -(χ ^ 2 * (1 + V / k ^ 2)) * Complex.normSq (z 0) +
      χ ^ 2 * Complex.normSq (z 1) + 2 * (χ * d / k) * (conj (z 0) * z 1).re := by
  simp only [quad, covarianceVirialMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im, Complex.normSq_apply]
  ring

private theorem quad_current (z : Fin 2 → ℂ) :
    quad hillCurrentMatrix z = (conj (z 0) * z 1).im := by
  norm_num [quad, hillCurrentMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.div_re,
    Complex.div_im, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

private theorem abs_quad_current_le (z : Fin 2 → ℂ) :
    |quad hillCurrentMatrix z| ≤ (Complex.normSq (z 0) + Complex.normSq (z 1)) / 2 := by
  rw [quad_current, abs_le]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  constructor
  · nlinarith only [sq_nonneg ((z 0).re + (z 1).im), sq_nonneg ((z 0).im - (z 1).re)]
  · nlinarith only [sq_nonneg ((z 0).re - (z 1).im), sq_nonneg ((z 0).im + (z 1).re)]

private theorem cutoff_velocity_le {k V χ d D : ℝ} (hk : 1 / 16 ≤ k)
    (hV : χ ≠ 0 → |V| ≤ 1) (hχ : |χ| ≤ D) (hd : |d| ≤ D) (z : Fin 2 → ℂ) :
    (χ ^ 2 * Complex.normSq (z 1)) / 2 ≤
      (769 * D ^ 2) * Complex.normSq (z 0) + quad (covarianceVirialMatrix k V χ d) z := by
  have hkpos : 0 < k := lt_of_lt_of_le (by norm_num) hk
  have hD := (abs_nonneg χ).trans hχ
  have hχsq : χ ^ 2 ≤ D ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg χ) hχ 2
  have hb : |d / k| ≤ 16 * D := by
    rw [abs_div, abs_of_pos hkpos]
    calc
      |d| / k ≤ D / k := div_le_div_of_nonneg_right hd hkpos.le
      _ ≤ D / (1 / 16) := div_le_div_of_nonneg_left hD (by norm_num) hk
      _ = 16 * D := by ring
  have hbsq : (d / k) ^ 2 ≤ 256 * D ^ 2 := by
    calc
      (d / k) ^ 2 = |d / k| ^ 2 := (sq_abs _).symm
      _ ≤ (16 * D) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
      _ = _ := by ring
  have hpotential : χ ^ 2 * (1 + V / k ^ 2) ≤ 257 * D ^ 2 := by
    by_cases hzero : χ = 0
    · simp [hzero]
      positivity
    · have hdiv : V / k ^ 2 ≤ 256 := calc
        _ ≤ 1 / k ^ 2 :=
          div_le_div_of_nonneg_right ((le_abs_self _).trans (hV hzero)) (sq_nonneg _)
        _ ≤ 1 / (1 / 16 : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num)
            (pow_le_pow_left₀ (by norm_num) hk 2)
        _ = _ := by norm_num
      calc
        _ ≤ χ ^ 2 * 257 := mul_le_mul_of_nonneg_left (by linarith only [hdiv]) (sq_nonneg _)
        _ ≤ _ := by simpa only [mul_comm] using
          mul_le_mul_of_nonneg_right hχsq (by norm_num : (0 : ℝ) ≤ 257)
  have hcost : χ ^ 2 * (1 + V / k ^ 2) + 2 * (d / k) ^ 2 ≤ 769 * D ^ 2 := by
    linarith only [hpotential, hbsq]
  have hcostZ := mul_le_mul_of_nonneg_right hcost (Complex.normSq_nonneg (z 0))
  have hcross :
      0 ≤ (χ ^ 2 * Complex.normSq (z 1)) / 2 +
        2 * (χ * d / k) * (conj (z 0) * z 1).re + 2 * (d / k) ^ 2 * Complex.normSq (z 0) := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply, mul_div_assoc]
    nlinarith only [sq_nonneg (χ * (z 1).re + 2 * (d / k) * (z 0).re),
      sq_nonneg (χ * (z 1).im + 2 * (d / k) * (z 0).im)]
  rw [quad_virial]
  linarith only [hcostZ, hcross]

/-- For `1 / 16 ≤ k`, the two signs of the squared-cutoff current are bounded
on every complex vector by the virial form plus `(1539 / 2) * D ^ 2` times
the position form. -/
theorem abs_covariance_cutoff_current_le {k V χ d D : ℝ} (hk : 1 / 16 ≤ k)
    (hV : χ ≠ 0 → |V| ≤ 1) (hχ : |χ| ≤ D) (hd : |d| ≤ D) (z : Fin 2 → ℂ) :
    |((fun i => conj (z i)) ⬝ᵥ ((χ ^ 2 • hillCurrentMatrix) *ᵥ z)).re| ≤
      ((fun i => conj (z i)) ⬝ᵥ
        ((((1539 / 2) * D ^ 2) • Matrix.diagonal ![(1 : ℂ), 0] +
          covarianceVirialMatrix k V χ d) *ᵥ z)).re := by
  change |quad (χ ^ 2 • hillCurrentMatrix) z| ≤
    quad (((1539 / 2) * D ^ 2) • Matrix.diagonal ![(1 : ℂ), 0] +
      covarianceVirialMatrix k V χ d) z
  rw [quad_smul, abs_mul, abs_of_nonneg (sq_nonneg χ), quad_add, quad_smul, quad_position]
  have hχsq : χ ^ 2 ≤ D ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg χ) hχ 2
  have hpos := mul_le_mul_of_nonneg_right hχsq (Complex.normSq_nonneg (z 0))
  calc
    _ ≤ χ ^ 2 * ((Complex.normSq (z 0) + Complex.normSq (z 1)) / 2) :=
      mul_le_mul_of_nonneg_left (abs_quad_current_le z) (sq_nonneg χ)
    _ ≤ _ := by
      linarith only [hpos, cutoff_velocity_le hk hV hχ hd z]

/-- When `1 / 16 ≤ k x` for every `x`, a positive real linear covariance
functional satisfying the cutoff virial and current moments has its uncut
current bounded by `c * ((1539 / 2) * D ^ 2)` times its position moment. -/
theorem abs_covariance_current_le {X : Type*}
    (Λ : (X → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] ℝ)
    (hΛ : ∀ A : X → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ x (z : Fin 2 → ℂ), 0 ≤ ((fun i => conj (z i)) ⬝ᵥ (A x *ᵥ z)).re) → 0 ≤ Λ A)
    {k V χ d φ : X → ℝ} {c D : ℝ} (hc : 0 < c)
    (hk : ∀ x, 1 / 16 ≤ k x) (hV : ∀ x, χ x ≠ 0 → |V x| ≤ 1)
    (hχ : ∀ x, |χ x| ≤ D) (hd : ∀ x, |d x| ≤ D) (hφ : ∀ x, 0 ≤ φ x)
    (hvirial : Λ (fun x => φ x • covarianceVirialMatrix (k x) (V x) (χ x) (d x)) = 0)
    (hcurrent : Λ (fun x => φ x • hillCurrentMatrix) =
      c * Λ (fun x => φ x • ((χ x) ^ 2 • hillCurrentMatrix))) :
    |Λ (fun x => φ x • hillCurrentMatrix)| ≤
      (c * ((1539 / 2) * D ^ 2)) * Λ (fun x => φ x • Matrix.diagonal ![(1 : ℂ), 0]) := by
  let P (x : X) := φ x • Matrix.diagonal ![(1 : ℂ), 0]
  let A (x : X) := φ x • covarianceVirialMatrix (k x) (V x) (χ x) (d x)
  let J (x : X) := φ x • ((χ x) ^ 2 • hillCurrentMatrix)
  let B := ((1539 / 2) * D ^ 2) • P + A
  have hpoint (x : X) (z : Fin 2 → ℂ) : |quad (J x) z| ≤ quad (B x) z := by
    have h := abs_covariance_cutoff_current_le (hk x) (hV x) (hχ x) (hd x) z
    change |quad ((χ x) ^ 2 • hillCurrentMatrix) z| ≤
      quad (((1539 / 2) * D ^ 2) • Matrix.diagonal ![(1 : ℂ), 0] +
        covarianceVirialMatrix (k x) (V x) (χ x) (d x)) z at h
    rw [show quad (J x) z = φ x * quad ((χ x) ^ 2 • hillCurrentMatrix) z from quad_smul ..,
      abs_mul, abs_of_nonneg (hφ x)]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left h (hφ x)
      _ = _ := by
        simp only [B, P, A, Pi.add_apply, Pi.smul_apply, quad_add, quad_smul]
        ring
  have hplus : 0 ≤ Λ (B + J) := hΛ _ fun x z => by
    change 0 ≤ quad (B x + J x) z
    rw [quad_add]
    linarith only [(abs_le.mp (hpoint x z)).1]
  have hminus : 0 ≤ Λ (B - J) := hΛ _ fun x z => by
    change 0 ≤ quad (B x - J x) z
    rw [quad_sub]
    exact sub_nonneg.mpr (abs_le.mp (hpoint x z)).2
  have hB : Λ B = ((1539 / 2) * D ^ 2) * Λ P := by
    change Λ (((1539 / 2) * D ^ 2) • P + A) = _
    rw [map_add, map_smul, smul_eq_mul, show Λ A = 0 from hvirial, add_zero]
  rw [map_add, hB] at hplus
  rw [map_sub, hB] at hminus
  have hbound : |Λ J| ≤ ((1539 / 2) * D ^ 2) * Λ P := by
    exact abs_le.mpr ⟨by linarith only [hplus], sub_nonneg.mp hminus⟩
  rw [hcurrent, abs_mul, abs_of_pos hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hbound hc.le

end NLW
