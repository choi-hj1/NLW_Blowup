module

public import NLW.Angular.FluxMean

import NLW.Angular.FluxWeight
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Ring

/-! # Slow divergence of the mean angular flux

The mean flux is quadratic in the slow cutoff. Differentiating its finite frequency sum yields the
flux estimate in the proof of Lemma 3.10.
-/

public section

open scoped BigOperators ContDiff

namespace NLW

/-- The first component of the angular mean of the time derivative times the
fast spatial gradient of the prescribed potential. -/
@[expose] noncomputable def angularFluxX (N : ℕ) (Λ : ℝ) (lam : ℝ × ℝ → ℝ)
    (y : ℝ × ℝ) : ℝ :=
  let Q := angularPotential N (245760 * lam y / (Λ ^ 2 * (N : ℝ)))
  angularMean (fun θ => fderiv ℝ Q θ (angularTime N) * fderiv ℝ Q θ (angularX N Λ))

/-- The second component of the angular mean of the time derivative times the
fast spatial gradient of the prescribed potential. -/
@[expose] noncomputable def angularFluxY (N : ℕ) (Λ : ℝ) (lam : ℝ × ℝ → ℝ)
    (y : ℝ × ℝ) : ℝ :=
  let Q := angularPotential N (245760 * lam y / (Λ ^ 2 * (N : ℝ)))
  angularMean (fun θ => fderiv ℝ Q θ (angularTime N) * fderiv ℝ Q θ (angularY N Λ))

private theorem fderiv_quadratic_cutoff_apply {lam : ℝ × ℝ → ℝ} {y : ℝ × ℝ}
    (hlam : DifferentiableAt ℝ lam y) (c S : ℝ) (v : ℝ × ℝ) :
    fderiv ℝ (fun z => (c * lam z) ^ 2 / 2 * S) y v =
      c ^ 2 * lam y * fderiv ℝ lam y v * S := by
  have hfun : (fun z => (c * lam z) ^ 2 / 2 * S) =
      fun z => (c * lam z) ^ 2 * (S / 2) := by
    funext z
    ring
  rw [hfun, (((hlam.hasFDerivAt.const_mul c).pow 2).mul_const (S / 2)).fderiv]
  change (S / 2) * ((2 • (c * lam y) ^ (2 - 1 : ℕ)) * (c * fderiv ℝ lam y v)) = _
  simp only [Nat.reduceSub, pow_one, two_nsmul]
  ring

/-- The slow directional derivative of the first flux component is the cutoff
times its directional derivative, scaled by the first coordinate frequency sum. -/
theorem fderiv_angularFluxX_apply {N : ℕ} (hN : 1 ≤ N) (Λ : ℝ)
    {lam : ℝ × ℝ → ℝ} {y : ℝ × ℝ} (hlam : DifferentiableAt ℝ lam y) (v : ℝ × ℝ) :
    fderiv ℝ (angularFluxX N Λ lam) y v =
      (245760 / (Λ ^ 2 * (N : ℝ))) ^ 2 * lam y * fderiv ℝ lam y v *
        ∑ i, (angularWaveVector N Λ i).1 / angularTemporal N i := by
  have hflux : angularFluxX N Λ lam = fun z =>
      (245760 / (Λ ^ 2 * (N : ℝ)) * lam z) ^ 2 / 2 *
        ∑ i, (angularWaveVector N Λ i).1 / angularTemporal N i := by
    funext z
    unfold angularFluxX
    rw [angularMean_angularPotential_time_mul_x hN]
    rw [div_eq_mul_inv (245760 * lam z), div_eq_mul_inv (245760 : ℝ),
      mul_right_comm (245760 : ℝ)]
  rw [hflux]
  exact fderiv_quadratic_cutoff_apply hlam _ _ v

/-- The slow directional derivative of the second flux component is the cutoff
times its directional derivative, scaled by the second coordinate frequency sum. -/
theorem fderiv_angularFluxY_apply {N : ℕ} (hN : 1 ≤ N) (Λ : ℝ)
    {lam : ℝ × ℝ → ℝ} {y : ℝ × ℝ} (hlam : DifferentiableAt ℝ lam y) (v : ℝ × ℝ) :
    fderiv ℝ (angularFluxY N Λ lam) y v =
      (245760 / (Λ ^ 2 * (N : ℝ))) ^ 2 * lam y * fderiv ℝ lam y v *
        ∑ i, (angularWaveVector N Λ i).2 / angularTemporal N i := by
  have hflux : angularFluxY N Λ lam = fun z =>
      (245760 / (Λ ^ 2 * (N : ℝ)) * lam z) ^ 2 / 2 *
        ∑ i, (angularWaveVector N Λ i).2 / angularTemporal N i := by
    funext z
    unfold angularFluxY
    rw [angularMean_angularPotential_time_mul_y hN]
    rw [div_eq_mul_inv (245760 * lam z), div_eq_mul_inv (245760 : ℝ),
      mul_right_comm (245760 : ℝ)]
  rw [hflux]
  exact fderiv_quadratic_cutoff_apply hlam _ _ v

/-- The slow divergence of the mean angular flux is bounded by
`40 * 245760 ^ 2 * B / (Λ ^ 3 * N)` when both cutoff coordinate derivatives
at the point have absolute value at most `B`. -/
theorem abs_angular_flux_divergence_le {N : ℕ} (hN : 1 ≤ N) {Λ B : ℝ} (hΛ : 4 ≤ Λ)
    {lam : ℝ × ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ lam) {y : ℝ × ℝ} (hlam : |lam y| ≤ 1)
    (hx : |fderiv ℝ lam y (1, 0)| ≤ B) (hy : |fderiv ℝ lam y (0, 1)| ≤ B) :
    |fderiv ℝ (angularFluxX N Λ lam) y (1, 0) +
      fderiv ℝ (angularFluxY N Λ lam) y (0, 1)| ≤
      40 * 245760 ^ 2 * B / (Λ ^ 3 * (N : ℝ)) := by
  have hd := hsmooth.differentiable (by simp) y
  rw [fderiv_angularFluxX_apply hN Λ hd, fderiv_angularFluxY_apply hN Λ hd]
  rcases eq_or_lt_of_le ((abs_nonneg _).trans hx) with hzero | hpos
  · subst B
    rw [abs_nonpos_iff.mp hx, abs_nonpos_iff.mp hy]
    simp only [mul_zero, zero_mul, add_zero, abs_zero, zero_div, le_refl]
  · have hX := abs_angular_flux_derivative_le hN hΛ hpos hlam hx
      (abs_sum_angular_wave_vector_fst_div_temporal_le hN hΛ)
    have hY := abs_angular_flux_derivative_le hN hΛ hpos hlam hy
      (abs_sum_angular_wave_vector_snd_div_temporal_le hN hΛ)
    refine (abs_add_le _ _).trans ((add_le_add hX hY).trans_eq ?_)
    rw [← add_div]
    congr 1
    ring

end NLW
