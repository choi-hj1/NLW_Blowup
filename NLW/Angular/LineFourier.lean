module

public import NLW.Angular.AngularProjection
public import NLW.Angular.LineWave
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import NLW.Angular.CircleProduct
import NLW.Angular.CircleShift
import NLW.Angular.LineProduct
import Mathlib.Algebra.Group.Torsion
import Mathlib.Tactic.Ring

/-! # Multiplication and radial differentiation of periodic line waves

Multiplication on one circle becomes lattice convolution. The radial derivative acts
as the angular derivative times the negative radial label of the generator. An
incident profile on a nonprimitive generator is lifted by integer dilation to the
circle of the smaller generator.
-/

public section

open scoped ContDiff

namespace NLW

variable {p q : WaveLattice} {f g : ℝ → ℂ}

/-- Lattice convolution of two smooth profiles on the same cyclic line gives the
Fourier coefficients of their pointwise product. -/
theorem lattice_conv_line_wave_coefficients (hq : q.1 ≠ 0)
    (hfp : Function.Periodic f (2 * Real.pi)) (hgp : Function.Periodic g (2 * Real.pi))
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    latticeConv (lineWaveCoefficients q f) (lineWaveCoefficients q g) =
      lineWaveCoefficients q (f * g) := by
  rw [lineWaveCoefficients, lineWaveCoefficients, lineWaveCoefficients,
    lattice_conv_line_embedding hq]
  exact congrArg (lineEmbedding q) (funext fun k ↦
    (fourierCoeffOn_mul Real.two_pi_pos hfp hgp hf hg k).symm)

/-- The fast radial derivative on a cyclic line acts as the angular derivative
times `-quadValue q.2 / d`, also at the zero harmonic. -/
theorem lattice_axial_derivative_line_wave_coefficients (hq : q.1 ≠ 0) (d : ℕ)
    (hfp : Function.Periodic f (2 * Real.pi)) (hf : ContDiff ℝ 1 f) :
    latticeAxialDerivative d (lineWaveCoefficients q f) =
      lineWaveCoefficients q (fun θ ↦ (↑(-(quadValue q.2 / (d : ℝ))) : ℂ) * deriv f θ) := by
  funext r
  by_cases hr : r ∈ Set.range (fun k : ℤ ↦ k • q)
  · obtain ⟨k, rfl⟩ := hr
    rw [latticeAxialDerivative, line_wave_coefficients_apply_zsmul hq,
      line_wave_coefficients_apply_zsmul hq, lattice_radial_derivative_multiplier_zsmul,
      AddCircle.fourierCoeffOn_const_mul, fourierCoeffOn_deriv_two_pi hfp hf]
    simp only [latticeCharDerivativeMultiplier, Prod.fst_zero, Prod.snd_zero, mul_zero,
      add_zero, mul_one, zero_sub]
    ring
  · simp only [latticeAxialDerivative, lineWaveCoefficients,
      line_embedding_apply_of_not_mem_range _ hr, mul_zero]

/-- A profile on the generator `M • p` has exactly the coefficients of the dilated
profile `θ ↦ f (M * θ)` on the circle of `p`. Frequencies not divisible by `M`
on that circle have zero coefficients. -/
theorem line_wave_coefficients_nsmul (hp : p.1 ≠ 0) {M : ℕ} (hM : 0 < M)
    (hfp : Function.Periodic f (2 * Real.pi)) (hf : ContDiff ℝ ∞ f) :
    lineWaveCoefficients (M • p) f =
      lineWaveCoefficients p (fun θ ↦ f ((M : ℝ) * θ)) := by
  have hM₀ : (M : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hq : (M • p).1 ≠ 0 := by
    change M • p.1 ≠ 0
    rw [← natCast_zsmul]
    intro hz
    exact hM₀ (IsAddTorsionFree.zsmul_left_injective hp (hz.trans (zero_zsmul _).symm))
  have hindex : Function.Injective (fun k : ℤ ↦ k • p) :=
    IsAddTorsionFree.zsmul_left_injective (fun h ↦ hp (congrArg Prod.fst h))
  have hmul (j : ℤ) : ((M : ℤ) * j) • p = j • (M • p) := by
    rw [mul_comm, mul_zsmul, natCast_zsmul]
  funext r
  by_cases hr : r ∈ Set.range (fun k : ℤ ↦ k • p)
  · obtain ⟨k, rfl⟩ := hr
    rw [line_wave_coefficients_apply_zsmul hp, fourierCoeffOn_comp_nat_mul _ hfp hf hM]
    by_cases hk : (M : ℤ) ∣ k
    · obtain ⟨j, rfl⟩ := hk
      change lineWaveCoefficients (M • p) f (((M : ℤ) * j) • p) = _
      rw [ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hM₀, hmul,
        line_wave_coefficients_apply_zsmul hq]
    · have hk' : k • p ∉ Set.range (fun j : ℤ ↦ j • (M • p)) := by
        rintro ⟨j, hj⟩
        exact hk ⟨j, (hindex ((hmul j).trans hj)).symm⟩
      rw [ite_eq_right hk, lineWaveCoefficients, line_embedding_apply_of_not_mem_range _ hk']
  · have hr' : r ∉ Set.range (fun j : ℤ ↦ j • (M • p)) := by
      rintro ⟨j, hj⟩
      exact hr ⟨(M : ℤ) * j, (hmul j).trans hj⟩
    simp only [lineWaveCoefficients, line_embedding_apply_of_not_mem_range _ hr,
      line_embedding_apply_of_not_mem_range _ hr']

private theorem periodic_comp_nat_mul {T : ℝ} (hfp : Function.Periodic f T) (M : ℕ) :
    Function.Periodic (fun θ ↦ f ((M : ℝ) * θ)) T := by
  intro θ
  simpa only [mul_add] using hfp.nat_mul M ((M : ℝ) * θ)

/-- Convolution of an incident wave with a profile on its covering circle gives
the coefficients of the product after dilating the incident profile. -/
theorem lattice_conv_line_wave_coefficients_nsmul_left (hp : p.1 ≠ 0) {M : ℕ}
    (hM : 0 < M) (hfp : Function.Periodic f (2 * Real.pi))
    (hgp : Function.Periodic g (2 * Real.pi)) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    latticeConv (lineWaveCoefficients (M • p) f) (lineWaveCoefficients p g) =
      lineWaveCoefficients p (fun θ ↦ f ((M : ℝ) * θ) * g θ) := by
  rw [line_wave_coefficients_nsmul hp hM hfp hf]
  exact lattice_conv_line_wave_coefficients hp (periodic_comp_nat_mul hfp M) hgp
    (hf.comp (contDiff_const.mul contDiff_id)) hg

/-- On the covering circle, the fast radial derivative of the incident wave times
the covering profile is angular differentiation of their reparametrized product
times the negative radial label of the covering generator. -/
theorem lattice_axial_derivative_conv_line_wave_coefficients_nsmul_left
    (hp : p.1 ≠ 0) {M : ℕ} (hM : 0 < M) (d : ℕ)
    (hfp : Function.Periodic f (2 * Real.pi)) (hgp : Function.Periodic g (2 * Real.pi))
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    latticeAxialDerivative d
        (latticeConv (lineWaveCoefficients (M • p) f) (lineWaveCoefficients p g)) =
      lineWaveCoefficients p (fun θ ↦ (↑(-(quadValue p.2 / (d : ℝ))) : ℂ) *
        deriv (fun t ↦ f ((M : ℝ) * t) * g t) θ) := by
  rw [lattice_conv_line_wave_coefficients_nsmul_left hp hM hfp hgp hf hg]
  exact lattice_axial_derivative_line_wave_coefficients hp d
    ((periodic_comp_nat_mul hfp M).mul hgp)
    (((hf.comp (contDiff_const.mul contDiff_id)).mul hg).of_le (by simp))

end NLW
