module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import NLW.Scalar.WeylCommutator

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.BilinearMap

/-! # Low-magnitude Weyl brackets and Hamilton fields

At fixed time the scale is constant in the phase variables. Profiles of the same
real symbol have proportional differentials. For the regularized oscillation
`λ * b (H * λ)`, the proportionality factor is the derivative of `k * b k`
at `k = H * λ`, including at zero.
-/

public section

namespace NLW

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An alternating bilinear pairing of differentials vanishes for profiles of
the same real symbol. The profiles may take values in a normed commutative real
algebra, including real or complex scalars. -/
theorem weyl_poisson_bracket_comp_eq_zero {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    (B : (E →L[ℝ] A) →ₗ[A] (E →L[ℝ] A) →ₗ[A] A)
    (hB : ∀ d, B d d = 0)
    {lam : E → ℝ} {f g : ℝ → A} {x : E}
    (hlam : DifferentiableAt ℝ lam x)
    (hf : DifferentiableAt ℝ f (lam x)) (hg : DifferentiableAt ℝ g (lam x)) :
    B (fderiv ℝ (f ∘ lam) x) (fderiv ℝ (g ∘ lam) x) = 0 := by
  let d : E →L[ℝ] A := (fderiv ℝ lam x).smulRight (1 : A)
  have hprofile (u : ℝ → A) (hu : DifferentiableAt ℝ u (lam x)) :
      fderiv ℝ (u ∘ lam) x = deriv u (lam x) • d := by
    rw [(hu.hasDerivAt.hasFDerivAt.comp x hlam.hasFDerivAt).fderiv]
    apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ lam x v • deriv u (lam x) =
      deriv u (lam x) * (fderiv ℝ lam x v • (1 : A))
    simp only [Algebra.smul_def, mul_one]
    exact mul_comm _ _
  rw [hprofile f hf, hprofile g hg, LinearMap.map_smul₂, (B d).map_smul, hB, smul_zero,
    smul_zero]

/-- The Fourier Weyl bracket vanishes for two spatially constant symbols,
whose Fourier amplitudes are supported at shift zero. -/
theorem weyl_pair_poisson_amplitude_eq_zero_of_zero_shift_support
    {q f : Space → Space → ℂ}
    (hq : ∀ z ≠ 0, q z = 0) (hf : ∀ z ≠ 0, f z = 0)
    (p : Space × Space) (x : Space) :
    weylPairPoissonAmplitude q f p x = 0 := by
  have hzero (v : Space) : (0 : Space →L[ℝ] ℂ) v = 0 := rfl
  rw [weylPairPoissonAmplitude]
  by_cases hp : p.1 = 0
  · by_cases hp' : p.2 = 0
    · simp only [hp, hp', map_zero, zero_mul, mul_zero, sub_zero]
    · rw [hf _ hp']
      simp only [Pi.zero_apply, mul_zero, fderiv_zero, hzero, sub_zero]
  · rw [hq _ hp]
    simp only [Pi.zero_apply, fderiv_zero, hzero, zero_mul, mul_zero, sub_zero]

/-- The derivative of `t * b t` at zero needs only continuity of `b` there. -/
theorem hasDerivAt_mul_profile_zero {b : ℝ → ℝ} (hb : ContinuousAt b 0) :
    HasDerivAt (fun t ↦ t * b t) (b 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (hb.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)] with t ht
  have ht' : t ≠ 0 := ht
  simp only [zero_add, zero_mul, sub_zero, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ ht', one_mul]

/-- The differential of the regularized oscillation is `β'(H * λ) • dλ`,
where `β k = k * b k` and the scale `H` is constant on phase space. -/
theorem hasFDerivAt_scaled_mul_profile {lam : E → ℝ} {dlam : E →L[ℝ] ℝ}
    {b : ℝ → ℝ} {H : ℝ} {x : E} (hlam : HasFDerivAt lam dlam x)
    (hb : DifferentiableAt ℝ b (H * lam x)) :
    HasFDerivAt (fun y ↦ lam y * b (H * lam y))
      (deriv (fun k ↦ k * b k) (H * lam x) • dlam) x := by
  have hβ : HasDerivAt (fun k ↦ k * b k)
      (1 * b (H * lam x) + H * lam x * deriv b (H * lam x)) (H * lam x) :=
    (hasDerivAt_id' (H * lam x)).mul hb.hasDerivAt
  have hbH := hb.hasDerivAt.comp (lam x) (hasDerivAt_const_mul H)
  have h : HasDerivAt (fun t ↦ t * b (H * t))
      (1 * b (H * lam x) + lam x * (deriv b (H * lam x) * H)) (lam x) :=
    (hasDerivAt_id' (lam x)).mul hbH
  have hmul : lam x * (deriv b (H * lam x) * H) = H * lam x * deriv b (H * lam x) := by
    ac_rfl
  rw [hmul, ← hβ.deriv] at h
  exact h.comp_hasFDerivAt x hlam

/-- At zero scaled magnitude the same differential formula holds assuming only
that the extended profile `b` is continuous at zero. -/
theorem hasFDerivAt_scaled_mul_profile_of_eq_zero {lam : E → ℝ} {dlam : E →L[ℝ] ℝ}
    {b : ℝ → ℝ} {H : ℝ} {x : E} (hlam : HasFDerivAt lam dlam x)
    (hb : ContinuousAt b 0) (hk : H * lam x = 0) :
    HasFDerivAt (fun y ↦ lam y * b (H * lam y))
      (deriv (fun k ↦ k * b k) (H * lam x) • dlam) x := by
  rw [hk, (hasDerivAt_mul_profile_zero hb).deriv]
  rcases mul_eq_zero.mp hk with hH | hx
  · simpa only [hH, zero_mul] using hlam.mul_const (b 0)
  · have hbH : ContinuousAt (fun t : ℝ ↦ b (H * t)) 0 :=
      hb.comp_of_eq (continuousAt_const.mul continuousAt_id) (mul_zero H)
    have h : HasFDerivAt (fun y ↦ lam y * b (H * lam y)) (b (H * 0) • dlam) x :=
      (hasDerivAt_mul_profile_zero hbH).comp_hasFDerivAt_of_eq x hlam hx.symm
    rwa [mul_zero] at h

/-- Applying the linear map from differentials to Hamilton vectors yields
`H_{λ b(Hλ)} = β'(Hλ) • H_λ` at the given phase point. -/
theorem hamilton_field_scaled_mul_profile (J : (E →L[ℝ] ℝ) →ₗ[ℝ] E)
    {lam : E → ℝ} {b : ℝ → ℝ} {H : ℝ} {x : E}
    (hlam : DifferentiableAt ℝ lam x) (hb : DifferentiableAt ℝ b (H * lam x)) :
    J (fderiv ℝ (fun y ↦ lam y * b (H * lam y)) x) =
      deriv (fun k ↦ k * b k) (H * lam x) • J (fderiv ℝ lam x) := by
  rw [(hasFDerivAt_scaled_mul_profile hlam.hasFDerivAt hb).fderiv, map_smul]

/-- The Hamilton field identity extends to zero scaled magnitude with coefficient
`β'(0) = b 0` for a continuous extension of the quotient. -/
theorem hamilton_field_scaled_mul_profile_of_eq_zero (J : (E →L[ℝ] ℝ) →ₗ[ℝ] E)
    {lam : E → ℝ} {b : ℝ → ℝ} {H : ℝ} {x : E}
    (hlam : DifferentiableAt ℝ lam x) (hb : ContinuousAt b 0) (hk : H * lam x = 0) :
    J (fderiv ℝ (fun y ↦ lam y * b (H * lam y)) x) =
      b 0 • J (fderiv ℝ lam x) := by
  rw [(hasFDerivAt_scaled_mul_profile_of_eq_zero hlam.hasFDerivAt hb hk).fderiv,
    hk, (hasDerivAt_mul_profile_zero hb).deriv, map_smul]

end NLW
