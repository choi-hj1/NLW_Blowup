module

public import NLW.Angular.MeanTruncation
public import NLW.Angular.SeriesDerivation

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! # Angular projection of the formal inward profile residual

The evaluation takes a slice at a fixed slow point. Fast derivatives act by their
wave lattice multipliers, while slow derivatives are evaluated after differentiation.
-/

public section

namespace NLW

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Compatibility of a fixed-slow-point evaluation with the four fast profile derivatives. -/
structure ProfileOperators.IsFourierEvaluation (D : ProfileOperators A)
    (E : A →ₐ[ℚ] RapidSeries) (P d Λ : ℕ) : Prop where
  fast (f : A) : E (D.fast f) = RapidSeries.radialDerivation d (E f)
  time (f : A) : E (D.time f) = RapidSeries.temporalDerivation P (E f)
  angle₁ (f : A) : E (D.angle₁ f) = RapidSeries.angularDerivation₁ P Λ (E f)
  angle₂ (f : A) : E (D.angle₂ f) = RapidSeries.angularDerivation₂ P Λ (E f)

namespace ProfileOperators.IsFourierEvaluation

variable {D : ProfileOperators A} {E : A →ₐ[ℚ] RapidSeries} {P d Λ : ℕ}
variable (hE : D.IsFourierEvaluation E P d Λ)

private theorem eval_rat_mul (q : ℚ) (a : A) (m : WaveLattice) :
    E (algebraMap ℚ A q * a) m = (q : ℂ) * E a m := by
  rw [← Algebra.smul_def, map_smul, RapidSeries.rat_smul_apply]

private theorem eval_half_mul (a : A) (m : WaveLattice) :
    E (algebraMap ℚ A (1 / 2 : ℚ) * a) m = E a m / 2 := by
  rw [eval_rat_mul]
  norm_num [div_eq_mul_inv, mul_comm]

private theorem eval_two_mul (a : A) (m : WaveLattice) :
    E (2 * a) m = 2 * E a m := by
  rw [two_mul, map_add, RapidSeries.add_apply, two_mul]

include hE

/-- The evaluated fast derivative is the axial multiplier on every wave coefficient. -/
theorem fast_apply (f : A) (m : WaveLattice) :
    E (D.fast f) m = latticeAxialDerivative d (E f) m := by
  rw [hE.fast]
  rfl

private theorem principal_apply_of_fst_eq_zero (f : A) {m : WaveLattice} (hm : m.1 = 0) :
    E (profilePrincipal D f) m = 0 := by
  simp only [profilePrincipal, map_add, RapidSeries.add_apply, eval_two_mul, eval_half_mul,
    hE.time, hE.angle₁, hE.angle₂, RapidSeries.temporalDerivation_apply,
    RapidSeries.angularDerivation₁_apply, RapidSeries.angularDerivation₂_apply, hm, quadValue,
    Prod.fst_zero, Prod.snd_zero, Int.cast_zero, zero_mul, mul_zero, zero_add, zero_div,
    Complex.ofReal_zero]

private theorem mixed_apply_of_fst_eq_zero (f : A) {m : WaveLattice} (hm : m.1 = 0) :
    E (profileMixed D f) m = 0 := by
  simp only [profileMixed, map_add, RapidSeries.add_apply, eval_two_mul,
    hE.time, hE.angle₁, hE.angle₂, RapidSeries.temporalDerivation_apply,
    RapidSeries.angularDerivation₁_apply, RapidSeries.angularDerivation₂_apply, hm, quadValue,
    Prod.fst_zero, Prod.snd_zero, Int.cast_zero, zero_mul, mul_zero, zero_add, zero_div,
    Complex.ofReal_zero]

/-- At every zero angular label, the full residual retains the slow logarithmic,
axial logarithmic, slow Laplacian, and velocity terms. The radial forcing has only
the joint constant coefficient at order two. -/
theorem residual_apply_of_fst_eq_zero (κ ℓ : A) (F H Gb : ℕ → A)
    {i : ℕ} (hi : 2 ≤ i) {m : WaveLattice} (hm : m.1 = 0)
    (ℓ₀ : ℂ) (hℓ : E ℓ = RapidSeries.constant ℓ₀) :
    E (profileResidualCoeff D κ ℓ i F H Gb) m =
      E (D.slow (logCoeff κ (profileVelocity D F H Gb) i)) m +
      latticeAxialDerivative d (E (logCoeff κ (profileVelocity D F H Gb) (i + 1))) m +
      E (profileLaplacian D (profilePotential F H Gb (i - 2))) m / 2 -
      E (profileVelocity D F H Gb i) m + (if i = 2 ∧ m = 0 then 2 * ℓ₀ else 0) := by
  have hforce : E (if i = 2 then 2 * ℓ else 0) m =
      if i = 2 ∧ m = 0 then 2 * ℓ₀ else 0 := by
    by_cases hi₂ : i = 2 <;> by_cases hm₀ : m = 0 <;>
      simp only [hi₂, hm₀, true_and, false_and, ite_true, ite_false, eval_two_mul, hℓ,
        RapidSeries.constant_apply, latticeDelta, mul_one, mul_zero, map_zero,
        RapidSeries.zero_apply]
  simp only [profileResidualCoeff, ite_eq_left (show 1 ≤ i by omega), ite_eq_left hi,
    map_add, map_sub, RapidSeries.add_apply, RapidSeries.sub_apply,
    hE.principal_apply_of_fst_eq_zero _ hm, hE.mixed_apply_of_fst_eq_zero _ hm, eval_half_mul,
    hE.fast_apply, hforce, zero_add]
  ring

/-- The angular-zero coefficient of the residual difference after radial subtraction. -/
theorem residual_sub_radial_apply_of_fst_eq_zero (κ ℓ : A) (F H Gb : ℕ → A)
    {i : ℕ} (hi : 2 ≤ i) {m : WaveLattice} (hm : m.1 = 0) :
    E (profileResidualCoeff D κ ℓ i F H Gb - profileResidualCoeff D κ ℓ i 0 0 Gb) m =
      E (D.slow (logCoeff κ (profileVelocity D F H Gb) i -
        logCoeff κ (profileVelocity D 0 0 Gb) i)) m +
      latticeAxialDerivative d (E (logCoeff κ (profileVelocity D F H Gb) (i + 1) -
        logCoeff κ (profileVelocity D 0 0 Gb) (i + 1))) m +
      E (profileLaplacian D (H (i - 2) + F (i - 2))) m / 2 -
      E (profileVelocity D F H 0 i) m := by
  rw [profileResidualCoeff_sub_radial D κ ℓ F H Gb hi]
  simp only [map_add, map_sub E, RapidSeries.add_apply, RapidSeries.sub_apply,
    hE.principal_apply_of_fst_eq_zero _ hm, hE.mixed_apply_of_fst_eq_zero _ hm, eval_half_mul,
    hE.fast_apply, zero_add]
  ring

/-- The torus mean of the evaluated residual reconstructs the projected coefficients
at all radial labels. -/
theorem angular_mean_residual (κ ℓ : A) (F H Gb : ℕ → A)
    {i : ℕ} (hi : 2 ≤ i) (ℓ₀ : ℂ) (hℓ : E ℓ = RapidSeries.constant ℓ₀) (x : ℝ) :
    angularMeanComplex (fun θ ↦ latticeReconstruct d (E (profileResidualCoeff D κ ℓ i F H Gb))
      θ x) =
    latticeReconstruct d (fun m ↦ if m.1 = 0 then
      E (D.slow (logCoeff κ (profileVelocity D F H Gb) i)) m +
      latticeAxialDerivative d (E (logCoeff κ (profileVelocity D F H Gb) (i + 1))) m +
      E (profileLaplacian D (profilePotential F H Gb (i - 2))) m / 2 -
      E (profileVelocity D F H Gb i) m + (if i = 2 ∧ m = 0 then 2 * ℓ₀ else 0)
      else 0) 0 x := by
  rw [angular_mean_complex_lattice_reconstruct
    (E (profileResidualCoeff D κ ℓ i F H Gb)).rapid_coe d 0 x]
  congr 1
  funext m
  by_cases hm : m.1 = 0
  · rw [ite_eq_left hm, ite_eq_left hm, hE.residual_apply_of_fst_eq_zero κ ℓ F H Gb hi hm ℓ₀ hℓ]
  · rw [ite_eq_right hm, ite_eq_right hm]

/-- At the joint constant, the residual difference normalized by its velocity factor
gives the heat operator on the sum of the two nonradial potentials. -/
theorem residual_sub_radial_joint_zero_iff (κ ℓ : A) (F H Gb : ℕ → A)
    {i : ℕ} (hi : 2 ≤ i) :
    E (profileResidualCoeff D κ ℓ i F H Gb - profileResidualCoeff D κ ℓ i 0 0 Gb) 0 = 0 ↔
      E (D.slow (H (i - 2) + F (i - 2))) 0 -
        E (profileLaplacian D (H (i - 2) + F (i - 2))) 0 / 4 =
      E (D.slow (logCoeff κ (profileVelocity D F H Gb) i -
        logCoeff κ (profileVelocity D 0 0 Gb) i)) 0 / 2 := by
  have hv : E (profileVelocity D F H 0 i) 0 =
      2 * E (D.slow (H (i - 2) + F (i - 2))) 0 := by
    simp only [profileVelocity, profilePotential, ite_eq_left hi,
      ite_eq_left (show 1 ≤ i by omega), Pi.zero_apply, zero_add,
      map_add, RapidSeries.add_apply, eval_two_mul, hE.fast_apply,
      lattice_axial_derivative_zero, mul_zero]
  rw [hE.residual_sub_radial_apply_of_fst_eq_zero κ ℓ F H Gb hi rfl,
    lattice_axial_derivative_zero, add_zero, hv]
  constructor
  · intro h
    linear_combination -(1 / 2 : ℂ) * h
  · intro h
    linear_combination -(2 : ℂ) * h

/-- When the slow derivative slices of the oscillatory potential have zero joint constant,
the heat equation acts on the slow potential alone. The spatial contribution is
minus one quarter of the Laplacian in the given profile operators. -/
theorem residual_sub_radial_joint_zero_heat_iff (κ ℓ : A) (F H Gb : ℕ → A)
    {i : ℕ} (hi : 2 ≤ i) (hslow : E (D.slow (F (i - 2))) 0 = 0)
    (hΔ : E (profileLaplacian D (F (i - 2))) 0 = 0) :
    E (profileResidualCoeff D κ ℓ i F H Gb - profileResidualCoeff D κ ℓ i 0 0 Gb) 0 = 0 ↔
      E (D.slow (H (i - 2))) 0 - E (profileLaplacian D (H (i - 2))) 0 / 4 =
      E (D.slow (logCoeff κ (profileVelocity D F H Gb) i -
        logCoeff κ (profileVelocity D 0 0 Gb) i)) 0 / 2 := by
  have hLap : profileLaplacian D (H (i - 2) + F (i - 2)) =
      profileLaplacian D (H (i - 2)) + profileLaplacian D (F (i - 2)) := by
    simp only [profileLaplacian, map_add]
    abel
  rw [hE.residual_sub_radial_joint_zero_iff κ ℓ F H Gb hi, map_add D.slow, hLap]
  simp only [map_add, RapidSeries.add_apply, hslow, hΔ, add_zero]

/-- At order two the heat source is one quarter of the slow derivative of the
incident velocity square weighted by κ², taken at the joint constant. -/
theorem residual_sub_radial_two_joint_zero_heat_iff (κ ℓ : A) (F H Gb : ℕ → A)
    (hslow : E (D.slow (F 0)) 0 = 0) (hΔ : E (profileLaplacian D (F 0)) 0 = 0) :
    E (profileResidualCoeff D κ ℓ 2 F H Gb - profileResidualCoeff D κ ℓ 2 0 0 Gb) 0 = 0 ↔
      E (D.slow (H 0)) 0 - E (profileLaplacian D (H 0)) 0 / 4 =
        E (D.slow (κ ^ 2 * profileVelocity D F H Gb 1 ^ 2)) 0 / 4 := by
  have hzero (F H : ℕ → A) : profileVelocity D F H Gb 0 = 0 := by
    simp [profileVelocity]
  have hradial : logCoeff κ (profileVelocity D 0 0 Gb) 2 = 0 := by
    rw [logCoeff_two κ _ (hzero 0 0), profileVelocity_one]
    simp
  rw [hE.residual_sub_radial_joint_zero_heat_iff κ ℓ F H Gb (le_refl 2) hslow hΔ,
    hradial, sub_zero, logCoeff_two κ _ (hzero F H), mul_pow, ← Algebra.smul_def,
    map_smul D.slow, Algebra.smul_def, eval_half_mul]
  rw [show 2 - 2 = 0 from rfl, div_div]
  norm_num

/-- The first heat equation also characterizes the full order-two joint residual
when the radial potential has the prescribed velocity and no spatial derivative. -/
theorem residual_two_joint_zero_heat_iff (κ ℓ : A) (F H Gb : ℕ → A)
    (hslow : E (D.slow (F 0)) 0 = 0) (hΔ : E (profileLaplacian D (F 0)) 0 = 0)
    (hGb : D.slow (Gb 0) = ℓ) (hs₁ : D.space₁ (Gb 0) = 0) (hs₂ : D.space₂ (Gb 0) = 0) :
    E (profileResidualCoeff D κ ℓ 2 F H Gb) 0 = 0 ↔
      E (D.slow (H 0)) 0 - E (profileLaplacian D (H 0)) 0 / 4 =
        E (D.slow (κ ^ 2 * profileVelocity D F H Gb 1 ^ 2)) 0 / 4 := by
  simpa only [profileResidualCoeff_two_radial D κ ℓ Gb hGb hs₁ hs₂, sub_zero] using
    hE.residual_sub_radial_two_joint_zero_heat_iff κ ℓ F H Gb hslow hΔ

end ProfileOperators.IsFourierEvaluation

/-- At a fixed slow point the expression inside the first heat source is the
incident self-convolution multiplied by the square of the slow radial coordinate. -/
theorem profile_incident_square_eval (D : ProfileOperators A) (E : A →ₐ[ℚ] RapidSeries)
    (κ : A) (κ₀ : ℂ) (hκ : E κ = RapidSeries.constant κ₀)
    (F H Gb : ℕ → A) (m : WaveLattice) :
    E (κ ^ 2 * profileVelocity D F H Gb 1 ^ 2) m =
      κ₀ ^ 2 * latticeConv (E (profileVelocity D F H Gb 1))
        (E (profileVelocity D F H Gb 1)) m := by
  rw [map_mul, map_pow, map_pow, hκ, pow_two (RapidSeries.constant κ₀),
    RapidSeries.constant_mul, RapidSeries.mul_apply]
  change latticeConv ((κ₀ * κ₀) • latticeDelta) _ m = _
  rw [lattice_conv_smul_left, lattice_conv_delta_left, smul_eq_mul,
    pow_two (E (profileVelocity D F H Gb 1)), RapidSeries.mul_apply, pow_two κ₀]

end NLW
