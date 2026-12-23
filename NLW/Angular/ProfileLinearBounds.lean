module

public import NLW.Angular.InwardProfileOperators
public import NLW.Angular.ProfileSeminorm

import NLW.Angular.JetMultipliers
import NLW.Angular.JetProducts
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Pointwise jet bounds for the linear inward profile terms

The fast, mixed, and slow terms have distinct losses in lattice weight and
slow derivative order. The radial potential has zero spatial Laplacian.
-/

public section

namespace NLW

open SlowProfile

variable {a : ℝ}

private theorem jetSeminorm_two_mul (u : SlowProfile a) (n j : ℕ) (z : profileDomain a) :
    (2 * u).jetSeminorm n j z = 2 * u.jetSeminorm n j z := by
  have h : (2 : SlowProfile a) * u = (2 : ℚ) • u := by
    rw [Algebra.smul_def, map_ofNat]
  rw [h, jetSeminorm_rat_smul]
  norm_num

private theorem jetSeminorm_half_mul (u : SlowProfile a) (n j : ℕ) (z : profileDomain a) :
    (algebraMap ℚ (SlowProfile a) (1 / 2 : ℚ) * u).jetSeminorm n j z =
      (1 / 2) * u.jetSeminorm n j z := by
  rw [← Algebra.smul_def, jetSeminorm_rat_smul]
  norm_num [norm_div]

private theorem jetSeminorm_neg (u : SlowProfile a) (n j : ℕ) (z : profileDomain a) :
    (-u).jetSeminorm n j z = u.jetSeminorm n j z := by
  have h : -u = (-1 : ℚ) • u := by simp
  rw [h, jetSeminorm_rat_smul]
  norm_num

private theorem jetSeminorm_ite_le (p : Prop) [Decidable p] {u : SlowProfile a} {B : ℝ}
    (n j : ℕ) (z : profileDomain a) (h : p → u.jetSeminorm n j z ≤ B) :
    (if p then u else 0).jetSeminorm n j z ≤ if p then B else 0 := by
  by_cases hp : p
  · simpa only [ite_eq_left hp] using h hp
  · simp only [ite_eq_right hp, jetSeminorm_zero, le_refl]

/-- The principal part loses two lattice weights with no increase in slow derivative order. -/
theorem jetSeminorm_inward_profilePrincipal_le (P d Λ : ℕ) (u : SlowProfile a)
    (n j : ℕ) (z : profileDomain a) :
    (profilePrincipal (inwardProfileOperators a P d Λ) u).jetSeminorm n j z ≤
      (2 * |(P : ℝ)⁻¹| * |(d : ℝ)⁻¹| + |(Λ : ℝ) / (P : ℝ)| ^ 2) *
        u.jetSeminorm n (j + 2) z := by
  have ht := (jetSeminorm_fastTemporalDerivation_le P (fastAxialDerivation d u) n j z).trans
    (mul_le_mul_of_nonneg_left (jetSeminorm_fastAxialDerivation_le d u n (j + 1) z)
      (abs_nonneg _))
  have h₁ := (jetSeminorm_fastSpatialDerivation₁_le P Λ (fastSpatialDerivation₁ P Λ u) n j z).trans
    (mul_le_mul_of_nonneg_left (jetSeminorm_fastSpatialDerivation₁_le P Λ u n (j + 1) z)
      (abs_nonneg _))
  have h₂ := (jetSeminorm_fastSpatialDerivation₂_le P Λ (fastSpatialDerivation₂ P Λ u) n j z).trans
    (mul_le_mul_of_nonneg_left (jetSeminorm_fastSpatialDerivation₂_le P Λ u n (j + 1) z)
      (abs_nonneg _))
  have hs := (jetSeminorm_add_le _ _ n j z).trans (add_le_add h₁ h₂)
  simp only [profilePrincipal, inwardProfileOperators, Derivation.coeFn_coe]
  refine (jetSeminorm_add_le _ _ n j z).trans ?_
  rw [jetSeminorm_two_mul, jetSeminorm_half_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left ht (by norm_num))
    (mul_le_mul_of_nonneg_left hs (by norm_num))).trans_eq ?_
  ring

/-- The mixed part loses one lattice weight and one slow derivative. -/
theorem jetSeminorm_inward_profileMixed_le (P d Λ : ℕ) (u : SlowProfile a)
    (n j : ℕ) (z : profileDomain a) :
    (profileMixed (inwardProfileOperators a P d Λ) u).jetSeminorm n j z ≤
      (2 * |(P : ℝ)⁻¹| + 2 * |(Λ : ℝ) / (P : ℝ)|) * u.jetSeminorm (n + 1) (j + 1) z := by
  have ht := (jetSeminorm_fastTemporalDerivation_le P (kappaDerivation a u) n j z).trans
    (mul_le_mul_of_nonneg_left (jetSeminorm_kappaDerivation_le u n (j + 1) z)
      (abs_nonneg _))
  have h₁ := (jetSeminorm_fastSpatialDerivation₁_le P Λ (spatialDerivation₁ a u) n j z).trans
    (mul_le_mul_of_nonneg_left (jetSeminorm_spatialDerivation₁_le u n (j + 1) z)
      (abs_nonneg _))
  have h₂ := (jetSeminorm_fastSpatialDerivation₂_le P Λ (spatialDerivation₂ a u) n j z).trans
    (mul_le_mul_of_nonneg_left (jetSeminorm_spatialDerivation₂_le u n (j + 1) z)
      (abs_nonneg _))
  simp only [profileMixed, inwardProfileOperators, Derivation.coeFn_coe]
  have hpair := jetSeminorm_add_le (2 * fastTemporalDerivation P (kappaDerivation a u))
    (fastSpatialDerivation₁ P Λ (spatialDerivation₁ a u)) n j z
  rw [jetSeminorm_two_mul] at hpair
  have htime := mul_le_mul_of_nonneg_left ht (show (0 : ℝ) ≤ 2 by norm_num)
  have hpair' := hpair.trans (add_le_add htime h₁)
  refine (jetSeminorm_add_le _ _ n j z).trans ((add_le_add hpair' h₂).trans_eq ?_)
  ring

/-- Half the slow planar Laplacian costs two slow derivatives with constant one. -/
theorem jetSeminorm_inward_half_profileLaplacian_le (P d Λ : ℕ) (u : SlowProfile a)
    (n j : ℕ) (z : profileDomain a) :
    (algebraMap ℚ (SlowProfile a) (1 / 2 : ℚ) *
      profileLaplacian (inwardProfileOperators a P d Λ) u).jetSeminorm n j z ≤
      u.jetSeminorm (n + 2) j z := by
  have h₁ := (jetSeminorm_spatialDerivation₁_le (spatialDerivation₁ a u) n j z).trans
    (jetSeminorm_spatialDerivation₁_le u (n + 1) j z)
  have h₂ := (jetSeminorm_spatialDerivation₂_le (spatialDerivation₂ a u) n j z).trans
    (jetSeminorm_spatialDerivation₂_le u (n + 1) j z)
  rw [jetSeminorm_half_mul]
  simp only [profileLaplacian, inwardProfileOperators, Derivation.coeFn_coe]
  refine (mul_le_mul_of_nonneg_left ((jetSeminorm_add_le _ _ n j z).trans
    (add_le_add h₁ h₂)) (by norm_num)).trans_eq ?_
  ring

/-- The radial potential has no spatial Laplacian in the inward chart. -/
@[simp] theorem inward_profileLaplacian_radialPotentialCoeff (P d Λ : ℕ)
    (c : ℕ → ℝ) (ℓ : ℝ) (i : ℕ) :
    profileLaplacian (inwardProfileOperators a P d Λ) (radialPotentialCoeff a c ℓ i) = 0 := by
  simp only [profileLaplacian, inwardProfileOperators, Derivation.coeFn_coe,
    radialPotentialCoeff, spatialDerivation₁_kappaZeroMode, spatialDerivation₂_kappaZeroMode,
    map_zero, add_zero]

/-- The constant forcing has jet seminorm bounded by its absolute value. -/
theorem jetSeminorm_ell_le (ℓ : ℝ) (n j : ℕ) (z : profileDomain a) :
    (ell a ℓ).jetSeminorm n j z ≤ |ℓ| := by
  have h := jetSeminorm_le_of_multiplier (u := (1 : SlowProfile a))
    (m := fun _ ↦ (ℓ : ℂ)) (k := 0) (C := |ℓ|)
    (fun _ ↦ by simp only [Complex.norm_real, Real.norm_eq_abs, pow_zero, mul_one, le_refl])
    (fun y q ↦ by rw [ell_apply, SlowProfile.one_apply]) n j z
  rcases eq_or_ne n 0 with rfl | hn
  · simpa only [Nat.add_zero, jetSeminorm_one_zero, mul_one] using h
  · rw [jetSeminorm_one_of_ne _ _ _ hn, mul_zero] at h
    exact h.trans (abs_nonneg ℓ)


private theorem jetSeminorm_add_le_of_le {u v : SlowProfile a} {A B : ℝ}
    {n j : ℕ} {z : profileDomain a}
    (hu : u.jetSeminorm n j z ≤ A) (hv : v.jetSeminorm n j z ≤ B) :
    (u + v).jetSeminorm n j z ≤ A + B :=
  (jetSeminorm_add_le u v n j z).trans (add_le_add hu hv)

/-- The velocity coefficient has distinct fast, slow nonradial, and radial
contributions. The radial term is the normalized velocity coefficient of the
radial potential at the shifted index. -/
theorem jetSeminorm_inward_profileVelocity_le (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ)
    (F H : ℕ → SlowProfile a) (i n j : ℕ) (z : profileDomain a) :
    (profileVelocity (inwardProfileOperators a P d Λ) F H
      (radialPotentialCoeff a c ℓ) i).jetSeminorm n j z ≤
      (if 1 ≤ i then 2 * |(d : ℝ)⁻¹| * (F (i - 1)).jetSeminorm n (j + 1) z else 0) +
      (if 2 ≤ i then
        (radialVelocityCoeff a c ℓ (i - 2)).jetSeminorm n j z +
        2 * (H (i - 2)).jetSeminorm (n + 1) j z +
        2 * (F (i - 2)).jetSeminorm (n + 1) j z else 0) := by
  unfold profileVelocity
  apply jetSeminorm_add_le_of_le
  · apply jetSeminorm_ite_le
    intro _
    change (2 * fastAxialDerivation d (F (i - 1))).jetSeminorm n j z ≤ _
    rw [jetSeminorm_two_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (jetSeminorm_fastAxialDerivation_le d _ n j z) (by norm_num)
  · apply jetSeminorm_ite_le
    intro _
    simp only [profilePotential, inwardProfileOperators, Derivation.coeFn_coe,
      map_add, mul_add, two_mul_kappaDerivation_radialPotentialCoeff]
    apply jetSeminorm_add_le_of_le
    · apply jetSeminorm_add_le_of_le
      · exact le_rfl
      · rw [jetSeminorm_two_mul]
        exact mul_le_mul_of_nonneg_left (jetSeminorm_kappaDerivation_le _ n j z) (by norm_num)
    · rw [jetSeminorm_two_mul]
      exact mul_le_mul_of_nonneg_left (jetSeminorm_kappaDerivation_le _ n j z) (by norm_num)

/-- The inward residual after removing its two logarithmic terms. The velocity
subtraction and the forcing at degree two are included. -/
@[expose] def profileLinearResidualCoeff {A : Type*} [CommRing A] [Algebra ℚ A]
    (D : ProfileOperators A) (ℓ : A) (i : ℕ) (F H Gb : ℕ → A) : A :=
  profilePrincipal D (F i) + (if 1 ≤ i then profileMixed D (F (i - 1)) else 0) +
    (if 2 ≤ i then
      algebraMap ℚ A (1 / 2 : ℚ) * profileLaplacian D (profilePotential F H Gb (i - 2)) else 0) -
    profileVelocity D F H Gb i + (if i = 2 then 2 * ℓ else 0)

/-- The linear expression is exactly the part of the residual left after
subtracting the slow and fast derivatives of the logarithmic coefficients. -/
theorem profileResidualCoeff_sub_log_eq_profileLinearResidualCoeff
    {A : Type*} [CommRing A] [Algebra ℚ A] (D : ProfileOperators A) (κ ℓ : A)
    (i : ℕ) (F H Gb : ℕ → A) :
    profileResidualCoeff D κ ℓ i F H Gb -
      (D.slow (logCoeff κ (profileVelocity D F H Gb) i) +
       D.fast (logCoeff κ (profileVelocity D F H Gb) (i + 1))) =
      profileLinearResidualCoeff D ℓ i F H Gb := by
  simp only [profileResidualCoeff, profileLinearResidualCoeff]
  ring

/-- The linear residual is controlled by the jets of the three shifted potential
coefficients, the heat profile, and the radial velocity. The radial potential
contributes only through velocity. All constants are independent of the base
point and the evaluation point. -/
theorem jetSeminorm_inward_profileLinearResidualCoeff_le (P d Λ : ℕ)
    (c : ℕ → ℝ) (ℓ : ℝ) (F H : ℕ → SlowProfile a) (i n j : ℕ) (z : profileDomain a) :
    (profileLinearResidualCoeff (inwardProfileOperators a P d Λ) (ell a ℓ) i F H
      (radialPotentialCoeff a c ℓ)).jetSeminorm n j z ≤
      (2 * |(P : ℝ)⁻¹| * |(d : ℝ)⁻¹| + |(Λ : ℝ) / (P : ℝ)| ^ 2) *
        (F i).jetSeminorm n (j + 2) z +
      (if 1 ≤ i then
        (2 * |(P : ℝ)⁻¹| + 2 * |(Λ : ℝ) / (P : ℝ)|) *
          (F (i - 1)).jetSeminorm (n + 1) (j + 1) z else 0) +
      (if 2 ≤ i then
        (H (i - 2)).jetSeminorm (n + 2) j z + (F (i - 2)).jetSeminorm (n + 2) j z else 0) +
      ((if 1 ≤ i then 2 * |(d : ℝ)⁻¹| * (F (i - 1)).jetSeminorm n (j + 1) z else 0) +
       (if 2 ≤ i then
         (radialVelocityCoeff a c ℓ (i - 2)).jetSeminorm n j z +
         2 * (H (i - 2)).jetSeminorm (n + 1) j z +
         2 * (F (i - 2)).jetSeminorm (n + 1) j z else 0)) +
      (if i = 2 then 2 * |ℓ| else 0) := by
  rw [profileLinearResidualCoeff, sub_eq_add_neg]
  apply jetSeminorm_add_le_of_le
  · apply jetSeminorm_add_le_of_le
    · apply jetSeminorm_add_le_of_le
      · apply jetSeminorm_add_le_of_le
        · exact jetSeminorm_inward_profilePrincipal_le P d Λ _ n j z
        · exact jetSeminorm_ite_le _ n j z (fun _ ↦ jetSeminorm_inward_profileMixed_le P d Λ _ n j z)
      · apply jetSeminorm_ite_le
        intro _
        have hLap (u v : SlowProfile a) :
            profileLaplacian (inwardProfileOperators a P d Λ) (u + v) =
              profileLaplacian (inwardProfileOperators a P d Λ) u +
              profileLaplacian (inwardProfileOperators a P d Λ) v := by
          simp only [profileLaplacian, map_add]
          ac_rfl
        simp only [profilePotential, hLap, inward_profileLaplacian_radialPotentialCoeff,
          zero_add, mul_add]
        exact jetSeminorm_add_le_of_le (jetSeminorm_inward_half_profileLaplacian_le P d Λ _ n j z)
          (jetSeminorm_inward_half_profileLaplacian_le P d Λ _ n j z)
    · rw [jetSeminorm_neg]
      exact jetSeminorm_inward_profileVelocity_le P d Λ c ℓ F H i n j z
  · apply jetSeminorm_ite_le
    intro _
    rw [jetSeminorm_two_mul]
    exact mul_le_mul_of_nonneg_left (jetSeminorm_ell_le ℓ n j z) (by norm_num)

end NLW
