module

public import NLW.Angular.InwardProfileOperators
public import NLW.Angular.RadialResidual

import Mathlib.Tactic.Ring

/-! # Exact radial cancellation in the inward slow-profile equation

The logarithmic coefficient of the radial velocity is the joint zero mode of
the scalar logarithmic coefficient. Its slow derivative gives the scalar
cancellation in the full slow-profile algebra.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

open SlowProfile

noncomputable section

variable {a : ℝ}

/-- Rational algebra homomorphisms commute with extraction of logarithmic coefficients. -/
theorem map_logCoeff {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℚ A] [Algebra ℚ B] (φ : A →ₐ[ℚ] B) (κ : A) (R : ℕ → A) (n : ℕ) :
    φ (logCoeff κ R n) = logCoeff (φ κ) (fun j ↦ φ (R j)) n := by
  have hpow (U : ℕ → A) (l n : ℕ) :
      φ (cauchyPowCoeff U l n) = cauchyPowCoeff (fun j ↦ φ (U j)) l n := by
    induction l generalizing n with
    | zero =>
      by_cases hn : n = 0 <;>
        simp only [cauchyPowCoeff_zero, hn, ite_true, ite_false, map_one, map_zero]
    | succ l ih => simp only [cauchyPowCoeff_succ, map_sum, map_mul, ih]
  simp only [logCoeff, map_sum, map_mul, AlgHom.commutes, hpow]

private def radialSliceAlgHom : ℝ →ₐ[ℚ] RapidSeries where
  toFun r := RapidSeries.constant (r : ℂ)
  map_one' := RapidSeries.ext fun q ↦ by
    rw [RapidSeries.constant_apply, RapidSeries.one_apply, Complex.ofReal_one, one_mul]
  map_zero' := RapidSeries.ext fun q ↦ by
    rw [RapidSeries.constant_apply, RapidSeries.zero_apply, Complex.ofReal_zero, zero_mul]
  map_mul' r s := by
    rw [Complex.ofReal_mul, RapidSeries.constant_mul]
  map_add' r s := RapidSeries.ext fun q ↦ by
    simp only [RapidSeries.constant_apply, RapidSeries.add_apply, Complex.ofReal_add, add_mul]
  commutes' r := RapidSeries.ext fun q ↦ by
    rw [RapidSeries.constant_apply, RapidSeries.algebraMap_apply]
    exact congrArg (· * latticeDelta q) (Complex.ofReal_ratCast r)

/-- The pure radial profile velocity is the joint zero mode of the scalar velocity. -/
theorem inward_radial_profileVelocity_apply (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ) (i : ℕ)
    (z : profileDomain a) (q : WaveLattice) :
    profileVelocity (inwardProfileOperators a P d Λ) 0 0 (radialPotentialCoeff a c ℓ) i z q =
      (radialProfileVelocity c ℓ z.val.1 i : ℂ) * latticeDelta q := by
  simp only [profileVelocity, Pi.zero_apply, map_zero, mul_zero, ite_self, zero_add,
    profilePotential, add_zero, radialProfileVelocity]
  by_cases hi : 2 ≤ i
  · rw [ite_eq_left hi, ite_eq_left hi]
    change (2 * kappaDerivation a (radialPotentialCoeff a c ℓ (i - 2))) z q = _
    rw [two_mul_kappaDerivation_radialPotentialCoeff, radialVelocityCoeff_apply,
      (hasDerivAt_radialProfilePotentialCoeff c ℓ (i - 2) z.val.1).deriv]
    by_cases he : (i - 2) % 2 = 0
    · rw [ite_eq_left he, ite_eq_left he]
      congr 2
      ring
    · simp only [ite_eq_right he, mul_zero]
  · simp only [ite_eq_right hi, SlowProfile.zero_apply, Complex.ofReal_zero, zero_mul]

/-- The inward logarithmic coefficient of the radial potential is the smooth scalar
logarithmic coefficient embedded as a joint zero mode. -/
theorem inward_radial_logCoeff_eq_kappaZeroMode (P d Λ : ℕ) {c : ℕ → ℝ} (hc : c 0 = 1)
    (ℓ : ℝ) (i : ℕ) :
    logCoeff (kappa a)
      (profileVelocity (inwardProfileOperators a P d Λ) 0 0 (radialPotentialCoeff a c ℓ)) i =
      kappaZeroMode (Complex.ofRealCLM ∘ fun k ↦ logCoeff k (radialProfileVelocity c ℓ k) i)
        (Complex.ofRealCLM.contDiff.comp (contDiff_logCoeff_radialProfileVelocity hc ℓ i)) := by
  apply SlowProfile.ext
  intro z q
  rw [← SlowProfile.eval_apply, eval_inward_logCoeff]
  have hv (j : ℕ) :
      SlowProfile.eval z
        (profileVelocity (inwardProfileOperators a P d Λ) 0 0 (radialPotentialCoeff a c ℓ) j) =
        radialSliceAlgHom (radialProfileVelocity c ℓ z.val.1 j) := by
    apply RapidSeries.ext
    intro m
    rw [SlowProfile.eval_apply, inward_radial_profileVelocity_apply]
    exact (RapidSeries.constant_apply _ _).symm
  simp only [hv]
  change logCoeff (radialSliceAlgHom z.val.1)
    (fun j ↦ radialSliceAlgHom (radialProfileVelocity c ℓ z.val.1 j)) i q = _
  rw [← map_logCoeff, kappaZeroMode_apply]
  exact RapidSeries.constant_apply _ _

/-- The normalized radial sequence satisfying the stationary logarithm recurrence
has zero inward profile residual in every degree. -/
theorem inward_radial_profileResidualCoeff_eq_zero (P d Λ : ℕ) {c : ℕ → ℝ} (hc : c 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    (ℓ : ℝ) (i : ℕ) :
    profileResidualCoeff (inwardProfileOperators a P d Λ) (kappa a) (SlowProfile.ell a ℓ)
      i 0 0 (radialPotentialCoeff a c ℓ) = 0 := by
  have hlap (j : ℕ) :
      profileLaplacian (inwardProfileOperators a P d Λ) (radialPotentialCoeff a c ℓ j) = 0 := by
    simp only [profileLaplacian, inwardProfileOperators, Derivation.coeFn_coe,
      radialPotentialCoeff, spatialDerivation₁_kappaZeroMode, spatialDerivation₂_kappaZeroMode,
      map_zero, add_zero]
  have hfast (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) :
      (inwardProfileOperators a P d Λ).fast (kappaZeroMode f hf) = 0 := by
    simp only [inwardProfileOperators, Derivation.coeFn_coe, fastAxialDerivation,
      kappaZeroMode, fastDirectionalDerivation_zeroMode]
  simp only [profileResidualCoeff, profilePrincipal, profileMixed, Pi.zero_apply, map_zero,
    mul_zero, add_zero, ite_self, zero_add, profilePotential, hlap,
    inward_radial_logCoeff_eq_kappaZeroMode P d Λ hc ℓ, hfast]
  apply SlowProfile.ext
  intro z q
  have hd := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z.val.1
    ((contDiff_logCoeff_radialProfileVelocity hc ℓ i).differentiable
      (by simp) z.val.1).hasDerivAt).deriv
  have hs := radialProfile_residual_eq_zero hc hrec ℓ z.val.1 i
  have hsub (u v : SlowProfile a) : (u - v) z q = u z q - v z q := rfl
  have hforcing : (if i = 2 then 2 * SlowProfile.ell a ℓ else 0 : SlowProfile a) z q =
      ((2 * ℓ * (if i = 2 then 1 else 0) : ℝ) : ℂ) * latticeDelta q := by
    by_cases hi : i = 2
    · rw [ite_eq_left hi, ite_eq_left hi, mul_one, two_mul, SlowProfile.add_apply, ell_apply,
        ← add_mul, ← Complex.ofReal_add, ← two_mul]
    · rw [ite_eq_right hi, ite_eq_right hi, mul_zero, Complex.ofReal_zero, zero_mul,
        SlowProfile.zero_apply]
  rw [SlowProfile.add_apply, hsub, hforcing, inward_radial_profileVelocity_apply,
    inwardProfileOperators, Derivation.coeFn_coe, kappaDerivation_kappaZeroMode,
    kappaZeroMode_apply, hd, ← sub_mul, ← add_mul]
  change (((deriv (fun k ↦ logCoeff k (radialProfileVelocity c ℓ k) i) z.val.1 : ℝ) : ℂ) -
    (radialProfileVelocity c ℓ z.val.1 i : ℂ) +
    ((2 * ℓ * (if i = 2 then 1 else 0) : ℝ) : ℂ)) * latticeDelta q = 0
  rw [← Complex.ofReal_sub, ← Complex.ofReal_add, hs, Complex.ofReal_zero, zero_mul]

/-- A single common radial Taylor sequence satisfies the quantitative estimates
and both the scalar and slow-profile residual identities at every order. -/
theorem exists_common_radial_series_with_inward_profile_residual_eq_zero :
    ∃ c : ℕ → ℝ, c 0 = 1 ∧ c 1 = 2 ∧
      (∀ m j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ ℓ k₀ : ℝ, 0 < ℓ → 0 < k₀ →
          ∀ᶠ ε : ℝ in 𝓝[>] 0,
            let L := ε ^ 2 * ℓ
            ∀ α : ℝ, 0 < α → α < 1 / 2 →
              |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
              |Real.log (1 / (α * L)) - 1 / ε| ≤ α →
              ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v →
                (∀ t : ℝ, 0 < t →
                  DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
                    ((1 - (1 + 2 * α) * (v t) ^ 2) / (1 - (v t) ^ 2)) * deriv v t =
                      2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
                (∀ t : ℝ, 0 < t →
                  (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
                ∀ κ ∈ Icc k₀ (8 * radialCut ε),
                  let f := fun k => k * radialRatio α L v (radialXi α L k) -
                    radialTaylorValue c j (L * k)
                  |radialLogDeriv m f κ| ≤ C * (L * κ) ^ (j + 1) ∧
                    |f κ| ≤ C * (L * κ) ^ (j + 1)) ∧
      (∀ (ℓ κ : ℝ) (i : ℕ),
        deriv (fun k => logCoeff k (radialProfileVelocity c ℓ k) i) κ -
          radialProfileVelocity c ℓ κ i + 2 * ℓ * (if i = 2 then 1 else 0) = 0) ∧
      ∀ (a ℓ : ℝ) (P d Λ i : ℕ),
        profileResidualCoeff (inwardProfileOperators a P d Λ) (kappa a) (SlowProfile.ell a ℓ)
          i 0 0 (radialPotentialCoeff a c ℓ) = 0 := by
  obtain ⟨c, hc₀, hc₁, hest, hrec⟩ := exists_common_radial_series_with_log_identity
  exact ⟨c, hc₀, hc₁, hest, radialProfile_residual_eq_zero hc₀ hrec,
    fun a ℓ P d Λ i ↦ inward_radial_profileResidualCoeff_eq_zero (a := a) P d Λ hc₀ hrec ℓ i⟩

end

end NLW
