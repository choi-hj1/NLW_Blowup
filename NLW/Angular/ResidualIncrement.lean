module

public import NLW.Angular.InwardProfileOperators

import Mathlib.Tactic.Ring

/-! # Increments of the inward profile residual

Changing the penultimate potential coefficient affects the current logarithmic term
only through the product of its velocity increment with the incident velocity.
-/

public section

namespace NLW

section Algebra

variable {A : Type*} [CommRing A] [Algebra ℚ A]

private theorem profilePrincipal_add (D : ProfileOperators A) (u v : A) :
    profilePrincipal D (u + v) = profilePrincipal D u + profilePrincipal D v := by
  simp only [profilePrincipal, map_add]
  ring

private theorem profileVelocity_eq_of_agree_below (D : ProfileOperators A)
    {F F' : ℕ → A} (H Gb : ℕ → A) {i : ℕ} (hF : ∀ j < i, F' j = F j) :
    ∀ j ≤ i, profileVelocity D F' H Gb j = profileVelocity D F H Gb j := by
  intro j hj
  have hfast : (if 1 ≤ j then 2 * D.fast (F' (j - 1)) else 0) =
      (if 1 ≤ j then 2 * D.fast (F (j - 1)) else 0) := by
    split
    · rw [hF (j - 1) (by omega)]
    · rfl
  have hslow : (if 2 ≤ j then 2 * D.slow (profilePotential F' H Gb (j - 2)) else 0) =
      (if 2 ≤ j then 2 * D.slow (profilePotential F H Gb (j - 2)) else 0) := by
    split
    · rw [profilePotential, profilePotential, hF (j - 2) (by omega)]
    · rfl
  exact congrArg₂ (· + ·) hfast hslow

private theorem profile_logCoeff_eq_of_velocity_agree_below (D : ProfileOperators A)
    (κ : A) {F F' : ℕ → A} (H Gb : ℕ → A) {i : ℕ}
    (h : ∀ j < i, profileVelocity D F' H Gb j = profileVelocity D F H Gb j) :
    logCoeff κ (profileVelocity D F' H Gb) i =
      logCoeff κ (profileVelocity D F H Gb) i :=
  logCoeff_eq_of_agree_below κ (by simp [profileVelocity]) (by simp [profileVelocity]) h

/-- At order `i`, profiles that agree below `i` can differ only in their principal term. -/
theorem profileResidualCoeff_sub_of_agree_below (D : ProfileOperators A) (κ ℓ : A)
    {F F' : ℕ → A} (H Gb : ℕ → A) {i : ℕ} (hF : ∀ j < i, F' j = F j) :
    profileResidualCoeff D κ ℓ i F' H Gb - profileResidualCoeff D κ ℓ i F H Gb =
      profilePrincipal D (F' i - F i) := by
  have hvel := profileVelocity_eq_of_agree_below D H Gb hF
  have hlog := profile_logCoeff_eq_of_velocity_agree_below D κ H Gb
    (fun j (hj : j < i) ↦ hvel j hj.le)
  have hlogSucc := profile_logCoeff_eq_of_velocity_agree_below D κ H Gb
    (fun j (hj : j < i + 1) ↦ hvel j (Nat.le_of_lt_succ hj))
  have hmixed : (if 1 ≤ i then profileMixed D (F' (i - 1)) else 0) =
      (if 1 ≤ i then profileMixed D (F (i - 1)) else 0) := by
    split
    · rw [hF (i - 1) (by omega)]
    · rfl
  have hlap : (if 2 ≤ i then
        algebraMap ℚ A (1 / 2 : ℚ) * profileLaplacian D (profilePotential F' H Gb (i - 2)) else 0) =
      (if 2 ≤ i then
        algebraMap ℚ A (1 / 2 : ℚ) * profileLaplacian D (profilePotential F H Gb (i - 2)) else 0) := by
    split
    · rw [profilePotential, profilePotential, hF (i - 2) (by omega)]
    · rfl
  simp only [profileResidualCoeff, hmixed, hlap, hvel i le_rfl, hlog, hlogSucc,
    profilePrincipal, map_sub]
  ring

/-- A change in the principal kernel at index `i - 1` preserves all residuals below `i`. -/
theorem profileResidualCoeff_eq_of_resonant_increment (D : ProfileOperators A) (κ ℓ : A)
    {F F' : ℕ → A} (H Gb : ℕ → A) {i : ℕ} (hi : 2 ≤ i) {V : A}
    (hF : ∀ j < i - 1, F' j = F j) (hV : F' (i - 1) = F (i - 1) + V)
    (hres : profilePrincipal D V = 0) {j : ℕ} (hj : j < i) :
    profileResidualCoeff D κ ℓ j F' H Gb = profileResidualCoeff D κ ℓ j F H Gb := by
  apply sub_eq_zero.mp
  rw [profileResidualCoeff_sub_of_agree_below D κ ℓ H Gb (fun k hk ↦ hF k (by omega))]
  by_cases heq : j = i - 1
  · rw [heq, hV, add_sub_cancel_left, hres]
  · rw [hF j (by omega), sub_self]
    simp only [profilePrincipal, map_zero, add_zero, mul_zero]

/-- The order-`i` residual changes by the principal term of `W`, the mixed
derivative of `V`, the incident coupling, and minus the velocity increment. -/
theorem profileResidualCoeff_eq_add_of_increment (D : ProfileOperators A) (κ ℓ : A)
    {F F' : ℕ → A} (H Gb : ℕ → A) {i : ℕ} (hi : 2 ≤ i) {V W : A}
    (hF : ∀ j < i - 1, F' j = F j) (hV : F' (i - 1) = F (i - 1) + V)
    (hW : F' i = F i + W) :
    profileResidualCoeff D κ ℓ i F' H Gb =
      profileResidualCoeff D κ ℓ i F H Gb +
        (profilePrincipal D W + profileMixed D V +
          D.fast (κ ^ 2 * (2 * D.fast (F 0)) * (2 * D.fast V)) - 2 * D.fast V) := by
  have hi₁ : 1 ≤ i := by omega
  have hF₀ : F' 0 = F 0 := hF 0 (by omega)
  have hF₂ : F' (i - 2) = F (i - 2) := hF _ (by omega)
  have hvel : ∀ j < i, profileVelocity D F' H Gb j = profileVelocity D F H Gb j :=
    fun j hj ↦ profileVelocity_eq_of_agree_below D H Gb hF j (by omega)
  have hvel_i : profileVelocity D F' H Gb i =
      profileVelocity D F H Gb i + 2 * D.fast V := by
    simp only [profileVelocity, ite_eq_left hi, ite_eq_left hi₁, hV,
      profilePotential, hF₂, map_add]
    ring
  have htruncate : truncateProfile i (profileVelocity D F' H Gb) =
      truncateProfile i (profileVelocity D F H Gb) := by
    funext j
    unfold truncateProfile
    split
    · exact hvel j ‹j < i›
    · rfl
  have hlog := profile_logCoeff_eq_of_velocity_agree_below D κ H Gb hvel
  have hlogSucc : logCoeff κ (profileVelocity D F' H Gb) (i + 1) =
      logCoeff κ (profileVelocity D F H Gb) (i + 1) +
        κ ^ 2 * (2 * D.fast (F 0)) * (2 * D.fast V) := by
    rw [profile_logCoeff_succ_eq_truncate_add D κ F' H Gb hi,
      profile_logCoeff_succ_eq_truncate_add D κ F H Gb hi, htruncate, hF₀, hvel_i]
    ring
  simp only [profileResidualCoeff, ite_eq_left hi, ite_eq_left hi₁, hW,
    profilePrincipal_add, hV, profilePotential, hF₂, hlog, hlogSucc, hvel_i,
    profileMixed, map_add]
  ring

end Algebra

open SlowProfile

variable {a : ℝ} {P d Λ : ℕ}

/-- A slow profile supported on resonant modes lies in the kernel of the inward principal operator. -/
theorem inward_profile_principal_eq_zero_of_resonantModes {V : SlowProfile a}
    (hV : resonantModes P d Λ V = V) :
    profilePrincipal (inwardProfileOperators a P d Λ) V = 0 := by
  apply SlowProfile.ext
  intro z q
  rw [inward_profile_principal_apply, SlowProfile.zero_apply]
  by_cases hq : latticeInwardSymbol P d Λ q = 0
  · simp only [hq, Complex.ofReal_zero, zero_mul]
  · have hv := congrArg (fun u : SlowProfile a ↦ u z q) hV
    change resonantModes P d Λ V z q = V z q at hv
    rw [resonantModes_apply, Set.indicator_of_notMem
      (show q ∉ {m : WaveLattice | latticeInwardSymbol P d Λ m = 0} from hq)] at hv
    rw [← hv, mul_zero]

/-- Adding a resonant component at order `i - 1` leaves every earlier inward residual unchanged. -/
theorem inward_profileResidualCoeff_eq_of_resonant_increment (ℓ : ℝ)
    {F F' : ℕ → SlowProfile a} (H Gb : ℕ → SlowProfile a)
    {i : ℕ} (hi : 2 ≤ i) {V : SlowProfile a}
    (hF : ∀ j < i - 1, F' j = F j) (hV : F' (i - 1) = F (i - 1) + V)
    (hres : resonantModes P d Λ V = V) {j : ℕ} (hj : j < i) :
    profileResidualCoeff (inwardProfileOperators a P d Λ) (SlowProfile.kappa a)
        (SlowProfile.ell a ℓ) j F' H Gb =
      profileResidualCoeff (inwardProfileOperators a P d Λ) (SlowProfile.kappa a)
        (SlowProfile.ell a ℓ) j F H Gb :=
  profileResidualCoeff_eq_of_resonant_increment _ _ _ H Gb hi hF hV
    (inward_profile_principal_eq_zero_of_resonantModes hres) hj

/-- For the actual slow Fourier profiles the incident term is
`κ² ∂ₓ(qⁱⁿ · 2∂ₓV)`. The current-order identity holds for every increment `V`. -/
theorem inward_profileResidualCoeff_eq_add_of_increment (ℓ : ℝ)
    {F F' : ℕ → SlowProfile a} (H Gb : ℕ → SlowProfile a)
    {i : ℕ} (hi : 2 ≤ i) {V W : SlowProfile a}
    (hF : ∀ j < i - 1, F' j = F j) (hV : F' (i - 1) = F (i - 1) + V)
    (hW : F' i = F i + W) :
    let D := inwardProfileOperators a P d Λ
    let κ := SlowProfile.kappa a
    profileResidualCoeff D κ (SlowProfile.ell a ℓ) i F' H Gb =
      profileResidualCoeff D κ (SlowProfile.ell a ℓ) i F H Gb +
        (profilePrincipal D W + profileMixed D V +
          κ ^ 2 * D.fast ((2 * D.fast (F 0)) * (2 * D.fast V)) - 2 * D.fast V) := by
  dsimp only
  rw [profileResidualCoeff_eq_add_of_increment _ _ _ H Gb hi hF hV hW, mul_assoc]
  have hk : fastAxialDerivation d (SlowProfile.kappa a) = 0 := by
    rw [fastAxialDerivation, SlowProfile.kappa, fastDirectionalDerivation_zeroMode]
  have hk₂ : fastAxialDerivation d (SlowProfile.kappa a ^ 2) = 0 := by
    rw [pow_two, Derivation.leibniz, hk, smul_zero, add_zero]
  have hmul (u : SlowProfile a) :
      (inwardProfileOperators a P d Λ).fast (SlowProfile.kappa a ^ 2 * u) =
        SlowProfile.kappa a ^ 2 * (inwardProfileOperators a P d Λ).fast u := by
    change fastAxialDerivation d (SlowProfile.kappa a ^ 2 * u) =
      SlowProfile.kappa a ^ 2 * fastAxialDerivation d u
    rw [Derivation.leibniz, hk₂, smul_zero, add_zero, smul_eq_mul]
  rw [hmul]

end NLW
