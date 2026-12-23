module

public import NLW.Angular.InwardProfileOperators
public import NLW.Angular.RealSeries

import Mathlib.Tactic.Abel

/-! # The final nonresonant inward update

Once the current residual vanishes on the resonant labels, division by the
principal symbol gives the correction to the current potential coefficient.
-/

public section

open scoped ComplexConjugate

namespace NLW

open SlowProfile

noncomputable section

section Triangularity

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Through order `i`, the velocity uses only potential coefficients below `i`. -/
theorem profileVelocity_eq_of_agree_below (D : ProfileOperators A) {F' F : ℕ → A}
    (H Gb : ℕ → A) {i j : ℕ} (hj : j ≤ i) (hF : ∀ k < i, F' k = F k) :
    profileVelocity D F' H Gb j = profileVelocity D F H Gb j := by
  unfold profileVelocity
  congr 1
  · split
    · rename_i h
      rw [hF (j - 1) (by omega)]
    · rfl
  · split
    · rename_i h
      rw [profilePotential, profilePotential, hF (j - 2) (by omega)]
    · rfl

/-- Changing the potential at and above order `i` changes the order-`i`
residual only through the principal term. -/
theorem profileResidualCoeff_eq_add_of_agree_below (D : ProfileOperators A) (κ ℓ : A)
    {i : ℕ} {F' F : ℕ → A} (H Gb : ℕ → A) (hF : ∀ k < i, F' k = F k) :
    profileResidualCoeff D κ ℓ i F' H Gb = profileResidualCoeff D κ ℓ i F H Gb +
      (profilePrincipal D (F' i) - profilePrincipal D (F i)) := by
  have hvel : ∀ j ≤ i, profileVelocity D F' H Gb j = profileVelocity D F H Gb j :=
    fun _ hj ↦ profileVelocity_eq_of_agree_below D H Gb hj hF
  have hlog (n : ℕ) (hn : n ≤ i + 1) :
      logCoeff κ (profileVelocity D F' H Gb) n = logCoeff κ (profileVelocity D F H Gb) n :=
    logCoeff_eq_of_agree_below κ (by simp [profileVelocity]) (by simp [profileVelocity])
      (fun j hj ↦ hvel j (by omega))
  have hmixed :
      (if 1 ≤ i then profileMixed D (F' (i - 1)) else 0) =
        (if 1 ≤ i then profileMixed D (F (i - 1)) else 0) := by
    by_cases hi : 1 ≤ i
    · simp only [ite_eq_left hi, hF (i - 1) (by omega)]
    · simp only [ite_eq_right hi]
  have hlap :
      (if 2 ≤ i then
        algebraMap ℚ A (1 / 2 : ℚ) * profileLaplacian D (profilePotential F' H Gb (i - 2))
        else 0) =
      (if 2 ≤ i then
        algebraMap ℚ A (1 / 2 : ℚ) * profileLaplacian D (profilePotential F H Gb (i - 2))
        else 0) := by
    by_cases hi : 2 ≤ i
    · simp only [ite_eq_left hi, profilePotential, hF (i - 2) (by omega)]
    · simp only [ite_eq_right hi]
  simp only [profileResidualCoeff, hmixed, hlap, hlog i (by omega), hlog (i + 1) le_rfl,
    hvel i le_rfl]
  abel

private theorem profilePrincipal_add (D : ProfileOperators A) (u v : A) :
    profilePrincipal D (u + v) = profilePrincipal D u + profilePrincipal D v := by
  simp only [profilePrincipal, map_add, mul_add]
  abel

end Triangularity

variable {a : ℝ} {P d Λ : ℕ}

/-- The correction is the negative residual divided by the inward symbol on each slice. -/
@[expose] def inwardPrincipalCorrection (P d Λ : ℕ) (hP : 0 < P) (hd : 0 < d)
    (r : SlowProfile a) : SlowProfile a :=
  divInwardSymbol P d Λ hP hd (-r)

/-- The coefficient of the correction is the explicit inward quotient. -/
theorem inwardPrincipalCorrection_apply (hP : 0 < P) (hd : 0 < d) (r : SlowProfile a)
    (z : profileDomain a) (q : WaveLattice) :
    inwardPrincipalCorrection P d Λ hP hd r z q =
      -r z q / (latticeInwardSymbol P d Λ q : ℂ) := by
  rw [inwardPrincipalCorrection, divInwardSymbol_apply]
  rfl

/-- The correction is supported on the nonresonant labels. -/
theorem inwardPrincipalCorrection_apply_of_resonant (hP : 0 < P) (hd : 0 < d)
    (r : SlowProfile a) (z : profileDomain a) {q : WaveLattice}
    (hq : latticeInwardSymbol P d Λ q = 0) :
    inwardPrincipalCorrection P d Λ hP hd r z q = 0 :=
  divInwardSymbol_apply_of_resonant P d Λ hP hd (-r) z hq

/-- A conjugate-symmetric residual gives a conjugate-symmetric correction. -/
theorem inwardPrincipalCorrection_conjSymmetric (hP : 0 < P) (hd : 0 < d)
    (r : SlowProfile a) (z : profileDomain a) (hr : LatticeConjSymmetric (r z)) :
    LatticeConjSymmetric (inwardPrincipalCorrection P d Λ hP hd r z) := by
  have hneg : LatticeConjSymmetric (fun q ↦ -r z q) := by
    intro q
    change -r z (-q) = conj (-r z q)
    rw [hr q, map_neg]
  intro q
  rw [inwardPrincipalCorrection_apply, inwardPrincipalCorrection_apply]
  exact hneg.div_inward_symbol P d Λ q

/-- Add the divided correction of the actual flat inward residual to `F i`. -/
@[expose] def inwardPrincipalUpdate (P d Λ : ℕ) (hP : 0 < P) (hd : 0 < d)
    (ℓ : ℝ) (i : ℕ) (F H Gb : ℕ → SlowProfile a) : ℕ → SlowProfile a :=
  Function.update F i (F i + inwardPrincipalCorrection P d Λ hP hd
    (profileResidualCoeff (inwardProfileOperators a P d Λ) (kappa a) (ell a ℓ) i F H Gb))

/-- At order `i`, the update adds the correction of the original order-`i` residual. -/
theorem inwardPrincipalUpdate_self (hP : 0 < P) (hd : 0 < d) (ℓ : ℝ)
    (i : ℕ) (F H Gb : ℕ → SlowProfile a) :
    inwardPrincipalUpdate P d Λ hP hd ℓ i F H Gb i =
      F i + inwardPrincipalCorrection P d Λ hP hd
        (profileResidualCoeff (inwardProfileOperators a P d Λ) (kappa a) (ell a ℓ) i F H Gb) :=
  Function.update_self _ _ _

/-- The update preserves every potential coefficient at a different index. -/
theorem inwardPrincipalUpdate_of_ne (hP : 0 < P) (hd : 0 < d) (ℓ : ℝ)
    {i j : ℕ} (F H Gb : ℕ → SlowProfile a) (hj : j ≠ i) :
    inwardPrincipalUpdate P d Λ hP hd ℓ i F H Gb j = F j :=
  Function.update_of_ne hj _ _

/-- At the updated index only the nonresonant modes can change. -/
theorem inwardPrincipalUpdate_apply_of_resonant (hP : 0 < P) (hd : 0 < d) (ℓ : ℝ)
    (i : ℕ) (F H Gb : ℕ → SlowProfile a) (z : profileDomain a) {q : WaveLattice}
    (hq : latticeInwardSymbol P d Λ q = 0) :
    inwardPrincipalUpdate P d Λ hP hd ℓ i F H Gb i z q = F i z q := by
  rw [inwardPrincipalUpdate_self, SlowProfile.add_apply,
    inwardPrincipalCorrection_apply_of_resonant hP hd _ z hq, add_zero]

/-- The update preserves the velocities through order `i`. -/
theorem profileVelocity_inwardPrincipalUpdate (hP : 0 < P) (hd : 0 < d) (ℓ : ℝ)
    {i j : ℕ} (F H Gb : ℕ → SlowProfile a) (hj : j ≤ i) :
    profileVelocity (inwardProfileOperators a P d Λ)
        (inwardPrincipalUpdate P d Λ hP hd ℓ i F H Gb) H Gb j =
      profileVelocity (inwardProfileOperators a P d Λ) F H Gb j :=
  profileVelocity_eq_of_agree_below _ H Gb hj
    (fun _ hk ↦ inwardPrincipalUpdate_of_ne hP hd ℓ F H Gb hk.ne)

/-- The update preserves every residual coefficient of order below `i`. -/
theorem profileResidualCoeff_inwardPrincipalUpdate_of_lt (hP : 0 < P) (hd : 0 < d)
    (ℓ : ℝ) {i j : ℕ} (F H Gb : ℕ → SlowProfile a) (hj : j < i) :
    profileResidualCoeff (inwardProfileOperators a P d Λ) (kappa a) (ell a ℓ) j
        (inwardPrincipalUpdate P d Λ hP hd ℓ i F H Gb) H Gb =
      profileResidualCoeff (inwardProfileOperators a P d Λ) (kappa a) (ell a ℓ) j F H Gb := by
  rw [profileResidualCoeff_eq_add_of_agree_below _ _ _ H Gb
    (fun _ hk ↦ inwardPrincipalUpdate_of_ne hP hd ℓ F H Gb (hk.trans hj).ne),
    inwardPrincipalUpdate_of_ne hP hd ℓ F H Gb hj.ne, sub_self, add_zero]

/-- If the resonant equations are solved, the divided correction cancels the
full residual at the current order. This applies in particular at every order `i ≥ 2`. -/
theorem profileResidualCoeff_inwardPrincipalUpdate_eq_zero (hP : 0 < P) (hd : 0 < d)
    (ℓ : ℝ) (i : ℕ) (F H Gb : ℕ → SlowProfile a)
    (hres : ∀ (z : profileDomain a) q, latticeInwardSymbol P d Λ q = 0 →
      profileResidualCoeff (inwardProfileOperators a P d Λ) (kappa a) (ell a ℓ)
        i F H Gb z q = 0) :
    profileResidualCoeff (inwardProfileOperators a P d Λ) (kappa a) (ell a ℓ) i
      (inwardPrincipalUpdate P d Λ hP hd ℓ i F H Gb) H Gb = 0 := by
  rw [profileResidualCoeff_eq_add_of_agree_below _ _ _ H Gb
    (fun _ hk ↦ inwardPrincipalUpdate_of_ne hP hd ℓ F H Gb hk.ne),
    inwardPrincipalUpdate_self, profilePrincipal_add,
    inwardPrincipalCorrection, inward_profile_principal_div_of_vanishes P d Λ hP hd _]
  · abel
  · intro z q hq
    change -profileResidualCoeff (inwardProfileOperators a P d Λ) (kappa a) (ell a ℓ)
      i F H Gb z q = 0
    rw [hres z q hq, neg_zero]

/-- At the updated index, a symmetric residual preserves conjugate symmetry of the potential. -/
theorem inwardPrincipalUpdate_conjSymmetric (hP : 0 < P) (hd : 0 < d) (ℓ : ℝ)
    (i : ℕ) (F H Gb : ℕ → SlowProfile a) (z : profileDomain a)
    (hF : LatticeConjSymmetric (F i z))
    (hres : LatticeConjSymmetric
      (profileResidualCoeff (inwardProfileOperators a P d Λ) (kappa a) (ell a ℓ) i F H Gb z)) :
    LatticeConjSymmetric (inwardPrincipalUpdate P d Λ hP hd ℓ i F H Gb i z) := by
  intro q
  rw [inwardPrincipalUpdate_self, SlowProfile.add_apply, SlowProfile.add_apply,
    hF q, inwardPrincipalCorrection_conjSymmetric hP hd _ z hres q, map_add]

end

end NLW
