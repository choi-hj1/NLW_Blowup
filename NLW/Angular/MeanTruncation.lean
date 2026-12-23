module

public import NLW.Angular.ProfileCoefficient
public import NLW.Angular.AngularProjection

import NLW.Angular.CharacterDerivative

/-! # Projected logarithmic truncation of the inward profile

At a fixed slow point the stationary logarithm's next coefficient couples the
current velocity to the incident velocity. The angular projection of its axial
derivative retains only the nonresonant part of that coupling.
-/

public section

namespace NLW

namespace RapidSeries

/-- Keep the wave coefficients selected by a spectral mask. -/
@[expose] noncomputable def mask (f : RapidSeries) (S : WaveLattice → Prop)
    [DecidablePred S] : RapidSeries :=
  ⟨fun m ↦ if S m then f m else 0, by
    have h := f.rapid_coe.mul_multiplier (a := fun m ↦ if S m then 1 else 0)
      (C := 1) (k := 0) (fun m ↦ by
        by_cases hm : S m <;> simp [hm])
    have heq : (fun m ↦ if S m then (1 : ℂ) else 0) * f.coeff =
        (fun m ↦ if S m then f m else 0) := by
      funext m
      change (if S m then (1 : ℂ) else 0) * f m = _
      rw [ite_mul, one_mul, zero_mul]
    rwa [heq] at h⟩

/-- The coefficient of a masked series is the original coefficient on the selected modes. -/
@[simp] theorem mask_apply (f : RapidSeries) (S : WaveLattice → Prop)
    [DecidablePred S] (m : WaveLattice) :
    f.mask S m = if S m then f m else 0 :=
  mk_apply _ _ _

/-- The constant profile with value `c`, supported at the joint zero mode. -/
@[expose] noncomputable def constant (c : ℂ) : RapidSeries :=
  ⟨c • latticeDelta, rapid_lattice_delta.smul c⟩

/-- The coefficient family of a constant profile is a scalar multiple of the delta. -/
@[simp] theorem constant_apply (c : ℂ) (m : WaveLattice) :
    constant c m = c * latticeDelta m :=
  mk_apply _ _ _

/-- Multiplication of constant profiles agrees with multiplication of their values. -/
theorem constant_mul (a b : ℂ) : constant a * constant b = constant (a * b) := by
  apply RapidSeries.ext
  intro m
  rw [mul_apply]
  change latticeConv (a • latticeDelta) (b • latticeDelta) m = (a * b) • latticeDelta m
  rw [lattice_conv_smul_left, lattice_conv_delta_left, Pi.smul_apply, smul_smul]

end RapidSeries

open Classical in
/-- The angularly constant part `h` of the current velocity, including all radial labels. -/
@[expose] noncomputable def profileAngularZero (f : RapidSeries) : RapidSeries :=
  f.mask (fun m ↦ m.1 = 0)

open Classical in
/-- The part `u` of the current velocity on resonances with nonzero angular label. -/
@[expose] noncomputable def profileResonant (P d Λ : ℕ) (f : RapidSeries) : RapidSeries :=
  f.mask (fun m ↦ m.1 ≠ 0 ∧ latticeInwardSymbol P d Λ m = 0)

open Classical in
/-- The remaining part `v` of the current velocity, supported at nonresonant modes
with nonzero angular label. -/
@[expose] noncomputable def profileNonresonant (P d Λ : ℕ) (f : RapidSeries) : RapidSeries :=
  f.mask (fun m ↦ m.1 ≠ 0 ∧ latticeInwardSymbol P d Λ m ≠ 0)

/-- The angular-zero, nonconstant resonant, and nonresonant masks partition the velocity. -/
theorem profile_angular_zero_add_resonant_add_nonresonant (P d Λ : ℕ) (f : RapidSeries) :
    profileAngularZero f + profileResonant P d Λ f + profileNonresonant P d Λ f = f := by
  apply RapidSeries.ext
  intro m
  by_cases hm : m.1 = 0 <;> by_cases hs : latticeInwardSymbol P d Λ m = 0 <;>
    simp [profileAngularZero, profileResonant, profileNonresonant, hm, hs]

/-- Before angular projection, the axial derivative of any stationary logarithmic
coefficient vanishes at the joint constant. -/
@[simp] theorem lattice_axial_derivative_logCoeff_zero (d : ℕ) (κ : RapidSeries)
    (R : ℕ → RapidSeries) (j : ℕ) :
    latticeAxialDerivative d (logCoeff (A := RapidSeries) κ R j) 0 = 0 :=
  lattice_axial_derivative_zero d _

/-- At every zero angular label, the axial derivative of the next logarithmic coefficient
uses only the earlier velocities and the nonresonant part of the current velocity. -/
theorem lattice_axial_derivative_logCoeff_succ_eq_truncate_add_of_fst_eq_zero
    {P d Λ : ℕ} (hP : 0 < P) (hd : 0 < d) (κ : ℝ)
    (R : ℕ → RapidSeries) (hR : R 0 = 0) {i : ℕ} (hi : 2 ≤ i)
    (hqAngular : ∀ m, m.1 = 0 → R 1 m = 0)
    (hqRes : ∀ m, latticeInwardSymbol P d Λ m ≠ 0 → R 1 m = 0)
    {n : WaveLattice} (hn : n.1 = 0) :
    latticeAxialDerivative d (logCoeff (A := RapidSeries) (RapidSeries.constant κ) R (i + 1)) n =
      latticeAxialDerivative d (logCoeff (A := RapidSeries) (RapidSeries.constant κ)
        (truncateProfile i R) (i + 1)) n +
      (κ : ℂ) ^ 2 * latticeAxialDerivative d
        (latticeConv (R 1) (profileNonresonant P d Λ (R i))) n := by
  have hcancel :=
    lattice_axial_derivative_conv_add_eq_of_fst_eq_zero hP hd
      (R 1).rapid_coe (profileAngularZero (R i)).rapid_coe
      (profileResonant P d Λ (R i)).rapid_coe (profileNonresonant P d Λ (R i)).rapid_coe
      hqAngular (fun m hm ↦ by simp [profileAngularZero, hm])
      (fun m hm ↦ by simp [profileResonant, hm]) hqRes
      (fun m hm ↦ by simp [profileResonant, hm]) hn
  have hsplit :
      (profileAngularZero (R i) : WaveLattice → ℂ) +
        (profileResonant P d Λ (R i) : WaveLattice → ℂ) +
        (profileNonresonant P d Λ (R i) : WaveLattice → ℂ) =
      (R i : WaveLattice → ℂ) := by
    funext m
    simpa only [RapidSeries.add_apply, Pi.add_apply] using
      congrArg (fun f : RapidSeries ↦ f m)
        (profile_angular_zero_add_resonant_add_nonresonant P d Λ (R i))
  rw [hsplit] at hcancel
  unfold latticeAxialDerivative at hcancel ⊢
  rw [logCoeff_succ_eq_truncate_add_lattice _ R hR hi n,
    pow_two (RapidSeries.constant (κ : ℂ)), RapidSeries.constant_mul]
  change _ * (_ + latticeConv (((κ : ℂ) * (κ : ℂ)) • latticeDelta)
    (latticeConv (R 1) (R i)) n) = _
  rw [lattice_conv_smul_left, lattice_conv_delta_left, smul_eq_mul, mul_add,
    mul_left_comm (latticeCharDerivativeMultiplier d 0 1 n) _ (latticeConv (R 1) (R i) n),
    hcancel, pow_two]

/-- The projected axial logarithmic source at the radial label `s`, with the
convolution written as a lattice sum and the axial multiplier displayed explicitly. -/
theorem lattice_axial_derivative_logCoeff_succ_apply_zero_angular
    {P d Λ : ℕ} (hP : 0 < P) (hd : 0 < d) (κ : ℝ)
    (R : ℕ → RapidSeries) (hR : R 0 = 0) {i : ℕ} (hi : 2 ≤ i)
    (hqAngular : ∀ m, m.1 = 0 → R 1 m = 0)
    (hqRes : ∀ m, latticeInwardSymbol P d Λ m ≠ 0 → R 1 m = 0)
    (s : ℤ × ℤ) :
    latticeAxialDerivative d (logCoeff (A := RapidSeries) (RapidSeries.constant κ) R (i + 1))
      (0, s) =
      (Complex.I * (↑(-(quadValue s / (d : ℝ))) : ℂ)) *
        (logCoeff (RapidSeries.constant κ) (truncateProfile i R) (i + 1) (0, s) +
          (κ : ℂ) ^ 2 * ∑' m : WaveLattice,
            R 1 m * profileNonresonant P d Λ (R i) ((0, s) - m)) := by
  rw [lattice_axial_derivative_logCoeff_succ_eq_truncate_add_of_fst_eq_zero
    hP hd κ R hR hi hqAngular hqRes (show ((0, s) : WaveLattice).1 = 0 from rfl)]
  simp only [latticeAxialDerivative, latticeCharDerivativeMultiplier, latticeConv,
    Prod.fst_zero, Prod.snd_zero, Int.cast_zero, mul_zero, add_zero, zero_sub, mul_one, mul_add]
  rw [mul_left_comm ((κ : ℂ) ^ 2)]

/-- The torus mean of the axial logarithmic source is the reconstruction of its
zero-angular coefficients, including every radial label. -/
theorem angular_mean_complex_axial_logCoeff_succ_eq_truncate_add
    {P d Λ : ℕ} (hP : 0 < P) (hd : 0 < d) (κ : ℝ)
    (R : ℕ → RapidSeries) (hR : R 0 = 0) {i : ℕ} (hi : 2 ≤ i)
    (hqAngular : ∀ m, m.1 = 0 → R 1 m = 0)
    (hqRes : ∀ m, latticeInwardSymbol P d Λ m ≠ 0 → R 1 m = 0) (x : ℝ) :
    angularMeanComplex (fun θ ↦ latticeDirectionalDeriv 0 1
      (latticeReconstruct d (logCoeff (A := RapidSeries) (RapidSeries.constant κ) R (i + 1)))
      θ x) =
    latticeReconstruct d (fun m ↦ if m.1 = 0 then
      latticeAxialDerivative d (logCoeff (A := RapidSeries) (RapidSeries.constant κ)
        (truncateProfile i R) (i + 1)) m +
      (κ : ℂ) ^ 2 * latticeAxialDerivative d
        (latticeConv (R 1) (profileNonresonant P d Λ (R i))) m
      else 0) 0 x := by
  have hrapid := (logCoeff (RapidSeries.constant κ) R (i + 1)).rapid_coe
  simp only [lattice_axial_deriv_reconstruct hrapid d]
  rw [angular_mean_complex_lattice_reconstruct (hrapid.axial_derivative d) d 0 x]
  congr 1
  funext m
  by_cases hm : m.1 = 0
  · rw [ite_eq_left hm, ite_eq_left hm,
      lattice_axial_derivative_logCoeff_succ_eq_truncate_add_of_fst_eq_zero
        hP hd κ R hR hi hqAngular hqRes hm]
  · rw [ite_eq_right hm, ite_eq_right hm]

end NLW
