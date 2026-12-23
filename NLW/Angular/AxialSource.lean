module

public import NLW.Angular.InwardProfileOperators
public import NLW.Angular.MeanOscillation

import Mathlib.Tactic.Ring

/-! # The axial source in the inward induction

The nonzero axial labels of the angular mean use the earlier velocities, the
nonresonant current velocity, and the earlier oscillatory potential. The axial
primitive solves this part of the coefficient equation on the closed slow domain.
-/

public section

namespace NLW

open SlowProfile

noncomputable section

variable {a : ℝ} {P d Λ : ℕ}

private theorem axial_mode_ne_zero {q : WaveLattice} (hq : q ∈ meanOscillationModes) :
    q ≠ 0 :=
  fun h ↦ hq.2 (congrArg Prod.snd h)

/-- Slow differentiation respects equality of a single Fourier coefficient on the slow domain. -/
theorem directionalDerivation_apply_congr {u w : SlowProfile a} (v : ProfilePoint)
    {q : WaveLattice} (h : ∀ z : profileDomain a, u z q = w z q) (z : profileDomain a) :
    directionalDerivation v u z q = directionalDerivation v w z q := by
  rw [directionalDerivation_apply, directionalDerivation_apply]
  congr 1
  apply fderivWithin_congr' _ z.property
  intro y hy
  change u.representative y q = w.representative y q
  rw [u.representative_apply ⟨y, hy⟩ q, w.representative_apply ⟨y, hy⟩ q, h]

/-- A coefficient that vanishes throughout the slow domain still vanishes after slow differentiation. -/
theorem directionalDerivation_apply_eq_zero {u : SlowProfile a} (v : ProfilePoint)
    {q : WaveLattice} (h : ∀ z : profileDomain a, u z q = 0) (z : profileDomain a) :
    directionalDerivation v u z q = 0 := by
  rw [directionalDerivation_apply_congr v (w := 0) (fun y ↦ (h y).trans (zero_apply y q).symm),
    map_zero, zero_apply]

private theorem inward_symbol_eq_zero_on_angular_mean {q : WaveLattice} (hq : q.1 = 0) :
    latticeInwardSymbol P d Λ q = 0 := by
  simp [latticeInwardSymbol, planarNormSq, hq, quadValue]

private theorem two_mul_profile_apply (u : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    (2 * u) z q = 2 * u z q := by
  rw [two_mul, add_apply, two_mul]

private theorem half_mul_profile_apply (u : SlowProfile a) (z : profileDomain a)
    (q : WaveLattice) : (algebraMap ℚ (SlowProfile a) (1 / 2) * u) z q = u z q / 2 := by
  rw [← Algebra.smul_def, rat_smul_apply]
  norm_num [div_eq_mul_inv, mul_comm]

/-- The right side of the mean velocity equation on nonzero axial modes. Here
`R` supplies the earlier velocities, `N` is the nonresonant current velocity,
and `f` is the earlier oscillatory potential. -/
def axialMeanVelocitySource (P d Λ i : ℕ) (R : ℕ → SlowProfile a) (N f : SlowProfile a) :
    SlowProfile a :=
  let D := inwardProfileOperators a P d Λ
  let S := truncateProfile i R
  mask meanOscillationModes
    (D.slow (logCoeff (kappa a) S i) +
      D.fast (logCoeff (kappa a) S (i + 1) + kappa a ^ 2 * R 1 * N) +
      algebraMap ℚ (SlowProfile a) (1 / 2) * profileLaplacian D f)

/-- On the axial sector, the source combines the truncated logarithmic terms,
the incident coupling to the known nonresonant velocity, and the slow Laplacian. -/
theorem axial_mean_velocity_source_apply (i : ℕ) (R : ℕ → SlowProfile a)
    (N f : SlowProfile a) (z : profileDomain a) {q : WaveLattice}
    (hq : q ∈ meanOscillationModes) :
    let D := inwardProfileOperators a P d Λ
    let S := truncateProfile i R
    axialMeanVelocitySource P d Λ i R N f z q =
      D.slow (logCoeff (kappa a) S i) z q +
      D.fast (logCoeff (kappa a) S (i + 1)) z q +
      D.fast (kappa a ^ 2 * R 1 * N) z q + profileLaplacian D f z q / 2 := by
  simp only [axialMeanVelocitySource, mask_apply, Set.indicator_of_mem hq, map_add,
    SlowProfile.add_apply, half_mul_profile_apply, add_assoc]

/-- The axial potential obtained by subtracting twice the earlier slow derivative
and applying the normalized axial inverse. -/
def axialMeanPotential (P d Λ i : ℕ) (R : ℕ → SlowProfile a) (N f : SlowProfile a) :
    SlowProfile a :=
  radialPrimitive d (mask meanOscillationModes
    (axialMeanVelocitySource P d Λ i R N f - 2 * kappaDerivation a f))

/-- Each slice of the bundled axial potential is the existing mean oscillation solver. -/
theorem axial_mean_potential_apply (i : ℕ) (R : ℕ → SlowProfile a) (N f : SlowProfile a)
    (z : profileDomain a) (q : WaveLattice) :
    axialMeanPotential P d Λ i R N f z q =
      meanOscillation d (axialMeanVelocitySource P d Λ i R N f z)
        (kappaDerivation a f z) q := by
  rw [axialMeanPotential, radialPrimitive_apply, meanOscillation, latticeRadialPrimitive,
    latticeRadialPrimitive, mask_apply]
  by_cases hq : q ∈ meanOscillationModes
  · rw [Set.indicator_of_mem hq, mean_oscillation_rhs_apply_of_mem hq]
    change SlowProfile.eval z (_ - _) q / _ = _
    rw [map_sub, RapidSeries.sub_apply, SlowProfile.eval_apply, SlowProfile.eval_apply,
      two_mul_profile_apply]
  · rw [Set.indicator_of_notMem hq, mean_oscillation_rhs_apply_of_notMem hq]

/-- The axial potential is supported on the zero angular, nonzero axial labels. -/
theorem axial_mean_potential_apply_of_notMem (i : ℕ) (R : ℕ → SlowProfile a)
    (N f : SlowProfile a) (z : profileDomain a) {q : WaveLattice}
    (hq : q ∉ meanOscillationModes) : axialMeanPotential P d Λ i R N f z q = 0 := by
  rw [axial_mean_potential_apply, mean_oscillation_apply_of_notMem _ _ _ hq]

/-- The fast velocity from the axial potential and the earlier slow velocity
sum to the prescribed mean velocity at every nonzero axial label. -/
theorem axial_mean_potential_recovers_velocity (hd : 0 < d) (i : ℕ)
    (R : ℕ → SlowProfile a) (N f : SlowProfile a) (z : profileDomain a)
    {q : WaveLattice} (hq : q ∈ meanOscillationModes) :
    (2 * (inwardProfileOperators a P d Λ).fast (axialMeanPotential P d Λ i R N f)) z q +
      (2 * kappaDerivation a f) z q = axialMeanVelocitySource P d Λ i R N f z q := by
  rw [two_mul_profile_apply, two_mul_profile_apply]
  change 2 * SlowProfile.eval z ((inwardProfileOperators a P d Λ).fast _) q + _ = _
  rw [(inward_profile_is_fourier_evaluation P d Λ z).fast_apply, SlowProfile.eval_apply,
    show (axialMeanPotential P d Λ i R N f z : WaveLattice → ℂ) =
      meanOscillation d (axialMeanVelocitySource P d Λ i R N f z) (kappaDerivation a f z) from
      funext (axial_mean_potential_apply i R N f z)]
  exact mean_oscillation_recovers_velocity hd _ _ hq

/-- Agreement of all earlier velocities suffices for equality of the axial source
with the same nonresonant current velocity and earlier oscillatory potential. -/
theorem axial_mean_velocity_source_congr {i : ℕ} (hi : 2 ≤ i)
    {R R' : ℕ → SlowProfile a} (h : ∀ j < i, R j = R' j) (N f : SlowProfile a) :
    axialMeanVelocitySource P d Λ i R N f = axialMeanVelocitySource P d Λ i R' N f := by
  have hs : truncateProfile i R = truncateProfile i R' := by
    funext j
    by_cases hj : j < i
    · simp only [truncateProfile, hj, ite_true, h j hj]
    · simp only [truncateProfile, hj, ite_false]
  simp only [axialMeanVelocitySource, hs, h 1 (by omega)]

private theorem nonresonant_velocity_slice (u : SlowProfile a) (z : profileDomain a) :
    nonresonantModes P d Λ u z = profileNonresonant P d Λ (u z) := by
  apply RapidSeries.ext
  intro q
  by_cases hs : latticeInwardSymbol P d Λ q = 0
  · simp [profileNonresonant, hs]
  · have hm : q.1 ≠ 0 := fun h ↦ hs (inward_symbol_eq_zero_on_angular_mean h)
    simp [profileNonresonant, hs, hm]

private theorem axial_coupling_apply (u N : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    (inwardProfileOperators a P d Λ).fast (kappa a ^ 2 * u * N) z q =
      (z.val.1 : ℂ) ^ 2 * latticeAxialDerivative d (latticeConv (u z) (N z)) q := by
  change SlowProfile.eval z ((inwardProfileOperators a P d Λ).fast _) q = _
  rw [(inward_profile_is_fourier_evaluation P d Λ z).fast_apply,
    map_mul, map_mul, map_pow, eval_inward_kappa, SlowProfile.eval_apply, SlowProfile.eval_apply,
    pow_two (RapidSeries.constant (z.val.1 : ℂ)), RapidSeries.constant_mul, mul_assoc]
  change latticeCharDerivativeMultiplier d 0 1 q *
    latticeConv (((z.val.1 : ℂ) * (z.val.1 : ℂ)) • latticeDelta) (latticeConv (u z) (N z)) q = _
  rw [lattice_conv_smul_left, lattice_conv_delta_left, smul_eq_mul, pow_two,
    mul_left_comm]
  rfl

private theorem slow_apply_profilePotential (F H Gb : ℕ → SlowProfile a) (j : ℕ)
    (z : profileDomain a) {q : WaveLattice}
    (hH : ∀ y : profileDomain a, H j y q = 0) (hGb : ∀ y : profileDomain a, Gb j y q = 0) :
    (inwardProfileOperators a P d Λ).slow (profilePotential F H Gb j) z q =
      kappaDerivation a (F j) z q := by
  simp only [profilePotential, map_add, SlowProfile.add_apply, inwardProfileOperators,
    Derivation.coeFn_coe, kappaDerivation, directionalDerivation_apply_eq_zero _ hH,
    directionalDerivation_apply_eq_zero _ hGb, zero_add]

private theorem laplacian_apply_profilePotential (F H Gb : ℕ → SlowProfile a) (j : ℕ)
    (z : profileDomain a) {q : WaveLattice}
    (hH : ∀ y : profileDomain a, H j y q = 0) (hGb : ∀ y : profileDomain a, Gb j y q = 0) :
    profileLaplacian (inwardProfileOperators a P d Λ) (profilePotential F H Gb j) z q =
      profileLaplacian (inwardProfileOperators a P d Λ) (F j) z q := by
  simp only [profileLaplacian, profilePotential, map_add, SlowProfile.add_apply,
    inwardProfileOperators, Derivation.coeFn_coe, spatialDerivation₁, spatialDerivation₂,
    directionalDerivation_apply_eq_zero _ (fun y ↦ directionalDerivation_apply_eq_zero _ hH y),
    directionalDerivation_apply_eq_zero _ (fun y ↦ directionalDerivation_apply_eq_zero _ hGb y),
    zero_add]

/-- On each nonzero axial label, the actual residual is the known source minus
the current fast velocity and the earlier oscillatory potential's slow velocity.
The current angular-zero velocity and both nonconstant resonant sectors drop
out of the logarithmic coupling. The current joint potential contributes
neither to that source nor to the earlier slow term on this label. -/
theorem inward_axial_residual_eq_source
    (hP : 0 < P) (hd : 0 < d) (ℓ : ℝ) (F H Gb : ℕ → SlowProfile a) {i : ℕ}
    (hi : 2 ≤ i) (z : profileDomain a) {q : WaveLattice} (hq : q ∈ meanOscillationModes)
    (hAngular : ∀ m, m.1 = 0 → F 0 z m = 0)
    (hprincipal : profilePrincipal (inwardProfileOperators a P d Λ) (F 0) = 0)
    (hH : ∀ (y : profileDomain a) m, m ≠ 0 → H (i - 2) y m = 0)
    (hGb : ∀ (y : profileDomain a) m, m ≠ 0 → Gb (i - 2) y m = 0) :
    let D := inwardProfileOperators a P d Λ
    let R := profileVelocity D F H Gb
    profileResidualCoeff D (kappa a) (SlowProfile.ell a ℓ) i F H Gb z q =
      axialMeanVelocitySource P d Λ i R (nonresonantModes P d Λ (R i)) (F (i - 2)) z q -
        (2 * D.fast (F (i - 1))) z q - (2 * kappaDerivation a (F (i - 2))) z q := by
  let D := inwardProfileOperators a P d Λ
  let R := profileVelocity D F H Gb
  let N := nonresonantModes P d Λ (R i)
  change SlowProfile.eval z (profileResidualCoeff D (kappa a) (SlowProfile.ell a ℓ) i F H Gb) q =
    axialMeanVelocitySource P d Λ i R N (F (i - 2)) z q - _ - _
  have hE := inward_profile_is_fourier_evaluation P d Λ z
  rw [hE.residual_apply_of_fst_eq_zero (kappa a) (SlowProfile.ell a ℓ) F H Gb hi hq.1 _
    (eval_inward_ell ℓ z)]
  change D.slow (logCoeff (kappa a) R i) z q + _ + _ - R i z q + _ = _
  rw [← hE.fast_apply, SlowProfile.eval_apply]
  have hfast := inward_axial_logCoeff_succ_apply_of_fst_eq_zero hP hd F H Gb hi z
    hAngular hprincipal hq.1
  change D.fast (logCoeff (kappa a) R (i + 1)) z q = _ at hfast
  rw [hfast]
  have hslow := slow_apply_profilePotential (P := P) (d := d) (Λ := Λ) F H Gb (i - 2) z
    (fun y ↦ hH y q (axial_mode_ne_zero hq)) (fun y ↦ hGb y q (axial_mode_ne_zero hq))
  have hlap := laplacian_apply_profilePotential (P := P) (d := d) (Λ := Λ) F H Gb (i - 2) z
    (fun y ↦ hH y q (axial_mode_ne_zero hq)) (fun y ↦ hGb y q (axial_mode_ne_zero hq))
  have hvel : R i z q = (2 * D.fast (F (i - 1))) z q +
      (2 * kappaDerivation a (F (i - 2))) z q := by
    simp only [R, D, profileVelocity, ite_eq_left hi, ite_eq_left (show 1 ≤ i by omega),
      SlowProfile.add_apply, two_mul_profile_apply, hslow]
  rw [hvel, SlowProfile.eval_apply, hlap,
    inward_profile_logCoeff_eq_truncate P d Λ F H Gb i]
  simp only [axialMeanVelocitySource, mask_apply, Set.indicator_of_mem hq, map_add,
    SlowProfile.add_apply, half_mul_profile_apply, axial_coupling_apply,
    axial_mode_ne_zero hq, and_false, ite_false, add_zero]
  dsimp only [D, R, N]
  rw [nonresonant_velocity_slice]
  ring

/-- The nonresonant part of the current velocity can be computed from the
current potential's nonresonant coefficients and the earlier oscillatory potential. -/
theorem inward_nonresonant_velocity_eq (F H Gb : ℕ → SlowProfile a) {i : ℕ}
    (hi : 2 ≤ i)
    (hH : ∀ (z : profileDomain a) q, q ≠ 0 → H (i - 2) z q = 0)
    (hGb : ∀ (z : profileDomain a) q, q ≠ 0 → Gb (i - 2) z q = 0) :
    let D := inwardProfileOperators a P d Λ
    nonresonantModes P d Λ (profileVelocity D F H Gb i) =
      nonresonantModes P d Λ
        (2 * D.fast (nonresonantModes P d Λ (F (i - 1))) + 2 * kappaDerivation a (F (i - 2))) := by
  dsimp only
  apply SlowProfile.ext
  intro z q
  rw [nonresonantModes_apply, nonresonantModes_apply]
  by_cases hq : latticeInwardSymbol P d Λ q ≠ 0
  · have hm : q.1 ≠ 0 := fun h ↦ hq (inward_symbol_eq_zero_on_angular_mean h)
    have h0 : q ≠ 0 := fun h ↦ hm (congrArg Prod.fst h)
    have hmem : q ∈ {m : WaveLattice | latticeInwardSymbol P d Λ m ≠ 0} := hq
    have hslow := slow_apply_profilePotential (P := P) (d := d) (Λ := Λ) F H Gb (i - 2) z
      (fun y ↦ hH y q h0) (fun y ↦ hGb y q h0)
    change kappaDerivation a (profilePotential F H Gb (i - 2)) z q = _ at hslow
    simp only [Set.indicator_of_mem hmem, profileVelocity, ite_eq_left hi,
      ite_eq_left (show 1 ≤ i by omega), SlowProfile.add_apply, two_mul_profile_apply, hslow,
      inwardProfileOperators, Derivation.coeFn_coe, fastAxialDerivation_apply,
      nonresonantModes_apply]
  · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq]

private theorem profile_velocity_eq_of_earlier
    {F F' H H' : ℕ → SlowProfile a} (Gb : ℕ → SlowProfile a) {i j : ℕ} (hj : j < i)
    (hF : ∀ k < i - 1, F k = F' k) (hH : ∀ k < i - 2, H k = H' k) :
    profileVelocity (inwardProfileOperators a P d Λ) F H Gb j =
      profileVelocity (inwardProfileOperators a P d Λ) F' H' Gb j := by
  unfold profileVelocity
  congr 1
  · by_cases h : 1 ≤ j
    · rw [ite_eq_left h, ite_eq_left h, hF _ (by omega)]
    · rw [ite_eq_right h, ite_eq_right h]
  · by_cases h : 2 ≤ j
    · rw [ite_eq_left h, ite_eq_left h, profilePotential, profilePotential,
        hF _ (by omega), hH _ (by omega)]
    · rw [ite_eq_right h, ite_eq_right h]

/-- The axial source is unchanged by varying the current joint potential and
any resonant coefficients of the current oscillatory potential. Only the
earlier potentials and the current nonresonant coefficients need to agree. -/
theorem inward_axial_source_independent
    (F F' H H' Gb : ℕ → SlowProfile a) {i : ℕ} (hi : 2 ≤ i)
    (hF : ∀ j < i - 1, F j = F' j) (hH : ∀ j < i - 2, H j = H' j)
    (hFnext : nonresonantModes P d Λ (F (i - 1)) = nonresonantModes P d Λ (F' (i - 1)))
    (hjoint : ∀ (z : profileDomain a) q, q ≠ 0 → H (i - 2) z q = 0)
    (hjoint' : ∀ (z : profileDomain a) q, q ≠ 0 → H' (i - 2) z q = 0)
    (hradial : ∀ (z : profileDomain a) q, q ≠ 0 → Gb (i - 2) z q = 0) :
    let D := inwardProfileOperators a P d Λ
    let R := profileVelocity D F H Gb
    let R' := profileVelocity D F' H' Gb
    axialMeanVelocitySource P d Λ i R (nonresonantModes P d Λ (R i)) (F (i - 2)) =
      axialMeanVelocitySource P d Λ i R' (nonresonantModes P d Λ (R' i)) (F' (i - 2)) := by
  dsimp only
  have hf : F (i - 2) = F' (i - 2) := hF _ (by omega)
  have hn : nonresonantModes P d Λ (profileVelocity (inwardProfileOperators a P d Λ) F H Gb i) =
      nonresonantModes P d Λ (profileVelocity (inwardProfileOperators a P d Λ) F' H' Gb i) := by
    rw [inward_nonresonant_velocity_eq F H Gb hi hjoint hradial,
      inward_nonresonant_velocity_eq F' H' Gb hi hjoint' hradial, hf, hFnext]
  rw [← hf, ← hn]
  exact axial_mean_velocity_source_congr hi
    (fun _ hj ↦ profile_velocity_eq_of_earlier Gb hj hF hH) _ _

/-- Replacing the axial sector at order `i - 1` by its normalized potential
cancels the full order-`i` residual at every nonzero axial label of the angular mean. -/
theorem inward_axial_residual_update_eq_zero
    (hP : 0 < P) (hd : 0 < d) (ℓ : ℝ) (F H Gb : ℕ → SlowProfile a) {i : ℕ}
    (hi : 2 ≤ i) (z : profileDomain a) {q : WaveLattice} (hq : q ∈ meanOscillationModes)
    (hAngular : ∀ m, m.1 = 0 → F 0 z m = 0)
    (hprincipal : profilePrincipal (inwardProfileOperators a P d Λ) (F 0) = 0)
    (hH : ∀ (y : profileDomain a) m, m ≠ 0 → H (i - 2) y m = 0)
    (hGb : ∀ (y : profileDomain a) m, m ≠ 0 → Gb (i - 2) y m = 0) :
    let D := inwardProfileOperators a P d Λ
    let R := profileVelocity D F H Gb
    let N := nonresonantModes P d Λ (R i)
    let A := axialMeanPotential P d Λ i R N (F (i - 2))
    let F' := Function.update F (i - 1) (mask meanOscillationModesᶜ (F (i - 1)) + A)
    profileResidualCoeff D (kappa a) (SlowProfile.ell a ℓ) i F' H Gb z q = 0 := by
  let D := inwardProfileOperators a P d Λ
  let R := profileVelocity D F H Gb
  let N := nonresonantModes P d Λ (R i)
  let A := axialMeanPotential P d Λ i R N (F (i - 2))
  let F' := Function.update F (i - 1) (mask meanOscillationModesᶜ (F (i - 1)) + A)
  change profileResidualCoeff D (kappa a) (SlowProfile.ell a ℓ) i F' H Gb z q = 0
  have hearly (j : ℕ) (hj : j < i - 1) : F' j = F j :=
    Function.update_of_ne (ne_of_lt hj) _ _
  have h0 := hearly 0 (by omega)
  have hf := hearly (i - 2) (by omega)
  have hnext : F' (i - 1) = mask meanOscillationModesᶜ (F (i - 1)) + A :=
    Function.update_self _ _ _
  have hn : nonresonantModes P d Λ (F' (i - 1)) = nonresonantModes P d Λ (F (i - 1)) := by
    rw [hnext]
    apply SlowProfile.ext
    intro y m
    rw [nonresonantModes_apply, nonresonantModes_apply]
    by_cases hm : m ∈ {l : WaveLattice | latticeInwardSymbol P d Λ l ≠ 0}
    · have hnot : m ∉ meanOscillationModes := fun h ↦ hm (inward_symbol_eq_zero_on_angular_mean h.1)
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, SlowProfile.add_apply, mask_apply,
        Set.indicator_of_mem (show m ∈ meanOscillationModesᶜ from hnot),
        show A y m = 0 from axial_mean_potential_apply_of_notMem i R N (F (i - 2)) y hnot,
        add_zero]
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm]
  have hs := inward_axial_source_independent F' F H H Gb hi hearly (fun _ _ ↦ rfl) hn hH hH hGb
  have hr := inward_axial_residual_eq_source hP hd ℓ F' H Gb hi z hq
    (by rw [h0]; exact hAngular) (by rw [h0]; exact hprincipal) hH hGb
  dsimp only at hs hr
  rw [hr, hs, hf]
  have ha : D.fast (F' (i - 1)) z q = D.fast A z q := by
    change SlowProfile.eval z ((inwardProfileOperators a P d Λ).fast (F' (i - 1))) q =
      SlowProfile.eval z ((inwardProfileOperators a P d Λ).fast A) q
    rw [(inward_profile_is_fourier_evaluation P d Λ z).fast_apply,
      (inward_profile_is_fourier_evaluation P d Λ z).fast_apply]
    change latticeCharDerivativeMultiplier d 0 1 q * F' (i - 1) z q =
      latticeCharDerivativeMultiplier d 0 1 q * A z q
    simp only [hnext, SlowProfile.add_apply, mask_apply,
      Set.indicator_of_notMem (fun h : q ∈ meanOscillationModesᶜ ↦ h hq), zero_add]
  have hv := axial_mean_potential_recovers_velocity (P := P) (Λ := Λ) hd i R N (F (i - 2)) z hq
  change axialMeanVelocitySource P d Λ i R N (F (i - 2)) z q -
    (2 * D.fast (F' (i - 1))) z q - (2 * kappaDerivation a (F (i - 2))) z q = 0
  rw [← hv, two_mul_profile_apply (D.fast (F' (i - 1))), two_mul_profile_apply (D.fast A), ha]
  ring

end

end NLW
