module

public import NLW.Angular.AxialSource
public import NLW.Angular.JointSource
public import NLW.Angular.PrincipalSuccessor
public import NLW.Angular.TransportNormalization
import NLW.Angular.ResidualIncrement
import NLW.Angular.ResonantMean
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Completion of an inward recursion step

After the mean equations, the remaining resonant velocity has an explicit
normalized transport equation with the known residual as its source. Its
radial primitive leaves the angular mean and earlier orders unchanged.
The principal correction then cancels the residual on the full lattice.
-/

public section

namespace NLW

open SlowProfile

noncomputable section

variable {a : ℝ} {P d Λ : ℕ}

private theorem damping_pos (hΛ : 0 < Λ) {q : WaveLattice} (hq : q.1 ≠ 0) :
    0 < planarNormSq (latticeVelocity Λ q.1) :=
  lt_of_lt_of_le (by positivity) (le_planar_norm_sq_lattice_velocity Λ hq)

private theorem radial_value_ne_zero (hP : 0 < P) (hΛ : 0 < Λ)
    {q : WaveLattice} (hq : q.1 ≠ 0) (hr : latticeInwardSymbol P d Λ q = 0) :
    quadValue q.2 ≠ 0 := by
  intro hzero
  have h := radial_temporal_ratio_eq_planar_norm_sq_lattice_velocity hP hq hr
  rw [hzero, zero_div, zero_div] at h
  exact (damping_pos hΛ hq).ne' h.symm

private theorem two_fast_radial_primitive_of_resonant (hP : 0 < P) (hd : 0 < d)
    (hΛ : 0 < Λ) (U : SlowProfile a)
    (hUmean : ∀ (z : profileDomain a) q, q.1 = 0 → U z q = 0)
    (hUres : ∀ (z : profileDomain a) q, latticeInwardSymbol P d Λ q ≠ 0 → U z q = 0) :
    2 * (inwardProfileOperators a P d Λ).fast (radialPrimitive d U) = U := by
  rw [inward_profile_two_fast_radial_primitive P Λ hd]
  apply SlowProfile.ext
  intro z q
  rw [mask_apply]
  by_cases hr : quadValue q.2 = 0
  · rw [Set.indicator_of_notMem (show q ∉ {m : WaveLattice | quadValue m.2 ≠ 0} from
      fun h ↦ h hr)]
    by_cases hm : q.1 = 0
    · exact (hUmean z q hm).symm
    · exact (hUres z q (fun h ↦ radial_value_ne_zero hP hΛ hm h hr)).symm
  · exact Set.indicator_of_mem (show q ∈ {m : WaveLattice | quadValue m.2 ≠ 0} from hr) _

private theorem resonantModes_radialPrimitive (U : SlowProfile a)
    (hUres : ∀ (z : profileDomain a) q, latticeInwardSymbol P d Λ q ≠ 0 → U z q = 0) :
    resonantModes P d Λ (radialPrimitive d U) = radialPrimitive d U := by
  apply SlowProfile.ext
  intro z q
  rw [resonantModes_apply]
  by_cases hq : latticeInwardSymbol P d Λ q = 0
  · exact Set.indicator_of_mem
      (show q ∈ {m : WaveLattice | latticeInwardSymbol P d Λ m = 0} from hq) _
  · rw [Set.indicator_of_notMem
      (show q ∉ {m : WaveLattice | latticeInwardSymbol P d Λ m = 0} from hq),
      radialPrimitive_apply, latticeRadialPrimitive, hUres z q hq, zero_div]

private theorem fast_apply_of_principal_eq_zero {u : SlowProfile a}
    (hu : profilePrincipal (inwardProfileOperators a P d Λ) u = 0)
    (z : profileDomain a) {q : WaveLattice} (hq : latticeInwardSymbol P d Λ q ≠ 0) :
    (2 * fastAxialDerivation d u) z q = 0 := by
  have h := congrArg (fun w : SlowProfile a ↦ w z q) hu
  change profilePrincipal (inwardProfileOperators a P d Λ) u z q = (0 : SlowProfile a) z q at h
  rw [inward_profile_principal_apply, SlowProfile.zero_apply] at h
  have hz := (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hq)
  simp only [two_mul, SlowProfile.add_apply, fastAxialDerivation_apply, hz, mul_zero, add_zero]

private theorem profileMixed_apply_eq_zero_of_mode_vanishes (V : SlowProfile a)
    (q : WaveLattice) (hV : ∀ z : profileDomain a, V z q = 0) (z : profileDomain a) :
    profileMixed (inwardProfileOperators a P d Λ) V z q = 0 := by
  simp only [profileMixed, inwardProfileOperators, Derivation.coeFn_coe,
    two_mul, SlowProfile.add_apply, fastTemporalDerivation_apply, fastSpatialDerivation₁_apply,
    fastSpatialDerivation₂_apply, kappaDerivation, spatialDerivation₁, spatialDerivation₂,
    V.directionalDerivation_apply_eq_zero _ q hV z, mul_zero, add_zero]

private theorem kappa_sq_mul_apply (u : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    (kappa a ^ 2 * u) z q = (z.val.1 : ℂ) ^ 2 * u z q := by
  rw [pow_two, mul_assoc]
  simp only [kappa, zeroMode_mul_apply, Function.comp_apply, Complex.ofRealCLM_apply]
  ring

/-- The angular mean of the differentiated interaction of two nonzero
angular resonant velocities vanishes, including at the joint label. -/
theorem fastAxialDerivation_mul_apply_eq_zero_of_resonant_of_fst_eq_zero
    (hP : 0 < P) (hd : 0 < d) (u v : SlowProfile a) (z : profileDomain a)
    (huMean : ∀ m, m.1 = 0 → u z m = 0) (hvMean : ∀ m, m.1 = 0 → v z m = 0)
    (huRes : ∀ m, latticeInwardSymbol P d Λ m ≠ 0 → u z m = 0)
    (hvRes : ∀ m, latticeInwardSymbol P d Λ m ≠ 0 → v z m = 0)
    {q : WaveLattice} (hq : q.1 = 0) :
    fastAxialDerivation d (u * v) z q = 0 := by
  rw [fastAxialDerivation_apply]
  by_cases hr : q.2 = 0
  · simp [hr, quadValue]
  · rw [SlowProfile.mul_apply,
      lattice_conv_eq_zero_of_resonant_support_of_fst_eq_zero hP hd
        huMean hvMean huRes hvRes hq hr, mul_zero]

/-- Insert the normalized radial primitive of the newly solved velocity at order `i - 1`. -/
@[expose] def inwardResonantPotentialUpdate (d i : ℕ) (F : ℕ → SlowProfile a)
    (U : SlowProfile a) : ℕ → SlowProfile a :=
  Function.update F (i - 1) (F (i - 1) + radialPrimitive d U)

/-- The primitive update adds only the linear and incident-coupling terms in
the new velocity to the order-`i` residual. -/
theorem inward_residual_resonantPotentialUpdate_apply (hP : 0 < P) (hd : 0 < d)
    (hΛ : 0 < Λ) (ℓ : ℝ) (F H Gb : ℕ → SlowProfile a) {i : ℕ} (hi : 2 ≤ i)
    (U : SlowProfile a)
    (hUmean : ∀ (z : profileDomain a) q, q.1 = 0 → U z q = 0)
    (hUres : ∀ (z : profileDomain a) q, latticeInwardSymbol P d Λ q ≠ 0 → U z q = 0)
    (z : profileDomain a) (q : WaveLattice) :
    let D := inwardProfileOperators a P d Λ
    let qIn := 2 * fastAxialDerivation d (F 0)
    profileResidualCoeff D (kappa a) (ell a ℓ) i (inwardResonantPotentialUpdate d i F U) H Gb z q =
      profileResidualCoeff D (kappa a) (ell a ℓ) i F H Gb z q +
        profileMixed D (radialPrimitive d U) z q - U z q +
        (z.val.1 : ℂ) ^ 2 * fastAxialDerivation d (qIn * U) z q := by
  dsimp only
  have hstep := inward_profileResidualCoeff_eq_add_of_increment (P := P) (d := d) (Λ := Λ)
    ℓ (F := F) (F' := inwardResonantPotentialUpdate d i F U) H Gb hi
    (V := radialPrimitive d U) (W := 0)
    (fun j hj ↦ Function.update_of_ne (ne_of_lt hj) _ _)
    (Function.update_self _ _ _)
    (by rw [inwardResonantPotentialUpdate, Function.update_of_ne (by omega : i ≠ i - 1), add_zero])
  dsimp only at hstep
  rw [hstep, two_fast_radial_primitive_of_resonant hP hd hΛ U hUmean hUres]
  have hsub (u v : SlowProfile a) : (u - v) z q = u z q - v z q := by
    change SlowProfile.eval z (u - v) q = _
    rw [map_sub, RapidSeries.sub_apply, SlowProfile.eval_apply, SlowProfile.eval_apply]
  simp only [profilePrincipal, map_zero, add_zero, mul_zero, zero_add, SlowProfile.add_apply,
    hsub, kappa_sq_mul_apply]
  change _ + (_ + (z.val.1 : ℂ) ^ 2 *
    fastAxialDerivation d ((2 * fastAxialDerivation d (F 0)) * U) z q - _) = _
  ring

/-- The radial primitive lies in the principal kernel, so its insertion preserves
the residual at all earlier indices. -/
theorem inward_residual_resonantPotentialUpdate_of_lt (ℓ : ℝ)
    (F H Gb : ℕ → SlowProfile a) {i j : ℕ} (hi : 2 ≤ i) (hj : j < i)
    (U : SlowProfile a)
    (hUres : ∀ (z : profileDomain a) q, latticeInwardSymbol P d Λ q ≠ 0 → U z q = 0) :
    let D := inwardProfileOperators a P d Λ
    profileResidualCoeff D (kappa a) (ell a ℓ) j (inwardResonantPotentialUpdate d i F U) H Gb =
      profileResidualCoeff D (kappa a) (ell a ℓ) j F H Gb :=
  inward_profileResidualCoeff_eq_of_resonant_increment ℓ H Gb hi
    (fun _ hk ↦ Function.update_of_ne (ne_of_lt hk) _ _)
    (Function.update_self _ _ _) (resonantModes_radialPrimitive U hUres) hj

/-- Inserting a nonzero angular resonant velocity preserves the full angular mean
of the current residual. The support of the incident profile and the resonance
identity give the required cancellation of the interaction. -/
theorem inward_residual_resonantPotentialUpdate_mean (hP : 0 < P) (hd : 0 < d)
    (hΛ : 0 < Λ) (ℓ : ℝ) (F H Gb : ℕ → SlowProfile a) {i : ℕ} (hi : 2 ≤ i)
    (U : SlowProfile a)
    (hUmean : ∀ (z : profileDomain a) q, q.1 = 0 → U z q = 0)
    (hUres : ∀ (z : profileDomain a) q, latticeInwardSymbol P d Λ q ≠ 0 → U z q = 0)
    (hIncidentMean : ∀ (z : profileDomain a) q, q.1 = 0 → F 0 z q = 0)
    (hIncidentRes : profilePrincipal (inwardProfileOperators a P d Λ) (F 0) = 0)
    (z : profileDomain a) {q : WaveLattice} (hq : q.1 = 0) :
    let D := inwardProfileOperators a P d Λ
    profileResidualCoeff D (kappa a) (ell a ℓ) i (inwardResonantPotentialUpdate d i F U) H Gb z q =
      profileResidualCoeff D (kappa a) (ell a ℓ) i F H Gb z q := by
  dsimp only
  rw [inward_residual_resonantPotentialUpdate_apply hP hd hΛ ℓ F H Gb hi U hUmean hUres]
  have hprim (y : profileDomain a) : radialPrimitive d U y q = 0 := by
    rw [radialPrimitive_apply, latticeRadialPrimitive, hUmean y q hq, zero_div]
  have hmean (m : WaveLattice) (hm : m.1 = 0) : (2 * fastAxialDerivation d (F 0)) z m = 0 := by
    simp only [two_mul, SlowProfile.add_apply, fastAxialDerivation_apply,
      hIncidentMean z m hm, mul_zero, add_zero]
  rw [profileMixed_apply_eq_zero_of_mode_vanishes _ q hprim z, hUmean z q hq,
    fastAxialDerivation_mul_apply_eq_zero_of_resonant_of_fst_eq_zero hP hd _ _ z hmean
      (fun m ↦ hUmean z m) (fun _ hm ↦ fast_apply_of_principal_eq_zero hIncidentRes z hm)
      (fun m ↦ hUres z m) hq, mul_zero, add_zero, sub_zero, add_zero]

/-- A velocity satisfying the normalized characteristic equation cancels the
order-`i` residual on its nonzero angular resonances. The source is the known
residual multiplied by the damping, with all mean corrections already included. -/
theorem inward_residual_resonantPotentialUpdate_of_transport (hP : 0 < P) (hd : 0 < d)
    (hΛ : 0 < Λ) (ℓ : ℝ) (F H Gb : ℕ → SlowProfile a) {i : ℕ} (hi : 2 ≤ i)
    (U : SlowProfile a)
    (hUmean : ∀ (z : profileDomain a) q, q.1 = 0 → U z q = 0)
    (hUres : ∀ (z : profileDomain a) q, latticeInwardSymbol P d Λ q ≠ 0 → U z q = 0)
    (z : profileDomain a) {q : WaveLattice} (hq : q.1 ≠ 0)
    (hr : latticeInwardSymbol P d Λ q = 0)
    (htransport :
      let b : ℂ := (planarNormSq (latticeVelocity Λ q.1) : ℂ)
      let qIn := 2 * fastAxialDerivation d (F 0)
      directionalDerivation (1, latticeVelocity Λ q.1) U z q + b * U z q -
          b * (z.val.1 : ℂ) ^ 2 * fastAxialDerivation d (qIn * U) z q =
        b * profileResidualCoeff (inwardProfileOperators a P d Λ) (kappa a) (ell a ℓ)
          i F H Gb z q) :
    profileResidualCoeff (inwardProfileOperators a P d Λ) (kappa a) (ell a ℓ)
      i (inwardResonantPotentialUpdate d i F U) H Gb z q = 0 := by
  have hnorm := inward_profile_transport_normalization hP (radialPrimitive d U)
    (2 * fastAxialDerivation d (F 0)) z hq hr
  dsimp only at hnorm htransport
  have hU : 2 * fastAxialDerivation d (radialPrimitive d U) = U :=
    two_fast_radial_primitive_of_resonant hP hd hΛ U hUmean hUres
  rw [hU, htransport] at hnorm
  rw [inward_residual_resonantPotentialUpdate_apply hP hd hΛ ℓ F H Gb hi U hUmean hUres]
  have hb := Complex.ofReal_ne_zero.mpr (damping_pos hΛ hq).ne'
  apply (mul_eq_zero.mp ?_).resolve_left hb
  calc
    _ = (planarNormSq (latticeVelocity Λ q.1) : ℂ) *
          profileResidualCoeff (inwardProfileOperators a P d Λ) (kappa a) (ell a ℓ) i F H Gb z q -
        (-(planarNormSq (latticeVelocity Λ q.1) : ℂ)) *
          (profileMixed (inwardProfileOperators a P d Λ) (radialPrimitive d U) z q - U z q +
            (z.val.1 : ℂ) ^ 2 * fastAxialDerivation d ((2 * fastAxialDerivation d (F 0)) * U) z q) := by
      ring
    _ = 0 := sub_eq_zero.mpr hnorm.symm


/-- The successor first inserts the resonant primitive and then divides the
resulting residual by the principal symbol on the nonresonant labels. -/
@[expose] def inwardResonantSuccessor (P d Λ : ℕ) (hP : 0 < P) (hd : 0 < d)
    (ℓ : ℝ) (i : ℕ) (F H Gb : ℕ → SlowProfile a) (U : SlowProfile a) : ℕ → SlowProfile a :=
  inwardPrincipalUpdate P d Λ hP hd ℓ i (inwardResonantPotentialUpdate d i F U) H Gb

/-- The two insertions affect only the potentials at indices `i - 1` and `i`. -/
theorem inwardResonantSuccessor_of_ne (hP : 0 < P) (hd : 0 < d) (ℓ : ℝ)
    (F H Gb : ℕ → SlowProfile a) (U : SlowProfile a) {i j : ℕ}
    (hj : j ≠ i) (hj' : j ≠ i - 1) :
    inwardResonantSuccessor P d Λ hP hd ℓ i F H Gb U j = F j := by
  rw [inwardResonantSuccessor, inwardPrincipalUpdate_of_ne hP hd ℓ _ H Gb hj,
    inwardResonantPotentialUpdate, Function.update_of_ne hj']

/-- Both insertions preserve the velocities at every order below `i`. -/
theorem profileVelocity_inwardResonantSuccessor_of_lt (hP : 0 < P) (hd : 0 < d)
    (ℓ : ℝ) (F H Gb : ℕ → SlowProfile a) (U : SlowProfile a) {i j : ℕ} (hj : j < i) :
    let D := inwardProfileOperators a P d Λ
    profileVelocity D (inwardResonantSuccessor P d Λ hP hd ℓ i F H Gb U) H Gb j =
      profileVelocity D F H Gb j := by
  dsimp only
  apply profileVelocity_eq_of_agree_below _ H Gb (i := i - 1) (by omega)
  intro k hk
  exact inwardResonantSuccessor_of_ne hP hd ℓ F H Gb U (by omega) hk.ne

/-- The successor after mean correction cancels the full order-`i` residual
and preserves all lower residuals if the supplied velocity solves the
normalized transport equation. -/
theorem inward_resonant_successor (hP : 0 < P) (hd : 0 < d) (hΛ : 0 < Λ)
    (ℓ : ℝ) (F H Gb : ℕ → SlowProfile a) {i : ℕ} (hi : 2 ≤ i) (U : SlowProfile a)
    (hUmean : ∀ (z : profileDomain a) q, q.1 = 0 → U z q = 0)
    (hUres : ∀ (z : profileDomain a) q, latticeInwardSymbol P d Λ q ≠ 0 → U z q = 0)
    (hIncidentMean : ∀ (z : profileDomain a) q, q.1 = 0 → F 0 z q = 0)
    (hIncidentRes : profilePrincipal (inwardProfileOperators a P d Λ) (F 0) = 0)
    (hMean : ∀ (z : profileDomain a) q, q.1 = 0 →
      profileResidualCoeff (inwardProfileOperators a P d Λ) (kappa a) (ell a ℓ) i F H Gb z q = 0)
    (htransport : ∀ (z : profileDomain a) q, q.1 ≠ 0 → latticeInwardSymbol P d Λ q = 0 →
      let b : ℂ := (planarNormSq (latticeVelocity Λ q.1) : ℂ)
      let qIn := 2 * fastAxialDerivation d (F 0)
      directionalDerivation (1, latticeVelocity Λ q.1) U z q + b * U z q -
          b * (z.val.1 : ℂ) ^ 2 * fastAxialDerivation d (qIn * U) z q =
        b * profileResidualCoeff (inwardProfileOperators a P d Λ) (kappa a) (ell a ℓ)
          i F H Gb z q) :
    let D := inwardProfileOperators a P d Λ
    let F' := inwardResonantSuccessor P d Λ hP hd ℓ i F H Gb U
    profileResidualCoeff D (kappa a) (ell a ℓ) i F' H Gb = 0 ∧
      ∀ j < i, profileResidualCoeff D (kappa a) (ell a ℓ) j F' H Gb =
        profileResidualCoeff D (kappa a) (ell a ℓ) j F H Gb := by
  dsimp only
  unfold inwardResonantSuccessor
  constructor
  · apply profileResidualCoeff_inwardPrincipalUpdate_eq_zero
    intro z q hr
    by_cases hq : q.1 = 0
    · rw [inward_residual_resonantPotentialUpdate_mean hP hd hΛ ℓ F H Gb hi U hUmean hUres
          hIncidentMean hIncidentRes z hq]
      exact hMean z q hq
    · exact inward_residual_resonantPotentialUpdate_of_transport hP hd hΛ ℓ F H Gb hi
        U hUmean hUres z hq hr (htransport z q hq hr)
  · intro j hj
    rw [profileResidualCoeff_inwardPrincipalUpdate_of_lt hP hd ℓ _ H Gb hj]
    exact inward_residual_resonantPotentialUpdate_of_lt ℓ F H Gb hi hj U hUres

/-- Replace the nonzero axial coefficients at order `i - 1` by their explicit
mean potential, retaining the other coefficients of that order. -/
@[expose] def inwardAxialPotentialUpdate (P d Λ i : ℕ) (F H Gb : ℕ → SlowProfile a) :
    ℕ → SlowProfile a :=
  let R := profileVelocity (inwardProfileOperators a P d Λ) F H Gb
  let N := nonresonantModes P d Λ (R i)
  Function.update F (i - 1) (mask meanOscillationModesᶜ (F (i - 1)) +
    axialMeanPotential P d Λ i R N (F (i - 2)))

private theorem inwardAxialPotentialUpdate_of_lt (F H Gb : ℕ → SlowProfile a)
    {i j : ℕ} (hj : j < i - 1) :
    inwardAxialPotentialUpdate P d Λ i F H Gb j = F j :=
  Function.update_of_ne (ne_of_lt hj) _ _

private theorem inwardAxialPotentialUpdate_eq_add (F H Gb : ℕ → SlowProfile a) (i : ℕ) :
    inwardAxialPotentialUpdate P d Λ i F H Gb (i - 1) = F (i - 1) +
      (axialMeanPotential P d Λ i (profileVelocity (inwardProfileOperators a P d Λ) F H Gb)
        (nonresonantModes P d Λ (profileVelocity (inwardProfileOperators a P d Λ) F H Gb i))
        (F (i - 2)) - mask meanOscillationModes (F (i - 1))) := by
  unfold inwardAxialPotentialUpdate
  rw [Function.update_self]
  have he : mask meanOscillationModesᶜ (F (i - 1)) + mask meanOscillationModes (F (i - 1)) =
      F (i - 1) := by
    apply SlowProfile.ext
    intro z q
    by_cases hq : q ∈ meanOscillationModes
    · simp only [SlowProfile.add_apply, mask_apply, Set.indicator_of_mem hq,
        Set.indicator_of_notMem (show q ∉ meanOscillationModesᶜ from fun h ↦ h hq), zero_add]
    · simp only [SlowProfile.add_apply, mask_apply, Set.indicator_of_notMem hq,
        Set.indicator_of_mem (show q ∈ meanOscillationModesᶜ from hq), add_zero]
  rw [← add_sub_assoc]
  apply eq_sub_of_add_eq
  rw [add_right_comm, he]

private theorem inwardAxialPotentialUpdate_preserves (ℓ : ℝ) (F H Gb : ℕ → SlowProfile a)
    {i j : ℕ} (hi : 2 ≤ i) (hj : j < i) :
    profileResidualCoeff (inwardProfileOperators a P d Λ) (kappa a) (ell a ℓ) j
        (inwardAxialPotentialUpdate P d Λ i F H Gb) H Gb =
      profileResidualCoeff (inwardProfileOperators a P d Λ) (kappa a) (ell a ℓ) j F H Gb := by
  apply inward_profileResidualCoeff_eq_of_resonant_increment ℓ H Gb hi
    (fun _ hk ↦ inwardAxialPotentialUpdate_of_lt F H Gb hk)
    (inwardAxialPotentialUpdate_eq_add F H Gb i) _ hj
  apply SlowProfile.ext
  intro z q
  rw [resonantModes_apply]
  by_cases hr : latticeInwardSymbol P d Λ q = 0
  · exact Set.indicator_of_mem
      (show q ∈ {m : WaveLattice | latticeInwardSymbol P d Λ m = 0} from hr) _
  · have hq : q ∉ meanOscillationModes := by
      intro hm
      exact hr (by simp [latticeInwardSymbol, planarNormSq, hm.1, quadValue])
    rw [Set.indicator_of_notMem
      (show q ∉ {m : WaveLattice | latticeInwardSymbol P d Λ m = 0} from hr)]
    change 0 = SlowProfile.eval z (_ - _) q
    rw [map_sub, RapidSeries.sub_apply, SlowProfile.eval_apply, SlowProfile.eval_apply,
      axial_mean_potential_apply_of_notMem _ _ _ _ z hq, mask_apply,
      Set.indicator_of_notMem hq, sub_zero]

/-- For the exact stationary radial series, the supplied joint chart heat
equation and the explicit axial update solve the entire mean equation.
A supplied solution of the remaining normalized transport equation then gives
exact order-`i` cancellation while preserving every lower residual and velocity. -/
theorem inward_resonant_successor_of_joint_heat (hP : 0 < P) (hd : 0 < d) (hΛ : 0 < Λ)
    (ℓ : ℝ) {c : ℕ → ℝ} (hc : c 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    (F H : ℕ → SlowProfile a) {i : ℕ} (hi : 2 ≤ i) (U : SlowProfile a)
    (hUmean : ∀ (z : profileDomain a) q, q.1 = 0 → U z q = 0)
    (hUres : ∀ (z : profileDomain a) q, latticeInwardSymbol P d Λ q ≠ 0 → U z q = 0)
    (hIncidentMean : ∀ (z : profileDomain a) q, q.1 = 0 → F 0 z q = 0)
    (hIncidentRes : profilePrincipal (inwardProfileOperators a P d Λ) (F 0) = 0)
    (hF : ∀ j < i - 1, ∀ z : profileDomain a, F j z 0 = 0)
    (hH : ∀ (z : profileDomain a) q, q ≠ 0 → H (i - 2) z q = 0)
    (hheat : ∀ z : profileDomain a,
      let D := inwardProfileOperators a P d Λ
      let Gb := radialPotentialCoeff a c ℓ
      inwardChartHeatOperator (fun w ↦ (H (i - 2)).representative w 0) z =
        inwardJointHeatSource i (profileVelocity D F H Gb) (profileVelocity D 0 0 Gb) z)
    (htransport : ∀ (z : profileDomain a) q, q.1 ≠ 0 → latticeInwardSymbol P d Λ q = 0 →
      let D := inwardProfileOperators a P d Λ
      let Gb := radialPotentialCoeff a c ℓ
      let Fa := inwardAxialPotentialUpdate P d Λ i F H Gb
      let b : ℂ := (planarNormSq (latticeVelocity Λ q.1) : ℂ)
      let qIn := 2 * fastAxialDerivation d (F 0)
      directionalDerivation (1, latticeVelocity Λ q.1) U z q + b * U z q -
          b * (z.val.1 : ℂ) ^ 2 * fastAxialDerivation d (qIn * U) z q =
        b * profileResidualCoeff D (kappa a) (ell a ℓ) i Fa H Gb z q) :
    let D := inwardProfileOperators a P d Λ
    let Gb := radialPotentialCoeff a c ℓ
    let Fa := inwardAxialPotentialUpdate P d Λ i F H Gb
    let F' := inwardResonantSuccessor P d Λ hP hd ℓ i Fa H Gb U
    profileResidualCoeff D (kappa a) (ell a ℓ) i F' H Gb = 0 ∧
      ∀ j < i,
        profileResidualCoeff D (kappa a) (ell a ℓ) j F' H Gb =
          profileResidualCoeff D (kappa a) (ell a ℓ) j F H Gb ∧
        profileVelocity D F' H Gb j = profileVelocity D F H Gb j := by
  let Gb := radialPotentialCoeff a c ℓ
  let Fa := inwardAxialPotentialUpdate P d Λ i F H Gb
  have hearly : ∀ j < i - 1, Fa j = F j :=
    fun _ hj ↦ inwardAxialPotentialUpdate_of_lt F H Gb hj
  have hzero := hearly 0 (by omega)
  have hGb (z : profileDomain a) (q : WaveLattice) (hq : q ≠ 0) : Gb (i - 2) z q = 0 := by
    simp [Gb, radialPotentialCoeff, kappaZeroMode_apply, latticeDelta, hq]
  have hmean (z : profileDomain a) (q : WaveLattice) (hq : q.1 = 0) :
      profileResidualCoeff (inwardProfileOperators a P d Λ) (kappa a) (ell a ℓ)
        i Fa H Gb z q = 0 := by
    by_cases hr : q.2 = 0
    · have he : q = 0 := Prod.ext hq hr
      rw [he]
      apply (inward_residual_joint_zero_iff P d Λ ℓ hc hrec Fa H hi
        (fun j hj z ↦ by rw [hearly j hj]; exact hF j hj z) z).mpr
      rw [inward_joint_heat_source_eq_of_earlier_potentials P d Λ Gb hearly
        (fun _ _ ↦ rfl) z]
      exact hheat z
    · exact inward_axial_residual_update_eq_zero hP hd ℓ F H Gb hi z ⟨hq, hr⟩
        (hIncidentMean z) hIncidentRes hH hGb
  obtain ⟨hcancel, hpreserve⟩ := inward_resonant_successor hP hd hΛ ℓ Fa H Gb hi U hUmean hUres
    (by rw [hzero]; exact hIncidentMean) (by rw [hzero]; exact hIncidentRes) hmean
    (fun z q hq hr ↦ by simpa only [hzero] using (htransport z q hq hr))
  refine ⟨hcancel, fun j hj ↦ ⟨(hpreserve j hj).trans
    (inwardAxialPotentialUpdate_preserves ℓ F H Gb hi hj), ?_⟩⟩
  exact (profileVelocity_inwardResonantSuccessor_of_lt hP hd ℓ Fa H Gb U hj).trans
    (profileVelocity_eq_of_agree_below _ H Gb (i := i - 1) (by omega) hearly)

end

end NLW
