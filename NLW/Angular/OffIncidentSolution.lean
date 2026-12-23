module

public import NLW.Angular.TransportNormalization
public import NLW.Angular.DampedRapid
public import NLW.Angular.IncidentSplit
public import NLW.Angular.IncidentCoupling
public import NLW.Angular.ResidualIncrement

import NLW.Angular.Generators
import NLW.Angular.LatticeResonance
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Off-incident solutions of the inward profile equation

The damped characteristic integral solves the normalized equation on the
off-incident resonances. Its radial primitive cancels the corresponding
projection of the original residual when the forcing is the residual
multiplied by the squared characteristic speed.
-/

public section

open Set

namespace NLW

open SlowProfile

/-- An order-four lattice bound for the damping multiplier `b_m = |v_m|²`. -/
theorem planar_norm_sq_lattice_velocity_le (Λ : ℕ) (q : WaveLattice) :
    planarNormSq (latticeVelocity Λ q.1) ≤ ((Λ : ℝ) / 2) ^ 2 * latticeWeight q ^ 4 := by
  have hb : 0 ≤ planarNormSq (latticeVelocity Λ q.1) := by unfold planarNormSq; positivity
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (sqrt_planar_norm_sq_lattice_velocity_le Λ q.1 q.2) 2
  rw [Real.sq_sqrt hb, mul_pow, ← pow_mul] at h
  exact h

/-- Multiplication by the squared characteristic speed preserves all rapid profile weights. -/
theorem RapidProfile.mul_lattice_damping {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f) (Λ : ℕ) :
    RapidProfile a S (fun z q ↦ (planarNormSq (latticeVelocity Λ q.1) : ℂ) * f z q) := by
  apply hf.mul_multiplier (B := ((Λ : ℝ) / 2) ^ 2) (k := 4)
  intro q
  rw [Complex.norm_of_nonneg (show 0 ≤ planarNormSq (latticeVelocity Λ q.1) by
    unfold planarNormSq; positivity)]
  exact planar_norm_sq_lattice_velocity_le Λ q

/-- The damping multiplier is real and even, so it preserves conjugate symmetry. -/
theorem LatticeConjSymmetric.mul_lattice_damping {f : WaveLattice → ℂ}
    (hf : LatticeConjSymmetric f) (Λ : ℕ) :
    LatticeConjSymmetric (fun q ↦ (planarNormSq (latticeVelocity Λ q.1) : ℂ) * f q) := by
  intro q
  simp only [Prod.fst_neg, lattice_velocity_neg, hf q, map_mul, Complex.conj_ofReal]

namespace IncidentLabels

variable {N Λ : ℕ} (labels : IncidentLabels N Λ)
variable {a : ℝ} {S : Set (ℝ × ℝ)} {f : ProfilePoint → WaveLattice → ℂ}

/-- The zero-data velocity driven by a normalized source on the off-incident resonances. -/
noncomputable def offIncidentVelocity (ha : 0 ≤ a) (hf : RapidProfile a S f) : SlowProfile a :=
  ofRapid (labels.offIncidentDampedTransport a f)
    (labels.rapidProfile_offIncidentDampedTransport ha hf)

/-- The bundled velocity has the characteristic-integral coefficients. -/
theorem off_incident_velocity_apply (ha : 0 ≤ a) (hf : RapidProfile a S f)
    (z : profileDomain a) (q : WaveLattice) :
    labels.offIncidentVelocity ha hf z q = labels.offIncidentDampedTransport a f z q :=
  ofRapid_apply _ _ z q

/-- Projecting the rapid source before solving leaves the bundled velocity unchanged. -/
theorem off_incident_velocity_project_source (ha : 0 ≤ a) (hf : RapidProfile a S f) :
    labels.offIncidentVelocity ha (labels.rapid_profile_off_incident_indicator hf) =
      labels.offIncidentVelocity ha hf := by
  apply SlowProfile.ext
  intro z q
  rw [labels.off_incident_velocity_apply, labels.off_incident_velocity_apply,
    labels.offIncidentDampedTransport_indicator]

/-- The velocity vanishes at the initial time, including at every retained mode. -/
theorem off_incident_velocity_initial (ha : 0 ≤ a) (hf : RapidProfile a S f)
    (y : ℝ × ℝ) (q : WaveLattice) :
    labels.offIncidentVelocity ha hf ⟨(a, y), ⟨le_rfl, mem_univ _⟩⟩ q = 0 := by
  rw [labels.off_incident_velocity_apply, labels.offIncidentDampedTransport_initial]

/-- The characteristic solution is supported on the off-incident resonances. -/
theorem support_off_incident_velocity (ha : 0 ≤ a) (hf : RapidProfile a S f)
    (z : profileDomain a) :
    Function.support (labels.offIncidentVelocity ha hf z : WaveLattice → ℂ) ⊆
      labels.offIncidentResonances := by
  intro q hq
  apply labels.support_offIncidentDampedTransport_subset a f z
  change labels.offIncidentDampedTransport a f z q ≠ 0
  rwa [← labels.off_incident_velocity_apply ha hf z q]

/-- The bundled velocity retains the source's global slow and lattice decay weights. -/
theorem rapid_off_incident_velocity (ha : 0 ≤ a) (hf : RapidProfile a S f) :
    RapidProfile a S (labels.offIncidentVelocity ha hf).representative :=
  rapid_ofRapid (labels.rapidProfile_offIncidentDampedTransport ha hf)

/-- Conjugate symmetry of the forcing yields conjugate symmetry of every velocity slice. -/
theorem conj_symmetric_off_incident_velocity (ha : 0 ≤ a) (hf : RapidProfile a S f)
    (hc : ∀ z ∈ profileDomain a, LatticeConjSymmetric (f z)) (z : profileDomain a) :
    LatticeConjSymmetric (labels.offIncidentVelocity ha hf z) := by
  intro q
  simp only [labels.off_incident_velocity_apply ha hf z]
  exact labels.latticeConjSymmetric_offIncidentDampedTransport le_rfl hc z.property q

/-- The normalized equation holds up to the initial boundary with the forcing
projected onto the off-incident resonances. -/
theorem off_incident_velocity_equation (ha : 0 ≤ a) (hf : RapidProfile a S f)
    (z : profileDomain a) (q : WaveLattice) :
    let U := labels.offIncidentVelocity ha hf
    directionalDerivation (1, latticeVelocity Λ q.1) U z q +
      (planarNormSq (latticeVelocity Λ q.1) : ℂ) * U z q =
      labels.offIncidentResonances.indicator (f z) q := by
  dsimp only
  rw [directionalDerivation_apply_of_eq _ _ _ (fun w r ↦ (labels.off_incident_velocity_apply ha hf w r).symm)]
  rw [labels.off_incident_velocity_apply]
  simpa only [profileDirectionalDerivative, Complex.real_smul] using
    labels.fderivWithin_offIncidentDampedTransport le_rfl (fun r _ ↦ hf.1 r) z.property q

/-- The normalized radial primitive of the off-incident velocity. -/
noncomputable def offIncidentPotential (ha : 0 ≤ a) (hf : RapidProfile a S f) : SlowProfile a :=
  radialPrimitive labels.d (labels.offIncidentVelocity ha hf)

/-- Each potential slice is the lattice radial primitive of its velocity slice. -/
theorem off_incident_potential_apply (ha : 0 ≤ a) (hf : RapidProfile a S f)
    (z : profileDomain a) (q : WaveLattice) :
    labels.offIncidentPotential ha hf z q =
      latticeRadialPrimitive labels.d (labels.offIncidentVelocity ha hf z) q :=
  radialPrimitive_apply _ _ z q

/-- Radial integration preserves the velocity's support. -/
theorem support_off_incident_potential (ha : 0 ≤ a) (hf : RapidProfile a S f)
    (z : profileDomain a) :
    Function.support (labels.offIncidentPotential ha hf z : WaveLattice → ℂ) ⊆
      labels.offIncidentResonances := by
  intro q hq
  apply labels.support_off_incident_velocity ha hf z
  intro hz
  apply hq
  rw [labels.off_incident_potential_apply, latticeRadialPrimitive, hz, zero_div]

/-- The normalized primitive inherits all rapid weights. -/
theorem rapid_off_incident_potential (ha : 0 ≤ a) (hf : RapidProfile a S f) :
    RapidProfile a S (labels.offIncidentPotential ha hf).representative :=
  rapid_radialPrimitive (labels.rapid_off_incident_velocity ha hf) labels.d

/-- The normalized primitive has zero initial data. -/
theorem off_incident_potential_initial (ha : 0 ≤ a) (hf : RapidProfile a S f)
    (y : ℝ × ℝ) (q : WaveLattice) :
    labels.offIncidentPotential ha hf ⟨(a, y), ⟨le_rfl, mem_univ _⟩⟩ q = 0 := by
  rw [labels.off_incident_potential_apply, latticeRadialPrimitive,
    labels.off_incident_velocity_initial, zero_div]

/-- The primitive of a conjugate-symmetric velocity is conjugate-symmetric. -/
theorem conj_symmetric_off_incident_potential (ha : 0 ≤ a) (hf : RapidProfile a S f)
    (hc : ∀ z ∈ profileDomain a, LatticeConjSymmetric (f z)) (z : profileDomain a) :
    LatticeConjSymmetric (labels.offIncidentPotential ha hf z) := by
  intro q
  simp only [labels.off_incident_potential_apply]
  exact ((labels.conj_symmetric_off_incident_velocity ha hf hc z).radial_primitive labels.d) q

/-- The radial frequency is nonzero on a nonzero angular resonance at positive
transverse scale. -/
theorem radial_freq_ne_zero_of_nonzero_angular_resonance (hΛ : 0 < Λ)
    {q : WaveLattice} (hq : q ∈ labels.nonzeroAngularResonances) :
    quadValue q.2 ≠ 0 := by
  intro hz
  have h := radial_temporal_ratio_eq_planar_norm_sq_lattice_velocity labels.P_pos hq.1 hq.2
  have hb : 0 < planarNormSq (latticeVelocity Λ q.1) :=
    (show 0 < (Λ : ℝ) ^ 2 / 12 by positivity).trans_le
      (le_planar_norm_sq_lattice_velocity Λ hq.1)
  rw [hz, zero_div, zero_div] at h
  exact hb.ne' h.symm

/-- Twice the fast axial derivative of the potential recovers the full velocity. -/
theorem two_fast_axial_off_incident_potential (hΛ : 0 < Λ)
    (ha : 0 ≤ a) (hf : RapidProfile a S f) :
    2 * fastAxialDerivation labels.d (labels.offIncidentPotential ha hf) =
      labels.offIncidentVelocity ha hf := by
  change 2 * (inwardProfileOperators a labels.P labels.d Λ).fast
    (radialPrimitive labels.d (labels.offIncidentVelocity ha hf)) = _
  rw [inward_profile_two_fast_radial_primitive _ _ labels.d_pos]
  apply SlowProfile.ext
  intro z q
  rw [mask_apply]
  by_cases hq : quadValue q.2 ≠ 0
  · exact indicator_of_mem hq _
  · rw [indicator_of_notMem (show q ∉ {m : WaveLattice | quadValue m.2 ≠ 0} from hq)]
    by_contra h
    exact hq (labels.radial_freq_ne_zero_of_nonzero_angular_resonance hΛ
      (labels.support_off_incident_velocity ha hf z (Ne.symm h)).1)

end IncidentLabels

section Incident

variable {N Λ : ℕ} (hN : 0 < N) (hΛ : 4 ≤ Λ)
variable {a δ : ℝ} {lam : ℝ × ℝ → ℝ}
variable (hQ : ∀ i, IsIncidentWave N (Λ : ℝ) δ lam i (incidentWave N Λ lam i))
variable (hslab : 1 - δ ≤ a)

include hQ hslab

local notation "labels" => incidentLabels hN hΛ

/-- The actual incident factor has zero axial coupling at off-incident outputs
for every velocity supported on the nonzero angular resonances. -/
theorem fast_axial_incident_mul_eq_zero_of_off_incident
    (qIn U : SlowProfile a) (z : profileDomain a)
    (hqIn : (qIn z : WaveLattice → ℂ) = incidentCoefficients labels lam z.val.1 z.val.2)
    (hU : Function.support (U z : WaveLattice → ℂ) ⊆ (labels).nonzeroAngularResonances)
    {q : WaveLattice} (hq : q ∈ (labels).offIncidentResonances) :
    fastAxialDerivation (labels).d (qIn * U) z q = 0 := by
  simpa only [latticeAxialDerivative, fastAxialDerivation, fastDirectionalDerivation_apply,
    SlowProfile.mul_apply, hqIn] using
    lattice_axial_derivative_incident_conv_eq_zero_of_off_incident hN hΛ hQ
      (hslab.trans z.property.1) z.val.2 hU hq

/-- On an off-incident resonance the normalized equation remains valid with
the incident coupling computed from any assembled resonant velocity. -/
theorem off_incident_velocity_equation_with_incident {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (ha : 0 ≤ a) (hf : RapidProfile a S f)
    (qIn Utotal : SlowProfile a) (z : profileDomain a)
    (hqIn : (qIn z : WaveLattice → ℂ) = incidentCoefficients labels lam z.val.1 z.val.2)
    (hU : Function.support (Utotal z : WaveLattice → ℂ) ⊆ (labels).nonzeroAngularResonances)
    {q : WaveLattice} (hq : q ∈ (labels).offIncidentResonances) :
    let U := (labels).offIncidentVelocity ha hf
    let b : ℂ := (planarNormSq (latticeVelocity Λ q.1) : ℂ)
    directionalDerivation (1, latticeVelocity Λ q.1) U z q + b * U z q -
      b * (z.val.1 : ℂ) ^ 2 * fastAxialDerivation (labels).d (qIn * Utotal) z q = f z q := by
  intro U b
  rw [fast_axial_incident_mul_eq_zero_of_off_incident hN hΛ hQ hslab qIn Utotal z hqIn hU hq,
    mul_zero, sub_zero]
  exact ((labels).off_incident_velocity_equation ha hf z q).trans (indicator_of_mem hq _)

/-- When the forcing is the original residual multiplied by the damping, the
radial primitive cancels that original residual at each off-incident resonance.
The identity includes the full incident product. -/
theorem off_incident_original_residual_eq_zero {S : Set (ℝ × ℝ)}
    {R : ProfilePoint → WaveLattice → ℂ} (ha : 0 ≤ a) (hR : RapidProfile a S R)
    (qIn : SlowProfile a) (z : profileDomain a)
    (hqIn : (qIn z : WaveLattice → ℂ) = incidentCoefficients labels lam z.val.1 z.val.2)
    {q : WaveLattice} (hq : q ∈ (labels).offIncidentResonances) :
    let V := (labels).offIncidentPotential ha (hR.mul_lattice_damping Λ)
    let U := 2 * fastAxialDerivation (labels).d V
    R z q + (profileMixed (inwardProfileOperators a (labels).P (labels).d Λ) V z q - U z q +
      (z.val.1 : ℂ) ^ 2 * fastAxialDerivation (labels).d (qIn * U) z q) = 0 := by
  intro V U
  have hΛ₀ : 0 < Λ := (by decide : 0 < (4 : ℕ)).trans_le hΛ
  have hU : U = (labels).offIncidentVelocity ha (hR.mul_lattice_damping Λ) :=
    (labels).two_fast_axial_off_incident_potential hΛ₀ ha (hR.mul_lattice_damping Λ)
  have hsupp : Function.support (U z : WaveLattice → ℂ) ⊆ (labels).nonzeroAngularResonances := by
    rw [hU]
    exact ((labels).support_off_incident_velocity ha _ z).trans (fun _ hm ↦ hm.1)
  have hcoupling := fast_axial_incident_mul_eq_zero_of_off_incident hN hΛ hQ hslab
    qIn U z hqIn hsupp hq
  let b : ℂ := (planarNormSq (latticeVelocity Λ q.1) : ℂ)
  have hnorm : -b *
      (profileMixed (inwardProfileOperators a (labels).P (labels).d Λ) V z q - U z q +
        (z.val.1 : ℂ) ^ 2 * fastAxialDerivation (labels).d (qIn * U) z q) =
      directionalDerivation (1, latticeVelocity Λ q.1) U z q + b * U z q -
        b * (z.val.1 : ℂ) ^ 2 * fastAxialDerivation (labels).d (qIn * U) z q :=
    inward_profile_transport_normalization (labels).P_pos V qIn z hq.1.1 hq.1.2
  have heq : directionalDerivation (1, latticeVelocity Λ q.1) U z q + b * U z q =
      b * R z q := by
    rw [hU]
    exact ((labels).off_incident_velocity_equation ha (hR.mul_lattice_damping Λ) z q).trans
      (indicator_of_mem hq _)
  have hb : b ≠ 0 :=
    Complex.ofReal_ne_zero.mpr ((show 0 < (Λ : ℝ) ^ 2 / 12 by positivity).trans_le
      (le_planar_norm_sq_lattice_velocity Λ hq.1.1)).ne'
  apply (mul_eq_zero.mp ?_).resolve_left (neg_ne_zero.mpr hb)
  rw [mul_add, hnorm, hcoupling, mul_zero, sub_zero, heq]
  ring

/-- Adding the constructed potential at order `i - 1` makes the order-`i`
inward residual zero on every off-incident resonance. The rapidity premise
concerns only the off-incident projection of the known residual. -/
theorem off_incident_inward_residual_coeff_eq_zero (ℓ : ℝ)
    (F H Gb : ℕ → SlowProfile a) {i : ℕ} (hi : 2 ≤ i)
    (ha : 0 ≤ a) {S : Set (ℝ × ℝ)}
    (hIn : ∀ z : profileDomain a,
      ((2 * fastAxialDerivation (labels).d (F 0) : SlowProfile a) z : WaveLattice → ℂ) =
        incidentCoefficients labels lam z.val.1 z.val.2)
    (hR : RapidProfile a S
      (mask (labels).offIncidentResonances
        (profileResidualCoeff (inwardProfileOperators a (labels).P (labels).d Λ)
          (kappa a) (SlowProfile.ell a ℓ) i F H Gb)).representative)
    (z : profileDomain a) {q : WaveLattice} (hq : q ∈ (labels).offIncidentResonances) :
    let D := inwardProfileOperators a (labels).P (labels).d Λ
    let V := (labels).offIncidentPotential ha (hR.mul_lattice_damping Λ)
    let F' := Function.update F (i - 1) (F (i - 1) + V)
    profileResidualCoeff D (kappa a) (SlowProfile.ell a ℓ) i F' H Gb z q = 0 := by
  intro D V F'
  have hF (j : ℕ) (hj : j < i - 1) : F' j = F j :=
    Function.update_of_ne hj.ne _ _
  have hV : F' (i - 1) = F (i - 1) + V := Function.update_self _ _ _
  have hFi : F' i = F i + 0 := by
    rw [add_zero]
    exact Function.update_of_ne (by omega) _ _
  have hinc := inward_profileResidualCoeff_eq_add_of_increment
    (P := (labels).P) (d := (labels).d) (Λ := Λ) ℓ H Gb hi hF hV hFi
  dsimp only at hinc
  rw [hinc, SlowProfile.add_apply]
  have hzero : profilePrincipal D (0 : SlowProfile a) z q = 0 := by
    change profilePrincipal (inwardProfileOperators a (labels).P (labels).d Λ) 0 z q = 0
    rw [inward_profile_principal_apply, SlowProfile.zero_apply, mul_zero]
  have hκ (w : SlowProfile a) : (kappa a * w) z q = (z.val.1 : ℂ) * w z q := by
    rw [kappa, zeroMode_mul_apply]
    rfl
  have hκ₂ (w : SlowProfile a) : (kappa a ^ 2 * w) z q = (z.val.1 : ℂ) ^ 2 * w z q := by
    rw [pow_two (kappa a), mul_assoc, hκ, hκ, pow_two, mul_assoc]
  have hcancel := off_incident_original_residual_eq_zero hN hΛ hQ hslab ha hR
    (2 * fastAxialDerivation (labels).d (F 0)) z (hIn z) hq
  dsimp only at hcancel
  rw [representative_apply, mask_apply, indicator_of_mem hq] at hcancel
  change _ + (profilePrincipal D (0 : SlowProfile a) z q + profileMixed D V z q +
    (kappa a ^ 2 * fastAxialDerivation (labels).d
      ((2 * fastAxialDerivation (labels).d (F 0)) * (2 * fastAxialDerivation (labels).d V)) :
        SlowProfile a) z q -
      (2 * fastAxialDerivation (labels).d V : SlowProfile a) z q) = 0
  rw [hzero, zero_add, hκ₂]
  convert hcancel using 1
  ring

end Incident

end NLW
