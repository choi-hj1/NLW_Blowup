module

public import NLW.Angular.OffIncidentSolution
public import NLW.Angular.LineSolution

import NLW.Angular.LineSuperposition
import NLW.Angular.Generators
import Mathlib.Tactic.Ring

/-! # Assembly of the incident and off-incident velocity solutions

On a punctured incident line, detuning restricts the full product to the
prescribed incident wave and the velocity on that line.
-/

public section

open Set
open scoped BigOperators ComplexConjugate ContDiff

namespace NLW

open SlowProfile

namespace IncidentLabels

variable {N Λ : ℕ} (labels : IncidentLabels N Λ)
variable {a : ℝ} {S : Set (ℝ × ℝ)}
variable {lam : ℝ × ℝ → ℝ} {R : ProfilePoint → WaveLattice → ℂ}

local notation "W" => fun i : AngularIndex N ↦
  labels.incidentLineSolution i a (angularOffset N i) lam (fun z q ↦ -R z q)

/-- The off-incident velocity and the finite sum of the individual covered
solutions. Here `R` is the known residual before updating the resonant velocity. -/
noncomputable def resonantVelocity (ha : 0 ≤ a) (hR : RapidProfile a S R)
    (hW : ∀ i, RapidProfile a S (W i)) : SlowProfile a :=
  labels.offIncidentVelocity ha (hR.mul_lattice_damping Λ) +
    ∑ i, ofRapid (W i) (hW i)

/-- The assembly evaluates to its off-incident value plus the covered coefficients. -/
theorem resonant_velocity_apply (ha : 0 ≤ a) (hR : RapidProfile a S R)
    (hW : ∀ i, RapidProfile a S (W i)) (z : profileDomain a) (q : WaveLattice) :
    labels.resonantVelocity ha hR hW z q =
      labels.offIncidentVelocity ha (hR.mul_lattice_damping Λ) z q + ∑ i, W i z q := by
  let ev : SlowProfile a →+ ℂ :=
    { toFun := fun u ↦ u z q
      map_zero' := SlowProfile.zero_apply z q
      map_add' := fun u v ↦ SlowProfile.add_apply u v z q }
  unfold resonantVelocity
  rw [SlowProfile.add_apply]
  change _ + ev (∑ i, ofRapid (W i) (hW i)) = _
  rw [map_sum]
  simp only [ev, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ofRapid_apply]

private theorem rapid_neg_residual (hR : RapidProfile a S R) :
    RapidProfile a S (fun z q ↦ -R z q) := by
  simpa only [neg_mul, one_mul] using hR.smul (-1)

private theorem conj_symmetric_neg_residual
    (hRreal : ∀ z ∈ profileDomain a, LatticeConjSymmetric (R z)) :
    ∀ z ∈ profileDomain a, LatticeConjSymmetric (fun q ↦ -R z q) := by
  intro z hz q
  simp only [hRreal z hz q, map_neg]

/-- Rapidity of the off-incident and individual incident residual projections
suffices for rapidity of the source restricted to nonzero angular resonances. -/
theorem rapid_profile_resonant_residual
    (hoff : RapidProfile a S (fun z ↦ labels.offIncidentResonances.indicator (R z)))
    (hi : ∀ i, RapidProfile a S (fun z ↦ (labels.incidentResonances i).indicator (R z))) :
    RapidProfile a S (fun z ↦ labels.nonzeroAngularResonances.indicator (R z)) := by
  have heq : (fun z ↦ labels.nonzeroAngularResonances.indicator (R z)) =
      fun z q ↦ labels.offIncidentResonances.indicator (R z) q +
        ∑ i, (labels.incidentResonances i).indicator (R z) q :=
    funext fun z ↦ funext fun q ↦ labels.nonzero_angular_resonances_indicator_apply (R z) q
  rw [heq]
  exact hoff.add (RapidProfile.finset_sum (I := Finset.univ) (fun i _ ↦ hi i))

variable (hRreal : ∀ z ∈ profileDomain a, LatticeConjSymmetric (R z))
variable (hsmall : ∀ (i : AngularIndex N), ∀ s ∈ Ici a, ∀ y₀,
  |angularTemporal N i * incidentAmplitude N Λ lam y₀ *
    burgIntegral (angularDamping N Λ i) s| < 1)

include hRreal hsmall in
private theorem support_covered_solution (hR : RapidProfile a S R)
    (i : AngularIndex N) (z : profileDomain a) :
    Function.support (W i z) ⊆ labels.incidentResonances i := by
  exact labels.support_incidentLineSolution i (rapid_neg_residual hR)
    (conj_symmetric_neg_residual hRreal) z.property.1
    (fun s hs ↦ hsmall i s hs.1)

variable (ha : 0 ≤ a) (hR : RapidProfile a S R)

include hRreal hsmall ha hR in
/-- The full solution is supported on the nonzero angular resonances. -/
theorem support_resonant_velocity (hW : ∀ i, RapidProfile a S (W i))
    (z : profileDomain a) :
    Function.support (labels.resonantVelocity ha hR hW z : WaveLattice → ℂ) ⊆
      labels.nonzeroAngularResonances := by
  intro q hq
  by_contra hres
  have hoff : labels.offIncidentVelocity ha (hR.mul_lattice_damping Λ) z q = 0 := by
    by_contra hne
    exact hres ((labels.support_off_incident_velocity ha _ z hne).1)
  apply hq
  rw [labels.resonant_velocity_apply ha hR hW, hoff, zero_add]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_contra hne
  exact hres ((labels.support_covered_solution hRreal hsmall hR i z hne).1)

include hRreal hsmall ha hR in
/-- At an incident mode the assembly equals the unique covered-line solution. -/
theorem resonant_velocity_apply_of_incident (hW : ∀ i, RapidProfile a S (W i))
    (z : profileDomain a) (i : AngularIndex N)
    {q : WaveLattice} (hq : q ∈ labels.incidentResonances i) :
    labels.resonantVelocity ha hR hW z q = W i z q := by
  classical
  have hoff : labels.offIncidentVelocity ha (hR.mul_lattice_damping Λ) z q = 0 := by
    by_contra hne
    exact Set.disjoint_left.mp (labels.disjoint_incident_resonances_off i) hq
      (labels.support_off_incident_velocity ha _ z hne)
  rw [labels.resonant_velocity_apply ha hR hW, hoff, zero_add]
  refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj ↦ ?_
  by_contra hne
  exact Set.disjoint_left.mp (labels.pairwise_disjoint_incident_resonances hj)
    (labels.support_covered_solution hRreal hsmall hR j z hne) hq

include hRreal hsmall ha hR in
/-- At an off-incident mode the assembly equals the damped characteristic solution. -/
theorem resonant_velocity_apply_of_off_incident (hW : ∀ i, RapidProfile a S (W i))
    (z : profileDomain a)
    {q : WaveLattice} (hq : q ∈ labels.offIncidentResonances) :
    labels.resonantVelocity ha hR hW z q =
      labels.offIncidentVelocity ha (hR.mul_lattice_damping Λ) z q := by
  rw [labels.resonant_velocity_apply ha hR hW, add_eq_left]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_contra hne
  exact Set.disjoint_left.mp (labels.disjoint_incident_resonances_off i)
    (labels.support_covered_solution hRreal hsmall hR i z hne) hq

include hRreal ha hR in
/-- The assembled velocity has conjugate-symmetric coefficients. -/
theorem conj_symmetric_resonant_velocity (hW : ∀ i, RapidProfile a S (W i))
    (z : profileDomain a) :
    LatticeConjSymmetric (labels.resonantVelocity ha hR hW z) := by
  have hoff := labels.conj_symmetric_off_incident_velocity ha (hR.mul_lattice_damping Λ)
    (fun x hx ↦ (hRreal x hx).mul_lattice_damping Λ) z
  have hlines : LatticeConjSymmetric (fun q ↦ ∑ i, W i z q) :=
    lattice_conj_symmetric_finset_sum (s := Finset.univ)
      (fun i _ ↦ labels.conj_symmetric_incidentLineSolution i)
  intro q
  rw [labels.resonant_velocity_apply ha hR hW, labels.resonant_velocity_apply ha hR hW,
    map_add, hoff q]
  exact congrArg (_ + ·) (hlines q)

include hRreal hsmall ha hR in
private theorem restrict_resonant_velocity_eq (hW : ∀ i, RapidProfile a S (W i))
    (z : profileDomain a) (i : AngularIndex N) :
    restrictAngularLine (labels.q i).1 (labels.resonantVelocity ha hR hW z) = W i z := by
  funext q
  by_cases hdet : angularLabelDet (labels.q i).1 q.1 = 0
  · rw [restrictAngularLine, ite_eq_left hdet]
    by_cases hres : q ∈ labels.nonzeroAngularResonances
    · exact labels.resonant_velocity_apply_of_incident hRreal hsmall ha hR hW z i ⟨hres, hdet⟩
    · have hu : labels.resonantVelocity ha hR hW z q = 0 := by
        by_contra hne
        exact hres (labels.support_resonant_velocity hRreal hsmall ha hR hW z hne)
      rw [hu]
      by_contra hne
      exact hres (labels.support_covered_solution hRreal hsmall hR i z (Ne.symm hne)).1
  · rw [restrictAngularLine, ite_eq_right hdet]
    by_contra hne
    exact hdet (labels.support_covered_solution hRreal hsmall hR i z (Ne.symm hne)).2

/-- The actual damping at any mode on a punctured incident line is the
incident radial-to-temporal frequency ratio. -/
theorem damping_eq_of_incident (hN : 0 < N) (i : AngularIndex N)
    {q : WaveLattice} (hq : q ∈ labels.incidentResonances i) :
    planarNormSq (latticeVelocity Λ q.1) = angularDamping N Λ i := by
  have hratio := radial_temporal_ratio_eq_planar_norm_sq_lattice_velocity labels.P_pos hq.1.1 hq.1.2
  obtain ⟨k, hk, rfl⟩ := (labels.mem_incident_resonances_iff i).mp hq
  have hn : quadValue (k • labels.primitiveGenerator i).1 / (labels.P : ℝ) ≠ 0 := by
    rw [labels.primitive_harmonic_temporal_eq]
    exact mul_ne_zero (div_ne_zero (Int.cast_ne_zero.mpr hk)
      (Nat.cast_ne_zero.mpr (labels.primitive_multiplicity_pos i).ne'))
      ((zero_lt_one.trans_le (angular_temporal_bounds hN i).1).ne')
  rw [← hratio, labels.primitive_harmonic_radial_eq_temporal_mul_damping hN,
    mul_comm, mul_div_cancel_right₀ _ hn]

section ActualLabels

variable (hN : 0 < N) (hΛ : 4 ≤ Λ)
variable {δ : ℝ}
variable (hQ : ∀ i, IsIncidentWave N (Λ : ℝ) δ lam i (incidentWave N Λ lam i))
variable (hslab : 1 - δ ≤ a) (hlam : ContDiff ℝ ∞ lam)

local notation "A" => incidentLabels hN hΛ

include hRreal hsmall ha hR hQ hslab hlam in
/-- At every incident-line mode the full velocity contributes the negative of
the known residual in the original projected equation. The product uses the
full incident profile and the full assembled velocity. -/
theorem resonant_velocity_projected_residual_of_incident
    (hLine : ∀ i : AngularIndex N, RapidProfile a S
      ((A).incidentLineSolution i a (angularOffset N i) lam (fun z q ↦ -R z q)))
    (qIn : SlowProfile a)
    (z : profileDomain a)
    (hqIn : (qIn z : WaveLattice → ℂ) = incidentCoefficients (A) lam z.val.1 z.val.2)
    (i : AngularIndex N) {q : WaveLattice} (hq : q ∈ (A).incidentResonances i) :
    let U := (A).resonantVelocity ha hR hLine
    let b : ℂ := (planarNormSq (latticeVelocity Λ q.1) : ℂ)
    (-b⁻¹) * directionalDerivation (1, latticeVelocity Λ q.1) U z q -
      U z q + (z.val.1 : ℂ) ^ 2 * fastAxialDerivation (A).d (qIn * U) z q = -R z q := by
  intro U b
  let V := (A).incidentLineSolution i a (angularOffset N i) lam (fun x r ↦ -R x r)
  have hval (x : profileDomain a) : U x q = V x q :=
    (A).resonant_velocity_apply_of_incident hRreal hsmall ha hR hLine x i hq
  have hv : latticeVelocity Λ q.1 = incidentVelocity N Λ i := by
    obtain ⟨k, hk, rfl⟩ := ((A).mem_incident_resonances_iff i).mp hq
    exact (A).primitive_harmonic_velocity_eq i hk
  have hb : b = (angularDamping N Λ i : ℂ) :=
    congrArg Complex.ofReal ((A).damping_eq_of_incident hN i hq)
  have hderiv : directionalDerivation (1, latticeVelocity Λ q.1) U z q =
      fderivWithin ℝ (fun x ↦ V x q) (profileDomain a) z (1, incidentVelocity N Λ i) := by
    rw [hv, directionalDerivation_apply]
    rw [fderivWithin_congr' (s := profileDomain a) (f₁ := fun x ↦ U.representative x q)
      (f := fun x ↦ V x q) (fun x hx ↦ (U.representative_apply ⟨x, hx⟩ q).trans (hval ⟨x, hx⟩))
      z.property]
  have hc : fastAxialDerivation (A).d (qIn * U) z q =
      latticeAxialDerivative (A).d (latticeConv
        (incidentLineCoefficients (A) i (incidentWave N Λ lam i) z.val.1 z.val.2
          (angularOffset N i)) (V z)) q := by
    have hl := lattice_axial_derivative_incident_conv_eq_on_incident hN hΛ hQ
      (hslab.trans z.property.1) z.val.2
      ((A).support_resonant_velocity hRreal hsmall ha hR hLine z) i hq
    rw [(A).restrict_resonant_velocity_eq hRreal hsmall ha hR hLine z i] at hl
    simpa only [latticeAxialDerivative, fastAxialDerivation, fastDirectionalDerivation_apply,
      SlowProfile.mul_apply, hqIn] using hl
  rw [hb, hderiv, hval, hc]
  exact ((A).incidentLineSolution_projected_residual i hN
    ((by decide : 0 < (4 : ℕ)).trans_le hΛ) hlam (rapid_neg_residual hR)
    (conj_symmetric_neg_residual hRreal) z.property.1 (hsmall i) q).trans
    (indicator_of_mem hq _)

include hRreal hsmall ha hR hQ hslab hlam in
/-- The assembled velocity solves the normalized equation at every nonzero
angular resonance, with source equal to the original residual times the squared
characteristic speed. This is the equation used to insert the radial primitive. -/
theorem resonant_velocity_transport
    (hLine : ∀ i : AngularIndex N, RapidProfile a S
      ((A).incidentLineSolution i a (angularOffset N i) lam (fun z q ↦ -R z q)))
    (qIn : SlowProfile a) (z : profileDomain a)
    (hqIn : (qIn z : WaveLattice → ℂ) = incidentCoefficients (A) lam z.val.1 z.val.2)
    {q : WaveLattice} (hq : q ∈ (A).nonzeroAngularResonances) :
    let U := (A).resonantVelocity ha hR hLine
    let b : ℂ := (planarNormSq (latticeVelocity Λ q.1) : ℂ)
    directionalDerivation (1, latticeVelocity Λ q.1) U z q + b * U z q -
      b * (z.val.1 : ℂ) ^ 2 * fastAxialDerivation (A).d (qIn * U) z q = b * R z q := by
  intro U b
  by_cases hi : ∃ i, q ∈ (A).incidentResonances i
  · obtain ⟨i, hi⟩ := hi
    have hp := resonant_velocity_projected_residual_of_incident hRreal hsmall ha hR
      hN hΛ hQ hslab hlam hLine qIn z hqIn i hi
    change (-b⁻¹) * _ - _ + _ = _ at hp
    have hΛ₀ : 0 < Λ := (by decide : 0 < (4 : ℕ)).trans_le hΛ
    have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr
      ((div_pos (pow_pos (Nat.cast_pos.mpr hΛ₀) 2) (by norm_num : (0 : ℝ) < 12)).trans_le
        (le_planar_norm_sq_lattice_velocity Λ hq.1)).ne'
    have he := congrArg (fun x : ℂ ↦ -b * x) hp
    rw [mul_add, mul_sub, ← mul_assoc, neg_mul_neg, mul_inv_cancel₀ hb, one_mul] at he
    linear_combination he
  · have hoff : q ∈ (A).offIncidentResonances := ⟨hq, fun i hd ↦ hi ⟨i, hq, hd⟩⟩
    let V := (A).offIncidentVelocity ha (hR.mul_lattice_damping Λ)
    have hval (x : profileDomain a) : U x q = V x q :=
      (A).resonant_velocity_apply_of_off_incident hRreal hsmall ha hR hLine x hoff
    have hderiv : directionalDerivation (1, latticeVelocity Λ q.1) U z q =
        directionalDerivation (1, latticeVelocity Λ q.1) V z q := by
      rw [directionalDerivation_apply, directionalDerivation_apply]
      exact congrFun (congrArg DFunLike.coe (fderivWithin_congr'
        (fun x hx ↦ (U.representative_apply ⟨x, hx⟩ q).trans
          ((hval ⟨x, hx⟩).trans (V.representative_apply ⟨x, hx⟩ q).symm))
        z.property)) _
    rw [hderiv, hval]
    exact off_incident_velocity_equation_with_incident hN hΛ hQ hslab ha
      (hR.mul_lattice_damping Λ) qIn U z hqIn
      ((A).support_resonant_velocity hRreal hsmall ha hR hLine z) hoff

end ActualLabels
end IncidentLabels
end NLW
