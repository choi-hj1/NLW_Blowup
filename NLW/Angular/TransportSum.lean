module

public import NLW.Angular.LineCouplingUpdate
public import NLW.Angular.ResonantUpdate

import NLW.Angular.IncidentCoupling
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Summation of the nonaxial transport outputs

The incident components occupy pairwise disjoint punctured lines. The remaining
component occupies their complement within the nonzero angular resonances.
Detuning identifies the full incident product on each part of this partition.
-/

public section

open Set
open scoped BigOperators ContDiff

namespace NLW

open SlowProfile

variable {N Λ : ℕ} {a : ℝ} {S : Set (ℝ × ℝ)}
variable {W : AngularIndex N → ProfilePoint → WaveLattice → ℂ}

/-- Sum the off-incident output and all the covered incident outputs. -/
noncomputable def transportSum (V : SlowProfile a) (hW : ∀ i, RapidProfile a S (W i)) :
    SlowProfile a :=
  V + ∑ i, ofRapid (W i) (hW i)

/-- Evaluation resolves the sum into the off-incident and covered coefficients. -/
theorem transportSum_apply (V : SlowProfile a) (hW : ∀ i, RapidProfile a S (W i))
    (z : profileDomain a) (q : WaveLattice) :
    transportSum V hW z q = V z q + ∑ i, W i z q := by
  let ev : SlowProfile a →+ ℂ :=
    { toFun := fun u ↦ u z q
      map_zero' := SlowProfile.zero_apply z q
      map_add' := fun u v ↦ SlowProfile.add_apply u v z q }
  unfold transportSum
  rw [SlowProfile.add_apply]
  change _ + ev (∑ i, ofRapid (W i) (hW i)) = _
  rw [map_sum]
  simp only [ev, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ofRapid_apply]

/-- The sum preserves the common reference set and all rapid jet weights. -/
theorem rapid_transportSum {V : SlowProfile a} (hV : RapidProfile a S V.representative)
    (hW : ∀ i, RapidProfile a S (W i)) :
    RapidProfile a S (transportSum V hW).representative := by
  apply (hV.add (RapidProfile.finset_sum (I := Finset.univ) (fun i _ ↦ hW i))).congr
  intro z hz
  funext q
  rw [(transportSum V hW).representative_apply ⟨z, hz⟩ q, transportSum_apply]
  exact congrArg (fun c ↦ c + ∑ i, W i z q) (V.representative_apply ⟨z, hz⟩ q).symm

namespace IncidentLabels

variable (labels : IncidentLabels N Λ)
variable {V : SlowProfile a} {hW : ∀ i, RapidProfile a S (W i)}
variable (hV : ∀ z : profileDomain a, Function.support (V z : WaveLattice → ℂ) ⊆
  labels.offIncidentResonances)
variable (hline : ∀ i, ∀ z : profileDomain a, Function.support (W i z) ⊆
  labels.incidentResonances i)

include hV hline in
/-- The transport sum vanishes outside the nonzero angular resonances. -/
theorem support_transportSum (z : profileDomain a) :
    Function.support (transportSum V hW z : WaveLattice → ℂ) ⊆
      labels.nonzeroAngularResonances := by
  intro q hq
  by_contra hr
  have hv : V z q = 0 := by
    by_contra hn
    exact hr (hV z hn).1
  apply hq
  rw [transportSum_apply, hv, zero_add]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_contra hn
  exact hr (hline i z hn).1

include hV hline in
/-- An incident coefficient comes from its unique covered component. -/
theorem transportSum_apply_of_incident (i : AngularIndex N) (z : profileDomain a)
    {q : WaveLattice} (hq : q ∈ labels.incidentResonances i) :
    transportSum V hW z q = W i z q := by
  classical
  have hv : V z q = 0 := by
    by_contra hn
    exact Set.disjoint_left.mp (labels.disjoint_incident_resonances_off i) hq (hV z hn)
  rw [transportSum_apply, hv, zero_add]
  refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj ↦ ?_
  by_contra hn
  exact Set.disjoint_left.mp (labels.pairwise_disjoint_incident_resonances hj)
    (hline j z hn) hq

include hline in
/-- An off-incident coefficient comes from the off-incident component. -/
theorem transportSum_apply_of_off_incident (z : profileDomain a)
    {q : WaveLattice} (hq : q ∈ labels.offIncidentResonances) :
    transportSum V hW z q = V z q := by
  rw [transportSum_apply, add_eq_left]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_contra hn
  exact Set.disjoint_left.mp (labels.disjoint_incident_resonances_off i) (hline i z hn) hq

include hV hline in
/-- Restriction to an incident angular line recovers the covered output as a
full lattice family, including the vanishing coefficient at its origin. -/
theorem restrictAngularLine_transportSum (i : AngularIndex N) (z : profileDomain a) :
    restrictAngularLine (labels.q i).1 (transportSum V hW z) = W i z := by
  funext q
  by_cases hdet : angularLabelDet (labels.q i).1 q.1 = 0
  · rw [restrictAngularLine, ite_eq_left hdet]
    by_cases hq : q ∈ labels.nonzeroAngularResonances
    · exact labels.transportSum_apply_of_incident hV hline i z ⟨hq, hdet⟩
    · have hu : transportSum V hW z q = 0 := by
        by_contra hn
        exact hq (labels.support_transportSum hV hline z hn)
      rw [hu]
      by_contra hn
      exact hq (hline i z (Ne.symm hn)).1
  · rw [restrictAngularLine, ite_eq_right hdet]
    by_contra hn
    exact hdet (hline i z (Ne.symm hn)).2

include hV hline in
/-- The axial primitive of the sum recovers the full transport velocity. -/
theorem two_fast_axial_radialPrimitive_transportSum (hΛ : 0 < Λ) :
    2 * fastAxialDerivation labels.d (radialPrimitive labels.d (transportSum V hW)) =
      transportSum V hW := by
  change 2 * (inwardProfileOperators a labels.P labels.d Λ).fast
    (radialPrimitive labels.d (transportSum V hW)) = transportSum V hW
  rw [inward_profile_two_fast_radial_primitive labels.P Λ labels.d_pos]
  apply SlowProfile.ext
  intro z q
  rw [mask_apply]
  by_cases hq : quadValue q.2 ≠ 0
  · exact indicator_of_mem hq _
  · rw [indicator_of_notMem hq]
    by_contra hn
    exact hq (labels.radial_freq_ne_zero_of_nonzero_angular_resonance hΛ
      (labels.support_transportSum hV hline z (Ne.symm hn)))

end IncidentLabels

section ActualIncident

variable (hN : 0 < N) (hΛ : 4 ≤ Λ)
variable {δ : ℝ} {lam : ℝ × ℝ → ℝ}
variable (hQ : ∀ i, IsIncidentWave N (Λ : ℝ) δ lam i (incidentWave N Λ lam i))
variable (hslab : 1 - δ ≤ a)

local notation "A" => incidentLabels hN hΛ

include hQ hslab in
/-- The covered projected residuals and the off-incident characteristic equation
imply the normalized nonaxial transport equation with the full incident product. -/
theorem transportSum_transport {V : SlowProfile a} (hW : ∀ i, RapidProfile a S (W i))
    (hV : ∀ z : profileDomain a, Function.support (V z : WaveLattice → ℂ) ⊆
      (A).offIncidentResonances)
    (hline : ∀ i, ∀ z : profileDomain a, Function.support (W i z) ⊆
      (A).incidentResonances i)
    (R : ProfilePoint → WaveLattice → ℂ)
    (hoff : ∀ (z : profileDomain a) (q : WaveLattice),
      let b : ℂ := (planarNormSq (latticeVelocity Λ q.1) : ℂ)
      directionalDerivation (1, latticeVelocity Λ q.1) V z q + b * V z q =
        (A).offIncidentResonances.indicator (fun r ↦
          (planarNormSq (latticeVelocity Λ r.1) : ℂ) * R z r) q)
    (hproj : ∀ (i : AngularIndex N) (z : profileDomain a) (q : WaveLattice),
      let b : ℂ := (angularDamping N Λ i : ℂ)
      let C := incidentLineCoefficients (A) i (incidentWave N Λ lam i)
        z.val.1 z.val.2 (angularOffset N i)
      (-b⁻¹) * fderivWithin ℝ (fun w ↦ W i w q) (profileDomain a) z
          (1, incidentVelocity N Λ i) - W i z q +
        (z.val.1 : ℂ) ^ 2 * latticeAxialDerivative (A).d (latticeConv C (W i z)) q =
          ((A).incidentResonances i).indicator (fun r ↦ -R z r) q)
    (qIn : SlowProfile a) (z : profileDomain a)
    (hqIn : (qIn z : WaveLattice → ℂ) = incidentCoefficients (A) lam z.val.1 z.val.2)
    {q : WaveLattice} (hq : q ∈ (A).nonzeroAngularResonances) :
    let U := transportSum V hW
    let b : ℂ := (planarNormSq (latticeVelocity Λ q.1) : ℂ)
    directionalDerivation (1, latticeVelocity Λ q.1) U z q + b * U z q -
      b * (z.val.1 : ℂ) ^ 2 * fastAxialDerivation (A).d (qIn * U) z q = b * R z q := by
  intro U b
  have hs := (A).support_transportSum (hW := hW) hV hline z
  by_cases hi : ∃ i, q ∈ (A).incidentResonances i
  · obtain ⟨i, hi⟩ := hi
    have hval (x : profileDomain a) : U x q = W i x q :=
      (A).transportSum_apply_of_incident hV hline i x hi
    have hv : latticeVelocity Λ q.1 = incidentVelocity N Λ i := by
      obtain ⟨k, hk, rfl⟩ := ((A).mem_incident_resonances_iff i).mp hi
      exact (A).primitive_harmonic_velocity_eq i hk
    have hb : b = (angularDamping N Λ i : ℂ) :=
      congrArg Complex.ofReal ((A).damping_eq_of_incident hN i hi)
    have hderiv : directionalDerivation (1, latticeVelocity Λ q.1) U z q =
        fderivWithin ℝ (fun x ↦ W i x q) (profileDomain a) z (1, incidentVelocity N Λ i) := by
      rw [hv, directionalDerivation_apply]
      rw [fderivWithin_congr' (s := profileDomain a)
        (f₁ := fun x ↦ U.representative x q) (f := fun x ↦ W i x q)
        (fun x hx ↦ (U.representative_apply ⟨x, hx⟩ q).trans (hval ⟨x, hx⟩)) z.property]
    have hc : fastAxialDerivation (A).d (qIn * U) z q =
        latticeAxialDerivative (A).d (latticeConv
          (incidentLineCoefficients (A) i (incidentWave N Λ lam i) z.val.1 z.val.2
            (angularOffset N i)) (W i z)) q := by
      have hl := lattice_axial_derivative_incident_conv_eq_on_incident hN hΛ hQ
        (hslab.trans z.property.1) z.val.2 hs i hi
      rw [(A).restrictAngularLine_transportSum hV hline i z] at hl
      simpa only [latticeAxialDerivative, fastAxialDerivation, fastDirectionalDerivation_apply,
        SlowProfile.mul_apply, hqIn] using hl
    have hp := hproj i z q
    dsimp only at hp
    rw [indicator_of_mem hi] at hp
    rw [← hb, ← hderiv, ← hval, ← hc] at hp
    have hΛpos : 0 < Λ := (by decide : 0 < (4 : ℕ)).trans_le hΛ
    have hbne : b ≠ 0 := Complex.ofReal_ne_zero.mpr
      ((div_pos (pow_pos (Nat.cast_pos.mpr hΛpos) 2) (by norm_num : (0 : ℝ) < 12)).trans_le
        (le_planar_norm_sq_lattice_velocity Λ hq.1)).ne'
    have he := congrArg (fun x : ℂ ↦ -b * x) hp
    change -b * (_ - _ + _) = -b * (-R z q) at he
    rw [mul_add, mul_sub, ← mul_assoc, neg_mul_neg, mul_inv_cancel₀ hbne, one_mul] at he
    linear_combination he
  · have hqoff : q ∈ (A).offIncidentResonances := ⟨hq, fun i hd ↦ hi ⟨i, hq, hd⟩⟩
    have hval (x : profileDomain a) : U x q = V x q :=
      (A).transportSum_apply_of_off_incident hline x hqoff
    have hderiv : directionalDerivation (1, latticeVelocity Λ q.1) U z q =
        directionalDerivation (1, latticeVelocity Λ q.1) V z q := by
      rw [directionalDerivation_apply, directionalDerivation_apply]
      rw [fderivWithin_congr' (s := profileDomain a)
        (f₁ := fun x ↦ U.representative x q) (f := fun x ↦ V.representative x q)
        (fun x hx ↦ (U.representative_apply ⟨x, hx⟩ q).trans
          ((hval ⟨x, hx⟩).trans (V.representative_apply ⟨x, hx⟩ q).symm)) z.property]
    rw [hderiv, hval, fast_axial_incident_mul_eq_zero_of_off_incident
      hN hΛ hQ hslab qIn U z hqIn hs hqoff, mul_zero, sub_zero]
    exact (hoff z q).trans (indicator_of_mem hqoff _)

end ActualIncident

namespace IncidentLabels

variable (labels : IncidentLabels N Λ) {lam : ℝ × ℝ → ℝ}
variable {R : ProfilePoint → WaveLattice → ℂ}

local notation "L" => fun i : AngularIndex N ↦
  labels.incidentLineSolution i a (angularOffset N i) lam (fun z q ↦ -R z q)

/-- The concrete characteristic and covered solvers give the general transport sum. -/
theorem transportSum_eq_resonantVelocity (ha : 0 ≤ a) (hR : RapidProfile a S R)
    (hL : ∀ i, RapidProfile a S (L i)) :
    transportSum (labels.offIncidentVelocity ha (hR.mul_lattice_damping Λ)) hL =
      labels.resonantVelocity ha hR hL := by
  apply SlowProfile.ext
  intro z q
  rw [transportSum_apply, labels.resonant_velocity_apply]

/-- Rapidity of the individual covered outputs and the known source gives
rapidity of the concrete assembled velocity on the same slow domain. -/
theorem rapid_resonantVelocity (ha : 0 ≤ a) (hR : RapidProfile a S R)
    (hL : ∀ i, RapidProfile a S (L i)) :
    RapidProfile a S (labels.resonantVelocity ha hR hL).representative := by
  rw [← labels.transportSum_eq_resonantVelocity ha hR hL]
  exact rapid_transportSum (labels.rapid_off_incident_velocity ha (hR.mul_lattice_damping Λ)) hL

end IncidentLabels

section Residual

variable (hN : 0 < N) (hΛ : 4 ≤ Λ) {δ : ℝ} {lam : ℝ × ℝ → ℝ}
variable {R : ProfilePoint → WaveLattice → ℂ}

local notation "A" => incidentLabels hN hΛ

/-- Inserting the primitive of the concrete sum cancels the order-`i`
residual at every nonzero angular resonance of the actual incident labels. -/
theorem inward_residual_resonantVelocity_eq_zero (ha : 0 ≤ a)
    (hQ : ∀ j, IsIncidentWave N (Λ : ℝ) δ lam j (incidentWave N Λ lam j))
    (hslab : 1 - δ ≤ a) (hlam : ContDiff ℝ ∞ lam)
    (hR : RapidProfile a S R) (hreal : ∀ z ∈ profileDomain a, LatticeConjSymmetric (R z))
    (hsmall : ∀ (j : AngularIndex N), ∀ s ∈ Ici a, ∀ y₀,
      |angularTemporal N j * incidentAmplitude N Λ lam y₀ *
        burgIntegral (angularDamping N Λ j) s| < 1)
    (hL : ∀ j : AngularIndex N, RapidProfile a S
      ((A).incidentLineSolution j a (angularOffset N j) lam (fun z q ↦ -R z q)))
    (ℓ : ℝ) (F H Gb : ℕ → SlowProfile a) {i : ℕ} (hi : 2 ≤ i)
    (z : profileDomain a) {q : WaveLattice} (hq : q ∈ (A).nonzeroAngularResonances)
    (hqIn : ((2 * fastAxialDerivation (A).d (F 0)) z : WaveLattice → ℂ) =
      incidentCoefficients (A) lam z.val.1 z.val.2)
    (hsource : R z q =
      profileResidualCoeff (inwardProfileOperators a (A).P (A).d Λ) (kappa a) (ell a ℓ)
        i F H Gb z q) :
    profileResidualCoeff (inwardProfileOperators a (A).P (A).d Λ) (kappa a) (ell a ℓ)
      i (inwardResonantPotentialUpdate (A).d i F ((A).resonantVelocity ha hR hL)) H Gb z q = 0 := by
  have hΛpos : 0 < Λ := (by decide : 0 < (4 : ℕ)).trans_le hΛ
  have hneg : RapidProfile a S (fun z q ↦ -R z q) := by
    simpa only [neg_mul, one_mul] using hR.smul (-1)
  have hnegreal (x : ProfilePoint) (hx : x ∈ profileDomain a) :
      LatticeConjSymmetric (fun r ↦ -R x r) := by
    intro r
    simp only [hreal x hx r, map_neg]
  have hcovered (j : AngularIndex N) (x : profileDomain a) :
      Function.support ((A).incidentLineSolution j a (angularOffset N j) lam
        (fun w r ↦ -R w r) x) ⊆ (A).incidentResonances j :=
    (A).support_incidentLineSolution j hneg hnegreal x.property.1
      (fun s hs ↦ hsmall j s hs.1)
  have hoff := (A).support_off_incident_velocity ha (hR.mul_lattice_damping Λ)
  have heq := (A).transportSum_eq_resonantVelocity ha hR hL
  let U := (A).resonantVelocity ha hR hL
  have hs (x : profileDomain a) : Function.support (U x : WaveLattice → ℂ) ⊆
      (A).nonzeroAngularResonances := by
    dsimp only [U]
    rw [← heq]
    exact (A).support_transportSum hoff hcovered x
  have hmean (x : profileDomain a) (r : WaveLattice) (hr : r.1 = 0) : U x r = 0 := by
    by_contra hn
    exact (hs x hn).1 hr
  have hres (x : profileDomain a) (r : WaveLattice)
      (hr : latticeInwardSymbol (A).P (A).d Λ r ≠ 0) : U x r = 0 := by
    by_contra hn
    exact hr (hs x hn).2
  apply inward_residual_resonantPotentialUpdate_of_transport (A).P_pos (A).d_pos hΛpos
    ℓ F H Gb hi U hmean hres z hq.1 hq.2
  have ht := transportSum_transport hN hΛ hQ hslab hL hoff hcovered R
    ((A).off_incident_velocity_equation ha (hR.mul_lattice_damping Λ))
    (fun j x r ↦ (A).incidentLineSolution_projected_residual j hN hΛpos hlam hneg
      hnegreal x.property.1 (hsmall j) r) _ z hqIn hq
  dsimp only at ht ⊢
  rw [heq] at ht
  rw [← hsource]
  exact ht

end Residual

end NLW
