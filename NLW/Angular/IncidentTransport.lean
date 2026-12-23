module

public import NLW.Angular.IncidentRapid
public import NLW.Angular.LineCouplingUpdate

import NLW.Angular.LabelDistinct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Rapid transport on the nonzero angular resonances

The covered incident solvers and the off-incident characteristic integral use
the punctured line masks and their complement. On the closed quarter slab,
their sum solves the equation with the full incident convolution.
-/

public section

open Set
open scoped BigOperators ContDiff Interval

namespace NLW

open SlowProfile

namespace IncidentLabels

variable {N Λ : ℕ} {a : ℝ} {S : Set (ℝ × ℝ)}
variable {lam : ℝ × ℝ → ℝ} {R : ProfilePoint → WaveLattice → ℂ}
variable (hN : 0 < N) (hΛ : 4 ≤ Λ)
variable (hlam : ContDiff ℝ ∞ lam) (hcompact : HasCompactSupport lam)
variable (hquarter : ∀ (i : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
  |angularTemporal N i * incidentAmplitude N Λ lam y *
    burgIntegral (angularDamping N Λ i) t| ≤ 1 / 4)

local notation "A" => incidentLabels hN hΛ
local notation "W" => fun i : AngularIndex N ↦
  IncidentLabels.incidentLineSolution A i a (angularOffset N i) lam (fun z q ↦ -R z q)
local notation "C" => fun z : ProfilePoint ↦ incidentCoefficients A lam (Prod.fst z) (Prod.snd z)

private theorem lambda_pos (hΛ : 4 ≤ Λ) : 0 < Λ :=
  (by decide : 0 < (4 : ℕ)).trans_le hΛ

include hquarter in
private theorem incident_parameter_lt_one (i : AngularIndex N) :
    ∀ t ∈ Ici a, ∀ y, |angularTemporal N i * incidentAmplitude N Λ lam y *
      burgIntegral (angularDamping N Λ i) t| < 1 :=
  fun t ht y ↦ (hquarter i t ht y).trans_lt (by norm_num)

private theorem rapid_neg_transport_source (hR : RapidProfile a S R) :
    RapidProfile a S (fun z q ↦ -R z q) := by
  simpa only [neg_mul, one_mul] using hR.smul (-1)

include hlam hcompact hquarter in
/-- A smooth compactly supported envelope gives rapid covered solutions on the
quarter slab, with the same reference set as the forcing. -/
theorem rapid_incident_transport_line (hR : RapidProfile a S R) (i : AngularIndex N) :
    RapidProfile a S (W i) :=
  (A).rapid_incidentLineSolution_of_compact_support i hN (lambda_pos hΛ) hlam hcompact
    (rapid_neg_transport_source hR) (hquarter i)

variable (ha : 0 ≤ a) (hR : RapidProfile a S R)
variable (hreal : ∀ z ∈ profileDomain a, LatticeConjSymmetric (R z))

/-- The velocity built from the actual masked characteristic solutions, with
zero data at the left endpoint. The input is in unnormalized residual units. -/
noncomputable def incidentTransportVelocity : SlowProfile a :=
  (A).resonantVelocity ha hR (rapid_incident_transport_line hN hΛ hlam hcompact hquarter hR)

local notation "U" => incidentTransportVelocity hN hΛ hlam hcompact hquarter ha hR

/-- The coefficient formula resolves the velocity into the damped characteristic
on the off-incident mask and the covered solutions on the incident masks. -/
theorem incident_transport_velocity_apply (z : profileDomain a) (q : WaveLattice) :
    U z q = (A).offIncidentVelocity ha (hR.mul_lattice_damping Λ) z q + ∑ i, W i z q :=
  (A).resonant_velocity_apply ha hR _ z q

/-- The velocity preserves all rapid slow and lattice weights of the forcing. -/
theorem rapid_incident_transport_velocity : RapidProfile a S (U).representative := by
  have hline := rapid_incident_transport_line hN hΛ hlam hcompact hquarter hR
  let V := (A).offIncidentVelocity ha (hR.mul_lattice_damping Λ)
  have hsum := ((A).rapid_off_incident_velocity ha (hR.mul_lattice_damping Λ)).add
    (RapidProfile.finset_sum (I := Finset.univ) (fun i _ ↦ hline i))
  apply hsum.congr
  intro z hz
  funext q
  rw [(U).representative_apply ⟨z, hz⟩ q,
    incident_transport_velocity_apply]
  exact congrArg (fun c ↦ c + ∑ i, W i z q) (V.representative_apply ⟨z, hz⟩ q).symm

include hreal in
/-- Only nonzero angular resonances occur in the velocity. -/
theorem support_incident_transport_velocity (z : profileDomain a) :
    Function.support (U z : WaveLattice → ℂ) ⊆ (A).nonzeroAngularResonances :=
  (A).support_resonant_velocity hreal (incident_parameter_lt_one hquarter) ha hR _ z

include hreal in
/-- Conjugate-symmetric forcing gives a conjugate-symmetric transport velocity. -/
theorem conj_symmetric_incident_transport_velocity (z : profileDomain a) :
    LatticeConjSymmetric (U z) :=
  (A).conj_symmetric_resonant_velocity hreal ha hR _ z

/-- All velocity coefficients vanish at the initial boundary. -/
theorem incident_transport_velocity_initial (y : ℝ × ℝ) (q : WaveLattice) :
    U ⟨(a, y), le_rfl, mem_univ _⟩ q = 0 := by
  rw [incident_transport_velocity_apply, (A).off_incident_velocity_initial, zero_add]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  exact congrFun ((A).incidentLineSolution_initial i (κ₀ := a) (y := y)) q

include hN hΛ in
private theorem incident_damping_pos (i : AngularIndex N) : 0 < angularDamping N Λ i :=
  (div_pos (pow_pos (Nat.cast_pos.mpr (lambda_pos hΛ)) 2) (by norm_num)).trans_le
    (angular_damping_bounds hN Λ i).1

include hlam hcompact hquarter in
/-- The full incident coefficients are rapid for distance to the envelope support
on every closed quarter slab. -/
theorem rapid_incident_coefficients_on_quarter :
    RapidProfile a (tsupport lam) C := by
  let M : ℝ := 245760 / ((Λ : ℝ) ^ 2 * (N : ℝ))
  have heq : incidentAmplitude N Λ lam = fun y ↦ M • lam y := by
    funext y
    simp only [incidentAmplitude, smul_eq_mul, M]
    ring
  have hsmooth := hlam.const_smul M
  have hsupp : tsupport (incidentAmplitude N Λ lam) ⊆ tsupport lam := by
    rw [heq]
    exact tsupport_smul_subset_right (fun _ ↦ M) lam
  have hcomp : HasCompactSupport (incidentAmplitude N Λ lam) := by
    rw [heq]
    exact hcompact.smul_left (f := fun _ ↦ M)
  apply RapidProfile.finset_sum (I := Finset.univ)
  intro i _
  apply rapid_profile_burgWave_line ((A).angular_ne_zero i) (incident_damping_pos hN hΛ i)
    (heq.symm ▸ hsmooth) hsupp
  · intro m
    obtain ⟨D, hD, hbound⟩ := hcomp.exists_bound_iteratedFDeriv (heq.symm ▸ hsmooth) m
    exact ⟨D, hD, hbound m le_rfl⟩
  · intro z hz
    exact hquarter i z.1 hz.1 _

/-- The bundled incident factor is the actual shifted incident Fourier series. -/
noncomputable def incidentTransportBackground : SlowProfile a :=
  ofRapid C (rapid_incident_coefficients_on_quarter hN hΛ hlam hcompact hquarter)

/-- Evaluation of the bundled background gives the full incident coefficient. -/
theorem incident_transport_background_apply (z : profileDomain a) (q : WaveLattice) :
    incidentTransportBackground hN hΛ hlam hcompact hquarter z q = C z q :=
  ofRapid_apply _ _ z q

local notation "Cᵢ" => fun (i : AngularIndex N) (z : ProfilePoint) ↦
  incidentLineCoefficients A i (incidentWave N Λ lam i)
    (Prod.fst z) (Prod.snd z) (angularOffset N i)

include hquarter in
private theorem support_incident_factor_on_quarter (i : AngularIndex N) (z : profileDomain a) :
    Function.support (Cᵢ i z) ⊆ (A).incidentResonances i := by
  have hsmall := incident_parameter_lt_one hquarter i z.val.1 z.property.1
    (z.val.2 - (z.val.1 - 1) • incidentVelocity N Λ i)
  let Q : ℝ → ℝ := fun θ ↦ incidentWave N Λ lam i (z.val.1, z.val.2, θ)
  have hper : Function.Periodic Q (2 * Real.pi) := periodic_burgWave hsmall
  have hmean : (∫ θ in (0 : ℝ)..(2 * Real.pi), Q θ) = 0 :=
    integral_burgWave_eq_zero hsmall
  have hshift : (∫ θ in (0 : ℝ)..(2 * Real.pi), (Q (θ + angularOffset N i) : ℂ)) = 0 := by
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_comp_add_right Q,
      zero_add, add_comm (2 * Real.pi) (angularOffset N i),
      hper.intervalIntegral_add_eq (angularOffset N i) 0, zero_add, hmean, Complex.ofReal_zero]
  intro r hr
  obtain ⟨hres, hangular⟩ :=
    support_line_wave_coefficients_subset ((A).angular_ne_zero i)
      ((A).inward_symbol_eq_zero i) hshift hr
  refine ⟨⟨hangular, hres⟩, ?_⟩
  obtain ⟨k, rfl⟩ := support_line_embedding_subset _ _ hr
  let v := ((A).q i).1
  change v.1 * (k * v.2) - v.2 * (k * v.1) = 0
  ring

include hquarter in
/-- The actual incident background has no mean or nonresonant coefficients on
the quarter slab. -/
theorem support_incident_coefficients_on_quarter (z : profileDomain a) :
    Function.support (C z) ⊆ (A).nonzeroAngularResonances := by
  intro q hq
  by_contra hr
  apply hq
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_contra hi
  exact hr (support_incident_factor_on_quarter hN hΛ hquarter i z hi).1

private theorem transport_det_zero_comm {v w : ℤ × ℤ} :
    angularLabelDet v w = 0 ↔ angularLabelDet w v = 0 := by
  have h : angularLabelDet v w = -angularLabelDet w v := by
    unfold angularLabelDet
    ring
  rw [h, neg_eq_zero]

private theorem transport_det_zero_iff_of_collinear {v w : ℤ × ℤ}
    (hv : v ≠ 0) (hw : w ≠ 0) (hvw : angularLabelDet v w = 0) (r : ℤ × ℤ) :
    angularLabelDet v r = 0 ↔ angularLabelDet w r = 0 := by
  constructor
  · intro hvr
    by_contra hwr
    exact hv (angular_label_eq_zero_of_det_eq_zero hwr
      (transport_det_zero_comm.mp hvw) (transport_det_zero_comm.mp hvr))
  · intro hwr
    by_contra hvr
    exact hw (angular_label_eq_zero_of_det_eq_zero hvr hvw (transport_det_zero_comm.mp hwr))

include hquarter in
private theorem restrict_incident_coefficients_on_quarter (i : AngularIndex N)
    (z : profileDomain a) : restrictAngularLine ((A).q i).1 (C z) = Cᵢ i z := by
  classical
  funext r
  by_cases hd : angularLabelDet ((A).q i).1 r.1 = 0
  · rw [restrictAngularLine, ite_eq_left hd]
    change (∑ j, Cᵢ j z r) = Cᵢ i z r
    refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hji ↦ ?_
    by_contra hj
    have hm := support_incident_factor_on_quarter hN hΛ hquarter j z hj
    exact hm.1.1 (angular_label_eq_zero_of_det_eq_zero
      ((A).angular_label_det_ne_zero hji.symm) hd hm.2)
  · rw [restrictAngularLine, ite_eq_right hd]
    by_contra hi
    exact hd (support_incident_factor_on_quarter hN hΛ hquarter i z (Ne.symm hi)).2

private theorem conv_restrict_of_nonzero_angular_support {f g : WaveLattice → ℂ}
    (hf : Function.support f ⊆ (A).nonzeroAngularResonances)
    (hg : Function.support g ⊆ (A).nonzeroAngularResonances)
    {q : WaveLattice} (hq : q ∈ (A).nonzeroAngularResonances) :
    latticeConv f g q =
      latticeConv (restrictAngularLine q.1 f) (restrictAngularLine q.1 g) q :=
  lattice_conv_eq_restrict_angular_line_of_resonant_support (A).P_pos (lambda_pos hΛ)
    (fun _ hr ↦ not_not.mp fun hn ↦ (hf hn).1 hr)
    (fun _ hr ↦ not_not.mp fun hn ↦ (hg hn).1 hr)
    (fun _ hr ↦ not_not.mp fun hn ↦ hr (hf hn).2)
    (fun _ hr ↦ not_not.mp fun hn ↦ hr (hg hn).2) hq.1 hq.2

variable (qIn : SlowProfile a) (z : profileDomain a)

include hlam hcompact hquarter ha hR hreal in
private theorem incident_transport_coupling (i : AngularIndex N)
    (hqIn : (qIn z : WaveLattice → ℂ) = incidentCoefficients (A) lam z.val.1 z.val.2)
    {q : WaveLattice} (hq : q ∈ (A).incidentResonances i) :
    fastAxialDerivation (A).d (qIn * U) z q =
      latticeAxialDerivative (A).d (latticeConv (Cᵢ i z) (W i z)) q := by
  let hline := rapid_incident_transport_line hN hΛ hlam hcompact hquarter hR
  have hrestrict (f : WaveLattice → ℂ) :
      restrictAngularLine q.1 f = restrictAngularLine ((A).q i).1 f := by
    funext r
    simp only [restrictAngularLine,
      ← transport_det_zero_iff_of_collinear ((A).angular_ne_zero i) hq.1.1 hq.2 r.1]
  have hU : restrictAngularLine ((A).q i).1 (U z) = W i z := by
    have hW : Function.support (W i z) ⊆ (A).incidentResonances i :=
      (A).support_incidentLineSolution i (rapid_neg_transport_source hR)
        (fun w hw s ↦ by simp only [hreal w hw s, map_neg]) z.property.1
        (fun t ht ↦ incident_parameter_lt_one hquarter i t ht.1)
    funext r
    by_cases hd : angularLabelDet ((A).q i).1 r.1 = 0
    · rw [restrictAngularLine, ite_eq_left hd]
      by_cases hr : r ∈ (A).nonzeroAngularResonances
      · exact (A).resonant_velocity_apply_of_incident hreal (incident_parameter_lt_one hquarter)
          ha hR hline z i ⟨hr, hd⟩
      · have hzU : U z r = 0 := not_not.mp fun hn ↦ hr
          (support_incident_transport_velocity hN hΛ hlam hcompact hquarter ha hR hreal z hn)
        rw [hzU]
        by_contra hn
        exact hr (hW (Ne.symm hn)).1
    · rw [restrictAngularLine, ite_eq_right hd]
      by_contra hn
      exact hd (hW (Ne.symm hn)).2
  have hc := conv_restrict_of_nonzero_angular_support hN hΛ
    (support_incident_coefficients_on_quarter hN hΛ hquarter z)
    (support_incident_transport_velocity hN hΛ hlam hcompact hquarter ha hR hreal z) hq.1
  rw [hrestrict, hrestrict, restrict_incident_coefficients_on_quarter hN hΛ hquarter, hU] at hc
  simp only [fastAxialDerivation, fastDirectionalDerivation_apply, SlowProfile.mul_apply,
    hqIn, latticeAxialDerivative, hc]

include hlam hcompact hquarter ha hR hreal in
private theorem off_incident_transport_coupling
    (hqIn : (qIn z : WaveLattice → ℂ) = incidentCoefficients (A) lam z.val.1 z.val.2)
    {q : WaveLattice}
    (hq : q ∈ (A).offIncidentResonances) :
    fastAxialDerivation (A).d (qIn * U) z q = 0 := by
  have hzero : restrictAngularLine q.1 (C z) = 0 := by
    funext r
    by_cases hd : angularLabelDet q.1 r.1 = 0
    · rw [restrictAngularLine, ite_eq_left hd, Pi.zero_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_contra hi
      have hm := support_incident_factor_on_quarter hN hΛ hquarter i z hi
      exact hm.1.1 (angular_label_eq_zero_of_det_eq_zero (hq.2 i) hm.2 hd)
    · simp only [restrictAngularLine, ite_eq_right hd, Pi.zero_apply]
  have hc := conv_restrict_of_nonzero_angular_support hN hΛ
    (support_incident_coefficients_on_quarter hN hΛ hquarter z)
    (support_incident_transport_velocity hN hΛ hlam hcompact hquarter ha hR hreal z) hq.1
  rw [hzero] at hc
  simp only [fastAxialDerivation, fastDirectionalDerivation_apply, SlowProfile.mul_apply,
    hqIn, hc]
  simp only [latticeConv, Pi.zero_apply, zero_mul, tsum_zero, mul_zero]

include hlam hcompact hquarter ha hR hreal in
/-- At every nonzero angular resonance the actual velocity solves the normalized
transport equation with the full incident product. Any bundled background with
the actual slice coefficients gives this identity. -/
theorem incident_transport_velocity_equation_of_eq
    (hqIn : (qIn z : WaveLattice → ℂ) = incidentCoefficients (A) lam z.val.1 z.val.2)
    {q : WaveLattice}
    (hq : q ∈ (A).nonzeroAngularResonances) :
    let b : ℂ := (planarNormSq (latticeVelocity Λ q.1) : ℂ)
    directionalDerivation (1, latticeVelocity Λ q.1) U z q + b * U z q -
      b * (z.val.1 : ℂ) ^ 2 * fastAxialDerivation (A).d (qIn * U) z q = b * R z q := by
  intro b
  let hline := rapid_incident_transport_line hN hΛ hlam hcompact hquarter hR
  have hsmall := incident_parameter_lt_one hquarter
  by_cases hi : ∃ i, q ∈ (A).incidentResonances i
  · obtain ⟨i, hi⟩ := hi
    have hval (x : profileDomain a) : U x q = W i x q :=
      (A).resonant_velocity_apply_of_incident hreal hsmall ha hR hline x i hi
    have hv : latticeVelocity Λ q.1 = incidentVelocity N Λ i := by
      obtain ⟨k, hk, rfl⟩ := ((A).mem_incident_resonances_iff i).mp hi
      exact (A).primitive_harmonic_velocity_eq i hk
    have hb : b = (angularDamping N Λ i : ℂ) :=
      congrArg Complex.ofReal ((A).damping_eq_of_incident hN i hi)
    have hderiv : directionalDerivation (1, latticeVelocity Λ q.1) U z q =
        fderivWithin ℝ (fun x ↦ W i x q) (profileDomain a) z (1, incidentVelocity N Λ i) := by
      rw [hv, directionalDerivation_apply]
      rw [fderivWithin_congr' (s := profileDomain a) (f₁ := fun x ↦ (U).representative x q)
        (f := fun x ↦ W i x q)
        (fun x hx ↦ ((U).representative_apply ⟨x, hx⟩ q).trans (hval ⟨x, hx⟩)) z.property]
    have hp := (A).incidentLineSolution_projected_residual i hN (lambda_pos hΛ)
      (φ := angularOffset N i) (y := z.val.2) hlam (rapid_neg_transport_source hR)
      (fun x hx r ↦ by simp only [hreal x hx r, map_neg]) z.property.1 (hsmall i) q
    dsimp only at hp
    rw [indicator_of_mem hi, ← hb, ← hderiv] at hp
    change -b⁻¹ * directionalDerivation (1, latticeVelocity Λ q.1) U z q -
      W i z q + (z.val.1 : ℂ) ^ 2 *
        latticeAxialDerivative (A).d (latticeConv (Cᵢ i z) (W i z)) q = -R z q at hp
    rw [← hval z,
      ← incident_transport_coupling hN hΛ hlam hcompact hquarter ha hR hreal qIn z i hqIn hi] at hp
    have hbne : b ≠ 0 := by
      rw [hb]
      exact Complex.ofReal_ne_zero.mpr (incident_damping_pos hN hΛ i).ne'
    have he := congrArg (fun x : ℂ ↦ -b * x) hp
    change -b * (_ - _ + _) = -b * (-R z q) at he
    rw [mul_add, mul_sub, ← mul_assoc, neg_mul_neg, mul_inv_cancel₀ hbne, one_mul] at he
    linear_combination he
  · have hqoff : q ∈ (A).offIncidentResonances := ⟨hq, fun i hd ↦ hi ⟨i, hq, hd⟩⟩
    let V := (A).offIncidentVelocity ha (hR.mul_lattice_damping Λ)
    have hval (x : profileDomain a) : U x q = V x q :=
      (A).resonant_velocity_apply_of_off_incident hreal hsmall ha hR hline x hqoff
    have hderiv : directionalDerivation (1, latticeVelocity Λ q.1) U z q =
        directionalDerivation (1, latticeVelocity Λ q.1) V z q := by
      rw [directionalDerivation_apply, directionalDerivation_apply]
      rw [fderivWithin_congr' (s := profileDomain a) (f₁ := fun x ↦ (U).representative x q)
        (f := fun x ↦ V.representative x q)
        (fun x hx ↦ ((U).representative_apply ⟨x, hx⟩ q).trans
          ((hval ⟨x, hx⟩).trans (V.representative_apply ⟨x, hx⟩ q).symm)) z.property]
    rw [hderiv, hval z,
      off_incident_transport_coupling hN hΛ hlam hcompact hquarter ha hR hreal qIn z hqIn hqoff,
      mul_zero, sub_zero]
    exact ((A).off_incident_velocity_equation ha (hR.mul_lattice_damping Λ) z q).trans
      (indicator_of_mem hqoff _)

include hreal in
/-- The constructed velocity and the constructed background satisfy normalized
transport at every nonzero angular resonance, including the initial boundary. -/
theorem incident_transport_velocity_equation (z : profileDomain a) {q : WaveLattice}
    (hq : q ∈ (A).nonzeroAngularResonances) :
    let b : ℂ := (planarNormSq (latticeVelocity Λ q.1) : ℂ)
    directionalDerivation (1, latticeVelocity Λ q.1) U z q + b * U z q -
      b * (z.val.1 : ℂ) ^ 2 * fastAxialDerivation (A).d
        (incidentTransportBackground hN hΛ hlam hcompact hquarter * U) z q = b * R z q :=
  incident_transport_velocity_equation_of_eq hN hΛ hlam hcompact hquarter ha hR hreal _ z
    (funext (incident_transport_background_apply hN hΛ hlam hcompact hquarter z)) hq

end IncidentLabels

end NLW
