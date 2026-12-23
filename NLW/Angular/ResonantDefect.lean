module

public import NLW.Angular.ResonantStep

import NLW.Angular.ResidualIncrement
import Mathlib.Tactic.Ring

/-! # Inward resonant recursion with a joint heat defect

The axial, transport, and principal updates resolve the nonzero lattice labels.
The joint label records the discrepancy between the flat chart heat operator
applied to the supplied slow potential and the source from earlier velocities.
-/

public section

open Set
open scoped ContDiff

namespace NLW

open SlowProfile

noncomputable section

variable {a : ℝ} {P d Λ : ℕ}

/-- With an exact radial background, the joint residual is twice the source
minus twice the flat chart heat operator on the supplied slow potential. -/
theorem inward_residual_joint_eq_heat_defect (P d Λ : ℕ) (ℓ : ℝ)
    {c : ℕ → ℝ} (hc : c 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    (F H : ℕ → SlowProfile a) {i : ℕ} (hi : 2 ≤ i)
    (hF : ∀ j < i - 1, ∀ z : profileDomain a, F j z 0 = 0) (z : profileDomain a) :
    let D := inwardProfileOperators a P d Λ
    let Gb := radialPotentialCoeff a c ℓ
    profileResidualCoeff D (kappa a) (ell a ℓ) i F H Gb z 0 =
      2 * (inwardJointHeatSource i (profileVelocity D F H Gb) (profileVelocity D 0 0 Gb) z -
        inwardChartHeatOperator (fun w ↦ (H (i - 2)).representative w 0) z) := by
  let D := inwardProfileOperators a P d Λ
  let Gb := radialPotentialCoeff a c ℓ
  have hj : i - 2 < i - 1 := by omega
  have hEval := inward_profile_is_fourier_evaluation P d Λ z
  have hres := hEval.residual_sub_radial_apply_of_fst_eq_zero
    (kappa a) (ell a ℓ) F H Gb hi (m := 0) rfl
  rw [show profileResidualCoeff D (kappa a) (ell a ℓ) i 0 0 Gb = 0 from
      inward_radial_profileResidualCoeff_eq_zero P d Λ hc hrec ℓ i,
    sub_zero, lattice_axial_derivative_zero, add_zero] at hres
  have hLap : profileLaplacian D (H (i - 2) + F (i - 2)) =
      profileLaplacian D (H (i - 2)) + profileLaplacian D (F (i - 2)) := by
    simp only [profileLaplacian, map_add]
    ac_rfl
  have hfast : D.fast (F (i - 1)) z 0 = 0 := by
    change SlowProfile.eval z (D.fast (F (i - 1))) 0 = 0
    rw [hEval.fast_apply, lattice_axial_derivative_zero]
  have hslow : D.slow (F (i - 2)) z 0 = 0 :=
    inward_slow_apply_joint_eq_zero P d Λ F hF hj z
  have hvel : profileVelocity D F H 0 i z 0 = 2 * D.slow (H (i - 2)) z 0 := by
    simp only [profileVelocity, profilePotential, ite_eq_left hi,
      ite_eq_left (show 1 ≤ i by omega), Pi.zero_apply, zero_add,
      two_mul, SlowProfile.add_apply, map_add, hfast, hslow, add_zero]
  rw [hLap, map_add, RapidSeries.add_apply] at hres
  change profileResidualCoeff D (kappa a) (ell a ℓ) i F H Gb z 0 =
    D.slow _ z 0 + (profileLaplacian D (H (i - 2)) z 0 +
      profileLaplacian D (F (i - 2)) z 0) / 2 - profileVelocity D F H 0 i z 0 at hres
  rw [inward_laplacian_apply_joint_eq_zero P d Λ F hF hj z, add_zero, hvel] at hres
  dsimp only
  rw [inward_chart_heat_operator_eq P d Λ (H (i - 2)) _
      ((H (i - 2)).locallyRapid_representative.contDiffOn 0)
      (fun w ↦ (H (i - 2)).representative_apply w 0) z]
  unfold inwardJointHeatSource
  rw [← inward_profile_logCoeff_eq_truncate P d Λ F H Gb i,
    ← inward_profile_logCoeff_eq_truncate P d Λ 0 0 Gb i]
  change _ = 2 * (D.slow _ z 0 / 2 - (D.slow _ z 0 - _))
  rw [hres]
  ring

/-- Principal division cancels the residual on nonresonant labels and
preserves its value on each resonant label. -/
theorem profileResidualCoeff_inwardPrincipalUpdate_apply (hP : 0 < P) (hd : 0 < d)
    (ℓ : ℝ) (i : ℕ) (F H Gb : ℕ → SlowProfile a)
    (z : profileDomain a) (q : WaveLattice) :
    let D := inwardProfileOperators a P d Λ
    profileResidualCoeff D (kappa a) (ell a ℓ) i
      (inwardPrincipalUpdate P d Λ hP hd ℓ i F H Gb) H Gb z q =
        if latticeInwardSymbol P d Λ q = 0
        then profileResidualCoeff D (kappa a) (ell a ℓ) i F H Gb z q else 0 := by
  dsimp only
  rw [profileResidualCoeff_eq_add_of_agree_below _ _ _ H Gb
    (fun _ hk ↦ inwardPrincipalUpdate_of_ne hP hd ℓ F H Gb hk.ne),
    SlowProfile.add_apply]
  rw [show ∀ u v : SlowProfile a, (u - v) z q = u z q - v z q from
    fun u v ↦ by
      change SlowProfile.eval z (u - v) q = _
      rw [map_sub, RapidSeries.sub_apply, SlowProfile.eval_apply, SlowProfile.eval_apply]]
  rw [inward_profile_principal_apply, inward_profile_principal_apply,
    inwardPrincipalUpdate_self, SlowProfile.add_apply, inwardPrincipalCorrection_apply]
  by_cases hr : latticeInwardSymbol P d Λ q = 0
  · simp only [hr, ite_true, Complex.ofReal_zero, zero_mul, sub_self, add_zero]
  · rw [ite_eq_right hr, mul_add, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr),
      add_sub_cancel_left, add_neg_cancel]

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

/-- The axial and resonant updates preserve earlier residuals and velocities.
The current residual vanishes away from the joint label, where it equals the
flat heat discrepancy in residual units. -/
theorem inward_resonant_successor_with_defect (hP : 0 < P) (hd : 0 < d) (hΛ : 0 < Λ)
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
    (∀ (z : profileDomain a) (q : WaveLattice),
      profileResidualCoeff D (kappa a) (ell a ℓ) i F' H Gb z q =
        if q = 0 then
          2 * (inwardJointHeatSource i (profileVelocity D F H Gb) (profileVelocity D 0 0 Gb) z -
            inwardChartHeatOperator (fun w ↦ (H (i - 2)).representative w 0) z)
        else 0) ∧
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
  have hFaMean (z : profileDomain a) (q : WaveLattice) (hq : q.1 = 0) :
      Fa 0 z q = 0 := by
    rw [hzero]
    exact hIncidentMean z q hq
  have hFaRes : profilePrincipal (inwardProfileOperators a P d Λ) (Fa 0) = 0 := by
    rw [hzero]
    exact hIncidentRes
  refine ⟨?_, fun j hj ↦ ⟨?_, ?_⟩⟩
  · intro z q
    rw [inwardResonantSuccessor, profileResidualCoeff_inwardPrincipalUpdate_apply]
    by_cases hr : latticeInwardSymbol P d Λ q = 0
    · rw [ite_eq_left hr]
      by_cases hq : q.1 = 0
      · rw [inward_residual_resonantPotentialUpdate_mean hP hd hΛ ℓ Fa H Gb hi U hUmean hUres
          hFaMean hFaRes z hq]
        by_cases hs : q.2 = 0
        · have he : q = 0 := Prod.ext hq hs
          rw [he, ite_eq_left rfl, inward_residual_joint_eq_heat_defect P d Λ ℓ hc hrec Fa H hi
            (fun j hj w ↦ by rw [hearly j hj]; exact hF j hj w) z]
          rw [inward_joint_heat_source_eq_of_earlier_potentials P d Λ Gb hearly
            (fun _ _ ↦ rfl) z]
        · rw [ite_eq_right (fun h : q = 0 ↦ hs (congrArg Prod.snd h))]
          exact inward_axial_residual_update_eq_zero hP hd ℓ F H Gb hi z ⟨hq, hs⟩
            (hIncidentMean z) hIncidentRes hH hGb
      · rw [ite_eq_right (fun h : q = 0 ↦ hq (congrArg Prod.fst h))]
        exact inward_residual_resonantPotentialUpdate_of_transport hP hd hΛ ℓ Fa H Gb hi
          U hUmean hUres z hq hr (by simpa only [hzero] using htransport z q hq hr)
    · rw [ite_eq_right hr, ite_eq_right]
      intro hq
      apply hr
      rw [hq]
      simp [latticeInwardSymbol, quadValue, planarNormSq]
  · unfold inwardResonantSuccessor
    rw [profileResidualCoeff_inwardPrincipalUpdate_of_lt hP hd ℓ _ H Gb hj,
      inward_residual_resonantPotentialUpdate_of_lt ℓ Fa H Gb hi hj U hUres]
    exact inwardAxialPotentialUpdate_preserves ℓ F H Gb hi hj
  · exact (profileVelocity_inwardResonantSuccessor_of_lt hP hd ℓ Fa H Gb U hj).trans
      (profileVelocity_eq_of_agree_below _ H Gb (i := i - 1) (by omega) hearly)

/-- The inward step with the actual incident transport cancels the current
residual on every nonzero label. At the joint label it records the flat heat
discrepancy, allowing arbitrary supplied slow potentials with the specified
mode support. Earlier residuals and velocities and the transport outputs
are preserved. -/
theorem InitialProfile.inward_resonant_step_with_defect
    {N Λ : ℕ} {a : ℝ} {S : Set (ℝ × ℝ)} {lam : ℝ × ℝ → ℝ}
    (hN : 0 < N) (hΛ : 4 ≤ Λ) (p : InitialProfile a (incidentLabels hN hΛ) lam)
    (hlam : ContDiff ℝ ∞ lam) (hcompact : HasCompactSupport lam)
    (hquarter : ∀ (k : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
      |angularTemporal N k * incidentAmplitude N Λ lam y *
        burgIntegral (angularDamping N Λ k) t| ≤ 1 / 4)
    (ha : 0 ≤ a) (ℓ : ℝ) {c : ℕ → ℝ} (hc : c 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    (F H : ℕ → SlowProfile a) {i : ℕ} (hi : 2 ≤ i) (hF₀ : F 0 = p.F0)
    (hF : ∀ j < i - 1, ∀ z : profileDomain a, F j z 0 = 0)
    (hH : ∀ (z : profileDomain a) q, q ≠ 0 → H (i - 2) z q = 0)
    (hR : RapidProfile a S
      (inwardResonantKnownResidual (incidentLabels hN hΛ) ℓ i F H (radialPotentialCoeff a c ℓ)).representative)
    (hreal : ∀ z : profileDomain a, LatticeConjSymmetric
      (inwardResonantKnownResidual (incidentLabels hN hΛ) ℓ i F H (radialPotentialCoeff a c ℓ) z)) :
    let A := incidentLabels hN hΛ
    let D := inwardProfileOperators a A.P A.d Λ
    let Gb := radialPotentialCoeff a c ℓ
    let Fa := inwardAxialPotentialUpdate A.P A.d Λ i F H Gb
    let U := IncidentLabels.incidentTransportVelocity hN hΛ hlam hcompact hquarter ha hR
    let F' := inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ i Fa H Gb U
    (∀ (z : profileDomain a) (q : WaveLattice),
      profileResidualCoeff D (kappa a) (ell a ℓ) i F' H Gb z q =
        if q = 0 then
          2 * (inwardJointHeatSource i (profileVelocity D F H Gb) (profileVelocity D 0 0 Gb) z -
            inwardChartHeatOperator (fun w ↦ (H (i - 2)).representative w 0) z)
        else 0) ∧
      (∀ j < i, profileResidualCoeff D (kappa a) (ell a ℓ) j F' H Gb =
        profileResidualCoeff D (kappa a) (ell a ℓ) j F H Gb ∧
        profileVelocity D F' H Gb j = profileVelocity D F H Gb j) ∧
      (∀ j, j ≠ i → j ≠ i - 1 → F' j = F j) ∧
      RapidProfile a S U.representative ∧
      (∀ z : profileDomain a, LatticeConjSymmetric (U z)) ∧
      (∀ (y : ℝ × ℝ) (q : WaveLattice), U ⟨(a, y), le_rfl, mem_univ _⟩ q = 0) := by
  let A := incidentLabels hN hΛ
  let Gb := radialPotentialCoeff a c ℓ
  let Fa := inwardAxialPotentialUpdate A.P A.d Λ i F H Gb
  let R := inwardResonantKnownResidual A ℓ i F H Gb
  let U := IncidentLabels.incidentTransportVelocity hN hΛ hlam hcompact hquarter ha hR
  have hsym (w : ProfilePoint) (hw : w ∈ profileDomain a) : LatticeConjSymmetric (R.representative w) := by
    rw [show R.representative w = (R ⟨w, hw⟩ : WaveLattice → ℂ) from
      funext (R.representative_apply ⟨w, hw⟩)]
    exact hreal ⟨w, hw⟩
  have hsupp (z : profileDomain a) :
      Function.support (U z : WaveLattice → ℂ) ⊆ A.nonzeroAngularResonances :=
    IncidentLabels.support_incident_transport_velocity hN hΛ hlam hcompact hquarter ha hR hsym z
  have hUmean (z : profileDomain a) (q : WaveLattice) (hq : q.1 = 0) : U z q = 0 :=
    not_not.mp fun h ↦ (hsupp z h).1 hq
  have hUres (z : profileDomain a) (q : WaveLattice)
      (hq : latticeInwardSymbol A.P A.d Λ q ≠ 0) : U z q = 0 :=
    not_not.mp fun h ↦ hq (hsupp z h).2
  have hIncidentMean (z : profileDomain a) (q : WaveLattice) (hq : q.1 = 0) : F 0 z q = 0 := by
    rw [hF₀]
    exact not_not.mp fun h ↦ (p.support_F0 z h).2.1 hq
  obtain ⟨hcancel, hpreserve⟩ := inward_resonant_successor_with_defect A.P_pos A.d_pos
    ((by decide : 0 < (4 : ℕ)).trans_le hΛ) ℓ hc hrec F H hi U hUmean hUres hIncidentMean
    (hF₀.symm ▸ p.profilePrincipal_F0_eq_zero) hF hH
    (fun z q hq hr ↦ p.inward_resonant_transport hN hΛ hlam hcompact hquarter ha ℓ i F H Gb
      hF₀ hR hreal z ⟨hq, hr⟩)
  refine ⟨hcancel, hpreserve, ?_,
    IncidentLabels.rapid_incident_transport_velocity hN hΛ hlam hcompact hquarter ha hR,
    IncidentLabels.conj_symmetric_incident_transport_velocity hN hΛ hlam hcompact hquarter ha hR hsym,
    IncidentLabels.incident_transport_velocity_initial hN hΛ hlam hcompact hquarter ha hR⟩
  intro j hj hj'
  change inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ i Fa H Gb U j = F j
  rw [inwardResonantSuccessor_of_ne A.P_pos A.d_pos ℓ Fa H Gb U hj hj']
  exact Function.update_of_ne hj' _ _

end

end NLW
