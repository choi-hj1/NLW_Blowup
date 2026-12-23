module

public import NLW.Angular.FirstInwardCancellation
public import NLW.Angular.IncidentTransport
public import NLW.Angular.ResonantUpdate

/-! # The inward resonant recursion step

After the joint heat and axial corrections, the projected known residual
drives the characteristic solution on the nonzero angular resonances.
The leading potential supplies the actual incident field in this equation.
-/

public section

open Set
open scoped ContDiff

namespace NLW

open SlowProfile

noncomputable section

/-- The known order-`i` residual after the axial update, projected to the
nonzero angular resonances. Its coefficients are in residual units. -/
@[expose] def inwardResonantKnownResidual {N Λ : ℕ} {a : ℝ}
    (labels : IncidentLabels N Λ) (ℓ : ℝ) (i : ℕ) (F H Gb : ℕ → SlowProfile a) :
    SlowProfile a :=
  mask labels.nonzeroAngularResonances
    (profileResidualCoeff (inwardProfileOperators a labels.P labels.d Λ) (kappa a) (ell a ℓ) i
      (inwardAxialPotentialUpdate labels.P labels.d Λ i F H Gb) H Gb)

/-- On the transport labels the projected source is the unscaled residual. -/
theorem inwardResonantKnownResidual_apply_of_mem {N Λ : ℕ} {a : ℝ}
    (labels : IncidentLabels N Λ) (ℓ : ℝ) (i : ℕ) (F H Gb : ℕ → SlowProfile a)
    (z : profileDomain a) {q : WaveLattice} (hq : q ∈ labels.nonzeroAngularResonances) :
    inwardResonantKnownResidual labels ℓ i F H Gb z q =
      profileResidualCoeff (inwardProfileOperators a labels.P labels.d Λ) (kappa a) (ell a ℓ) i
        (inwardAxialPotentialUpdate labels.P labels.d Λ i F H Gb) H Gb z q := by
  rw [inwardResonantKnownResidual, mask_apply, indicator_of_mem hq]

/-- With the actual leading potential and the quarter bound, the characteristic
velocity solves the normalized equation driven by the projected known residual.
The damping multiplies the residual once, on the right-hand side. -/
theorem InitialProfile.inward_resonant_transport
    {N Λ : ℕ} {a : ℝ} {S : Set (ℝ × ℝ)} {lam : ℝ × ℝ → ℝ}
    (hN : 0 < N) (hΛ : 4 ≤ Λ) (p : InitialProfile a (incidentLabels hN hΛ) lam)
    (hlam : ContDiff ℝ ∞ lam) (hcompact : HasCompactSupport lam)
    (hquarter : ∀ (k : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
      |angularTemporal N k * incidentAmplitude N Λ lam y *
        burgIntegral (angularDamping N Λ k) t| ≤ 1 / 4)
    (ha : 0 ≤ a) (ℓ : ℝ) (i : ℕ) (F H Gb : ℕ → SlowProfile a) (hF₀ : F 0 = p.F0)
    (hR : RapidProfile a S (inwardResonantKnownResidual (incidentLabels hN hΛ) ℓ i F H Gb).representative)
    (hreal : ∀ z : profileDomain a,
      LatticeConjSymmetric (inwardResonantKnownResidual (incidentLabels hN hΛ) ℓ i F H Gb z))
    (z : profileDomain a) {q : WaveLattice} (hq : q ∈ (incidentLabels hN hΛ).nonzeroAngularResonances) :
    let A := incidentLabels hN hΛ
    let D := inwardProfileOperators a A.P A.d Λ
    let U := IncidentLabels.incidentTransportVelocity hN hΛ hlam hcompact hquarter ha hR
    let b : ℂ := (planarNormSq (latticeVelocity Λ q.1) : ℂ)
    directionalDerivation (1, latticeVelocity Λ q.1) U z q + b * U z q -
        b * (z.val.1 : ℂ) ^ 2 * fastAxialDerivation A.d ((2 * fastAxialDerivation A.d (F 0)) * U) z q =
      b * profileResidualCoeff D (kappa a) (ell a ℓ) i
        (inwardAxialPotentialUpdate A.P A.d Λ i F H Gb) H Gb z q := by
  let A := incidentLabels hN hΛ
  let R := inwardResonantKnownResidual A ℓ i F H Gb
  have hsym (w : ProfilePoint) (hw : w ∈ profileDomain a) : LatticeConjSymmetric (R.representative w) := by
    rw [show R.representative w = (R ⟨w, hw⟩ : WaveLattice → ℂ) from
      funext (R.representative_apply ⟨w, hw⟩)]
    exact hreal ⟨w, hw⟩
  have heq := IncidentLabels.incident_transport_velocity_equation_of_eq hN hΛ hlam hcompact
    hquarter ha hR hsym p.qIn z (funext (p.qIn_apply z)) hq
  dsimp only at heq ⊢
  rw [R.representative_apply z, inwardResonantKnownResidual_apply_of_mem _ _ _ _ _ _ z hq] at heq
  rw [hF₀, p.two_mul_fastAxialDerivation_F0]
  exact heq

/-- The inward successor uses the axial mean potential, the radial primitive of
the characteristic velocity, and the principal-symbol correction. It cancels
the full current residual and preserves all earlier residuals and velocities. -/
theorem InitialProfile.inward_resonant_step_of_joint_heat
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
    (hheat : ∀ z : profileDomain a,
      let A := incidentLabels hN hΛ
      let D := inwardProfileOperators a A.P A.d Λ
      let Gb := radialPotentialCoeff a c ℓ
      inwardChartHeatOperator (fun w ↦ (H (i - 2)).representative w 0) z =
        inwardJointHeatSource i (profileVelocity D F H Gb) (profileVelocity D 0 0 Gb) z)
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
    profileResidualCoeff D (kappa a) (ell a ℓ) i F' H Gb = 0 ∧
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
  obtain ⟨hcancel, hpreserve⟩ := inward_resonant_successor_of_joint_heat A.P_pos A.d_pos
    ((by decide : 0 < (4 : ℕ)).trans_le hΛ) ℓ hc hrec F H hi U hUmean hUres hIncidentMean
    (hF₀.symm ▸ p.profilePrincipal_F0_eq_zero) hF hH hheat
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
