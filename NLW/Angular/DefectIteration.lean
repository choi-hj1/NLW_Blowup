module

public import NLW.Angular.JointIteration

import NLW.Angular.ResonantDefect

/-! # Finite inward iteration with a joint heat defect

The normalized inward updates can be iterated with a prescribed slow joint
family. The residual at the joint label records the error in the flat chart
heat equation, while all nonzero labels are resolved at each step.
-/

public section

open Set
open scoped ContDiff ComplexConjugate Topology

namespace NLW

open SlowProfile

/-- A finite inward stage with all nonzero labels resolved through order `i`. -/
structure InwardDefectStage {N Λ : ℕ} {a : ℝ} {labels : IncidentLabels N Λ}
    {lam : ℝ × ℝ → ℝ} (p : InitialProfile a labels lam) (ℓ : ℝ)
    (F H Gb : ℕ → SlowProfile a) (i : ℕ) : Prop where
  /-- The leading coefficient is the incident potential. -/
  leading : F 0 = p.F0
  /-- The oscillatory family has zero joint Fourier constant. -/
  joint_zero : ∀ j, ∀ z : profileDomain a, F j z 0 = 0
  /-- Every coefficient is rapid and conjugate-symmetric. -/
  regular : ∀ j, RapidProfile a (tsupport lam) (F j).representative ∧
    ∀ z : profileDomain a, LatticeConjSymmetric (F j z)
  /-- The full residual vanishes at orders zero and one within the stage. -/
  residual_low_zero : ∀ j ≤ i, j ≤ 1 →
    profileResidualCoeff (inwardProfileOperators a labels.P labels.d Λ)
      (kappa a) (ell a ℓ) j F H Gb = 0
  /-- Through the stage order the residual is supported at the joint label. -/
  residual_off_joint_zero : ∀ j ≤ i, ∀ (z : profileDomain a) (q : WaveLattice), q ≠ 0 →
    profileResidualCoeff (inwardProfileOperators a labels.P labels.d Λ)
      (kappa a) (ell a ℓ) j F H Gb z q = 0
  /-- The top coefficient has only its nonresonant part. -/
  top_nonresonant : ∀ (z : profileDomain a) q, latticeInwardSymbol labels.P labels.d Λ q = 0 →
    F i z q = 0
  /-- Coefficients beyond the finite stage are zero. -/
  tail_zero : ∀ j > i, F j = 0

/-- Exact residual cancellation gives the corresponding defect stage. -/
theorem InwardJointStage.to_defect_stage {N Λ : ℕ} {a : ℝ} {labels : IncidentLabels N Λ}
    {lam : ℝ × ℝ → ℝ} {p : InitialProfile a labels lam} {ℓ : ℝ}
    {F H Gb : ℕ → SlowProfile a} {i : ℕ} (h : InwardJointStage p ℓ F H Gb i) :
    InwardDefectStage p ℓ F H Gb i := by
  refine ⟨h.leading, h.joint_zero, h.regular, fun j hj _ ↦ h.residual_zero j hj,
    ?_, h.top_nonresonant, h.tail_zero⟩
  intro j hj z q _
  rw [h.residual_zero j hj, SlowProfile.zero_apply]

private theorem regular_zero (a : ℝ) (S : Set (ℝ × ℝ)) :
    RapidProfile a S (0 : SlowProfile a).representative ∧
      ∀ z : profileDomain a, LatticeConjSymmetric ((0 : SlowProfile a) z) := by
  refine ⟨(RapidProfile.zero a S).congr ?_, fun z q ↦ ?_⟩
  · intro z hz
    funext q
    rw [(0 : SlowProfile a).representative_apply ⟨z, hz⟩, SlowProfile.zero_apply]
  · simp only [SlowProfile.zero_apply, map_zero]

private theorem inward_symbol_zero (P d Λ : ℕ) : latticeInwardSymbol P d Λ 0 = 0 := by
  simp [latticeInwardSymbol, planarNormSq, quadValue]

/-- Construct the normalized inward successor from the prescribed slow
joint coefficients. The order-`i` residual is the joint heat defect computed
from the successor velocities, and earlier residuals and velocities are preserved. -/
theorem InitialProfile.inward_joint_successor_with_defect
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
    (hFzero : ∀ j < i - 1, ∀ z : profileDomain a, F j z 0 = 0)
    (hF : ∀ j < i, RapidProfile a S (F j).representative)
    (hFreal : ∀ j < i, ∀ z : profileDomain a, LatticeConjSymmetric (F j z))
    (hHsupp : ∀ j ≤ i - 2, ∀ (z : profileDomain a) q, q ≠ 0 → H j z q = 0)
    (hH : ∀ j ≤ i - 2, HasPolynomialTimeGrowth (H j))
    (hHreal : ∀ j ≤ i - 2, ∀ z : profileDomain a, conj (H j z 0) = H j z 0) :
    let A := incidentLabels hN hΛ
    let D := inwardProfileOperators a A.P A.d Λ
    let Gb := radialPotentialCoeff a c ℓ
    ∃ (F' : ℕ → SlowProfile a) (U : SlowProfile a),
      F' = inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ i
        (inwardAxialPotentialUpdate A.P A.d Λ i (Function.update F i 0) H Gb) H Gb U ∧
      (∀ (z : profileDomain a) (q : WaveLattice),
        profileResidualCoeff D (kappa a) (ell a ℓ) i F' H Gb z q =
          if q = 0 then
            2 * (inwardJointHeatSource i (profileVelocity D F' H Gb)
              (profileVelocity D 0 0 Gb) z -
              inwardChartHeatOperator (fun w ↦ (H (i - 2)).representative w 0) z)
          else 0) ∧
      (∀ j < i, profileResidualCoeff D (kappa a) (ell a ℓ) j F' H Gb =
        profileResidualCoeff D (kappa a) (ell a ℓ) j F H Gb ∧
        profileVelocity D F' H Gb j = profileVelocity D F H Gb j) ∧
      (∀ j, j ≠ i → j ≠ i - 1 → F' j = F j) ∧
      RapidProfile a S U.representative ∧
      (∀ z : profileDomain a, LatticeConjSymmetric (U z)) ∧
      (∀ (y : ℝ × ℝ) (q : WaveLattice), U ⟨(a, y), le_rfl, mem_univ _⟩ q = 0) ∧
      (∀ j ≤ i, RapidProfile a S (F' j).representative ∧
        ∀ z : profileDomain a, LatticeConjSymmetric (F' j z)) ∧
      (∀ (z : profileDomain a) q, latticeInwardSymbol A.P A.d Λ q = 0 → F' i z q = 0) ∧
      (∀ j, j ≠ i → ∀ z : profileDomain a, F' j z 0 = F j z 0) ∧
      (∀ (z : profileDomain a) q, q ∈ A.nonzeroAngularResonances →
        let b : ℂ := (planarNormSq (latticeVelocity Λ q.1) : ℂ)
        let Fa := inwardAxialPotentialUpdate A.P A.d Λ i (Function.update F i 0) H Gb
        directionalDerivation (1, latticeVelocity Λ q.1) U z q + b * U z q -
          b * (z.val.1 : ℂ) ^ 2 * fastAxialDerivation A.d
            ((2 * fastAxialDerivation A.d (F 0)) * U) z q =
          b * profileResidualCoeff D (kappa a) (ell a ℓ) i Fa H Gb z q) := by
  let A := incidentLabels hN hΛ
  let Gb := radialPotentialCoeff a c ℓ
  let D := inwardProfileOperators a A.P A.d Λ
  let G := Function.update F i (0 : SlowProfile a)
  have hGi : G i = 0 := Function.update_self _ _ _
  have hGF (j : ℕ) (hj : j ≠ i) : G j = F j := Function.update_of_ne hj _ _
  have hG₀ : G 0 = p.F0 := (hGF 0 (by omega)).trans hF₀
  have hIncident : profilePrincipal D (G 0) = 0 :=
    hG₀.symm ▸ p.profilePrincipal_F0_eq_zero
  have hAngular (z : profileDomain a) (q : WaveLattice) (hq : q.1 = 0) : G 0 z q = 0 := by
    rw [hG₀]
    exact not_not.mp fun h ↦ (p.support_F0 z h).2.1 hq
  have hG (j : ℕ) (hj : j ≤ i) : RapidProfile a S (G j).representative ∧
      ∀ z : profileDomain a, LatticeConjSymmetric (G j z) := by
    by_cases he : j = i
    · subst j
      rw [hGi]
      exact regular_zero a S
    · rw [hGF j he]
      exact ⟨hF j (lt_of_le_of_ne hj he), hFreal j (lt_of_le_of_ne hj he)⟩
  have hHsym (j : ℕ) (hj : j ≤ i - 2) (z : profileDomain a) : LatticeConjSymmetric (H j z) :=
    conj_symmetric_of_joint_support (hHsupp j hj z) (hHreal j hj z)
  have hR : RapidProfile a S (inwardResonantKnownResidual A ℓ i G H Gb).representative := by
    rw [inwardResonantKnownResidual_eq_inwardKnownResonantResidual]
    exact rapid_inward_known_resonant_residual A.P_pos A.d_pos ℓ c G H hi hIncident
      (fun j hj ↦ (hG j hj.le).1) hHsupp hH
  have hreal (z : profileDomain a) :
      LatticeConjSymmetric (inwardResonantKnownResidual A ℓ i G H Gb z) := by
    rw [inwardResonantKnownResidual_eq_inwardKnownResonantResidual]
    exact conj_symmetric_inward_known_resonant_residual A.P_pos A.d_pos ℓ c G H hi
      hIncident (fun j hj ↦ (hG j hj.le).2) hHsym z
  obtain ⟨hcancel, hpreserve, hcoeff, hU, hUreal, hinit⟩ :=
    p.inward_resonant_step_with_defect hN hΛ hlam hcompact hquarter ha ℓ hc hrec
      G H hi hG₀ (fun j hj z ↦ by rw [hGF j (by omega)]; exact hFzero j hj z)
      (hHsupp _ le_rfl) hR hreal
  let U := IncidentLabels.incidentTransportVelocity hN hΛ hlam hcompact hquarter ha hR
  refine ⟨_, U, rfl, ?_, ?_, ?_, hU, hUreal, hinit, ?_, ?_, ?_, ?_⟩
  · intro z q
    rw [hcancel z q, inward_joint_heat_source_eq_of_agree_below
      (fun j hj ↦ (hpreserve j hj).2.symm) (fun _ _ ↦ rfl) z]
  · intro j hj
    refine ⟨(hpreserve j hj).1.trans ?_, (hpreserve j hj).2.trans ?_⟩
    · change profileResidualCoeff D (kappa a) (ell a ℓ) j G H Gb =
        profileResidualCoeff D (kappa a) (ell a ℓ) j F H Gb
      rw [profileResidualCoeff_eq_add_of_agree_below D (kappa a) (ell a ℓ) H Gb
        (fun k hk ↦ hGF k (hk.trans hj).ne), hGF j hj.ne, sub_self, add_zero]
    · exact profileVelocity_eq_of_agree_below D H Gb hj.le (fun k hk ↦ hGF k hk.ne)
  · exact fun j hj hj' ↦ (hcoeff j hj hj').trans (hGF j hj)
  · exact inward_resonant_successor_estimates A.P_pos A.d_pos ℓ c G H hi hAngular
      hIncident (fun j hj ↦ (hG j hj).1) (fun j hj ↦ (hG j hj).2)
      hHsupp hH hHsym U hU hUreal
  · intro z q hq
    let Fa := inwardAxialPotentialUpdate A.P A.d Λ i G H Gb
    let Fr := inwardResonantPotentialUpdate A.d i Fa U
    change inwardPrincipalUpdate A.P A.d Λ A.P_pos A.d_pos ℓ i Fr H Gb i z q = 0
    rw [inwardPrincipalUpdate_apply_of_resonant A.P_pos A.d_pos ℓ i Fr H Gb z hq]
    have hne : i ≠ i - 1 := by omega
    have hr : Fr i = Fa i := Function.update_of_ne hne _ _
    have hx : Fa i = G i := Function.update_of_ne hne _ _
    rw [hr, hx, hGi, SlowProfile.zero_apply]
  · intro j hj z
    rw [inward_joint_successor_apply_zero A.P_pos A.d_pos ℓ i G H Gb U j z, hGF j hj]
  · intro z q hq
    simpa only [hGF 0 (by omega)] using
      (p.inward_resonant_transport hN hΛ hlam hcompact hquarter ha ℓ i G H Gb hG₀ hR hreal z hq)

/-- Iterate the normalized inward updates through order `M + 1` for the
prescribed real, joint-supported slow potentials of polynomial growth.
Completed coefficients, the top principal term, residuals, and velocities
are stable in later stages. The final joint defect is computed from the
final velocities. -/
theorem InitialProfile.inward_defect_iteration
    {N Λ M : ℕ} {a : ℝ} {lam : ℝ × ℝ → ℝ}
    (hN : 0 < N) (hΛ : 4 ≤ Λ) (p : InitialProfile a (incidentLabels hN hΛ) lam)
    (hlam : ContDiff ℝ ∞ lam) (hcompact : HasCompactSupport lam)
    (hquarter : ∀ (k : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
      |angularTemporal N k * incidentAmplitude N Λ lam y *
        burgIntegral (angularDamping N Λ k) t| ≤ 1 / 4)
    (ha : 0 ≤ a) (ℓ : ℝ) {c : ℕ → ℝ} (hc : c 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    (H : ℕ → SlowProfile a) :
    let A := incidentLabels hN hΛ
    let D := inwardProfileOperators a A.P A.d Λ
    let Gb := radialPotentialCoeff a c ℓ
    resonantModes A.P A.d Λ (firstInwardForcing A.P A.d Λ p.F0 p.qIn) = 0 →
    (∀ j < M, ∀ (z : profileDomain a) q, q ≠ 0 → H j z q = 0) →
    (∀ j < M, HasPolynomialTimeGrowth (H j)) →
    (∀ j < M, ∀ z : profileDomain a, conj (H j z 0) = H j z 0) →
    ∃ stages : ℕ → ℕ → SlowProfile a,
      (∀ n ≤ M, InwardDefectStage p ℓ (stages n) H Gb (n + 1)) ∧
      (∀ n < M, inward_joint_transition A (tsupport lam) ℓ (n + 2)
        (stages n) (stages (n + 1)) H Gb) ∧
      (∀ n m, n ≤ m → m ≤ M →
          (∀ j ≤ n, stages m j = stages n j) ∧
          (∀ j ≤ n + 1,
            profileResidualCoeff D (kappa a) (ell a ℓ) j (stages m) H Gb =
              profileResidualCoeff D (kappa a) (ell a ℓ) j (stages n) H Gb ∧
            profileVelocity D (stages m) H Gb j = profileVelocity D (stages n) H Gb j) ∧
          profilePrincipal D (stages m (n + 1)) = profilePrincipal D (stages n (n + 1))) ∧
      (∀ j ≤ 1, profileResidualCoeff D (kappa a) (ell a ℓ) j (stages M) H Gb = 0) ∧
      (∀ i, 2 ≤ i → i ≤ M + 1 → ∀ (z : profileDomain a) (q : WaveLattice),
        profileResidualCoeff D (kappa a) (ell a ℓ) i (stages M) H Gb z q =
          if q = 0 then
            2 * (inwardJointHeatSource i (profileVelocity D (stages M) H Gb)
              (profileVelocity D 0 0 Gb) z -
              inwardChartHeatOperator (fun w ↦ (H (i - 2)).representative w 0) z)
          else 0) := by
  intro A D Gb hbase hHsupp hH hHreal
  suffices h : ∀ k ≤ M, ∃ stages : ℕ → ℕ → SlowProfile a,
      (∀ n ≤ k, InwardDefectStage p ℓ (stages n) H Gb (n + 1)) ∧
      (∀ n < k, inward_joint_transition A (tsupport lam) ℓ (n + 2)
        (stages n) (stages (n + 1)) H Gb) ∧
      ∀ n m, n ≤ m → m ≤ k →
        (∀ j ≤ n, stages m j = stages n j) ∧
        (∀ j ≤ n + 1,
          profileResidualCoeff D (kappa a) (ell a ℓ) j (stages m) H Gb =
            profileResidualCoeff D (kappa a) (ell a ℓ) j (stages n) H Gb ∧
          profileVelocity D (stages m) H Gb j = profileVelocity D (stages n) H Gb j) from by
    obtain ⟨stages, hstages, htransition, hstable⟩ := h M le_rfl
    have hfinal := hstages M le_rfl
    refine ⟨stages, hstages, htransition, ?_,
      fun j hj ↦ hfinal.residual_low_zero j (by omega) hj, ?_⟩
    · intro n m hnm hm
      obtain ⟨hcoef, hrv⟩ := hstable n m hnm hm
      refine ⟨hcoef, hrv, ?_⟩
      have he := profileResidualCoeff_eq_add_of_agree_below D (kappa a) (ell a ℓ) H Gb
        (i := n + 1) (fun j hj ↦ hcoef j (Nat.le_of_lt_succ hj))
      exact sub_eq_zero.mp (add_eq_left.mp (he.symm.trans (hrv (n + 1) le_rfl).1))
    · intro i hi hiM z q
      by_cases hq : q = 0
      · subst q
        rw [ite_eq_left rfl]
        exact inward_residual_joint_eq_heat_defect A.P A.d Λ ℓ hc hrec (stages M) H hi
          (fun j _ ↦ hfinal.joint_zero j) z
      · rw [ite_eq_right hq]
        exact hfinal.residual_off_joint_zero i hiM z q hq
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨F, hF⟩ := p.inward_joint_stage_one hbase ℓ H Gb
    exact ⟨fun _ ↦ F, fun n hn ↦ by simpa only [Nat.eq_zero_of_le_zero hn] using hF.to_defect_stage,
      fun n hn ↦ (Nat.not_lt_zero n hn).elim,
      fun _ _ _ _ ↦ ⟨fun _ _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩⟩
  | succ k ih =>
    intro hk
    obtain ⟨stages, hstages, htransition, hstable⟩ := ih (by omega)
    let F := stages k
    have hF : InwardDefectStage p ℓ F H Gb (k + 1) := hstages k le_rfl
    obtain ⟨G, U, hupdate, hcancel, hpreserve, hagree, hU, hUreal, hUinit, hregular,
        htop, hjoint, htransport⟩ :=
      p.inward_joint_successor_with_defect hN hΛ hlam hcompact hquarter ha ℓ hc hrec F H
        (i := k + 2) (by omega) hF.leading (fun j _ ↦ hF.joint_zero j)
        (fun j _ ↦ (hF.regular j).1) (fun j _ ↦ (hF.regular j).2)
        (fun j hj ↦ hHsupp j (by omega)) (fun j hj ↦ hH j (by omega))
        (fun j hj ↦ hHreal j (by omega))
    have hearly (j : ℕ) (hj : j ≤ k) : G j = F j := hagree j (by omega) (by omega)
    have htail (j : ℕ) (hj : k + 2 < j) : G j = 0 :=
      (hagree j (by omega) (by omega)).trans (hF.tail_zero j (by omega))
    have hG : InwardDefectStage p ℓ G H Gb (k + 2) := by
      refine ⟨(hearly 0 (Nat.zero_le _)).trans hF.leading, ?_, ?_, ?_, ?_, htop, htail⟩
      · intro j z
        rcases eq_or_ne j (k + 2) with rfl | hj
        · exact htop z 0 (inward_symbol_zero _ _ _)
        · exact (hjoint j hj z).trans (hF.joint_zero j z)
      · intro j
        by_cases hj : j ≤ k + 2
        · exact hregular j hj
        · rw [htail j (by omega)]
          exact regular_zero _ _
      · intro j _ hj
        exact (hpreserve j (by omega)).1.trans (hF.residual_low_zero j (by omega) hj)
      · intro j hj z q hq
        rcases eq_or_lt_of_le hj with rfl | hj'
        · simpa only [ite_eq_right hq] using hcancel z q
        · rw [(hpreserve j hj').1]
          exact hF.residual_off_joint_zero j (by omega) z q hq
    refine ⟨Function.update stages (k + 1) G, ?_, ?_, ?_⟩
    · intro n hn
      rcases eq_or_lt_of_le hn with rfl | hn'
      · rw [Function.update_self]
        exact hG
      · rw [Function.update_of_ne hn'.ne]
        exact hstages n (by omega)
    · intro n hn
      rw [Function.update_of_ne hn.ne]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl | hn'
      · rw [Function.update_self]
        exact ⟨U, hupdate, hU, hUreal, hUinit, htransport⟩
      · rw [Function.update_of_ne (show n + 1 ≠ k + 1 by omega)]
        exact htransition n hn'
    · intro n m hnm hm
      rcases eq_or_lt_of_le hm with rfl | hm'
      · rw [Function.update_self]
        rcases eq_or_lt_of_le hnm with rfl | hn'
        · rw [Function.update_self]
          exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩
        · rw [Function.update_of_ne hn'.ne]
          obtain ⟨hcoef, hrv⟩ := hstable n k (by omega) le_rfl
          exact ⟨fun j hj ↦ (hearly j (by omega)).trans (hcoef j hj),
            fun j hj ↦ ⟨(hpreserve j (by omega)).1.trans (hrv j hj).1,
              (hpreserve j (by omega)).2.trans (hrv j hj).2⟩⟩
      · rw [Function.update_of_ne hm'.ne, Function.update_of_ne (lt_of_le_of_lt hnm hm').ne]
        exact hstable n m hnm (by omega)

end NLW
