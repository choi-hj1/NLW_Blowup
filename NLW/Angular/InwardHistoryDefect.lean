module

public import NLW.Angular.InwardHistoryResidual
public import NLW.Angular.InwardStepAdjusted

import NLW.Angular.HeatCausality
import NLW.Angular.InwardResidualHeat
import NLW.Angular.OffIncidentSolution
import NLW.Angular.ResonantDefect

/-! # Residual cancellation along a finite inward history

The adjusted first step and the later normalized updates resolve every
nonzero label. The joint residual retains the chart heat discrepancy.
-/

public section

open Set
open scoped ContDiff

namespace NLW

open SlowProfile

private theorem regular_zero {a : ℝ} {E : Set (ℝ × ℝ)} :
    RapidProfile a E (0 : SlowProfile a).representative ∧
      ∀ z : profileDomain a, LatticeConjSymmetric ((0 : SlowProfile a) z) := by
  refine ⟨(RapidProfile.zero a E).congr ?_, fun z q ↦ ?_⟩
  · intro z hz
    funext q
    rw [(0 : SlowProfile a).representative_apply ⟨z, hz⟩, SlowProfile.zero_apply]
  · simp only [SlowProfile.zero_apply, map_zero]

/-- With a zero input at order `i`, the new top coefficient is the division
of the negative residual after both predecessor corrections. -/
theorem inward_resonant_successor_top_eq_div {a : ℝ} {P d Λ : ℕ}
    (hP : 0 < P) (hd : 0 < d) (ℓ : ℝ) {i : ℕ} (hi : 2 ≤ i)
    (F H Gb : ℕ → SlowProfile a) (U : SlowProfile a) (hzero : F i = 0) :
    let Fa := inwardAxialPotentialUpdate P d Λ i F H Gb
    let Fr := inwardResonantPotentialUpdate d i Fa U
    inwardResonantSuccessor P d Λ hP hd ℓ i Fa H Gb U i =
      divInwardSymbol P d Λ hP hd (-
        profileResidualCoeff (inwardProfileOperators a P d Λ) (kappa a) (ell a ℓ) i Fr H Gb) := by
  intro Fa Fr
  have hne : i ≠ i - 1 := by omega
  have hr : Fr i = Fa i := Function.update_of_ne hne _ _
  have hx : Fa i = F i := Function.update_of_ne hne _ _
  change inwardPrincipalUpdate P d Λ hP hd ℓ i Fr H Gb i = _
  rw [inwardPrincipalUpdate_self, hr, hx, hzero, zero_add, inwardPrincipalCorrection]

/-- The actual characteristic solution and the axial and principal updates
advance a defect stage when the new slow family agrees at the earlier orders.
The rapidity proof supplied to the transport solver may use the entire chart. -/
theorem InwardDefectStage.normalized_successor
    {N Λ : ℕ} {a ℓ : ℝ} {lam : ℝ × ℝ → ℝ} {c : ℕ → ℝ}
    (hN : 0 < N) (hΛ : 4 ≤ Λ) {p : InitialProfile a (incidentLabels hN hΛ) lam}
    (hlam : ContDiff ℝ ∞ lam) (hcompact : HasCompactSupport lam)
    (hquarter : ∀ (k : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
      |angularTemporal N k * incidentAmplitude N Λ lam y *
        burgIntegral (angularDamping N Λ k) t| ≤ 1 / 4)
    (ha : 0 ≤ a) (hc : c 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    {F H K : ℕ → SlowProfile a} {i : ℕ} (hi : 2 ≤ i)
    (prev : InwardDefectStage p ℓ F H (radialPotentialCoeff a c ℓ) (i - 1))
    (hagree : ∀ j < i - 2, K j = H j)
    (hsupp : ∀ j ≤ i - 2, ∀ (z : profileDomain a) q, q ≠ 0 → K j z q = 0)
    (hgrowth : ∀ j ≤ i - 2, HasPolynomialTimeGrowth (K j))
    (hsym : ∀ j ≤ i - 2, ∀ z : profileDomain a, LatticeConjSymmetric (K j z)) :
    let A := incidentLabels hN hΛ
    let Gb := radialPotentialCoeff a c ℓ
    let G := Function.update F i 0
    let R := inwardResonantKnownResidual A ℓ i G K Gb
    ∀ hR : RapidProfile a univ R.representative,
      let U := IncidentLabels.incidentTransportVelocity hN hΛ hlam hcompact hquarter ha hR
      let Fa := inwardAxialPotentialUpdate A.P A.d Λ i G K Gb
      InwardDefectStage p ℓ (inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ i Fa K Gb U)
        K Gb i := by
  intro A Gb G R hR U Fa
  have hGF : G = F := by
    funext j
    by_cases hj : j = i
    · subst j
      exact (Function.update_self _ _ _).trans (prev.tail_zero i (by omega)).symm
    · exact Function.update_of_ne hj _ _
  have hprincipal : profilePrincipal (inwardProfileOperators a A.P A.d Λ) (G 0) = 0 := by
    rw [hGF, prev.leading]
    exact p.profilePrincipal_F0_eq_zero
  have hGreg (j : ℕ) : RapidProfile a (tsupport lam) (G j).representative ∧
      ∀ z : profileDomain a, LatticeConjSymmetric (G j z) := by
    rw [hGF]
    exact prev.regular j
  have hRlocal : RapidProfile a (tsupport lam) R.representative := by
    change RapidProfile a _ (inwardResonantKnownResidual A ℓ i G K Gb).representative
    rw [inwardResonantKnownResidual_eq_inwardKnownResonantResidual]
    exact rapid_inward_known_resonant_residual A.P_pos A.d_pos ℓ c G K hi hprincipal
      (fun j _ ↦ (hGreg j).1) hsupp hgrowth
  have hRreal (z : profileDomain a) : LatticeConjSymmetric (R z) := by
    change LatticeConjSymmetric (inwardResonantKnownResidual A ℓ i G K Gb z)
    rw [inwardResonantKnownResidual_eq_inwardKnownResonantResidual]
    exact conj_symmetric_inward_known_resonant_residual A.P_pos A.d_pos ℓ c G K hi hprincipal
      (fun j _ ↦ (hGreg j).2) hsym z
  let Ulocal := IncidentLabels.incidentTransportVelocity hN hΛ hlam hcompact hquarter ha hRlocal
  have hUeq : U = Ulocal := by
    apply SlowProfile.ext
    intro z q
    dsimp only [U, Ulocal]
    rw [IncidentLabels.incident_transport_velocity_apply,
      IncidentLabels.incident_transport_velocity_apply,
      IncidentLabels.off_incident_velocity_apply, IncidentLabels.off_incident_velocity_apply]
  rw [hUeq]
  have hlead : G 0 = p.F0 := by rw [hGF, prev.leading]
  have hjoint (j : ℕ) (z : profileDomain a) : G j z 0 = 0 := by
    rw [hGF]
    exact prev.joint_zero j z
  obtain ⟨hcancel, hpreserve, hcoeff, hUrapid, hUreal, _⟩ :=
    p.inward_resonant_step_with_defect hN hΛ hlam hcompact hquarter ha ℓ hc hrec G K hi hlead
      (fun j _ ↦ hjoint j) (hsupp _ le_rfl) hRlocal hRreal
  let T := inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ i Fa K Gb Ulocal
  have htail (j : ℕ) (hj : i < j) : T j = 0 := by
    rw [show T j = G j from hcoeff j (by omega) (by omega), hGF]
    exact prev.tail_zero j (by omega)
  have hreg := inward_resonant_successor_estimates A.P_pos A.d_pos ℓ c G K hi
    (fun z q hq ↦ by
      rw [hlead]
      by_contra hn
      exact (p.support_F0 z hn).2.1 hq)
    hprincipal (fun j _ ↦ (hGreg j).1) (fun j _ ↦ (hGreg j).2)
    hsupp hgrowth hsym Ulocal hUrapid hUreal
  have hres (j : ℕ) (hj : j < i) :
      profileResidualCoeff (inwardProfileOperators a A.P A.d Λ) (kappa a) (ell a ℓ) j T K Gb =
        profileResidualCoeff (inwardProfileOperators a A.P A.d Λ) (kappa a) (ell a ℓ) j F H Gb := by
    rw [show profileResidualCoeff (inwardProfileOperators a A.P A.d Λ) (kappa a) (ell a ℓ)
      j T K Gb = _ from (hpreserve j hj).1, hGF]
    exact profileResidualCoeff_eq_of_slow_agree_below _ _ _ _ _ hj hagree
  change InwardDefectStage p ℓ T K Gb i
  refine ⟨(hcoeff 0 (by omega) (by omega)).trans hlead, ?_, ?_, ?_, ?_, ?_, htail⟩
  · intro j z
    rw [show T j z 0 = G j z 0 from
      inward_joint_successor_apply_zero A.P_pos A.d_pos ℓ i G K Gb Ulocal j z]
    exact hjoint j z
  · intro j
    by_cases hj : j ≤ i
    · exact hreg j hj
    · rw [htail j (by omega)]
      exact regular_zero
  · intro j _ hj
    rw [hres j (by omega)]
    exact prev.residual_low_zero j (by omega) hj
  · intro j hj z q hq
    rcases eq_or_lt_of_le hj with rfl | hj
    · exact (hcancel z q).trans (ite_eq_right hq)
    · rw [hres j hj]
      exact prev.residual_off_joint_zero j (by omega) z q hq
  · intro z q hq
    rw [show T i = _ from inward_resonant_successor_top_eq_div A.P_pos A.d_pos ℓ hi
      G K Gb Ulocal (Function.update_self _ _ _)]
    exact divInwardSymbol_apply_of_resonant _ _ _ _ _ _ z hq

/-- Changing the slow family beyond the coefficients visible at order `i`
preserves the full defect-stage statement. -/
theorem InwardDefectStage.of_slow_agree
    {N Λ : ℕ} {a ℓ : ℝ} {A : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ}
    {p : InitialProfile a A lam} {F H K Gb : ℕ → SlowProfile a} {i : ℕ}
    (stage : InwardDefectStage p ℓ F H Gb i) (h : ∀ j < i + 1 - 2, K j = H j) :
    InwardDefectStage p ℓ F K Gb i := by
  refine ⟨stage.leading, stage.joint_zero, stage.regular, ?_, ?_, stage.top_nonresonant,
    stage.tail_zero⟩
  · intro j hj hlow
    rw [profileResidualCoeff_eq_of_slow_agree_below _ _ _ F Gb (i := i + 1) (by omega) h]
    exact stage.residual_low_zero j hj hlow
  · intro j hj z q hq
    rw [profileResidualCoeff_eq_of_slow_agree_below _ _ _ F Gb (i := i + 1) (by omega) h]
    exact stage.residual_off_joint_zero j hj z q hq

/-- The remaining residual at any resolved order at least two is exactly
twice the flat chart heat discrepancy on the joint label. -/
theorem InwardDefectStage.residual_eq_heat_defect
    {N Λ : ℕ} {a ℓ : ℝ} {A : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ}
    {p : InitialProfile a A lam} {c : ℕ → ℝ} {F H : ℕ → SlowProfile a} {i j : ℕ}
    (stage : InwardDefectStage p ℓ F H (radialPotentialCoeff a c ℓ) i)
    (hc : c 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    (hj : 2 ≤ j) (hji : j ≤ i) (z : profileDomain a) (q : WaveLattice) :
    let O := inwardProfileOperators a A.P A.d Λ
    let Gb := radialPotentialCoeff a c ℓ
    profileResidualCoeff O (kappa a) (ell a ℓ) j F H Gb z q =
      if q = 0 then
        2 * (inwardJointHeatSource j (profileVelocity O F H Gb) (profileVelocity O 0 0 Gb) z -
          inwardChartHeatOperator (fun w ↦ (H (j - 2)).representative w 0) z)
      else 0 := by
  intro O Gb
  by_cases hq : q = 0
  · subst q
    rw [ite_eq_left rfl]
    exact inward_residual_joint_eq_heat_defect A.P A.d Λ ℓ hc hrec F H hj
      (fun n _ ↦ stage.joint_zero n) z
  · rw [ite_eq_right hq]
    exact stage.residual_off_joint_zero j hji z q hq

private theorem hasPolynomialTimeGrowth_of_bounded_jets {a : ℝ} (v : SlowProfile a)
    (h : ∀ n j : ℕ, ∃ C ≥ (0 : ℝ), ∀ z : profileDomain a, v.jetSeminorm n j z ≤ C) :
    HasPolynomialTimeGrowth v := by
  intro n j
  choose C hC hb using fun m ↦ h m j
  refine ⟨∑ m ∈ Finset.range (n + 1), C m, 0,
    Finset.sum_nonneg (fun m _ ↦ hC m), ?_⟩
  intro m hm z hz q
  let w : profileDomain a := ⟨z, hz⟩
  rw [pow_zero, mul_one]
  have hterm : latticeWeight q ^ j *
      ‖iteratedFDerivWithin ℝ m (fun y ↦ v.representative y q) (profileDomain a) z‖ ≤
      v.jetSeminorm m j w :=
    (v.summable_jetSeminorm m j w).le_tsum q
      (fun r _ ↦ mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight r)) _)
        (norm_nonneg _))
  exact hterm.trans ((hb m w).trans
    (Finset.single_le_sum (fun k _ ↦ hC k) (Finset.mem_range_succ_iff.mpr hm)))

namespace InwardSequenceStage

variable {ι : Type*} {a aStar : ℝ} {J D d D₁ : ι → ℝ} {N Λ : ℕ}
variable (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
variable {hN₀ : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
variable {p : ∀ u k, InitialProfile a (incidentLabels hN₀ hΛ) ((P u).envelope k)}
variable {M : ℕ} {S : ℕ → InwardSequenceStage a (fun u ↦ (P u).count)}

/-- The stage built from the first two updated coefficients retains the full
order-two successor, whose zeroth coefficient is incident and whose tail is zero. -/
theorem initial_fast_eq_order_two_successor (H₀ : ι → InwardSmoothBackground a)
    (U : ∀ u, Fin (P u).count → SlowProfile a) :
    let A := incidentLabels hN₀ hΛ
    let Gb := radialPotentialCoeff a c ℓ
    let V := fun u k (_ : ℕ) ↦ (H₀ u).chart ((P u).centers k)
      (P u).chart_pos (P u).chart_lt (P u).chart_inside
    let G := fun u k ↦ inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
      (inwardAxialPotentialUpdate A.P A.d Λ 2 (p u k).firstInwardInput (V u k) Gb)
      (V u k) Gb (U u k)
    ∀ u k, (initial P p (fun u k ↦ G u k 1) (fun u k ↦ G u k 2) H₀).fast u k = G u k := by
  intro A Gb V G u k
  have hG (j : ℕ) (h₁ : j ≠ 1) (h₂ : j ≠ 2) : G u k j = (p u k).firstInwardInput j := by
    dsimp only [G]
    rw [inwardResonantSuccessor_of_ne A.P_pos A.d_pos ℓ _ _ _ _ h₂ h₁,
      inwardAxialPotentialUpdate, Function.update_of_ne h₁]
  funext j
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ 2 < j by omega) with rfl | rfl | rfl | hj
  · rw [initial_fast_zero, hG 0 (by decide) (by decide)]
    rfl
  · exact initial_fast_one P p _ _ H₀ u k
  · exact initial_fast_two P p _ _ H₀ u k
  · have h₀ : j ≠ 0 := by omega
    have h₁ : j ≠ 1 := by omega
    have h₂ : j ≠ 2 := by omega
    rw [hG j h₁ h₂]
    simp only [initial, ite_eq_right h₀, ite_eq_right h₁, ite_eq_right h₂, InitialProfile.firstInwardInput,
      Function.update_of_ne h₁, Function.update_of_ne h₀, Pi.zero_apply]

/-- At stage zero, the spherical rotation bounds control the initial chart
jets and hence the chart's polynomial growth. -/
theorem History.initial_chart_polynomial_growth
    (hist : History P D₁ hN₀ hΛ p c ℓ M S)
    (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u)
    (u : ι) (k : Fin (P u).count) :
    HasPolynomialTimeGrowth (((S 0).slow u 0).chart ((P u).centers k)
      (P u).chart_pos (P u).chart_lt (P u).chart_inside) := by
  obtain ⟨L, hL, hchart⟩ := exists_jetSeminorm_inwardChartSlowPotential_le
  apply hasPolynomialTimeGrowth_of_bounded_jets
  intro n j
  obtain ⟨C, hC, hb⟩ := (hist.bounds 0 (Nat.zero_le M)).slow_jets n 0
  have hw : 0 ≤ C * D₁ u ^ 2 := mul_nonneg hC (sq_nonneg _)
  refine ⟨L n * (C * D₁ u ^ 2), mul_nonneg (hL n) hw, fun z ↦ ?_⟩
  exact hchart (hD u) (hJ u) ((P u).centers k) ((S 0).slow u 0).smooth
    (fun _ _ _ ↦ rfl) (fun _ ↦ C * D₁ u ^ 2) (fun _ _ ↦ hw) n j
    (fun m w hmw t ht y ↦ by
      simpa only [Nat.mul_zero, Nat.zero_add, pow_zero, div_one] using
        hb u 0 le_rfl m w hmw t ht y) z

/-- The bounded chart jets of each new slow coefficient, together with the
initial chart bound, give polynomial growth throughout the history. -/
theorem History.chart_polynomial_growth (hist : History P D₁ hN₀ hΛ p c ℓ M S)
    (h₀ : ∀ u k, HasPolynomialTimeGrowth (((S 0).slow u 0).chart ((P u).centers k)
      (P u).chart_pos (P u).chart_lt (P u).chart_inside))
    {r j : ℕ} (hr : r ≤ M) (hj : j ≤ r) (u : ι) (k : Fin (P u).count) :
    HasPolynomialTimeGrowth (((S r).slow u j).chart ((P u).centers k)
      (P u).chart_pos (P u).chart_lt (P u).chart_inside) := by
  rw [(hist.agree_completed P hj hr).2 u j le_rfl]
  cases j with
  | zero => exact h₀ u k
  | succ j =>
    have step := hist.step j (by omega)
    apply hasPolynomialTimeGrowth_of_bounded_jets
    intro n w
    obtain ⟨C, hC, hb⟩ := step.chart_jets n w 0
    refine ⟨C * |D₁ u ^ (8 * (j + 1) + 2)|, mul_nonneg hC (abs_nonneg _), fun z ↦ ?_⟩
    have hz := hb u k z
    rw [show j + 3 - 2 = j + 1 by omega, pow_zero, div_one] at hz
    exact hz.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC)

/-- The adjusted order-two fast identity and the normalized history updates
give a defect stage at every order `r + 2`. Initial cancellation uses the
resonant first-forcing identity and the radial coefficient recurrence. -/
theorem History.defect_stages (hist : History P D₁ hN₀ hΛ p c ℓ M S)
    (ha : 0 ≤ a) (hc : c 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    (hforcing : ∀ u k, let A := incidentLabels hN₀ hΛ
      resonantModes A.P A.d Λ (firstInwardForcing A.P A.d Λ (p u k).F0 (p u k).qIn) = 0)
    (hquarter : ∀ u k (j : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
      |angularTemporal N j * incidentAmplitude N Λ ((P u).envelope k) y *
        burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4)
    (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u)
    (H₀ : ι → InwardSmoothBackground a)
    (hinit :
      let A := incidentLabels hN₀ hΛ
      let Gb := radialPotentialCoeff a c ℓ
      let V := fun u k (_ : ℕ) ↦ (H₀ u).chart ((P u).centers k)
        (P u).chart_pos (P u).chart_lt (P u).chart_inside
      let F := fun u k ↦ (p u k).firstInwardInput
      let R := fun u k ↦ inwardResonantKnownResidual A ℓ 2 (F u k) (V u k) Gb
      ∃ hR : ∀ u k, RapidProfile a univ (R u k).representative,
        let G := fun u k ↦ inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
          (inwardAxialPotentialUpdate A.P A.d Λ 2 (F u k) (V u k) Gb) (V u k) Gb
          (IncidentLabels.incidentTransportVelocity hN₀ hΛ ((P u).envelope_smooth k)
            ((P u).envelope_compact k) (hquarter u k) ha (hR u k))
        S 0 = initial P p (fun u k ↦ G u k 1) (fun u k ↦ G u k 2) H₀) :
    ∀ r ≤ M, ∀ u k,
      InwardDefectStage (p u k) ℓ ((S r).fast u k)
        (fun j ↦ ((S r).slow u j).chart ((P u).centers k)
          (P u).chart_pos (P u).chart_lt (P u).chart_inside)
        (radialPotentialCoeff a c ℓ) (r + 2) := by
  let A := incidentLabels hN₀ hΛ
  let Gb := radialPotentialCoeff a c ℓ
  let V := fun r u k j ↦ ((S r).slow u j).chart ((P u).centers k)
    (P u).chart_pos (P u).chart_lt (P u).chart_inside
  have hsupp r u k j (z : profileDomain a) q (hq : q ≠ 0) : V r u k j z q = 0 :=
    inwardBackgroundProfile_apply_of_ne_zero ((P u).centers k) (P u).chart_pos
      (P u).chart_lt (P u).chart_inside ((S r).slow u j).smooth z hq
  have hsym r u k j (z : profileDomain a) : LatticeConjSymmetric (V r u k j z) :=
    inwardBackgroundProfile_conjSymmetric ((P u).centers k) (P u).chart_pos
      (P u).chart_lt (P u).chart_inside ((S r).slow u j).smooth z
  have hchart₀ := hist.initial_chart_polynomial_growth P hD hJ
  intro r
  induction r with
  | zero =>
    intro _ u k
    obtain ⟨F, hF⟩ := (p u k).inward_joint_stage_one (hforcing u k) ℓ (V 0 u k) Gb
    have hprev := hF.to_defect_stage
    have hcanon := hprev.eq_firstInwardInput
    have hreset : Function.update F 2 0 = (p u k).firstInwardInput := by
      rw [← hcanon]
      funext j
      by_cases hj : j = 2
      · subst j
        exact (Function.update_self _ _ _).trans (hprev.tail_zero 2 (by decide)).symm
      · exact Function.update_of_ne hj _ _
    obtain ⟨hR, hS⟩ := hinit
    let K₀ := (H₀ u).chart ((P u).centers k)
      (P u).chart_pos (P u).chart_lt (P u).chart_inside
    have hV₀ : V 0 u k 0 = K₀ := by
      dsimp only [V, K₀]
      rw [hS, initial_slow_zero]
    have hnext := InwardDefectStage.normalized_successor hN₀ hΛ ((P u).envelope_smooth k)
      ((P u).envelope_compact k) (hquarter u k) ha hc hrec (i := 2) (by decide)
      hprev (K := fun _ ↦ K₀) (fun j hj ↦ (Nat.not_lt_zero j hj).elim)
      (fun _ _ ↦ hV₀ ▸ hsupp 0 u k 0) (fun _ _ ↦ hV₀ ▸ hchart₀ u k)
      (fun _ _ ↦ hV₀ ▸ hsym 0 u k 0)
    dsimp only at hnext
    rw [hreset] at hnext
    have hu := initial_fast_eq_order_two_successor P (p := p) (c := c) (ℓ := ℓ) H₀
      (fun u k ↦ IncidentLabels.incidentTransportVelocity hN₀ hΛ ((P u).envelope_smooth k)
        ((P u).envelope_compact k) (hquarter u k) ha (hR u k)) u k
    have hfast := (congrArg (fun T : InwardSequenceStage a (fun u ↦ (P u).count) ↦
      T.fast u k) hS).trans hu
    rw [hfast]
    apply (hnext (hR u k)).of_slow_agree
    intro j hj
    have hj₀ : j = 0 := by omega
    subst j
    exact hV₀
  | succ r ih =>
    intro hr u k
    have step := hist.step r (by omega)
    obtain ⟨ha', hquarter', hR, hu, _⟩ := step.fast_update
    have hprev : InwardDefectStage (p u k) ℓ ((S r).fast u k) (V r u k) Gb
        (r + 3 - 1) := by
      rw [show r + 3 - 1 = r + 2 by omega]
      exact ih (by omega) u k
    have hnext := InwardDefectStage.normalized_successor hN₀ hΛ ((P u).envelope_smooth k)
      ((P u).envelope_compact k) (hquarter' u k) ha' hc hrec (i := r + 3) (by omega) hprev
      (K := V (r + 1) u k) (fun j hj ↦ by
        dsimp only [V]
        rw [step.slow_eq u j hj])
      (fun j _ ↦ hsupp (r + 1) u k j)
      (fun j hj ↦ hist.chart_polynomial_growth P hchart₀ hr (by omega) u k)
      (fun j _ ↦ hsym (r + 1) u k j) (hR u k)
    rw [hu u k]
    exact hnext

/-- The zero initial trace of the transport correction at step `r + 3`
persists when the completed predecessor is read in a later stage. -/
theorem History.completed_transport_trace_zero
    (hist : History P D₁ hN₀ hΛ p c ℓ M S) {r s : ℕ} (hrs : r + 1 ≤ s) (hs : s ≤ M)
    (u : ι) (k : Fin (P u).count) (y : ℝ × ℝ) (q : WaveLattice) :
    let A := incidentLabels hN₀ hΛ
    let V := fun j ↦ ((S (r + 1)).slow u j).chart ((P u).centers k)
      (P u).chart_pos (P u).chart_lt (P u).chart_inside
    let F := Function.update ((S r).fast u k) (r + 3) 0
    let Fa := inwardAxialPotentialUpdate A.P A.d Λ (r + 3) F V (radialPotentialCoeff a c ℓ)
    (((S s).fast u k (r + 2)) - Fa (r + 2)) ⟨(a, y), le_rfl, mem_univ _⟩ q = 0 := by
  intro A V F Fa
  rw [(hist.agree_completed P hrs hs).1 u k (r + 2) (by omega)]
  have step := hist.step r (by omega)
  obtain ⟨_, _, _, _, htrace⟩ := step.fast_update
  have ht := htrace u k y q
  change (((S (r + 1)).fast u k (r + 3 - 1)) - Fa (r + 3 - 1))
    ⟨(a, y), le_rfl, mem_univ _⟩ q = 0 at ht
  simpa only [show r + 3 - 1 = r + 2 by omega] using ht

/-- Every residual through order `r + 2` agrees as a full chart profile
at stage `r` and at all later stages, including the joint label. -/
theorem History.residual_eq_through_top (hist : History P D₁ hN₀ hΛ p c ℓ M S)
    {r s j : ℕ} (hrs : r ≤ s) (hs : s ≤ M) (hj : j ≤ r + 2)
    (u : ι) (k : Fin (P u).count) :
    let A := incidentLabels hN₀ hΛ
    let O := inwardProfileOperators a A.P A.d Λ
    let Gb := radialPotentialCoeff a c ℓ
    let V := fun n m ↦ ((S n).slow u m).chart ((P u).centers k)
      (P u).chart_pos (P u).chart_lt (P u).chart_inside
    profileResidualCoeff O (kappa a) (ell a ℓ) j ((S s).fast u k) (V s) Gb =
      profileResidualCoeff O (kappa a) (ell a ℓ) j ((S r).fast u k) (V r) Gb := by
  rcases eq_or_lt_of_le hj with rfl | hj
  · exact hist.residual_eq_top P hrs hs u k
  · exact hist.residual_eq P hrs hs (by omega) u k

end InwardSequenceStage

end NLW
