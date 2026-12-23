module

public import NLW.Angular.InwardFirstPhysical

import NLW.Angular.AdaptiveBuilder
import NLW.Angular.HeatCausality
import NLW.Angular.ResonantDefect

/-! # Identification of the first coefficient in the physical inward iteration -/

public section

open Metric Set
open scoped ContDiff ComplexConjugate

namespace NLW

open SlowProfile

private theorem first_axial_update_eq_of_slow_zero_eq {a : ℝ} (P d Λ : ℕ)
    (F Gb : ℕ → SlowProfile a) {H H' : ℕ → SlowProfile a} (h : H 0 = H' 0) :
    inwardAxialPotentialUpdate P d Λ 2 F H Gb = inwardAxialPotentialUpdate P d Λ 2 F H' Gb := by
  let D := inwardProfileOperators a P d Λ
  let V := profileVelocity D F H Gb
  let V' := profileVelocity D F H' Gb
  have hv (j : ℕ) (hj : j ≤ 2) : V j = V' j :=
    profileVelocity_eq_of_slow_agree_below D F Gb (i := 3) (by omega)
      (fun k hk => by
        have hk₀ : k = 0 := by omega
        simpa only [hk₀] using h)
  have hp : axialMeanPotential P d Λ 2 V (nonresonantModes P d Λ (V 2)) (F 0) =
      axialMeanPotential P d Λ 2 V' (nonresonantModes P d Λ (V' 2)) (F 0) := by
    rw [hv 2 le_rfl]
    apply SlowProfile.ext
    intro z q
    rw [axial_mean_potential_apply, axial_mean_potential_apply]
    simp only [axial_mean_velocity_source_congr (by decide : 2 ≤ (2 : ℕ))
      (fun j hj => hv j hj.le)]
  exact congrArg (fun u => Function.update F 1 (mask meanOscillationModesᶜ (F 1) + u)) hp

private theorem first_known_residual_eq_of_slow_zero_eq {N Λ : ℕ} {a : ℝ} (ℓ : ℝ)
    (A : IncidentLabels N Λ) (F Gb : ℕ → SlowProfile a)
    {H H' : ℕ → SlowProfile a} (h : H 0 = H' 0) :
    inwardResonantKnownResidual A ℓ 2 F H Gb = inwardResonantKnownResidual A ℓ 2 F H' Gb := by
  rw [inwardResonantKnownResidual, inwardResonantKnownResidual,
    first_axial_update_eq_of_slow_zero_eq A.P A.d Λ F Gb h]
  exact congrArg (mask A.nonzeroAngularResonances)
    (profileResidualCoeff_eq_of_slow_agree_below (inwardProfileOperators a A.P A.d Λ)
      (kappa a) (ell a ℓ) _ Gb (i := 3) (by decide)
      (fun k hk => by
        have hk₀ : k = 0 := by omega
        simpa only [hk₀] using h))

private theorem incident_transport_eq_of_residual_eq {N Λ : ℕ} {a : ℝ} {S T : Set (ℝ × ℝ)}
    {lam : ℝ × ℝ → ℝ} (hN : 0 < N) (hΛ : 4 ≤ Λ)
    (hlam : ContDiff ℝ ∞ lam) (hcompact : HasCompactSupport lam)
    (hquarter : ∀ k : AngularIndex N, ∀ t ∈ Ici a, ∀ y,
      |angularTemporal N k * incidentAmplitude N Λ lam y *
        burgIntegral (angularDamping N Λ k) t| ≤ 1 / 4)
    (ha : 0 ≤ a) {u v : SlowProfile a} (he : u = v)
    (hu : RapidProfile a S u.representative) (hv : RapidProfile a T v.representative) :
    IncidentLabels.incidentTransportVelocity hN hΛ hlam hcompact hquarter ha hu =
      IncidentLabels.incidentTransportVelocity hN hΛ hlam hcompact hquarter ha hv := by
  subst v
  apply SlowProfile.ext
  intro z q
  rw [IncidentLabels.incident_transport_velocity_apply,
    IncidentLabels.incident_transport_velocity_apply,
    IncidentLabels.off_incident_velocity_apply, IncidentLabels.off_incident_velocity_apply]

section PacketIteration

variable {N Λ : ℕ} {a aStar J D d D₁ : ℝ} {c : ℕ → ℝ}
variable (hN : 0 < N) (hΛ : 4 ≤ Λ) (P : InwardPacketData N Λ aStar J D d)
variable (p : ∀ k, InitialProfile a (incidentLabels hN hΛ) (P.envelope k))

local notation "A" => incidentLabels hN hΛ
local notation "ℓ" => ((aStar / 16) / ((Λ : ℝ) ^ 2 * N))
local notation "Gb" => radialPotentialCoeff a c ℓ
local notation "K" => fun (H : ℕ → InwardSmoothBackground a) k j =>
  InwardSmoothBackground.chart (H j) (P.centers k) P.chart_pos P.chart_lt P.chart_inside
local notation "Stage" => InwardAdaptiveStage p P.centers P.chart_pos P.chart_lt P.chart_inside ℓ Gb

private theorem rapid_zero_representative (a : ℝ) (S : Set (ℝ × ℝ)) :
    RapidProfile a S (0 : SlowProfile a).representative :=
  (RapidProfile.zero a S).congr fun z hz =>
    funext fun q => by rw [(0 : SlowProfile a).representative_apply ⟨z, hz⟩, SlowProfile.zero_apply]

private theorem exists_explicit_packet_chart_successor
    {n : ℕ} (ha : 0 ≤ a) (hq : ∀ (k : Fin P.count) (r : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
      |angularTemporal N r * incidentAmplitude N Λ (P.envelope k) y *
        burgIntegral (angularDamping N Λ r) t| ≤ 1 / 4) (hc : c 0 = 1)
    (hrec : ∀ j : ℕ, 0 < j →
      (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
    (S : Stage n) (G : InwardSmoothBackground a)
    (hg : ∀ k, HasPolynomialTimeGrowth (G.chart (P.centers k) P.chart_pos P.chart_lt P.chart_inside))
    (k : Fin P.count) :
    let H := Function.update S.H n G
    let i := n + 2
    let F := Function.update (S.F k) i 0
    let R := inwardResonantKnownResidual A ℓ i F (K H k) Gb
    ∃ hR : RapidProfile a (tsupport (P.envelope k)) R.representative,
      let U := IncidentLabels.incidentTransportVelocity hN hΛ (P.envelope_smooth k)
        (P.envelope_compact k) (hq k) ha hR
      let F' := inwardResonantSuccessor (IncidentLabels.P A) (IncidentLabels.d A) Λ (IncidentLabels.P_pos A) (IncidentLabels.d_pos A) ℓ i
        (inwardAxialPotentialUpdate (IncidentLabels.P A) (IncidentLabels.d A) Λ i F (K H k) Gb) (K H k) Gb U
      InwardDefectStage (p k) ℓ F' (K H k) Gb i ∧
      (∀ j ≤ n, F' j = S.F k j) := by
  intro H i F R
  let V := K H k
  let hS := S.defect k
  have hFi : F i = 0 := Function.update_self _ _ _
  have hF (j : ℕ) : F j = S.F k j := by
    by_cases hj : j = i
    · subst j
      exact hFi.trans (hS.tail_zero i (show n + 1 < n + 2 by omega)).symm
    · exact Function.update_of_ne hj _ _
  have hF₀ : F 0 = (p k).F0 := (hF 0).trans hS.leading
  have hprincipal := hF₀.symm ▸ (p k).profilePrincipal_F0_eq_zero
  have hreg (j : ℕ) : RapidProfile a (tsupport (P.envelope k)) (F j).representative ∧
      ∀ z : profileDomain a, LatticeConjSymmetric (F j z) := by
    rw [hF j]
    exact hS.regular j
  have hsupp (j : ℕ) (z : profileDomain a) (q : WaveLattice) (hq : q ≠ 0) : V j z q = 0 :=
    inwardBackgroundProfile_apply_of_ne_zero (P.centers k) P.chart_pos P.chart_lt
      P.chart_inside (H j).smooth z hq
  have hsym (j : ℕ) (z : profileDomain a) : LatticeConjSymmetric (V j z) :=
    conj_symmetric_of_joint_support (fun q hq => hsupp j z q hq)
      (inwardBackgroundProfile_conj_apply (P.centers k) P.chart_pos P.chart_lt
        P.chart_inside (H j).smooth z 0)
  have hK (j : ℕ) (hj : j < n) : V j = K S.H k j :=
    congrArg (fun W : InwardSmoothBackground a =>
      W.chart (P.centers k) P.chart_pos P.chart_lt P.chart_inside)
      (Function.update_of_ne hj.ne _ _ : H j = S.H j)
  have hgrowth (j : ℕ) (hj : j ≤ i - 2) : HasPolynomialTimeGrowth (V j) := by
    have hj' : j ≤ n := by omega
    rcases eq_or_lt_of_le hj' with rfl | hlt
    · simpa only [V, H, Function.update_self] using hg k
    · rw [hK j hlt]
      exact S.slow_growth k j hlt
  have hR : RapidProfile a (tsupport (P.envelope k)) R.representative := by
    change RapidProfile a _ (inwardResonantKnownResidual A ℓ i F V Gb).representative
    rw [inwardResonantKnownResidual_eq_inwardKnownResonantResidual]
    exact rapid_inward_known_resonant_residual (IncidentLabels.P_pos A) (IncidentLabels.d_pos A) ℓ c F V (by omega) hprincipal
      (fun j _ => (hreg j).1) (fun j _ => hsupp j) hgrowth
  have hRreal (z : profileDomain a) : LatticeConjSymmetric (R z) := by
    change LatticeConjSymmetric (inwardResonantKnownResidual A ℓ i F V Gb z)
    rw [inwardResonantKnownResidual_eq_inwardKnownResonantResidual]
    exact conj_symmetric_inward_known_resonant_residual (IncidentLabels.P_pos A) (IncidentLabels.d_pos A) ℓ c F V (by omega)
      hprincipal (fun j _ => (hreg j).2) (fun j _ => hsym j) z
  obtain ⟨hcancel, hpreserve, hagree, hU, hUreal, _⟩ :=
    (p k).inward_resonant_step_with_defect hN hΛ (P.envelope_smooth k) (P.envelope_compact k)
      (hq k) ha ℓ hc hrec F V (i := i) (by omega) hF₀
      (fun j _ z => by rw [hF j]; exact hS.joint_zero j z) (hsupp (i - 2)) hR hRreal
  refine ⟨hR, ?_⟩
  intro U F'
  have hearly (j : ℕ) (hj : j ≤ n) : F' j = S.F k j :=
    (hagree j (by omega) (by omega)).trans (hF j)
  have htail (j : ℕ) (hj : i < j) : F' j = 0 :=
    (hagree j (by omega) (by omega)).trans ((hF j).trans (hS.tail_zero j (by omega)))
  have hregular := inward_resonant_successor_estimates (IncidentLabels.P_pos A) (IncidentLabels.d_pos A) ℓ c F V (i := i)
    (by omega) (fun z q hq => by rw [hF₀]; exact not_not.mp fun h => ((p k).support_F0 z h).2.1 hq)
    hprincipal (fun j _ => (hreg j).1) (fun j _ => (hreg j).2)
    (fun j _ => hsupp j) hgrowth (fun j _ => hsym j) U hU hUreal
  have hres (j : ℕ) (hj : j < i) :
      profileResidualCoeff (inwardProfileOperators a (IncidentLabels.P A) (IncidentLabels.d A) Λ) (kappa a) (ell a ℓ) j F' V Gb =
        profileResidualCoeff (inwardProfileOperators a (IncidentLabels.P A) (IncidentLabels.d A) Λ) (kappa a) (ell a ℓ)
          j (S.F k) (K S.H k) Gb := by
    rw [(hpreserve j hj).1, show F = S.F k from funext hF]
    exact profileResidualCoeff_eq_of_slow_agree_below _ _ _ _ _ hj
      (fun m hm => hK m (by omega))
  refine ⟨⟨(hearly 0 (Nat.zero_le n)).trans hS.leading, ?_, ?_, ?_, ?_, ?_, htail⟩, hearly⟩
  · intro j z
    change inwardResonantSuccessor (IncidentLabels.P A) (IncidentLabels.d A) Λ (IncidentLabels.P_pos A) (IncidentLabels.d_pos A) ℓ i
      (inwardAxialPotentialUpdate (IncidentLabels.P A) (IncidentLabels.d A) Λ i F V Gb) V Gb U j z 0 = 0
    rw [inward_joint_successor_apply_zero (IncidentLabels.P_pos A) (IncidentLabels.d_pos A) ℓ i F V Gb U j z, hF j]
    exact hS.joint_zero j z
  · intro j
    by_cases hj' : j ≤ i
    · exact hregular j hj'
    · rw [htail j (by omega)]
      exact ⟨rapid_zero_representative _ _, fun z q => by simp only [SlowProfile.zero_apply, map_zero]⟩
  · intro j _ hj
    rw [hres j (by omega)]
    exact hS.residual_low_zero j (by omega) hj
  · intro j hj z q hq
    rcases eq_or_lt_of_le hj with rfl | hj'
    · exact (hcancel z q).trans (ite_eq_right hq)
    · rw [hres j hj']
      exact hS.residual_off_joint_zero j (by omega) z q hq
  · intro z q hq
    let Fa := inwardAxialPotentialUpdate (IncidentLabels.P A) (IncidentLabels.d A) Λ i F V Gb
    let Fr := inwardResonantPotentialUpdate (IncidentLabels.d A) i Fa U
    change inwardPrincipalUpdate (IncidentLabels.P A) (IncidentLabels.d A) Λ (IncidentLabels.P_pos A) (IncidentLabels.d_pos A) ℓ i Fr V Gb i z q = 0
    rw [inwardPrincipalUpdate_apply_of_resonant (IncidentLabels.P_pos A) (IncidentLabels.d_pos A) ℓ i Fr V Gb z hq,
      show Fr i = Fa i from Function.update_of_ne (by omega : i ≠ i - 1) _ _,
      show Fa i = F i from Function.update_of_ne (by omega : i ≠ i - 1) _ _,
      hFi, SlowProfile.zero_apply]

/-- The adaptive heat construction can retain the explicit first transport update
at any positive stage on the prescribed packets. The successor uses the chart
restriction of the final stage's own first heat coefficient. -/
theorem exists_inwardPacketStage_with_first_successor
    (ha : a ∈ Icc (0 : ℝ) 1) (hD₁ : 1 ≤ D₁)
    (hq : ∀ (k : Fin P.count) (r : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
      |angularTemporal N r * incidentAmplitude N Λ (P.envelope k) y *
        burgIntegral (angularDamping N Λ r) t| ≤ 1 / 4)
    (hc : c 0 = 1)
    (hrec : ∀ j : ℕ, 0 < j →
      (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
    (hbase : ∀ k, resonantModes (IncidentLabels.P A) (IncidentLabels.d A) Λ (firstInwardForcing (IncidentLabels.P A) (IncidentLabels.d A) Λ (p k).F0 (p k).qIn) = 0)
    (M : ℕ) (hM : 0 < M) :
    ∃ F H, InwardPacketStage P p c M F H D₁ ∧
      ∀ k, ∃ hR : RapidProfile a (tsupport (P.envelope k))
          (inwardResonantKnownResidual A ℓ 2 (p k).firstInwardInput (K H k) Gb).representative,
        F k 1 = inwardResonantSuccessor (IncidentLabels.P A) (IncidentLabels.d A) Λ (IncidentLabels.P_pos A) (IncidentLabels.d_pos A) ℓ 2
          (inwardAxialPotentialUpdate (IncidentLabels.P A) (IncidentLabels.d A) Λ 2 (p k).firstInwardInput (K H k) Gb)
          (K H k) Gb (IncidentLabels.incidentTransportVelocity hN hΛ (P.envelope_smooth k)
            (P.envelope_compact k) (hq k) ha.1 hR) 1 := by
  have hb : 1 ≤ D₁ ^ 2 := one_le_pow₀ hD₁
  let Source (H : ℕ → InwardSmoothBackground a) F :=
    InwardSmoothBackground.packetSource H (IncidentLabels.P A) (IncidentLabels.d A) Λ c ℓ F P.centers P.taper_pos P.taper_lt
      P.chart_pos P.chart_lt P.chart_inside
  have build (n : ℕ) : ∃ S : Stage n, InwardPacketStage P p c n S.F S.H D₁ ∧
      (0 < n → ∀ k, ∃ hR : RapidProfile a (tsupport (P.envelope k))
          (inwardResonantKnownResidual A ℓ 2 (p k).firstInwardInput (K S.H k) Gb).representative,
        S.F k 1 = inwardResonantSuccessor (IncidentLabels.P A) (IncidentLabels.d A) Λ (IncidentLabels.P_pos A) (IncidentLabels.d_pos A) ℓ 2
          (inwardAxialPotentialUpdate (IncidentLabels.P A) (IncidentLabels.d A) Λ 2 (p k).firstInwardInput (K S.H k) Gb)
          (K S.H k) Gb (IncidentLabels.incidentTransportVelocity hN hΛ (P.envelope_smooth k)
            (P.envelope_compact k) (hq k) ha.1 hR) 1) := by
    induction n with
    | zero =>
      let H : ℕ → InwardSmoothBackground a := fun _ => ⟨0, contDiffOn_const⟩
      choose F hF using fun k => (p k).inward_joint_stage_one (hbase k) ℓ (K H k) Gb
      have defStage (k : Fin P.count) := (hF k).to_defect_stage
      refine ⟨⟨F, H, fun _ _ => rfl, fun _ j hj => (Nat.not_lt_zero j hj).elim, defStage⟩,
        ⟨defStage, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro j hj
        exact (Nat.not_lt_zero j hj).elim
      · intro j hj
        exact (Nat.not_lt_zero j hj).elim
      · intro j hj
        exact (Nat.not_lt_zero j hj).elim
      · intro _ hpos
        exact (Nat.not_lt_zero 0 hpos).elim
      · intro hpos
        exact (Nat.not_lt_zero 0 hpos).elim
    | succ n ih =>
      obtain ⟨S, hS, hfirst⟩ := ih
      obtain ⟨f, G, hf, hdec, hsource, hrule, hsolves, hgrowth, hjets⟩ :=
        S.exists_adjusted_heat_insertion (c := c) P.correction_smooth P.radius_ge_one ha.1 ha.2
          hb P.taper_pos P.taper_lt hS.rapid_background
      let H := Function.update S.H n G
      have hHself : H n = G := Function.update_self _ _ _
      have hH (j : ℕ) (hj : j < n) : H j = S.H j := Function.update_of_ne hj.ne _ _
      choose hR hchart using exists_explicit_packet_chart_successor hN hΛ P p ha.1 hq hc hrec S G hgrowth
      let F (k : Fin P.count) := inwardResonantSuccessor (IncidentLabels.P A) (IncidentLabels.d A) Λ (IncidentLabels.P_pos A) (IncidentLabels.d_pos A) ℓ (n + 2)
        (inwardAxialPotentialUpdate (IncidentLabels.P A) (IncidentLabels.d A) Λ (n + 2) (Function.update (S.F k) (n + 2) 0) (K H k) Gb)
        (K H k) Gb (IncidentLabels.incidentTransportVelocity hN hΛ (P.envelope_smooth k)
          (P.envelope_compact k) (hq k) ha.1 (hR k))
      have hF (k : Fin P.count) (j : ℕ) (hj : j ≤ n) : F k j = S.F k j := (hchart k).2 j hj
      have htail (j : ℕ) (hj : n + 1 ≤ j) : (H j).value = 0 := by
        rw [show H j = S.H j from Function.update_of_ne (by omega) _ _]
        exact S.slow_tail_zero j (by omega)
      let T : Stage (n + 1) := ⟨F, H, htail, fun k j hj => by
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj'
        · rw [hHself]
          exact hgrowth k
        · rw [hH j hj']
          exact S.slow_growth k j hj', fun k => (hchart k).1⟩
      have hsrc (j : ℕ) (hj : j ≤ n) (t : Ici a) (y : UnitSphere) :
          Source S.H S.F (j + 2) t y = Source H F (j + 2) t y :=
        InwardSmoothBackground.packetSource_eq_of_agree_below (IncidentLabels.P A) (IncidentLabels.d A) Λ c ℓ P.centers
          P.taper_pos P.taper_lt P.chart_pos P.chart_lt P.chart_inside t y
          (fun k m hm => (hF k m (by omega)).symm) (fun m hm => (hH m (by omega)).symm)
      have hheat : ∀ j < n + 1, ∃ g : ℝ → Space → ℝ,
          ContDiff ℝ ∞ (Function.uncurry g) ∧ HasScaledSphereSourceDecay J a 1 g ∧
          (∀ (t : Ici a) (y : UnitSphere), (g t y : ℂ) = Source H F (j + 2) t y) ∧
          inward_adjusted_heat_rule J D₁ P.correction j g (H j) ∧
          SolvesInwardSphericalHeat J g (H j) := by
        intro j hj
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj'
        · exact ⟨f, hf, hdec, fun t y => (hsource t y).trans (hsrc _ le_rfl t y),
            hHself ▸ hrule, hHself ▸ hsolves⟩
        · obtain ⟨g, hg, hdec', hmatch, hrule', hsolves'⟩ := hS.heat j hj'
          exact ⟨g, hg, hdec', fun t y => (hmatch t y).trans (hsrc j hj'.le t y),
            hH j hj' ▸ hrule', hH j hj' ▸ hsolves'⟩
      refine ⟨T, ⟨T.defect, htail, ?_, hheat, ?_, ?_⟩, ?_⟩
      · intro j hj
        change HasRapidTimeJets a (sphere 0 1) (fun z => ((H j).value z : ℂ))
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj'
        · rw [hHself]
          exact hjets
        · rw [hH j hj']
          exact hS.rapid_background j hj'
      · intro j hj k t y hy
        obtain ⟨g, _, _, hmatch, _, hsolve⟩ := hheat j hj
        exact InwardAdaptiveStage.residual_joint_eq_round_correction_of_spherical_heat
          hN hΛ p P.centers P.taper_pos P.taper_lt P.chart_pos P.chart_lt P.chart_inside T
          hc hrec P.taper_inside P.taper_separated hsolve t k y hy (hmatch t y)
      · intro L _ hL
        obtain ⟨g, _, _, _, h0, _⟩ := hheat 0 (Nat.zero_lt_succ n)
        obtain ⟨U, hU, _, htrace⟩ := inward_adjusted_heat_rule_initial_trace P.correction_smooth
          (zero_lt_one.trans_le P.radius_ge_one) (zero_lt_one.trans_le hD₁) hL h0
        exact ⟨U, hU, htrace⟩
      · intro _ k
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · have hinput := (S.defect k).eq_firstInwardInput
          have hupdate : Function.update (S.F k) 2 0 = (p k).firstInwardInput := by
            rw [hinput]
            funext j
            by_cases hj : j = 2
            · subst j
              simp [InitialProfile.firstInwardInput]
            · exact Function.update_of_ne hj _ _
          have hid : inwardResonantKnownResidual A ℓ 2 (Function.update (S.F k) 2 0) (K H k) Gb =
              inwardResonantKnownResidual A ℓ 2 (p k).firstInwardInput (K H k) Gb := by rw [hupdate]
          let hR' := hid ▸ hR k
          refine ⟨hR', ?_⟩
          have hU := incident_transport_eq_of_residual_eq hN hΛ (P.envelope_smooth k)
            (P.envelope_compact k) (hq k) ha.1 hid (hR k) hR'
          change F k 1 = _
          dsimp only [F]
          rw [hU, hupdate]
        · obtain ⟨hR₀, heq⟩ := hfirst hn k
          have h0 : K S.H k 0 = K H k 0 :=
            congrArg (fun W : InwardSmoothBackground a =>
              W.chart (P.centers k) P.chart_pos P.chart_lt P.chart_inside) (hH 0 hn).symm
          have hid := first_known_residual_eq_of_slow_zero_eq ℓ A (p k).firstInwardInput Gb
            (H := K S.H k) (H' := K H k) h0
          let hR' := hid ▸ hR₀
          refine ⟨hR', ?_⟩
          have hU := incident_transport_eq_of_residual_eq hN hΛ (P.envelope_smooth k)
            (P.envelope_compact k) (hq k) ha.1 hid hR₀ hR'
          change F k 1 = _
          have hax := first_axial_update_eq_of_slow_zero_eq (IncidentLabels.P A) (IncidentLabels.d A) Λ
            (p k).firstInwardInput Gb (H := K S.H k) (H' := K H k) h0
          rw [hF k 1 hn, heq, hU, hax]
          simp only [inwardResonantSuccessor, inwardPrincipalUpdate_of_ne _ _ _ _ _ _
            (by decide : 1 ≠ 2)]
          rfl
  obtain ⟨S, hS, hfirst⟩ := build M
  exact ⟨S.F, S.H, hS, hfirst hM⟩

end PacketIteration

/-- For every prescribed stage of order at least two, the rounded packet data
support a common physical slab with the sharpened first-order estimates. The
complete selected coefficient is exactly the normalized order-two successor,
and the heat derivative is taken from the same selected stage. -/
theorem exists_inward_realization_first_physical_stage {N Λ : ℕ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) {d : ℝ} (hd : 1 ≤ d)
    (M : ℕ) (hM : 2 ≤ M) :
    let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
    let A := incidentLabels hN₀ hΛ
    ∃ (aStar ε₀ : ℝ), 0 < aStar ∧ aStar ≤ 1 ∧ 0 < ε₀ ∧
      let ℓ := (aStar / 16) / ((Λ : ℝ) ^ (2 : ℕ) * N)
      0 < ℓ ∧
      let I := Ioo (0 : ℝ) ε₀
      let a := fun (ε : I) => 1 - (ε : ℝ) ^ (1 / 8 : ℝ)
      let D := fun (ε : I) => (ε : ℝ) ^ (-1 / 256 : ℝ)
      let D₁ := fun (ε : I) => (ε : ℝ) ^ (-1 / 128 : ℝ)
      ∃ J : I → ℝ, (∀ ε, d ≤ D ε ∧ 120 * D ε ≤ D₁ ε ∧ D₁ ε ≤ J ε) ∧
        (∀ ε : I, ∃ exponent : ℕ, Odd exponent ∧ 5 < exponent ∧
          let L := (ε : ℝ) ^ (2 : ℕ) * ℓ
          |(exponent : ℝ) - (1 + 2 * L * Real.exp (1 / (ε : ℝ)))| ≤ 1 ∧
          J ε = nullSphereRadius ((2 / ((exponent : ℝ) - 1)) * L)) ∧
        ∃ (P : ∀ ε, InwardPacketData N Λ aStar (J ε) (D ε) d)
          (p : ∀ (ε : I) (k : Fin (P ε).count),
            InitialProfile (a ε) A ((P ε).envelope k))
          (c : I → ℕ → ℝ)
          (H : ∀ ε, ℕ → InwardSmoothBackground (a ε))
          (F : ∀ ε, Fin (P ε).count → ℕ → SlowProfile (a ε)),
          (∀ ε, c ε 0 = 1 ∧ c ε 1 = 2 ∧
            ∀ j : ℕ, 0 < j →
              (j : ℝ) * radialStationaryLogCoeff (c ε) j =
                c ε j - (if j = 1 then 2 else 0)) ∧
          (∀ ε, InwardPacketStage (P ε) (p ε) (c ε) M (F ε) (H ε) (D₁ ε)) ∧
          let K := fun (ε : I) (k : Fin (P ε).count) (j : ℕ) =>
            (H ε j).chart ((P ε).centers k) (P ε).chart_pos (P ε).chart_lt (P ε).chart_inside
          let Gb := fun (ε : I) => radialPotentialCoeff (a ε) (c ε) ℓ
          let f := fun (ε : I) (k : Fin (P ε).count) => (p ε k).firstInwardInput
          let Fa := fun (ε : I) (k : Fin (P ε).count) =>
            inwardAxialPotentialUpdate A.P A.d Λ 2 (f ε k) (K ε k) (Gb ε)
          let R := fun (ε : I) (k : Fin (P ε).count) =>
            inwardResonantKnownResidual A ℓ 2 (f ε k) (K ε k) (Gb ε)
          ∃ ha : ∀ ε, a ε ∈ Icc (1 / 2 : ℝ) 1,
            ∃ hquarter : ∀ (ε : I) (k : Fin (P ε).count) (r : AngularIndex N),
              ∀ t ∈ Ici (a ε), ∀ y,
                |angularTemporal N r * incidentAmplitude N Λ ((P ε).envelope k) y *
                  burgIntegral (angularDamping N Λ r) t| ≤ 1 / 4,
            ∃ hR : ∀ (ε : I) (k : Fin (P ε).count), RapidProfile (a ε) univ (R ε k).representative,
              (∀ (ε : I) (k : Fin (P ε).count),
                let U := IncidentLabels.incidentTransportVelocity hN₀ hΛ
                  ((P ε).envelope_smooth k) ((P ε).envelope_compact k) (hquarter ε k)
                  ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha ε).1) (hR ε k)
                F ε k 1 = inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
                  (Fa ε k) (K ε k) (Gb ε) U 1) ∧
              ∀ n j : ℕ, ∃ Kfirst Kheat : ℝ, 0 < Kfirst ∧ 0 < Kheat ∧
                ∀ (ε : I) (k : Fin (P ε).count) (z : profileDomain (a ε)),
                  (kappaDerivation (a ε) (K ε k 0)).jetSeminorm n j z ≤ Kheat ∧
                  (z.val.1 ≤ 2 → (F ε k 1).jetSeminorm n j z ≤ Kfirst) := by
  intro hN₀ A
  obtain ⟨aStar, B, C, _, haStar, haStar₁, hBC, εr, hεr, hreal⟩ :=
    exists_inward_realization hN hΛ hd
  obtain ⟨εb, hεb, hℓ, hbound⟩ :=
    exists_uniform_jetSeminorm_inward_first_physical hN hΛ B C (fun m => (hBC m).2.1) hd haStar
  obtain ⟨δ, hδ, hq⟩ := exists_incident_line_quarter_slab hΛ hN
  let aq : ℝ := 1 - δ
  have haq : aq < 1 := sub_lt_self _ hδ
  let εq := (1 - aq) ^ (8 : ℕ)
  let ε₀ := min εr (min εb εq)
  refine ⟨aStar, ε₀, haStar, haStar₁,
    lt_min hεr (lt_min hεb (pow_pos (sub_pos.mpr haq) _)), hℓ, ?_⟩
  intro I a D D₁
  let ℓ := (aStar / 16) / ((Λ : ℝ) ^ (2 : ℕ) * N)
  have hdata (ε : I) :
      ∃ J : ℝ, (d ≤ D ε ∧ 120 * D ε ≤ D₁ ε ∧ D₁ ε ≤ J) ∧
        (∃ exponent : ℕ, Odd exponent ∧ 5 < exponent ∧
          let L := (ε : ℝ) ^ (2 : ℕ) * ℓ
          |(exponent : ℝ) - (1 + 2 * L * Real.exp (1 / (ε : ℝ)))| ≤ 1 ∧
          J = nullSphereRadius ((2 / ((exponent : ℝ) - 1)) * L)) ∧
        ∃ (P : InwardPacketData N Λ aStar J (D ε) d)
          (p : ∀ k, InitialProfile (a ε) A (P.envelope k))
          (c : ℕ → ℝ) (H : ℕ → InwardSmoothBackground (a ε))
          (F : Fin P.count → ℕ → SlowProfile (a ε)),
          (c 0 = 1 ∧ c 1 = 2 ∧ ∀ j : ℕ, 0 < j →
            (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0)) ∧
          InwardPacketStage P p c M F H (D₁ ε) ∧
          (∀ k m x, ‖iteratedFDeriv ℝ m (P.envelope k) x‖ ≤ C m * (d⁻¹) ^ m) ∧
          (∀ m x, ‖iteratedFDeriv ℝ m (fun y : Space =>
              ((Λ : ℝ) ^ (2 : ℕ) * (N : ℝ)) * P.correction y) x‖ ≤
            B m * ((d / J)⁻¹) ^ m) ∧
          ∃ ha : 0 ≤ a ε,
            ∃ hquarter : ∀ k (r : AngularIndex N), ∀ t ∈ Ici (a ε), ∀ y,
              |angularTemporal N r * incidentAmplitude N Λ (P.envelope k) y *
                burgIntegral (angularDamping N Λ r) t| ≤ 1 / 4,
            let K := fun k j => (H j).chart (P.centers k) P.chart_pos P.chart_lt P.chart_inside
            let Gb := radialPotentialCoeff (a ε) c ℓ
            ∀ k, ∃ hR : RapidProfile (a ε) (tsupport (P.envelope k))
                (inwardResonantKnownResidual A ℓ 2 (p k).firstInwardInput (K k) Gb).representative,
              F k 1 = inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
                (inwardAxialPotentialUpdate A.P A.d Λ 2 (p k).firstInwardInput (K k) Gb)
                (K k) Gb (IncidentLabels.incidentTransportVelocity hN₀ hΛ (P.envelope_smooth k)
                  (P.envelope_compact k) (hquarter k) ha hR) 1 := by
    have hε : (ε : ℝ) ∈ Ioo 0 εr :=
      ⟨ε.property.1, ε.property.2.trans_le (min_le_left _ _)⟩
    obtain ⟨_, hdD, hD₁, hDD₁, _, _, exponent, hodd, hfive, hnear, _, _, hD₁J,
      P, henv, hcorr, _, c, ha, ha₁, hc₀, hc₁, hc, p, hstage⟩ := hreal ε hε
    have hεq : (ε : ℝ) ≤ εq := ε.property.2.le.trans
      ((min_le_right _ _).trans (min_le_right _ _))
    have hstart : aq ≤ a ε :=
      le_first_heat_initial_time_of_le_pow haq ε.property.1.le hεq
    have hquarter (k : Fin P.count) (r : AngularIndex N) :=
      hq (a ε) hstart (P.envelope k) (P.envelope_range k) r
    obtain ⟨F₀, H₀, hzero, _⟩ := hstage 0
    have hbase (k : Fin P.count) :
        resonantModes A.P A.d Λ (firstInwardForcing A.P A.d Λ (p k).F0 (p k).qIn) = 0 := by
      let S := hzero.defect k
      apply SlowProfile.ext
      intro z q
      rw [resonantModes_apply, SlowProfile.zero_apply]
      by_cases hq' : latticeInwardSymbol A.P A.d Λ q = 0
      · rw [indicator_of_mem (show q ∈ {m | latticeInwardSymbol A.P A.d Λ m = 0} from hq')]
        have hz := congrArg (fun v : SlowProfile (a ε) => v z q)
          (S.residual_low_zero 1 le_rfl le_rfl)
        rw [(p k).profileResidualCoeff_one_apply_of_resonant ℓ (F₀ k)
          (fun j => (H₀ j).chart (P.centers k) P.chart_pos P.chart_lt P.chart_inside)
          (radialPotentialCoeff (a ε) c ℓ) S.leading z hq', SlowProfile.zero_apply] at hz
        exact hz
      · exact indicator_of_notMem
          (show q ∉ {m | latticeInwardSymbol A.P A.d Λ m = 0} from hq') _
    obtain ⟨F, H, hpacket, hfirst⟩ := exists_inwardPacketStage_with_first_successor
      hN₀ hΛ P p ⟨ha, ha₁.le⟩ hD₁ hquarter hc₀ hc hbase M (by omega)
    exact ⟨_, ⟨hdD, hDD₁, hD₁J⟩, ⟨exponent, hodd, hfive, hnear, rfl⟩,
      P, p, c, H, F, ⟨hc₀, hc₁, hc⟩, hpacket, henv, hcorr, ha, hquarter, hfirst⟩
  choose J hscales hround P p c H F hc hstage henv hcorr hapos hquarter hfirst using hdata
  obtain ⟨ha, hq', hR, hest⟩ := hbound (fun ε : I => ε.val) J
    (fun ε => ⟨ε.property.1, ε.property.2.trans_le
      ((min_le_right _ _).trans (min_le_left _ _))⟩)
    (fun ε => (hscales ε).1) (fun ε => (hscales ε).2.1) (fun ε => (hscales ε).2.2)
    P p H c (fun _ => M) F (fun ε => (hc ε).2.1) (fun _ => by omega) hstage henv hcorr
  refine ⟨J, hscales, hround, P, p, c, H, F, hc, hstage, ha, hq', hR, ?_, ?_⟩
  · intro ε k
    obtain ⟨hR₀, heq⟩ := hfirst ε k
    have hU := incident_transport_eq_of_residual_eq hN₀ hΛ ((P ε).envelope_smooth k)
      ((P ε).envelope_compact k) (hq' ε k) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha ε).1)
      rfl hR₀ (hR ε k)
    exact heq.trans (congrArg (fun U => inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
      (inwardAxialPotentialUpdate A.P A.d Λ 2 (p ε k).firstInwardInput
        (fun j => (H ε j).chart ((P ε).centers k) (P ε).chart_pos (P ε).chart_lt (P ε).chart_inside)
        (radialPotentialCoeff (a ε) (c ε) ℓ))
      (fun j => (H ε j).chart ((P ε).centers k) (P ε).chart_pos (P ε).chart_lt (P ε).chart_inside)
      (radialPotentialCoeff (a ε) (c ε) ℓ) U 1) hU)
  · intro n j
    obtain ⟨Kfirst, Kheat, hKfirst, hKheat, hjet⟩ := hest n j
    refine ⟨Kfirst, Kheat, hKfirst, hKheat, fun ε k z => ⟨(hjet ε k z).1, fun hz => ?_⟩⟩
    obtain ⟨hR₀, heq⟩ := hfirst ε k
    have hU := incident_transport_eq_of_residual_eq hN₀ hΛ ((P ε).envelope_smooth k)
      ((P ε).envelope_compact k) (hq' ε k) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha ε).1)
      rfl hR₀ (hR ε k)
    rw [heq, hU]
    exact (hjet ε k z).2 hz

end NLW
