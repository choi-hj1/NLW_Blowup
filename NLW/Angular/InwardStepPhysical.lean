module

public import NLW.Angular.InwardStepAdjusted

import NLW.Angular.FirstOrderUniform
import NLW.Angular.JetMultipliers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Weighted order-two initialization on balanced physical packets -/

public section

open Set Metric
open scoped BigOperators ContDiff

namespace NLW

open SlowProfile

/-- The balanced cell construction supplies common derivative budgets for the
planar envelopes and the rescaled correction before any packet scales are chosen. -/
theorem exists_inwardPacketData_with_uniform_jet_bounds {N Λ : ℕ}
    (hN : 1 ≤ N) (hΛ : 4 ≤ Λ) :
    ∃ (aStar : ℝ) (B C : ℕ → ℝ), 0 < aStar ∧ aStar ≤ 1 ∧
      (∀ m, 0 ≤ B m ∧ 0 ≤ C m) ∧
      ∀ (J D d : ℝ), 1 ≤ d → d ≤ D → 120 * D ≤ J →
        ∃ P : InwardPacketData N Λ aStar J D d,
          (∀ k m x, ‖iteratedFDeriv ℝ m (P.envelope k) x‖ ≤ C m * (d⁻¹) ^ m) ∧
          (∀ m x, ‖iteratedFDeriv ℝ m (fun y : Space =>
            ((Λ : ℝ) ^ (2 : ℕ) * N) * P.correction y) x‖ ≤ B m * ((d / J)⁻¹) ^ m) := by
  obtain ⟨aStar, B, C, haStar, haStar₁, hBC, hcell⟩ := exists_inward_envelopes
  have hΛr : (4 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  refine ⟨aStar, B, C, haStar, haStar₁, hBC, fun J D d hd hdD hDJ => ?_⟩
  obtain ⟨_, _, hJ, hr, hrR, hB, hBC', hCJ, hrB, k, hk, centers, packets,
    lam, correction, hgeom, hsep, hlam, hdisj, hsmooth, hmean, hcount, hmass,
    hcore, hneighborhood, hfar, hsign, hjet, hFjet⟩ := hcell hN hΛr hd hdD hDJ
  let P : InwardPacketData N Λ aStar J D d :=
    ⟨k, hk, centers, packets, lam, correction, hgeom, hJ, hr, hrR, hB, hBC', hCJ, hrB, hsep,
      fun i => (hlam i).1, fun i => (hlam i).2.1, fun i => (hlam i).2.2.1,
      fun i => (hlam i).2.2.2.1, fun i => (hlam i).2.2.2.2, hdisj, hsmooth, hmean,
      hcount, hmass, hcore, hneighborhood, hfar, hsign⟩
  exact ⟨P, hjet, hFjet⟩

/-- On a single positive range of starting times, the balanced physical packets
supply the adjusted first background and the two normalized fast corrections.
The same scale bounds used in the physical realization suffice for every
member of the family. The packets and their derivative budgets are fixed
before the starting time is chosen. -/
theorem exists_weighted_inward_packet_step_physical {N Λ : ℕ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    let hN₀ : 0 < N := LT.lt.trans_le (Nat.zero_lt_succ 56033279) hN
    let A := incidentLabels hN₀ hΛ
    ∃ (a₀ aStar : ℝ) (B C : ℕ → ℝ) (c : ℕ → ℝ),
      let ℓ : ℝ := (aStar / 16) / ((Λ : ℝ) ^ (2 : ℕ) * N)
      a₀ ∈ Ico (1 / 2 : ℝ) 1 ∧ 0 < aStar ∧ aStar ≤ 1 ∧ 0 < ℓ ∧
      (∀ m, 0 ≤ B m ∧ 0 ≤ C m) ∧ c 0 = 1 ∧ c 1 = 2 ∧
      (∀ j : ℕ, 0 < j →
        (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0)) ∧
      ∀ (ι : Type*) (J D D₁ : ι → ℝ) (d : ℝ) (hd : 1 ≤ d) (hdD : ∀ u, d ≤ D u),
        (∀ u, 120 * D u ≤ D₁ u) → (∀ u, D₁ u ≤ J u) →
        ∃ P : ∀ u : ι, InwardPacketData N Λ aStar (J u) (D u) d,
          (∀ u, 1 ≤ D u ∧ 12 * D u ≤ J u ∧ 1 ≤ D₁ u) ∧
          (∀ u k m x, ‖iteratedFDeriv ℝ m ((P u).envelope k) x‖ ≤ C m) ∧
          (∀ u m x, ‖iteratedFDeriv ℝ m (fun y : Space =>
            ((Λ : ℝ) ^ (2 : ℕ) * N) * (P u).correction y) x‖ ≤ B m * ((d / J u)⁻¹) ^ m) ∧
          ∀ a ∈ Ico a₀ 1,
            ∃ (p : ∀ (u : ι) (k : Fin (P u).count), InitialProfile a A ((P u).envelope k))
              (G : ι → InwardSmoothBackground a),
              let source : ι → ℝ → Space → ℝ := fun u =>
                globalFirstHeatSource N Λ (P u).centers (P u).envelope
                  (P u).radius_ge_one (le_trans hd (hdD u))
              let V := fun (u : ι) (k : Fin (P u).count) (_ : ℕ) => (G u).chart ((P u).centers k)
                (P u).chart_pos (P u).chart_lt (P u).chart_inside
              let F := fun (u : ι) (k : Fin (P u).count) => (p u k).firstInwardInput
              let Gb := radialPotentialCoeff a c ℓ
              let Fa := fun (u : ι) (k : Fin (P u).count) => inwardAxialPotentialUpdate A.P A.d Λ 2 (F u k) (V u k) Gb
              let R := fun (u : ι) (k : Fin (P u).count) => inwardResonantKnownResidual A ℓ 2 (F u k) (V u k) Gb
              (∀ u k, resonantModes A.P A.d Λ (firstInwardForcing A.P A.d Λ (p u k).F0 (p u k).qIn) = 0) ∧
              (∀ u, inward_adjusted_heat_rule (J u) (D₁ u) (P u).correction 0 (source u) (G u) ∧
                SolvesInwardSphericalHeat (J u) (source u) (G u)) ∧
              (∀ (u : ι) {M : ℕ} {Fphys : Fin (P u).count → ℕ → SlowProfile a}
                {Hphys : ℕ → InwardSmoothBackground a}, 0 < M →
                InwardPacketStage (P u) (p u) c M Fphys Hphys (D₁ u) →
                (∀ t ≥ a, ∀ y : UnitSphere, (Hphys 0).value (t, y) = (G u).value (t, y)) ∧
                ∀ k, (Hphys 0).chart ((P u).centers k) (P u).chart_pos
                  (P u).chart_lt (P u).chart_inside = V u k 0) ∧
              (∀ n b, ∃ K ≥ (0 : ℝ), ∀ u m (w : List (Fin 3 × Fin 3)), m + w.length ≤ n →
                ∀ t ≥ a, ∀ y : UnitSphere,
                  |scaledSphereWord (J u) w (fun x => iteratedDerivWithin m
                    (fun s => (G u).value (s, x)) (Ici a) t) y| ≤
                    K * D₁ u ^ 2 / (1 + t / D₁ u ^ 2) ^ b) ∧
              ∃ (ha₀ : 0 ≤ a)
                (hquarter : ∀ u k (r : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
                  |angularTemporal N r * incidentAmplitude N Λ ((P u).envelope k) y *
                    burgIntegral (angularDamping N Λ r) t| ≤ 1 / 4)
                (hR : ∀ u k, RapidProfile a univ (R u k).representative),
                let F' := fun (u : ι) (k : Fin (P u).count) => inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
                  (Fa u k) (V u k) Gb (IncidentLabels.incidentTransportVelocity hN₀ hΛ
                    ((P u).envelope_smooth k) ((P u).envelope_compact k) (hquarter u k) ha₀ (hR u k))
                (∀ u k y q, (F' u k 1 - Fa u k 1) ⟨(a, y), le_rfl, mem_univ _⟩ q = 0) ∧
                (∀ u k, nonresonantModes A.P A.d Λ (F' u k 2) = F' u k 2) ∧
                (∀ u k (z : profileDomain a) (q : WaveLattice), q ≠ 0 →
                  profileResidualCoeff (inwardProfileOperators a A.P A.d Λ) (kappa a) (ell a ℓ)
                    2 (F' u k) (V u k) Gb z q = 0) ∧
                ∀ n j b : ℕ, ∃ K : ℝ, 0 ≤ K ∧
                  ∀ (u : ι) (k : Fin (P u).count) (l : ℕ), l ≤ n → ∀ (w : ℕ), w ≤ j →
                    ∀ z : profileDomain a,
                      (p u k).F0.jetSeminorm l w z ≤ K / (1 + z.val.1) ^ b ∧
                      (F' u k 1).jetSeminorm l w z ≤ K * D₁ u ^ (8 : ℕ) / (1 + z.val.1) ^ b ∧
                      (F' u k 2).jetSeminorm l w z ≤ K * D₁ u ^ (8 : ℕ) / (1 + z.val.1) ^ b := by
  intro hN₀ A
  have hN₁ : 1 ≤ N := Nat.one_le_of_lt hN₀
  obtain ⟨aSource, haSource, hincident⟩ := exists_inward_adjusted_step_start hN hΛ
  obtain ⟨aInit, haInit, hinitial⟩ := exists_initial_profile_for_joint_iteration_on_slab hN hΛ
  obtain ⟨aStar, B, C, haStar, haStar₁, hBC, hpackets⟩ :=
    exists_inwardPacketData_with_uniform_jet_bounds hN₁ hΛ
  obtain ⟨c, hc₀, hc₁, _, hrec⟩ := exists_common_radial_series_with_log_identity
  let ℓ : ℝ := (aStar / 16) / ((Λ : ℝ) ^ (2 : ℕ) * N)
  have hℓ : 0 < ℓ := div_pos (div_pos haStar (by norm_num))
    (mul_pos (pow_pos (Nat.cast_pos.mpr (zero_lt_four.trans_le hΛ)) _) (Nat.cast_pos.mpr hN₀))
  let a₀ := max aSource aInit
  refine ⟨a₀, aStar, B, C, c, ⟨haSource.1.trans (le_max_left _ _),
    max_lt haSource.2 haInit.2⟩, haStar, haStar₁, hℓ, hBC,
    hc₀, hc₁, hrec, ?_⟩
  intro ι J D D₁ d hd hdD hDD₁ hD₁J
  have hD (u : ι) : 1 ≤ D u := hd.trans (hdD u)
  have hD₁ (u : ι) : 1 ≤ D₁ u := by linarith only [hD u, hDD₁ u]
  have hJ (u : ι) : 12 * D u ≤ J u := by linarith only [hD u, hDD₁ u, hD₁J u]
  choose P henv hcorr using fun u => hpackets (J u) (D u) d hd (hdD u)
    ((hDD₁ u).trans (hD₁J u))
  have henv' (u : ι) (k : Fin (P u).count) (m : ℕ) (x : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ m ((P u).envelope k) x‖ ≤ C m :=
    (henv u k m x).trans (mul_le_of_le_one_right (hBC m).2
      (pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hd)) (inv_le_one_of_one_le₀ hd)))
  refine ⟨P, fun u => ⟨hD u, hJ u, hD₁ u⟩, henv', hcorr, ?_⟩
  intro a ha
  have haSource' : aSource ≤ a := (le_max_left _ _).trans ha.1
  have haInit' : a ∈ Ico aInit 1 := ⟨(le_max_right _ _).trans ha.1, ha.2⟩
  have ha' : a ∈ Icc (1 / 2 : ℝ) 1 := ⟨haSource.1.trans haSource', ha.2.le⟩
  choose p hbase using fun u (k : Fin (P u).count) =>
    (hinitial a haInit' ((P u).envelope k) ((P u).envelope_smooth k) ((P u).envelope_range k)
      (fun m => ⟨C m, (hBC m).2, henv' u k m⟩)).2
  have hincident' (u : ι) (k : Fin (P u).count) := hincident haSource'
    ((P u).envelope k) ((P u).envelope_smooth k) ((P u).envelope_range k)
  let hquarter := fun u k => (hincident' u k).2
  obtain ⟨G, hheat, hagree, hsphere, ha₀, hR, htrace, hnonres, hfast⟩ :=
    exists_weighted_inward_packet_step_adjusted hN hΛ P hD p B C (fun m => (hBC m).2) c
      ha' hd hJ hD₁ henv' hcorr (fun u k => (hincident' u k).1) hquarter
  refine ⟨p, G, hbase, hheat, hagree, hsphere, ha₀, hquarter, hR, htrace, hnonres, ?_, ?_⟩
  · intro u k z q hq
    exact ((p u k).firstInwardInput_successor_spec hN₀ hΛ ((P u).envelope_smooth k)
      ((P u).envelope_compact k) (hquarter u k) ha₀ hc₀ hrec ((P u).centers k)
      (P u).chart_pos (P u).chart_lt (P u).chart_inside (fun _ => G u) (hR u k)).1 z q hq
  · let I := Σ u : ι, Fin (P u).count
    let amp : ℝ := 245760 / ((Λ : ℝ) ^ (2 : ℕ) * N)
    have hAmp (x : I) (m : ℕ) (y : ℝ × ℝ) :
        ‖iteratedFDeriv ℝ m (incidentAmplitude N Λ ((P x.1).envelope x.2)) y‖ ≤ ‖amp‖ * C m := by
      have he : incidentAmplitude N Λ ((P x.1).envelope x.2) =
          fun w => amp • (P x.1).envelope x.2 w := by
        funext w
        simp only [incidentAmplitude, amp, smul_eq_mul, div_mul_eq_mul_div]
      rw [he, iteratedFDeriv_const_smul_apply'
        (((P x.1).envelope_smooth x.2).contDiffAt.of_le (by simp)), norm_smul]
      exact mul_le_mul_of_nonneg_left (henv' x.1 x.2 m y) (norm_nonneg _)
    have hQ := exists_uniform_jetSeminorm_incident_qIn hN₀ hΛ (fun x : I => p x.1 x.2)
      (fun _ => ha'.1) (fun x => (P x.1).envelope_smooth x.2) (fun m => ‖amp‖ * C m)
      (fun m => mul_nonneg (norm_nonneg _) (hBC m).2) hAmp (fun x => hquarter x.1 x.2)
    intro n j b
    choose Q hQ₀ hQjet using hQ b
    choose K hK hKjet using fun l w => hfast l w b
    let budget (l w : ℕ) := (A.d : ℝ) / 2 * Q l (w + 1) + K l w
    have hbudget (l w : ℕ) : 0 ≤ budget l w :=
      add_nonneg (mul_nonneg (by positivity) (hQ₀ _ _)) (hK _ _)
    let total := ∑ l ∈ Finset.range (n + 1), ∑ w ∈ Finset.range (j + 1), budget l w
    have htotal (l : ℕ) (hl : l ≤ n) (w : ℕ) (hw : w ≤ j) : budget l w ≤ total :=
      (Finset.single_le_sum (fun v _ => hbudget l v) (Finset.mem_range_succ_iff.mpr hw)).trans
        (Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun v _ => hbudget i v))
          (Finset.mem_range_succ_iff.mpr hl))
    refine ⟨total, Finset.sum_nonneg (fun l _ => Finset.sum_nonneg (fun w _ => hbudget l w)),
      fun u k l hl w hw z => ?_⟩
    have hz : 0 ≤ z.val.1 := ha₀.trans z.property.1
    have hden : 0 ≤ (1 + z.val.1) ^ b := by positivity
    have hzero := hQjet l (w + 1) (⟨u, k⟩ : I) z
    rw [abs_of_nonneg hz, zpow_neg, zpow_natCast, ← div_eq_mul_inv] at hzero
    have hzero' : (p u k).F0.jetSeminorm l w z ≤
        ((A.d : ℝ) / 2 * Q l (w + 1)) / (1 + z.val.1) ^ b := by
      rw [(p u k).F0_eq, mul_div_assoc]
      exact (jetSeminorm_radialPrimitive_le _ _ l w z).trans
        (mul_le_mul_of_nonneg_left hzero (by positivity))
    have h₀ : (A.d : ℝ) / 2 * Q l (w + 1) ≤ total :=
      (le_add_of_nonneg_right (hK l w)).trans (htotal l hl w hw)
    have h₁ : K l w ≤ total :=
      (le_add_of_nonneg_left (mul_nonneg (by positivity) (hQ₀ _ _))).trans (htotal l hl w hw)
    have hmono := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₁ (pow_nonneg (zero_le_one.trans (hD₁ u)) 8)) hden
    exact ⟨hzero'.trans (div_le_div_of_nonneg_right h₀ hden),
      (hKjet l w u k z).1.trans hmono, (hKjet l w u k z).2.trans hmono⟩

end NLW
