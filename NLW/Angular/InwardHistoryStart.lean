module

public import NLW.Angular.InwardSequence
public import NLW.Angular.InwardStepAdjusted

import NLW.Angular.InwardFirstPhysical
import NLW.Angular.JetMultipliers
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Inward histories from the adjusted first heat solution -/

public section

open Set
open scoped BigOperators ContDiff

namespace NLW

open SlowProfile

private theorem exists_uniform_inward_leading_jets
    {ι : Type*} {N Λ : ℕ} {a : ℝ} {lam : ι → ℝ × ℝ → ℝ}
    (hN : 0 < N) (hΛ : 4 ≤ Λ)
    (p : ∀ u, InitialProfile a (incidentLabels hN hΛ) (lam u))
    (ha : 1 / 2 ≤ a) (hlam : ∀ u, ContDiff ℝ ∞ (lam u))
    (C : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m)
    (henv : ∀ u m y, ‖iteratedFDeriv ℝ m (lam u) y‖ ≤ C m)
    (hquarter : ∀ u (r : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
      |angularTemporal N r * incidentAmplitude N Λ (lam u) y *
        burgIntegral (angularDamping N Λ r) t| ≤ 1 / 4) :
    ∀ n j b : ℕ, ∃ K ≥ (0 : ℝ), ∀ u (z : profileDomain a),
      (p u).F0.jetSeminorm n j z ≤ K / (1 + z.val.1) ^ b := by
  let s : ℝ := 245760 / ((Λ : ℝ) ^ 2 * N)
  have hamp (u : ι) (m : ℕ) (y : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ m (incidentAmplitude N Λ (lam u)) y‖ ≤ ‖s‖ * C m := by
    have he : incidentAmplitude N Λ (lam u) = fun x => s • lam u x := by
      funext x
      simp only [s, incidentAmplitude, smul_eq_mul, div_mul_eq_mul_div]
    rw [he, iteratedFDeriv_const_smul_apply' ((hlam u).contDiffAt.of_le (by simp)), norm_smul]
    exact mul_le_mul_of_nonneg_left (henv u m y) (norm_nonneg _)
  intro n j b
  obtain ⟨K, hK, hq⟩ := exists_uniform_jetSeminorm_incident_qIn hN hΛ p (fun _ => ha)
    hlam (fun m => ‖s‖ * C m) (fun m => mul_nonneg (norm_nonneg _) (hC m)) hamp
    hquarter b n (j + 1)
  let A := incidentLabels hN hΛ
  have hd : 0 ≤ (A.d : ℝ) / 2 := by positivity
  refine ⟨(A.d : ℝ) / 2 * K, mul_nonneg hd hK, fun u z => ?_⟩
  have hz := ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans ha).trans z.property.1
  have hb := hq u z
  rw [abs_of_nonneg hz, zpow_neg, zpow_natCast, ← div_eq_mul_inv] at hb
  rw [(p u).F0_eq, mul_div_assoc]
  exact (jetSeminorm_radialPrimitive_le _ _ n j z).trans (mul_le_mul_of_nonneg_left hb hd)

/-- The physical scale separation supplies the three lower bounds for the weighted history. -/
theorem inward_packet_history_scale_bounds {d D D₁ J : ℝ}
    (hd : 1 ≤ d) (hdD : d ≤ D) (hDD₁ : 120 * D ≤ D₁) (hD₁J : D₁ ≤ J) :
    1 ≤ D ∧ 12 * D ≤ J ∧ 1 ≤ D₁ := by
  have hD := hd.trans hdD
  have hm : 12 * D ≤ 120 * D :=
    mul_le_mul_of_nonneg_right (by norm_num) (zero_le_one.trans hD)
  have hD₁ : 1 ≤ D₁ := (one_le_mul_of_one_le_of_one_le (by norm_num) hD).trans hDD₁
  exact ⟨hD, hm.trans (hDD₁.trans hD₁J), hD₁⟩

/-- On a common late slab, the adjusted first heat solution supplies the initial stage
of a full weighted history. The first two fast updates use the cutoff charts of that
same heat solution. The corrected background persists at every stage and agrees with
the degree-zero background of any positive physical stage on the same slab and packet data. -/
theorem exists_weighted_inward_packet_history_adjusted
    {ι : Type*} {N Λ : ℕ} {aStar d : ℝ} {J D D₁ : ι → ℝ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ)
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
    (B C : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m) (c : ℕ → ℝ) (M : ℕ)
    (hd : 1 ≤ d) (hD : ∀ u, 1 ≤ D u)
    (hJ : ∀ u, 12 * D u ≤ J u) (hD₁ : ∀ u, 1 ≤ D₁ u)
    (henv : ∀ u k m x, ‖iteratedFDeriv ℝ m ((P u).envelope k) x‖ ≤ C m)
    (hcorr : ∀ u m x, ‖iteratedFDeriv ℝ m (fun y : Space => ((Λ : ℝ) ^ 2 * N) *
      (P u).correction y) x‖ ≤ B m * ((d / J u)⁻¹) ^ m) :
    let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
    let A := incidentLabels hN₀ hΛ
    let ℓ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
    let source := fun (u : ι) => globalFirstHeatSource N Λ (P u).centers (P u).envelope
      (P u).radius_ge_one (hD u)
    ∃ a₀ ∈ Ico (1 / 2 : ℝ) 1, ∀ (a : ℝ), a ∈ Icc a₀ 1 →
      ∃ (p : ∀ (u : ι) (k : Fin (P u).count), InitialProfile a A ((P u).envelope k))
        (H₀ : ι → InwardSmoothBackground a)
        (S : ℕ → InwardSequenceStage a (fun u => (P u).count)),
        let V := fun (u : ι) (k : Fin (P u).count) (_ : ℕ) => (H₀ u).chart ((P u).centers k)
          (P u).chart_pos (P u).chart_lt (P u).chart_inside
        let F := fun (u : ι) (k : Fin (P u).count) => (p u k).firstInwardInput
        let Gb := radialPotentialCoeff a c ℓ
        let Fa := fun (u : ι) (k : Fin (P u).count) => inwardAxialPotentialUpdate A.P A.d Λ 2 (F u k) (V u k) Gb
        let R := fun (u : ι) (k : Fin (P u).count) => inwardResonantKnownResidual A ℓ 2 (F u k) (V u k) Gb
        InwardSequenceStage.History P D₁ hN₀ hΛ p c ℓ M S ∧
        (∀ r ≤ M, ∀ (u : ι), (S r).slow u 0 = H₀ u) ∧
        (∀ (u : ι), inward_adjusted_heat_rule (J u) (D₁ u) (P u).correction 0 (source u) (H₀ u) ∧
          SolvesInwardSphericalHeat (J u) (source u) (H₀ u)) ∧
        (∀ (u : ι) {L : ℕ} {Fphys : Fin (P u).count → ℕ → SlowProfile a}
          {pphys : ∀ k, InitialProfile a A ((P u).envelope k)}
          {Hphys : ℕ → InwardSmoothBackground a}, 0 < L →
          InwardPacketStage (P u) pphys c L Fphys Hphys (D₁ u) →
          (∀ t ≥ a, ∀ y : UnitSphere, (Hphys 0).value (t, y) = (H₀ u).value (t, y)) ∧
          ∀ k : Fin (P u).count, (Hphys 0).chart ((P u).centers k) (P u).chart_pos
            (P u).chart_lt (P u).chart_inside = V u k 0) ∧
        ∃ (ha₀ : 0 ≤ a)
          (hquarter : ∀ (u : ι) (k : Fin (P u).count) (r : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
            |angularTemporal N r * incidentAmplitude N Λ ((P u).envelope k) y *
              burgIntegral (angularDamping N Λ r) t| ≤ 1 / 4)
          (hR : ∀ (u : ι) (k : Fin (P u).count), RapidProfile a univ (R u k).representative),
          let F' := fun (u : ι) (k : Fin (P u).count) => inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
            (Fa u k) (V u k) Gb (IncidentLabels.incidentTransportVelocity hN₀ hΛ
              ((P u).envelope_smooth k) ((P u).envelope_compact k) (hquarter u k) ha₀ (hR u k))
          S 0 = InwardSequenceStage.initial P p (fun u k => F' u k 1) (fun u k => F' u k 2) H₀ ∧
          (∀ (u : ι) (k : Fin (P u).count) (y : ℝ × ℝ) (q : WaveLattice),
            (F' u k 1 - Fa u k 1) ⟨(a, y), le_rfl, mem_univ _⟩ q = 0) ∧
          ∀ n j b : ℕ, ∃ K ≥ (0 : ℝ), ∀ (u : ι) (k : Fin (P u).count) (z : profileDomain a),
            ((S 0).fast u k 1).jetSeminorm n j z ≤ K * D₁ u ^ (8 : ℕ) / (1 + z.val.1) ^ b ∧
            ((S 0).fast u k 2).jetSeminorm n j z ≤ K * D₁ u ^ (8 : ℕ) / (1 + z.val.1) ^ b := by
  classical
  intro hN₀ A ℓ source
  obtain ⟨δp, hδp, hp⟩ := exists_initial_profile hN hΛ
  obtain ⟨a₂, ha₂, hstep₂⟩ := exists_inward_adjusted_step_start hN hΛ
  obtain ⟨δ, hδ, hseq⟩ := InwardSequenceStage.exists_weighted_inward_packet_sequence
    hN hΛ c ℓ M hD hJ hD₁ P C henv
  let a₀ := max a₂ (max (1 - δp) (1 - δ))
  refine ⟨a₀, ⟨ha₂.1.trans (le_max_left _ _),
    max_lt ha₂.2 (max_lt (sub_lt_self _ hδp) (sub_lt_self _ hδ))⟩, ?_⟩
  intro a ha
  have ha' : a ∈ Icc (1 / 2 : ℝ) 1 := ⟨ha₂.1.trans ((le_max_left _ _).trans ha.1), ha.2⟩
  have hpstart : 1 - δp ≤ a :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ha.1)
  have hstart : 1 - δ ≤ a :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ha.1)
  let p (u : ι) (k : Fin (P u).count) : InitialProfile a A ((P u).envelope k) :=
    (Classical.choice (hp ((P u).envelope k) ((P u).envelope_smooth k)
      ((P u).envelope_range k) (fun m => ⟨C m, hC m, henv u k m⟩))).restrictSlab hpstart
  have hstart₂ (u : ι) (k : Fin (P u).count) := hstep₂
    (a := a) ((le_max_left a₂ _).trans ha.1) ((P u).envelope k)
    ((P u).envelope_smooth k) ((P u).envelope_range k)
  let hquarter := fun (u : ι) (k : Fin (P u).count) => (hstart₂ u k).2
  obtain ⟨H₀, hheat, _, hslow, ha₀, hR, htrace, hnr, hfast⟩ :=
    exists_weighted_inward_packet_step_adjusted hN hΛ P hD p B C hC c
      ha' hd hJ hD₁ henv hcorr (fun u k => (hstart₂ u k).1) hquarter
  let V := fun (u : ι) (k : Fin (P u).count) (_ : ℕ) => (H₀ u).chart ((P u).centers k)
    (P u).chart_pos (P u).chart_lt (P u).chart_inside
  let Fa := fun (u : ι) (k : Fin (P u).count) => inwardAxialPotentialUpdate A.P A.d Λ 2 (p u k).firstInwardInput
    (V u k) (radialPotentialCoeff a c ℓ)
  let F' := fun (u : ι) (k : Fin (P u).count) => inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
    (Fa u k) (V u k) (radialPotentialCoeff a c ℓ) (IncidentLabels.incidentTransportVelocity hN₀ hΛ
      ((P u).envelope_smooth k) ((P u).envelope_compact k) (hquarter u k) ha₀ (hR u k))
  let F₁ := fun (u : ι) (k : Fin (P u).count) => F' u k 1
  let F₂ := fun (u : ι) (k : Fin (P u).count) => F' u k 2
  let I := Σ u : ι, Fin (P u).count
  have hlead := exists_uniform_inward_leading_jets hN₀ hΛ
    (fun i : I => p i.1 i.2) ha'.1 (fun i => (P i.1).envelope_smooth i.2)
    C hC (fun i => henv i.1 i.2) (fun i => hquarter i.1 i.2)
  have hinit : InwardSequenceStage.Bounds P D₁ A p 0 (InwardSequenceStage.initial P p F₁ F₂ H₀) := by
    apply InwardSequenceStage.initial_bounds P D₁ p F₁ F₂ H₀ hnr _ hslow
    intro n j b
    choose K₀ hK₀ hzero using fun l w => hlead l w b
    choose K₂ hK₂ htwo using fun l w => hfast l w b
    let K := ∑ l ∈ Finset.range (n + 1), ∑ w ∈ Finset.range (j + 1), (K₀ l w + K₂ l w)
    have hK : 0 ≤ K :=
      Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun w _ => add_nonneg (hK₀ l w) (hK₂ l w)
    refine ⟨K, hK, ?_⟩
    intro u k l hl w hw z
    have hsum : K₀ l w + K₂ l w ≤ K :=
      (Finset.single_le_sum (fun r _ => add_nonneg (hK₀ l r) (hK₂ l r))
        (Finset.mem_range_succ_iff.mpr hw)).trans
        (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun r _ => add_nonneg (hK₀ i r) (hK₂ i r))
          (Finset.mem_range_succ_iff.mpr hl))
    have hle₀ : K₀ l w ≤ K := (le_add_of_nonneg_right (hK₂ l w)).trans hsum
    have hle₂ : K₂ l w ≤ K := (le_add_of_nonneg_left (hK₀ l w)).trans hsum
    have hz := ha₀.trans z.property.1
    have hb : 0 ≤ (1 + z.val.1) ^ b := by positivity
    have hDpos : 0 ≤ D₁ u := zero_le_one.trans (hD₁ u)
    have hpows : D₁ u ^ (8 : ℕ) ≤ D₁ u ^ (16 : ℕ) := pow_le_pow_right₀ (hD₁ u) (by decide)
    exact ⟨(hzero l w ⟨u, k⟩ z).trans (div_le_div_of_nonneg_right hle₀ hb),
      (htwo l w u k z).1.trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle₂ (pow_nonneg hDpos _)) hb),
      (htwo l w u k z).2.trans
        (div_le_div_of_nonneg_right (mul_le_mul hle₂ hpows (pow_nonneg hDpos _) hK) hb)⟩
  obtain ⟨S, hS, hist⟩ := hseq ha' hstart p F₁ F₂ H₀ hinit
  refine ⟨p, H₀, S, hist, ?_, hheat, ?_, ha₀, hquarter, hR, hS, htrace, ?_⟩
  · intro r hr u
    exact ((hist.agree_completed P (Nat.zero_le r) hr).2 u 0 le_rfl).trans
      (congrArg (fun T => T.slow u 0) hS)
  · intro u L Fphys pphys Hphys hL hstage
    exact hstage.first_heat_eq_adjusted hL (hD u) (fun k => (hstart₂ u k).1) (H₀ u) (hheat u).1
  · rw [hS]
    exact hfast

end NLW
