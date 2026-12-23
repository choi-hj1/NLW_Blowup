module

public import NLW.Angular.InwardHistoryStart
import all NLW.Angular.InwardSequence
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # One sequence of stages for the inward histories of all lengths

Section 3.4, (3.30). The recursion for the coefficients `G̃_j`, `Ḡ_j` of the inward potential does
not depend on the order at which it is stopped, and all steps are possible on a common slab `κ ≥ 1 -
δ`. So there is one infinite sequence of stages whose restrictions are the histories of all lengths.
The coefficient of order `j` is the same for all lengths.
-/

public section

open Set
open scoped ContDiff

namespace NLW

open SlowProfile InwardSequenceStage

variable {ι : Type*} {aStar : ℝ} {N Λ : ℕ}

/-- One step of the recursion on the common slab: the bounds of the stage `r` give the next stage.
-/
private theorem exists_next (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (c : ℕ → ℝ) (ℓ : ℝ) {J D D₁ d : ι → ℝ}
    (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u) (hD₁ : ∀ u, 1 ≤ D₁ u)
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
    (B : ℕ → ℝ) (hB : ∀ u k m y, ‖iteratedFDeriv ℝ m ((P u).envelope k) y‖ ≤ B m) :
    let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
    let A := incidentLabels hN₀ hΛ
    ∃ δ > (0 : ℝ), ∀ {a : ℝ}, a ∈ Icc (1 / 2 : ℝ) 1 → 1 - δ ≤ a →
      ∀ (p : ∀ u k, InitialProfile a A ((P u).envelope k)) (r : ℕ)
        (S : InwardSequenceStage a (fun u ↦ (P u).count)), Bounds P D₁ A p r S →
        ∃ T, Step P D₁ hN₀ hΛ c ℓ (r + 3) S T ∧ Bounds P D₁ A p (r + 1) T := by
  intro hN₀ A
  obtain ⟨δ, hδ, advance⟩ := weighted_packet_step_common_slab (ι := ι) hN hΛ
  refine ⟨δ, hδ, ?_⟩
  intro a ha hstart p r S prev
  have ha₀ : 0 ≤ a := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans ha.1
  choose CF hCF hfast using prev.fast_jets
  choose CH hCH hslow using prev.slow_jets
  obtain ⟨G, hheat, hG, hchart, hquarter, hR, hfast_eq, htrace, hnr, hnew⟩ :=
    advance (i := r + 3) (by omega) c ℓ CF CH B hCF hCH
      ha hstart hD hJ hD₁ P hB p S.fast S.slow
      prev.leading prev.nonresonant
      (fun n j b u k m hm ↦ hfast n j b u k m (by omega))
      (fun n b u m hm ↦ hslow n b u m (by omega))
  let H' := fun u ↦ Function.update (S.slow u) (r + 3 - 2) (G u)
  let V := fun u k m ↦ (H' u m).chart ((P u).centers k)
    (P u).chart_pos (P u).chart_lt (P u).chart_inside
  let Gb := radialPotentialCoeff a c ℓ
  let Fz := fun u k ↦ Function.update (S.fast u k) (r + 3) (0 : SlowProfile a)
  let Fa := fun u k ↦ inwardAxialPotentialUpdate A.P A.d Λ (r + 3) (Fz u k) (V u k) Gb
  let F' := fun u k ↦ inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ (r + 3)
    (Fa u k) (V u k) Gb (IncidentLabels.incidentTransportVelocity hN₀ hΛ
      ((P u).envelope_smooth k) ((P u).envelope_compact k) (hquarter u k) ha₀ (hR u k))
  let T : InwardSequenceStage a (fun u ↦ (P u).count) := ⟨F', H'⟩
  have hG' (u : ι) : T.slow u (r + 3 - 2) = G u := Function.update_self _ _ _
  have hstep : Step P D₁ hN₀ hΛ c ℓ (r + 3) S T := by
    refine ⟨hfast_eq, ?_, ?_, hchart, ?_⟩
    · intro u m hm
      exact Function.update_of_ne hm.ne _ _
    · intro u t ht y
      rw [hG']
      exact hheat u t ht y
    · exact ⟨ha₀, hquarter, hR, fun _ _ ↦ rfl, htrace⟩
  have hG₁ (u : ι) : T.slow u (r + 1) = G u := hG' u
  have hshift : r + 3 - 2 = r + 1 := rfl
  exact ⟨T, hstep, prev.next P ha₀ hD₁ hstep hnr hnew (by
    simpa only [hG₁, hshift] using hG)⟩

/-- Section 3.5: one infinite sequence of stages on a common slab, whose first `M` stages are a
history of length `M` for every `M`. The slab `δ` is chosen after the data `c`, `ℓ`, the packets and
`B`, and before the start `a`, the profiles and the first stage. -/
theorem exists_seedStage_sequence (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (c : ℕ → ℝ) (ℓ : ℝ) {J D D₁ d : ι → ℝ}
    (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u) (hD₁ : ∀ u, 1 ≤ D₁ u)
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
    (B : ℕ → ℝ) (hB : ∀ u k m y, ‖iteratedFDeriv ℝ m ((P u).envelope k) y‖ ≤ B m) :
    let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
    let A := incidentLabels hN₀ hΛ
    ∃ δ > (0 : ℝ), ∀ {a : ℝ}, a ∈ Icc (1 / 2 : ℝ) 1 → 1 - δ ≤ a →
      ∀ (p : ∀ u k, InitialProfile a A ((P u).envelope k))
        (S₀ : InwardSequenceStage a (fun u ↦ (P u).count)), Bounds P D₁ A p 0 S₀ →
        ∃ S : ℕ → InwardSequenceStage a (fun u ↦ (P u).count),
          S 0 = S₀ ∧ ∀ M, History P D₁ hN₀ hΛ p c ℓ M S := by
  classical
  intro hN₀ A
  obtain ⟨δ, hδ, h⟩ := exists_next hN hΛ c ℓ hD hJ hD₁ P B hB
  refine ⟨δ, hδ, fun {a} ha hstart p S₀ h₀ ↦ ?_⟩
  choose next hstep hbounds using h ha hstart p
  let S : ∀ r : ℕ, {T : InwardSequenceStage a (fun u ↦ (P u).count) // Bounds P D₁ A p r T} := fun r ↦
    Nat.rec ⟨S₀, h₀⟩ (fun r T ↦ ⟨next r T.1 T.2, hbounds r T.1 T.2⟩) r
  exact ⟨fun r ↦ (S r).1, rfl, fun M ↦ ⟨fun r _ ↦ (S r).2, fun r _ ↦ hstep r (S r).1 (S r).2⟩⟩

/-- The adjusted start of the inward histories (`exists_weighted_inward_packet_history_adjusted`)
with one sequence of stages for all lengths. The start `a₀` of the slab, the incident profiles, the
first slow coefficient `H₀` and the stages are chosen before the length. -/
theorem exists_seedStage_history_adjusted {d : ℝ} {J D D₁ : ι → ℝ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
    (B C : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m) (c : ℕ → ℝ) (hd : 1 ≤ d) (hD : ∀ u, 1 ≤ D u)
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
        (∀ M, InwardSequenceStage.History P D₁ hN₀ hΛ p c ℓ M S) ∧
        (∀ r (u : ι), (S r).slow u 0 = H₀ u) ∧
        (∀ (u : ι), inward_adjusted_heat_rule (J u) (D₁ u) (P u).correction 0 (source u) (H₀ u) ∧
          SolvesInwardSphericalHeat (J u) (source u) (H₀ u)) ∧
        ∃ (ha₀ : 0 ≤ a)
          (hquarter : ∀ (u : ι) (k : Fin (P u).count) (r : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
            |angularTemporal N r * incidentAmplitude N Λ ((P u).envelope k) y *
              burgIntegral (angularDamping N Λ r) t| ≤ 1 / 4)
          (hR : ∀ (u : ι) (k : Fin (P u).count), RapidProfile a univ (R u k).representative),
          let F' := fun (u : ι) (k : Fin (P u).count) => inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
            (Fa u k) (V u k) Gb (IncidentLabels.incidentTransportVelocity hN₀ hΛ
              ((P u).envelope_smooth k) ((P u).envelope_compact k) (hquarter u k) ha₀ (hR u k))
          S 0 = InwardSequenceStage.initial P p (fun u k => F' u k 1) (fun u k => F' u k 2) H₀ := by
  intro hN₀ A ℓ source
  obtain ⟨a₀, ha₀, hstart⟩ := exists_weighted_inward_packet_history_adjusted hN hΛ P B C hC c 0 hd hD hJ hD₁
    henv hcorr
  obtain ⟨δ, hδ, hseq⟩ := exists_seedStage_sequence hN hΛ c ℓ hD hJ hD₁ P C henv
  refine ⟨max a₀ (1 - δ), ⟨ha₀.1.trans (le_max_left _ _), max_lt ha₀.2 (sub_lt_self _ hδ)⟩, fun a ha ↦ ?_⟩
  obtain ⟨p, H₀, S', hist, hslow, hheat, -, ha', hquarter, hR, hS', -, -⟩ :=
    hstart a ⟨(le_max_left _ _).trans ha.1, ha.2⟩
  obtain ⟨S, hS, hall⟩ := hseq (a := a) ⟨ha₀.1.trans ((le_max_left _ _).trans ha.1), ha.2⟩
    ((le_max_right _ _).trans ha.1) p (S' 0) (hist.bounds 0 le_rfl)
  refine ⟨p, H₀, S, hall, fun r u ↦ ?_, hheat, ha', hquarter, hR, hS.trans hS'⟩
  exact (((hall r).agree_completed P (Nat.zero_le r) le_rfl).2 u 0 le_rfl).trans
    ((congrArg (fun T ↦ T.slow u 0) hS).trans (hslow 0 le_rfl u))

end NLW
