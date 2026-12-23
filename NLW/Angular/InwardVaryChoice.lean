module

public import NLW.Angular.InwardHistoryDefect
public import NLW.Angular.IncidentSource
public import NLW.Angular.SlowSource

import NLW.Angular.InwardCanonicalPhysical

/-! # Inward histories on varying physical slabs -/

public section

open Set

namespace NLW

open SlowProfile

namespace InwardSequenceStage

variable {ι η : Type*} {a aStar : ℝ} {N Λ : ℕ} {J D d D₁ : ι → ℝ}

/-- Pull back a stage along a map of packet indices, keeping its coefficient profiles at
the same physical start. -/
@[expose] def reindex {count : ι → ℕ} (S : InwardSequenceStage a count) (f : η → ι) :
    InwardSequenceStage a (fun v ↦ count (f v)) where
  fast v := S.fast (f v)
  slow v := S.slow (f v)

/-- Reindexing preserves the initial stage with the same normalized inputs. -/
theorem reindex_initial (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
    {A : IncidentLabels N Λ} (p : ∀ u k, InitialProfile a A ((P u).envelope k))
    (F₁ F₂ : ∀ u, Fin (P u).count → SlowProfile a) (H₀ : ι → InwardSmoothBackground a)
    (f : η → ι) :
    (initial P p F₁ F₂ H₀).reindex f =
      initial (fun v ↦ P (f v)) (fun v ↦ p (f v)) (fun v ↦ F₁ (f v))
        (fun v ↦ F₂ (f v)) (fun v ↦ H₀ (f v)) := rfl

/-- Every reindexed family inherits the history at the same start. The bounds keep
their original constants, and the heat and transport identities hold at each transition. -/
theorem History.reindex {P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u)}
    {hN : 0 < N} {hΛ : 4 ≤ Λ}
    {p : ∀ u k, InitialProfile a (incidentLabels hN hΛ) ((P u).envelope k)}
    {c : ℕ → ℝ} {ℓ : ℝ} {M : ℕ} {S : ℕ → InwardSequenceStage a (fun u ↦ (P u).count)}
    (hist : History P D₁ hN hΛ p c ℓ M S) (f : η → ι) :
    History (fun v ↦ P (f v)) (fun v ↦ D₁ (f v)) hN hΛ (fun v ↦ p (f v)) c ℓ M
      (fun r ↦ (S r).reindex f) := by
  refine ⟨?_, ?_⟩
  · intro r hr
    have bounds := hist.bounds r hr
    refine ⟨fun v ↦ bounds.leading (f v), fun v ↦ bounds.nonresonant (f v), ?_, ?_⟩
    · intro n j s
      obtain ⟨C, hC, h⟩ := bounds.fast_jets n j s
      exact ⟨C, hC, fun v ↦ h (f v)⟩
    · intro n s
      obtain ⟨C, hC, h⟩ := bounds.slow_jets n s
      exact ⟨C, hC, fun v ↦ h (f v)⟩
  · intro r hr
    have step := hist.step r hr
    refine ⟨fun v ↦ step.fast_eq (f v), fun v ↦ step.slow_eq (f v),
      fun v ↦ step.heat (f v), ?_, ?_⟩
    · intro n j s
      obtain ⟨C, hC, h⟩ := step.chart_jets n j s
      exact ⟨C, hC, fun v ↦ h (f v)⟩
    · obtain ⟨ha, hq, hR, hfast, htrace⟩ := step.fast_update
      exact ⟨ha, fun v ↦ hq (f v), fun v ↦ hR (f v),
        fun v ↦ hfast (f v), fun v ↦ htrace (f v)⟩

end InwardSequenceStage

/-- A family of balanced physical packets has a common late-start threshold. For any
admissible start function, each packet has a singleton history initialized at its
own start by the canonical order-two update and the adjusted first heat solution.
The same histories carry the incident forcing identities and nonzero-label
residual cancellation at every stage. -/
theorem exists_inward_singleton_histories_varying_start {N Λ : ℕ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (M : ℕ) :
    let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
    let A := incidentLabels hN₀ hΛ
    ∃ (aStar : ℝ) (c : ℕ → ℝ),
      let ℓ : ℝ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
      0 < aStar ∧ aStar ≤ 1 ∧ 0 < ℓ ∧ c 0 = 1 ∧ c 1 = 2 ∧
      (∀ j : ℕ, 0 < j →
        (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0)) ∧
      ∀ (ι : Type*) (J D D₁ : ι → ℝ) (d : ℝ) (hd : 1 ≤ d) (hdD : ∀ u, d ≤ D u),
        (∀ u, 120 * D u ≤ D₁ u) → (∀ u, D₁ u ≤ J u) →
        ∃ (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d) (a₀ : ℝ),
          a₀ ∈ Ico (1 / 2 : ℝ) 1 ∧ (∀ u, 1 ≤ D u ∧ 12 * D u ≤ J u) ∧
          ∀ (a : ι → ℝ), (∀ u, a u ∈ Ico a₀ 1) →
          ∃ (p : ∀ u k, InitialProfile (a u) A ((P u).envelope k))
            (H₀ : ∀ u, InwardSmoothBackground (a u))
            (S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit => (P u).count))
            (ha₀ : ∀ u, 0 ≤ a u)
            (hquarter : ∀ u k (j : AngularIndex N), ∀ t ∈ Ici (a u), ∀ y,
              |angularTemporal N j * incidentAmplitude N Λ ((P u).envelope k) y *
                burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4),
            ∀ u,
              let packet := fun _ : Unit => P u
              let source := globalFirstHeatSource N Λ (P u).centers (P u).envelope
                (P u).radius_ge_one (hd.trans (hdD u))
              let V := fun r k m => ((S u r).slow () m).chart ((P u).centers k)
                (P u).chart_pos (P u).chart_lt (P u).chart_inside
              InwardSequenceStage.History packet (fun _ => D₁ u) hN₀ hΛ (fun _ => p u)
                c ℓ M (S u) ∧
              (let V₀ := fun k (_ : ℕ) => (H₀ u).chart ((P u).centers k)
                 (P u).chart_pos (P u).chart_lt (P u).chart_inside
               let F := fun k => (p u k).firstInwardInput
               let Gb := radialPotentialCoeff (a u) c ℓ
               let R := fun k => inwardResonantKnownResidual A ℓ 2 (F k) (V₀ k) Gb
               ∃ hR : ∀ k, RapidProfile (a u) univ (R k).representative,
                 let G := fun k => inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
                   (inwardAxialPotentialUpdate A.P A.d Λ 2 (F k) (V₀ k) Gb) (V₀ k) Gb
                   (IncidentLabels.incidentTransportVelocity hN₀ hΛ ((P u).envelope_smooth k)
                     ((P u).envelope_compact k) (hquarter u k) (ha₀ u) (hR k))
                 S u 0 = InwardSequenceStage.initial packet (fun _ => p u)
                   (fun _ k => G k 1) (fun _ k => G k 2) (fun _ => H₀ u)) ∧
              (∀ k, resonantModes A.P A.d Λ
                (firstInwardForcing A.P A.d Λ (p u k).F0 (p u k).qIn) = 0) ∧
              (∀ k (s : ℝ), a u < s → ∀ w,
                incidentHeatSource N Λ ((P u).envelope k) s w 0 =
                  slowIncidentSource Finset.univ (fun _ => incidentAmplitude N Λ ((P u).envelope k))
                    (incidentVelocity N Λ) (angularDamping N Λ) s w) ∧
              (∀ r ≤ M, (S u r).slow () 0 = H₀ u) ∧
              (inward_adjusted_heat_rule (J u) (D₁ u) (P u).correction 0 source (H₀ u) ∧
                SolvesInwardSphericalHeat (J u) source (H₀ u)) ∧
              (∀ r ≤ M, SolvesInwardSphericalHeat (J u)
                (inwardStepHeatSource (P u) A c ℓ 2 ((S u r).fast ()) ((S u r).slow ()))
                ((S u r).slow () 0)) ∧
              (∀ r ≤ M, ∀ k, InwardDefectStage (p u k) ℓ ((S u r).fast () k)
                (V r k) (radialPotentialCoeff (a u) c ℓ) (r + 2)) ∧
              (∀ r ≤ M, ∀ k j, j ≤ r + 2 → ∀ (z : profileDomain (a u)) (q : WaveLattice), q ≠ 0 →
                profileResidualCoeff (inwardProfileOperators (a u) A.P A.d Λ)
                  (kappa (a u)) (ell (a u) ℓ) j ((S u r).fast () k) (V r k)
                  (radialPotentialCoeff (a u) c ℓ) z q = 0) := by
  classical
  intro hN₀ A
  obtain ⟨aStar, c, hStar, hStar₁, hℓ, hc₀, hc₁, hrec, hfamily⟩ :=
    exists_weighted_inward_packet_history_canonical_physical hN hΛ M
  refine ⟨aStar, c, hStar, hStar₁, hℓ, hc₀, hc₁, hrec, ?_⟩
  intro ι J D D₁ d hd hdD hDD₁ hD₁J
  obtain ⟨P, a₀, ha₀, hscale, hstart⟩ := hfamily ι J D D₁ d hd hdD hDD₁ hD₁J
  refine ⟨P, a₀, ha₀, hscale, ?_⟩
  intro a ha
  -- Build at each physical start before selecting its packet index.
  choose p H₀ S hnonneg hquarter hspec using fun u => hstart (a u) (ha u)
  refine ⟨fun u => p u u, fun u => H₀ u u, fun u r => (S u r).reindex (fun _ : Unit => u),
    hnonneg, fun u => hquarter u u, ?_⟩
  intro u
  obtain ⟨hist, ⟨hR, hS⟩, hforcing, hdiag, hzero, hheat, hstepHeat, _, hdefect, hcancel, _⟩ :=
    hspec u
  refine ⟨hist.reindex (fun _ : Unit => u), ⟨hR u, ?_⟩, hforcing u, hdiag u,
    fun r hr => hzero r hr u, hheat u, fun r hr => hstepHeat r hr u,
    fun r hr => hdefect r hr u, fun r hr => hcancel r hr u⟩
  exact (congrArg (fun T : InwardSequenceStage (a u) (fun v => (P v).count) =>
    T.reindex (fun _ : Unit => u)) hS).trans (InwardSequenceStage.reindex_initial P _ _ _ _ _)

end NLW
