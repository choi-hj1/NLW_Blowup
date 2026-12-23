module

public import NLW.Acoustic.SeedTaperReduce
public import NLW.Acoustic.SeedTaperOutgoingGood
import NLW.Acoustic.SeedTaperOutgoingWave

/-! # The traces at `κ = 1` for a family of packets

Section 4.1. For the packet atlas, with large `N` and `Λ`, common envelope bounds and small `ε`, the
outgoing primitive belongs to the class and satisfies the wave equation at `κ = 1` to leading order.
The data on the inward velocity which are needed in addition are collected in the structure
`SeedTaperInwardTraces` and are assumed here. `SeedTaperActual` constructs them.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

variable {N Λ : ℕ} {aStar : ℝ}

/-- What has to be known of an inward potential near `κ = 1` in the charts of the packet atlas
(Section 4.1 and Lemma 3.10). All families are uniform over the index set of the packets. -/
structure SeedTaperInwardTraces {ι : Type*} (P : SeedTaperPacketFamily ι N Λ aStar) where
  /-- The inward potential in the charts, as a function of `κ`. -/
  potential : P.ChartIndex → Lift → ℝ
  /-- The scaled velocity `(R - 1)/ε` as a function of `x = (κ - 1)/ε`. -/
  wave : P.ChartIndex → Lift → ℝ
  value : P.ChartIndex → Lift → ℝ
  slope : P.ChartIndex → Lift → ℝ
  /-- The constant `c₀` of the graphs. -/
  shift : ℝ
  wave_good : P.atlas.Good wave
  value_good : P.atlas.Good value
  slope_good : P.atlas.Good slope
  smooth : ∀ k, ∀ q ∈ P.atlas.dom k, ContDiffAt ℝ ∞ (potential k)
    ((1 + P.eps k.1 * q.1.1, q.1.2), q.2)
  velocity_eq : ∀ k, ∀ q ∈ P.atlas.dom k, 2 * fderiv ℝ (potential k)
    ((1 + P.eps k.1 * q.1.1, q.1.2), q.2) ((1, 0), 0) = 1 + P.eps k.1 * wave k q
  value_zero : ∀ k, ∀ q ∈ P.atlas.dom k, value k q = seedTaperZero value k q
  /-- At `κ = 1` the inward velocity is `1 + ε ∂_Ω Q^out + O(ε²)`. -/
  value_eq : ∀ k, ∀ q ∈ P.atlas.dom k, seedTaperZero wave k q -
    seedTaperZero (seedTaperDir (seedTaperTimeDir P.atlas.time) P.outgoing) k q =
      P.eps k.1 * value k q
  /-- At `κ = 1` the radial derivative of the inward velocity is `-1` plus the
  charge plus `O(ε)`. -/
  slope_eq : ∀ k, ∀ q ∈ P.atlas.dom k, seedTaperZero (seedTaperDir ((1, 0), 0) wave) k q =
    -1 + seedTaperCharge P.atlas P.outgoing k q + P.eps k.1 * slope k q
  /-- Lemma `sign`: the mean of the normalized tilt has a positive lower bound. -/
  exists_mean_lower : ∃ c > 0, ∀ k, ∀ q ∈ P.atlas.dom k,
    c ≤ seedTaperMean (seedTaperTiltBase P.atlas wave P.outgoing value shift) k q

/-- Section 4.1: for envelopes with common bounds of their derivatives and for a common range of
`ε`, the inward data give all traces which are used for the moving graphs, for `56033280 ≤ N` and `4
≤ Λ`. The class of the outgoing primitive and its wave equation at `κ = 1` come from
`SeedTaperOutgoingGood` and `SeedTaperOutgoingWave`; the inward data are the hypothesis. -/
theorem exists_seedTaperTraces_of_inward (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (B : ℕ → ℝ)
    (hB : ∀ j, 0 ≤ B j) :
    ∃ η > 0, ∀ {ι : Type*} (P : SeedTaperPacketFamily ι N Λ aStar), (∀ i, P.eps i ≤ η) →
      (∀ i k j y, ‖iteratedFDeriv ℝ j ((P.packet i).envelope k) y‖ ≤ B j) →
        ∀ I : SeedTaperInwardTraces P, ∃ T : SeedTaperTraces P.atlas,
          T.inward = I.potential ∧ T.wave = I.wave ∧ T.outgoing = P.outgoing ∧
            T.shift = I.shift := by
  obtain ⟨η, hη, hgood⟩ := SeedTaperPacketFamily.exists_outgoing_good (aStar := aStar)
    (by omega : 2457600 ≤ N) (by omega : 0 < Λ) B hB
  refine ⟨η, hη, fun {ι} P hP henv I ↦ ?_⟩
  have ho := hgood P hP henv
  have hcurv := P.outgoing_curvature hN hΛ ho hB henv
  let R : SeedTaperProfiles P.atlas :=
    { wave := I.wave
      outgoing := P.outgoing
      inward := I.potential
      value := I.value
      slope := I.slope
      curvature := P.outgoingCurvature
      shift := I.shift
      lo_eq := fun _ ↦ rfl
      hi_eq := rfl
      wave_good := I.wave_good
      outgoing_good := ho
      value_good := I.value_good
      slope_good := I.slope_good
      curvature_good := hcurv.1
      inward_smooth := I.smooth
      inward_eq := I.velocity_eq
      value_zero := I.value_zero
      value_eq := I.value_eq
      slope_eq := I.slope_eq
      curvature_eq := hcurv.2
      exists_mean_lower := I.exists_mean_lower }
  exact ⟨R.traces, rfl, rfl, rfl, rfl⟩

end NLW
