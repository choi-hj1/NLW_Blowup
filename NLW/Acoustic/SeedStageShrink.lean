module

public import NLW.Acoustic.SeedTaperShrink
public import NLW.Acoustic.SeedStageClose
public import NLW.Acoustic.SeedStageFast
public import NLW.Acoustic.SeedTaperInwardSlope
public import NLW.Acoustic.SeedTaperReduce
public import NLW.Acoustic.OuterChartDataStageBounds
public import NLW.Acoustic.OuterChartDataHistoryInward
import NLW.Acoustic.SeedTaperRotate

/-! # The traces of a history on a smaller range of `ε`

Section 3.5. The restriction of a history to `ε < η` has the same coefficients at the pairs of the
smaller range. So all functions at `κ = 1` and all their bounds are read off at the embedded charts.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "MixedLetter" => AcousticMixedLetter
local notation "Plane" => Fin 3 × Fin 3

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r) {η : ℝ} (hη : 0 < η)

/-- A chart of the restricted history as a chart of the history. -/
@[expose] def seedStageEmbed (k : (H.shrink η hη).family.ChartIndex) : H.family.ChartIndex :=
  ⟨k.1.embed (min_le_left _ _), k.2⟩

variable {H hη}

theorem seedStageEmbed_lt (k : (H.shrink η hη).family.ChartIndex) : (H.seedStageEmbed hη k).1.eps < η :=
  H.shrink_eps_lt hη k.1

theorem seedStageEmbed_dom {k : (H.shrink η hη).family.ChartIndex} {q : Lift}
    (hq : q ∈ (H.shrink η hη).family.atlas.dom k) : q ∈ H.family.atlas.dom (H.seedStageEmbed hη k) := by
  obtain ⟨u, k | e⟩ := k <;> exact hq

theorem seedStageEmbed_disk {k : (H.shrink η hη).family.ChartIndex} {y : ℝ × ℝ}
    (hy : y ∈ (H.shrink η hη).family.atlas.disk k) : y ∈ H.family.atlas.disk (H.seedStageEmbed hη k) := by
  obtain ⟨u, k | e⟩ := k <;> exact hy

theorem seedStageShrink_outgoing (k : (H.shrink η hη).family.ChartIndex) :
    (H.shrink η hη).family.outgoing k = H.family.outgoing (H.seedStageEmbed hη k) := by
  obtain ⟨u, k | e⟩ := k <;> rfl

theorem seedStageShrink_wave (k : (H.shrink η hη).family.ChartIndex) :
    (H.shrink η hη).wave k = H.wave (H.seedStageEmbed hη k) := by
  obtain ⟨u, k | e⟩ := k <;> rfl

theorem seedStageShrink_value (k : (H.shrink η hη).family.ChartIndex) :
    (H.shrink η hη).value k = H.value (H.seedStageEmbed hη k) := by
  obtain ⟨u, k | e⟩ := k <;> rfl

theorem seedStageShrink_slopeError (k : (H.shrink η hη).family.ChartIndex) :
    (H.shrink η hη).slopeError k = H.slopeError (H.seedStageEmbed hη k) := by
  obtain ⟨u, k | e⟩ := k <;> rfl

theorem seedStageShrink_fastNext (k : (H.shrink η hη).family.ChartIndex) :
    (H.shrink η hη).fastNext k = H.fastNext (H.seedStageEmbed hη k) := by
  obtain ⟨u, k | e⟩ := k <;> rfl

theorem seedStageShrink_heatTrace (k : (H.shrink η hη).family.ChartIndex) :
    (H.shrink η hη).outerChartHeatTrace k = H.outerChartHeatTrace (H.seedStageEmbed hη k) := by
  obtain ⟨u, k | e⟩ := k <;> rfl

theorem seedStageShrink_charge (k : (H.shrink η hη).family.ChartIndex) :
    seedTaperCharge (H.shrink η hη).family.atlas (H.shrink η hη).family.outgoing k =
      seedTaperCharge H.family.atlas H.family.outgoing (H.seedStageEmbed hη k) := by
  obtain ⟨u, k | e⟩ := k <;> rfl

theorem seedStageShrink_tilt (c₀ : ℝ) (k : (H.shrink η hη).family.ChartIndex) :
    seedTaperTiltBase (H.shrink η hη).family.atlas (H.shrink η hη).wave (H.shrink η hη).family.outgoing
      (H.shrink η hη).value c₀ k = seedTaperTiltBase H.family.atlas H.wave H.family.outgoing H.value c₀
        (H.seedStageEmbed hη k) := by
  obtain ⟨u, k | e⟩ := k <;> rfl

section Transfer

variable {F' : (H.shrink η hη).family.ChartIndex → Lift → ℝ} {F : H.family.ChartIndex → Lift → ℝ}
  (h : ∀ k, F' k = F (H.seedStageEmbed hη k)) {B : ℕ → ℝ}
include h

theorem seedStageShrink_mean (k : (H.shrink η hη).family.ChartIndex) :
    seedTaperMean F' k = seedTaperMean F (H.seedStageEmbed hη k) :=
  funext fun q ↦ congrArg angularMean (funext fun θ ↦ congrFun (h k) (q.1, θ))

theorem seedStageShrink_timeInv (P : ℕ) (k : (H.shrink η hη).family.ChartIndex) :
    seedTaperTimeInv P F' k = seedTaperTimeInv P F (H.seedStageEmbed hη k) :=
  funext fun q ↦ congrArg (fun G ↦ layerMovingDefectPrimitive P 0 G q) (h k)

theorem seedStageShrink_good (hF : H.family.atlas.Good F) : (H.shrink η hη).family.atlas.Good F' := by
  obtain ⟨hc, g, hg⟩ := hF
  refine ⟨fun n ↦ ?_, fun u ↦ g (u.embed (min_le_left _ _)), fun k q hq ↦ ?_⟩
  · obtain ⟨hr, C, hC, b, hb⟩ := hc n
    refine ⟨⟨fun k ↦ ?_, fun k z hz t ↦ ?_, fun k z hz s ↦ ?_⟩, C, hC, b, fun k q hq ↦ ?_⟩
    · rw [h k]
      exact (hr.smooth _).mono fun q hq ↦ seedStageEmbed_dom hq
    · rw [h k]
      exact hr.per₁ _ z (seedStageEmbed_dom (q := (z, 0)) ⟨hz, mem_univ _⟩).1 t
    · rw [h k]
      exact hr.per₂ _ z (seedStageEmbed_dom (q := (z, 0)) ⟨hz, mem_univ _⟩).1 s
    · rw [h k]
      exact hb _ q (seedStageEmbed_dom hq)
  · rw [h k, hg _ (seedStageEmbed_dom hq)]
    obtain ⟨u, k | e⟩ := k <;> rfl

theorem seedStageShrink_jetBound (hF : H.family.atlas.SeedStageJetBound B F) :
    (H.shrink η hη).family.atlas.SeedStageJetBound B F' := fun n ↦ by
  obtain ⟨ε₁, hε₁, hb⟩ := hF n
  refine ⟨ε₁, hε₁, fun k hk q hq ↦ ?_⟩
  rw [h k]
  exact hb (H.seedStageEmbed hη k) hk q (seedStageEmbed_dom hq)

theorem seedStageShrink_rot (a : Plane) (k : (H.shrink η hη).family.ChartIndex) :
    (H.shrink η hη).family.atlas.rot a F' k = H.family.atlas.rot a F (H.seedStageEmbed hη k) := by
  funext q
  unfold SeedTaperAtlas.rot
  rw [h k]
  obtain ⟨u, k | e⟩ := k <;> rfl

theorem seedStageShrink_slowRot (a : Plane) (k : (H.shrink η hη).family.ChartIndex) :
    (H.shrink η hη).family.atlas.slowRot a F' k = H.family.atlas.slowRot a F (H.seedStageEmbed hη k) := by
  funext q
  unfold SeedTaperAtlas.slowRot seedTaperDir
  rw [h k]
  obtain ⟨u, k | e⟩ := k <;> rfl

theorem seedStageShrink_word (w : List MixedLetter) (k : (H.shrink η hη).family.ChartIndex) :
    (H.shrink η hη).family.atlas.seedInnerWord F' w k =
      H.family.atlas.seedInnerWord F w (H.seedStageEmbed hη k) := by
  induction w generalizing k with
  | nil => exact h k
  | cons l w ih =>
    match l with
    | none => exact funext fun q ↦ congrArg (fun G ↦ fderiv ℝ G q ((1, 0), 0)) (ih k)
    | some (.inl i) => exact funext fun q ↦ congrArg (fun G ↦ 2 * Real.pi *
        fderiv ℝ G q (0, if i = 0 then (1, 0) else (0, 1))) (ih k)
    | some (.inr i) => exact seedStageShrink_rot ih (i, i + 1) k

theorem seedStageShrink_traceBound (hF : H.family.atlas.SeedInnerTraceBound B F) :
    (H.shrink η hη).family.atlas.SeedInnerTraceBound B F' := fun n ↦ by
  obtain ⟨ε₁, hε₁, hb⟩ := hF n
  refine ⟨ε₁, hε₁, fun k hk y hy α w hw ↦ ?_⟩
  rw [seedStageShrink_word h w k]
  exact hb (H.seedStageEmbed hη k) hk y (seedStageEmbed_disk hy) α w hw

end Transfer

end SeedTaperHistory

end NLW
