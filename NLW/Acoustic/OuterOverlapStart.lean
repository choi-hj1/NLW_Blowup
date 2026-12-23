module

public import NLW.Acoustic.OuterOverlapLayer
public import NLW.Acoustic.OuterChartDataLayerUniform
public import NLW.Acoustic.OuterChartRefPacket
import all NLW.Acoustic.OuterExactModelCurrent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The transition approximation and the chart solutions have the same data

Proposition 4.3 and Section 4.4. For `0 < r < hi - 5 / 2` and small `ε`, on the graph `s = ε² r`
over the chart about a packet, the comparison potential of the transition and its velocity are the
potential and the velocity of the transition layer in the coordinates of the chart. By the fields
`potential` and `velocity` of `OuterChartLayerSolution` the exact outgoing solutions have the same
data for `r = R₀`.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => AcousticPhysicalSectionPoint

open SeedTaperAtlas

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d₀ : ℝ} {r₀ : ℕ} (H : SeedTaperHistory hN hΛ aStar d₀ r₀)

/-- The chart coordinates of a point over the sphere in the layer atlas are those of the chart about the packet. -/
theorem outerOverlap_chart_eq {M hi ε₀ : ℝ} (hM : 0 < M) (hhi : 0 < hi) (hε₀ : ε₀ < 1) (u : H.Index)
    (l : Fin (H.packet u).count) (hu : H.family.atlas.eps u ≤ ε₀) {J : ℝ} (hJ : u.eps * J = u.radius) (t : ℝ) (θ : Angles)
    (y : UnitSphere) : (H.family.atlas.layer M hi ε₀ hM hhi hε₀).seedInnerChart ⟨⟨u, .inl l⟩, hu⟩ (t, (θ, (y : Space))) =
      outerChartLiftPoint (outerChartRefMap u.eps (u.eps * J) (outerChartRefFrame ((H.packet u).centers l))
        (outerChartActualFrame N Λ) (t, (θ, (y : Space)))) := by
  rw [hJ, outerChartRefMap_packet]
  have h : (H.family.atlas.layer M hi ε₀ hM hhi hε₀).coverPosition ⟨⟨u, .inl l⟩, hu⟩ (y : Space) =
      frameProjection ((H.packet u).centers l) (u.radius • (y : Space)) := by
    unfold SeedTaperAtlas.coverPosition
    rw [sphereNormalize_coe]
    rfl
  unfold seedInnerChart outerChartLiftPoint
  rw [h]
  rfl

/-- Sections 4.2 and 4.4, for traces with the inward and the outgoing potential of the history and a
transition layer `D`. For `0 < r < hi - 5 / 2` and small `ε` the comparison potential of the
transition, at the points of the graph `s = ε² r` over the chart about the packet `l`, has the
potential and the velocity of `D`. The height is smooth and periodic and, over the sphere and for
these `r`, the graph height with some correction `e`. The bound for `ε` depends on the history, the
traces and the layer. -/
theorem exists_outerOverlap_start (hℓ : 0 < seedTaperEll N Λ aStar) {T : SeedTaperTraces H.family.atlas}
    (hT : T.inward = H.potential) (hTo : T.outgoing = H.family.outgoing) {J₀ n : ℕ} (D : OuterChartLayer T J₀ n) {η : ℝ}
    (hη : 0 < η) : ∃ ε₁ > (0 : ℝ), ∀ (u : H.Index) (hu : H.family.atlas.eps u ≤ D.ε₀), u.eps ≤ ε₁ →
      ∀ {Hs : Angles × Space → ℝ}, OuterExactQuietLink T u Hs → ∀ {J : ℝ}, u.eps * J = u.radius →
      ∀ {height e : Phys → ℝ}, ContDiff ℝ ∞ height → AcousticPhysicalPeriodic height →
      (∀ r ∈ Ioo 0 (D.hi - 5 / 2), ∀ (θ : Angles) (y : UnitSphere), height (u.eps ^ 2 * r, θ, (y : Space)) =
        outerExactGraphHeight u.eps T.shift (outerGlobalPrimitive (H.packet u) u.eps η hη) Hs e
          (u.eps ^ 2 * r, θ, (y : Space))) →
      ∀ (l : Fin (H.packet u).count) (θ : Angles) (y : UnitSphere),
        u.radius • (y : Space) ∈ frameChartHemisphere ((H.packet u).centers l) u.radius →
        frameProjection ((H.packet u).centers l) (u.radius • (y : Space)) ∈ H.family.atlas.disk ⟨u, .inl l⟩ →
      ∀ r ∈ Ioo 0 (D.hi - 5 / 2),
        let ζ := (outerChartRefMap u.eps (u.eps * J) (outerChartRefFrame ((H.packet u).centers l))
          (outerChartActualFrame N Λ) (r, (θ, (y : Space))))
        H.seedInnerReference D.small D.good ⟨u, hu⟩ (outerExactLift height (u.eps ^ 2 * r, (θ, (y : Space)))) =
            D.potential ⟨u, .inl l⟩ ζ ∧
          outerExactModelRate (u.eps * J) height (H.seedInnerReference D.small D.good ⟨u, hu⟩)
            (u.eps ^ 2 * r, (θ, (y : Space))) = D.velocity ⟨u, .inl l⟩ ζ := by
  obtain ⟨e₅, he₅, hrange⟩ := H.exists_seedInner_range
  obtain ⟨e₆, he₆, hgraph⟩ := H.exists_outerOverlap_reading hTo D.small hη
  refine ⟨min (min e₅ e₆) 1, by positivity, ?_⟩
  intro u hu hu' Hs hlink J hJ height e hh hhp heq l θ y hhem hdisk r hr ζ
  have hu₅ := hu'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hu₆ := hu'.trans ((min_le_left _ _).trans (min_le_right _ _))
  let 𝔸 := H.family.atlas.layer D.M D.hi D.ε₀ D.M_pos D.hi_pos D.lt_one
  let i : {u : H.Index // H.family.atlas.eps u ≤ D.ε₀} := ⟨u, hu⟩
  let k : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ D.ε₀} := ⟨⟨u, .inl l⟩, hu⟩
  have hk : 𝔸.base k = i := rfl
  have hε : 0 < u.eps := u.eps_pos
  have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  have hy₀ : (y : Space) ≠ 0 := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
  obtain ⟨hleft, hread⟩ := hgraph i hu₆ hlink hJ hh hhp heq
  let d : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ D.ε₀} → Lift → ℝ := fun _ _ ↦ 0
  have hd : 𝔸.SeedInnerSmall d := outerOverlap_small_zero 𝔸
  let z : Phys := (r, (θ, (y : Space)))
  let q := 𝔸.seedInnerChart k z
  have hqζ : q = outerChartLiftPoint ζ := H.outerOverlap_chart_eq D.M_pos D.hi_pos D.lt_one u l hu hJ r θ y
  have hz' : 𝔸.radius (𝔸.base k) • (sphereNormalize z.2.2 : Space) ∈
      frameChartHemisphere (𝔸.center k) (𝔸.radius (𝔸.base k)) ∧ 𝔸.coverPosition k z.2.2 ∈ 𝔸.disk k := by
    unfold SeedTaperAtlas.coverPosition
    change _ • (sphereNormalize (y : Space) : Space) ∈ _ ∧ frameProjection _ (_ • (sphereNormalize (y : Space) : Space)) ∈ _
    rw [sphereNormalize_coe]
    exact ⟨hhem, hdisk⟩
  have hz : z ∈ 𝔸.seedInnerDom k (Ioo 0 (D.hi - 5 / 2)) := ⟨hr, hy₀, hz'⟩
  have hq : q ∈ 𝔸.dom k := seedInnerChart_mem (fun r hr ↦ by
    rw [𝔸.lo_eq, hk]
    exact ⟨by linarith only [(hread.subset hr).1], by
      change r < D.hi
      linarith only [(hread.subset hr).2, (show 𝔸.hi = D.hi from rfl)]⟩) hz
  -- The point of the graph.
  obtain ⟨Q, hQe, -, -, hch⟩ := H.seedInner_graph_point D.small hd hread hk hz hy
  have hQq : Q = q := by
    rw [hQe]
    change (((q.1.1 + _ * 0 : ℝ), q.1.2), q.2) = q
    rw [mul_zero, add_zero]
  rw [hQq] at hch
  set x : Phys := outerExactLift height (u.eps ^ 2 * r, (θ, (y : Space))) with hx
  have hch' : 𝔸.seedInnerChart k x = D.small.graph.map k q := hch
  constructor
  · have hκ : x.1 = D.small.graph.height k q := congrArg (fun p : Lift ↦ p.1.1) hch'
    have hκ₁ : |x.1 - 1| ≤ u.eps := by
      rw [hκ]
      exact H.abs_seedInner_height_sub_one_le D.small hq
    have hκ₂ := abs_le.mp hκ₁
    obtain ⟨hr₁, hr₂⟩ := hrange u hu₅
    have hx' : x ∈ 𝔸.seedInnerDom k (Ioo ((1 + i.1.start) / 2) (radialCut i.1.eps / 4)) :=
      ⟨⟨by linarith only [hr₁, hκ₂.1], by linarith only [hr₂, hκ₂.2]⟩, hy₀, hz'⟩
    rw [H.seedInnerReference_eq D.small D.good hT hk hx' hy, hch']
    unfold seedInnerRefChart
    have h₁ : D.small.graph.seedInnerExt D.w k (D.small.graph.map k q) = D.small.graph.seedInnerTrace D.w k q :=
      SeedTaperGraph.seedInnerExt_graph D.small.speed_le D.good hq
    have h₂ : 𝔸.seedInnerWindow k q = 1 := seedInnerWindow_eq_one (by
      rw [hk]
      change 𝔸.left i + 3 / 2 ≤ r
      linarith only [hleft, hr.1]) (by
        change r ≤ D.hi - 3 / 2
        linarith only [hr.2])
    rw [h₁]
    unfold SeedTaperGraph.seedInnerTrace OuterChartLayer.potential OuterChartLayer.graph
    rw [h₂, one_mul, outerChartSeedAt_eq hu, outerChartSeedAt_eq hu, ← hqζ]
    have h₃ : D.small.graph.map k q = ((1 + outerChartScale H.family.atlas ⟨u, .inl l⟩ *
        (outerChartScale H.family.atlas ⟨u, .inl l⟩ * T.rise D.ε₀ k q), ζ.2.1), ζ.2.2) := by
      have h₄ : q.1.2 = ζ.2.1 := congrArg (fun p : Lift ↦ p.1.2) hqζ
      have h₅ : q.2 = ζ.2.2 := congrArg (fun p : Lift ↦ p.2) hqζ
      refine Prod.ext (Prod.ext ?_ h₄) h₅
      change 1 + u.eps ^ 2 * T.rise D.ε₀ k q = 1 + u.eps * (u.eps * T.rise D.ε₀ k q)
      ring
    rw [h₃]
    rfl
  · -- The velocity.
    have hP := H.seedInner_profile D.small D.good hT hℓ hd (outerOverlap_clock_eq N) (hrange u hu₅) hread
      (fun r hr ↦ ⟨by linarith only [hr.1, hleft], hr.2⟩) (t := 1) (hu'.trans (min_le_right _ _))
        (ℓ := seedTaperEll N Λ aStar) (m := 0) (E := fun k q ↦ 𝔸.model (fun i ↦ H.family.atlas.eps i.1 ^ 2 *
          seedTaperEll N Λ aStar) (D.small.graph.outerChartField D.w) k (D.small.graph.map k q))
            fun k _ q _ ↦ by rw [pow_zero, one_mul]
    have hv := hP.velocity k hk z hz hy
    rw [outerOverlap_shift_zero] at hv
    have h₁ : outerExactModelRate (u.eps * J) height (H.seedInnerReference D.small D.good i)
        (u.eps ^ 2 * r, (θ, (y : Space))) = D.small.graph.outerChartVel D.w k q := hv
    have hroot := outerChartSeed_root_eq D.small hq
    rw [h₁]
    unfold OuterChartLayer.velocity OuterChartLayer.graph SeedTaperGraph.outerChartVel
    rw [outerChartSeedAt_eq hu, outerChartSeedAt_eq hu, ← hqζ]
    have hroot' : D.small.coeff.root k q = layerRoot (outerChartSeedDensity T ⟨u, .inl l⟩ ζ.2.1) ζ.1 := by
      have h₄ : q.1.2 = ζ.2.1 := congrArg (fun p : Lift ↦ p.1.2) hqζ
      have h₅ : q.1.1 = ζ.1 := congrArg (fun p : Lift ↦ p.1.1) hqζ
      rw [← h₄, ← h₅]
      exact hroot
    have hvel : D.small.coeff.velocity k q = T.wave ⟨u, .inl l⟩ (outerChartLiftPoint
        ((outerChartScale H.family.atlas ⟨u, .inl l⟩ * T.rise D.ε₀ k q, ζ.2) : OutgoingJetPoint)) := by
      have h₄ : q.1.2 = ζ.2.1 := congrArg (fun p : Lift ↦ p.1.2) hqζ
      have h₅ : q.2 = ζ.2.2 := congrArg (fun p : Lift ↦ p.2) hqζ
      change T.wave ⟨u, .inl l⟩ ((u.eps * T.rise D.ε₀ k q, q.1.2), q.2) = _
      rw [h₄, h₅]
      rfl
    rw [← hroot', ← hvel]
    change 1 + u.eps * _ - u.eps ^ 2 * (_ * (1 + u.eps * D.w k q)) = 1 + u.eps * _ - u.eps ^ 2 * (_ + u.eps * (_ * D.w k q))
    ring

end SeedTaperHistory

end NLW
