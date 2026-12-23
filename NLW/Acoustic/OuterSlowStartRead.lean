module

public import NLW.Acoustic.OuterSlowStartPotential
public import NLW.Acoustic.OuterSlowStartMean
public import NLW.Acoustic.OuterOverlapLayer
import NLW.Acoustic.SeedInnerActual
import all NLW.Acoustic.OuterExactModelCurrent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The transition approximation on the actual graphs in all charts

Proposition 4.3, and Section 4.5, for the proof of (4.34). On the graph `s = ε² r` the comparison
potential of the transition and its velocity are read, in every chart of the atlas of the layer,
from the potential and the velocity of the transition approximation. The traces of the slow problem
are the means of these two functions over the angles of period one. They are smooth on the whole
space.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => AcousticPhysicalSectionPoint

open SeedTaperAtlas

/-- The mean over the angles of a potential on the graph `s = t` of `height`. -/
@[expose] def outerSlowStartPotential (t : ℝ) (height G : Phys → ℝ) (x : Space) : ℝ :=
  outerSlowStartMean fun θ ↦ G (height (t, (θ, x)), (θ, x))

/-- The mean over the angles of twice the height derivative of a potential on the graph `s = t` of `height`. -/
@[expose] def outerSlowStartVelocity (t : ℝ) (height G : Phys → ℝ) (x : Space) : ℝ :=
  outerSlowStartMean fun θ ↦ 2 * fderiv ℝ G (height (t, (θ, x)), (θ, x)) (1, (0, 0), 0)

private theorem contDiff_graph (t : ℝ) {height : Phys → ℝ} (hh : ContDiff ℝ ∞ height) :
    ContDiff ℝ ∞ fun p : Angles × Space ↦ ((height (t, p), p) : Phys) :=
  (hh.comp (contDiff_const.prodMk contDiff_id)).prodMk contDiff_id

theorem contDiff_outerSlowStartPotential (t : ℝ) {height G : Phys → ℝ} (hh : ContDiff ℝ ∞ height) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (outerSlowStartPotential t height G) :=
  contDiff_outerSlowStartMean (f := fun p : Angles × Space ↦ G (height (t, p), p)) (hG.comp (contDiff_graph t hh))

theorem contDiff_outerSlowStartVelocity (t : ℝ) {height G : Phys → ℝ} (hh : ContDiff ℝ ∞ height) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (outerSlowStartVelocity t height G) :=
  contDiff_outerSlowStartMean (f := fun p : Angles × Space ↦ 2 * fderiv ℝ G (height (t, p), p) (1, (0, 0), 0))
    (contDiff_const.mul (((hG.fderiv_right (m := ∞) (by simp)).comp (contDiff_graph t hh)).clm_apply contDiff_const))

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d₀ : ℝ} {r₀ : ℕ} (H : SeedTaperHistory hN hΛ aStar d₀ r₀)

/-- Section 4.2 and Section 4.5: for `0 < r < hi - 5 / 2` and small `ε` the comparison potential of
the transition, at the points of the graph `s = ε² r` over an arbitrary chart, has the potential and
the velocity of the transition approximation. The height is, over the sphere and for these `r`, the
graph height with some correction `e`. -/
theorem exists_outerSlowStart_read (hℓ : 0 < seedTaperEll N Λ aStar) {T : SeedTaperTraces H.family.atlas}
    (hT : T.inward = H.potential) (hTo : T.outgoing = H.family.outgoing) {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi}
    {hε₀ : ε₀ < 1} (hs : T.Small M hi ε₀ hM hhi hε₀) {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
    (hw : (H.family.atlas.layer M hi ε₀ hM hhi hε₀).Good w) {η : ℝ} (hη : 0 < η) :
    ∃ ε₁ > (0 : ℝ), ∀ i : {u : H.Index // H.family.atlas.eps u ≤ ε₀}, i.1.eps ≤ ε₁ →
      ∀ {Hs : Angles × Space → ℝ}, OuterExactQuietLink T i.1 Hs → ∀ {height e : Phys → ℝ}, ContDiff ℝ ∞ height →
      AcousticPhysicalPeriodic height →
      (∀ r ∈ Ioo 0 (hi - 5 / 2), ∀ (θ : Angles) (y : UnitSphere), height (i.1.eps ^ 2 * r, θ, (y : Space)) =
        outerExactGraphHeight i.1.eps T.shift (outerGlobalPrimitive (H.packet i.1) i.1.eps η hη) Hs e
          (i.1.eps ^ 2 * r, θ, (y : Space))) →
      ∀ k, (H.family.atlas.layer M hi ε₀ hM hhi hε₀).base k = i → ∀ (θ : Angles) (y : UnitSphere) (r : ℝ),
        ((r, (θ, (y : Space))) : Phys) ∈ (H.family.atlas.layer M hi ε₀ hM hhi hε₀).seedInnerDom k (Ioo 0 (hi - 5 / 2)) →
        let q := (H.family.atlas.layer M hi ε₀ hM hhi hε₀).seedInnerChart k (r, (θ, (y : Space)))
        q ∈ (H.family.atlas.layer M hi ε₀ hM hhi hε₀).dom k ∧
        H.seedInnerReference hs hw i (height (i.1.eps ^ 2 * r, (θ, (y : Space))), (θ, (y : Space))) =
            T.outerSlowStartPot hs w k q ∧
          2 * fderiv ℝ (H.seedInnerReference hs hw i) (height (i.1.eps ^ 2 * r, (θ, (y : Space))), (θ, (y : Space)))
            (1, (0, 0), 0) = hs.graph.outerChartVel w k q := by
  obtain ⟨e₅, he₅, hrange⟩ := H.exists_seedInner_range
  obtain ⟨e₆, he₆, hgraph⟩ := H.exists_outerOverlap_reading hTo hs hη
  refine ⟨min (min e₅ e₆) 1, by positivity, ?_⟩
  intro i hi' Hs hlink height e hh hhp heq k hk θ y r hz q
  have hi₅ := hi'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hi₆ := hi'.trans ((min_le_left _ _).trans (min_le_right _ _))
  let 𝔸 := H.family.atlas.layer M hi ε₀ hM hhi hε₀
  have hε : 0 < i.1.eps := i.1.eps_pos
  have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  let J : ℝ := i.1.radius / i.1.eps
  have hJ : i.1.eps * J = i.1.radius := mul_div_cancel₀ _ hε.ne'
  obtain ⟨hleft, hread⟩ := hgraph i hi₆ hlink hJ hh hhp heq
  let d : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ := fun _ _ ↦ 0
  have hd : 𝔸.SeedInnerSmall d := outerOverlap_small_zero 𝔸
  have hq : q ∈ 𝔸.dom k := seedInnerChart_mem (fun r hr ↦ by
    rw [𝔸.lo_eq, hk]
    exact ⟨by linarith only [(hread.subset hr).1], by
      change r < hi
      linarith only [(hread.subset hr).2, (show 𝔸.hi = hi from rfl)]⟩) hz
  have hkε : 𝔸.eps (𝔸.base k) = i.1.eps := by rw [hk]; rfl
  refine ⟨hq, ?_, ?_⟩
  · -- The point of the graph.
    obtain ⟨Q, hQe, -, -, hch⟩ := H.seedInner_graph_point hs hd hread hk hz hy
    have hQq : Q = q := by
      rw [hQe]
      change (((q.1.1 + _ * 0 : ℝ), q.1.2), q.2) = q
      rw [mul_zero, add_zero]
    rw [hQq] at hch
    set x : Phys := (height (i.1.eps ^ 2 * r, (θ, (y : Space))), (θ, (y : Space))) with hx
    have hch' : 𝔸.seedInnerChart k x = hs.graph.map k q := hch
    have hκ : x.1 = hs.graph.height k q := congrArg (fun p : Lift ↦ p.1.1) hch'
    have hκ₁ : |x.1 - 1| ≤ i.1.eps := by
      rw [hκ, ← hkε]
      exact H.abs_seedInner_height_sub_one_le hs hq
    have hκ₂ := abs_le.mp hκ₁
    obtain ⟨hr₁, hr₂⟩ := hrange i.1 hi₅
    have hx' : x ∈ 𝔸.seedInnerDom k (Ioo ((1 + i.1.start) / 2) (radialCut i.1.eps / 4)) :=
      ⟨⟨by linarith only [hr₁, hκ₂.1], by linarith only [hr₂, hκ₂.2]⟩, hz.2⟩
    rw [H.seedInnerReference_eq hs hw hT hk hx' hy, hch']
    have h₁ : hs.graph.seedInnerExt w k (hs.graph.map k q) = hs.graph.seedInnerTrace w k q :=
      SeedTaperGraph.seedInnerExt_graph hs.speed_le hw hq
    have h₂ : 𝔸.seedInnerWindow k q = 1 := seedInnerWindow_eq_one (by
      rw [hk]
      change 𝔸.left i + 3 / 2 ≤ r
      linarith only [hleft, hz.1.1]) (by
        change r ≤ hi - 3 / 2
        linarith only [hz.1.2])
    unfold seedInnerRefChart
    rw [h₁]
    unfold SeedTaperGraph.seedInnerTrace SeedTaperTraces.outerSlowStartPot
    rw [h₂, one_mul]
    have h₃ : hs.graph.map k q = ((1 + H.family.atlas.eps (H.family.atlas.base k.1) * T.inArg ε₀ k q, q.1.2), q.2) := by
      refine Prod.ext (Prod.ext ?_ rfl) rfl
      change 1 + H.family.atlas.eps (H.family.atlas.base k.1) ^ 2 * T.rise ε₀ k q =
        1 + H.family.atlas.eps (H.family.atlas.base k.1) * (H.family.atlas.eps (H.family.atlas.base k.1) * T.rise ε₀ k q)
      ring
    rw [h₃]
    rfl
  · have hP := H.seedInner_profile hs hw hT hℓ hd (outerOverlap_clock_eq N) (hrange i.1 hi₅) hread
      (fun r hr ↦ ⟨by linarith only [hr.1, hleft], hr.2⟩) (t := 1) (hi'.trans (min_le_right _ _))
        (ℓ := seedTaperEll N Λ aStar) (m := 0) (E := fun k q ↦ 𝔸.model (fun i ↦ H.family.atlas.eps i.1 ^ 2 *
          seedTaperEll N Λ aStar) (hs.graph.outerChartField w) k (hs.graph.map k q))
            fun k _ q _ ↦ by rw [pow_zero, one_mul]
    have hv := hP.velocity k hk (r, (θ, (y : Space))) hz hy
    rw [outerOverlap_shift_zero] at hv
    exact hv

end SeedTaperHistory

end NLW
