module

public import NLW.Acoustic.OuterSlowStartRead
import NLW.Acoustic.SeedTaperGraphMean
import all NLW.Acoustic.OuterChartDataNearResidual
import Mathlib.Tactic.Linarith

/-! # The traces of the slow problem in the charts

Section 4.2, (4.13) and Lemma 4.7(i). Over the sphere the means over the angles of period one of the
comparison potential of the transition and of its velocity on the graph `s = ε² r` are the angular
means of the potential and of the velocity of the transition approximation in every chart.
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

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d₀ : ℝ} {r₀ : ℕ} (H : SeedTaperHistory hN hΛ aStar d₀ r₀)

/-- The potential of the transition approximation on the graphs is periodic in the angles. -/
private theorem pot_periodic {T : SeedTaperTraces H.family.atlas} (hT : T.inward = H.potential) {M hi ε₀ : ℝ} {hM : 0 < M}
    {hhi : 0 < hi} {hε₀ : ε₀ < 1} (hs : T.Small M hi ε₀ hM hhi hε₀)
    {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
    (hw : (H.family.atlas.layer M hi ε₀ hM hhi hε₀).Good w) (k) {z : ℝ × (ℝ × ℝ)}
    (hz : z ∈ (H.family.atlas.layer M hi ε₀ hM hhi hε₀).slab k) :
    (∀ t, Function.Periodic (fun s ↦ T.outerSlowStartPot hs w k (z, (s, t))) (2 * Real.pi)) ∧
      ∀ s, Function.Periodic (fun t ↦ T.outerSlowStartPot hs w k (z, (s, t))) (2 * Real.pi) := by
  let ε := H.family.atlas.eps (H.family.atlas.base k.1)
  have h₁ (α : Angles) : T.outerSlowStartPot hs w k (z, α) = H.radialPotential k.1.1 (1 + ε * T.inArg ε₀ k (z, α)) +
      ε * H.family.atlas.evalAt (fun k q ↦ k.1.eps * H.correction k q) (T.inArg ε₀) k (z, α) +
        ε ^ 4 * (hs.coeff.root k (z, α) * hs.coeff.pot w k (z, α)) := by
    have h₂ := H.potential_eq (k := k.1) (q := ((T.inArg ε₀ k (z, α), z.2), α)) hz.2
    unfold SeedTaperTraces.outerSlowStartPot
    rw [hT]
    have h₃ : ε ^ 2 * H.correction k.1 ((T.inArg ε₀ k (z, α), z.2), α) =
        ε * (ε * H.correction k.1 ((T.inArg ε₀ k (z, α), z.2), α)) := by rw [sq, mul_assoc]
    exact congrArg (· + ε ^ 4 * (hs.coeff.root k (z, α) * hs.coeff.pot w k (z, α)))
      (h₂.trans (congrArg (H.radialPotential k.1.1 (1 + ε * T.inArg ε₀ k (z, α)) + ·) h₃))
  have ha := hs.inArg_good.reg
  have hb := (hs.in_good H.correction_good).reg
  have hc := (hs.coeff.root_good.mul (SeedTaperCoeff.pot_good (C := hs.coeff) hw)).reg
  constructor
  · intro t s
    have h₂ := ha.per₁ k z hz t s
    have h₃ := hb.per₁ k z hz t s
    have h₄ := hc.per₁ k z hz t s
    beta_reduce at h₂ h₃ h₄ ⊢
    rw [h₁, h₁, h₂, h₃, h₄]
  · intro s t
    have h₂ := ha.per₂ k z hz s t
    have h₃ := hb.per₂ k z hz s t
    have h₄ := hc.per₂ k z hz s t
    beta_reduce at h₂ h₃ h₄ ⊢
    rw [h₁, h₁, h₂, h₃, h₄]

/-- Section 4.2, (4.13), and Lemma 4.7(i): over the sphere, for `0 < r < hi - 5 / 2` and small `ε`,
the traces `outerSlowStartPotential` and `outerSlowStartVelocity` of the comparison potential of the
transition on the graph `s = ε² r` are the angular means of the potential and of the velocity of the
transition approximation in every chart which contains the direction. The height is, over the sphere
and for these `r`, the graph height with some correction `e`. -/
theorem exists_outerSlowStart_torus (hℓ : 0 < seedTaperEll N Λ aStar) {T : SeedTaperTraces H.family.atlas}
    (hT : T.inward = H.potential) (hTo : T.outgoing = H.family.outgoing) {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi}
    {hε₀ : ε₀ < 1} (hs : T.Small M hi ε₀ hM hhi hε₀) {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
    (hw : (H.family.atlas.layer M hi ε₀ hM hhi hε₀).Good w) {η : ℝ} (hη : 0 < η) :
    ∃ ε₁ > (0 : ℝ), ∀ i : {u : H.Index // H.family.atlas.eps u ≤ ε₀}, i.1.eps ≤ ε₁ →
      ∀ {Hs : Angles × Space → ℝ}, OuterExactQuietLink T i.1 Hs → ∀ {height e : Phys → ℝ}, ContDiff ℝ ∞ height →
      AcousticPhysicalPeriodic height →
      (∀ r ∈ Ioo 0 (hi - 5 / 2), ∀ (θ : Angles) (y : UnitSphere), height (i.1.eps ^ 2 * r, θ, (y : Space)) =
        outerExactGraphHeight i.1.eps T.shift (outerGlobalPrimitive (H.packet i.1) i.1.eps η hη) Hs e
          (i.1.eps ^ 2 * r, θ, (y : Space))) →
      ∀ k : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀}, H.family.atlas.base k.1 = i.1 → ∀ y : UnitSphere,
        i.1.radius • (y : Space) ∈ frameChartHemisphere (H.family.atlas.center k.1) i.1.radius →
        frameProjection (H.family.atlas.center k.1) (i.1.radius • (y : Space)) ∈ H.family.atlas.disk k.1 →
      ∀ r ∈ Ioo 0 (hi - 5 / 2),
        let q : Lift := ((r, frameProjection (H.family.atlas.center k.1) (i.1.radius • (y : Space))), 0)
        q ∈ (H.family.atlas.layer M hi ε₀ hM hhi hε₀).dom k ∧
        outerSlowStartPotential (i.1.eps ^ 2 * r) height (H.seedInnerReference hs hw i) y =
            seedTaperMean (T.outerSlowStartPot hs w) k q ∧
          outerSlowStartVelocity (i.1.eps ^ 2 * r) height (H.seedInnerReference hs hw i) y =
            seedTaperMean (hs.graph.outerChartVel w) k q := by
  obtain ⟨ε₁, hε₁, hread⟩ := H.exists_outerSlowStart_read hℓ hT hTo hs hw hη
  refine ⟨ε₁, hε₁, ?_⟩
  intro i hi' Hs hlink height e hh hhp heq k hk y hhem hdisk r hr q
  let 𝔸 := H.family.atlas.layer M hi ε₀ hM hhi hε₀
  have hk' : 𝔸.base k = i := Subtype.ext hk
  have hy₀ : (y : Space) ≠ 0 := norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp y.2).trans_ne one_ne_zero)
  have hrad : 𝔸.radius (𝔸.base k) = i.1.radius := by rw [hk']; rfl
  have hz' : 𝔸.radius (𝔸.base k) • (sphereNormalize (y : Space) : Space) ∈
      frameChartHemisphere (𝔸.center k) (𝔸.radius (𝔸.base k)) ∧ 𝔸.coverPosition k (y : Space) ∈ 𝔸.disk k := by
    unfold SeedTaperAtlas.coverPosition
    rw [sphereNormalize_coe, hrad]
    exact ⟨hhem, hdisk⟩
  have hpos : 𝔸.coverPosition k (y : Space) = frameProjection (H.family.atlas.center k.1) (i.1.radius • (y : Space)) := by
    unfold SeedTaperAtlas.coverPosition
    rw [sphereNormalize_coe, hrad]
    rfl
  let c : Angles := (𝔸.shear / 𝔸.eps (𝔸.base k)) • frameProjection (H.family.atlas.center k.1) (i.1.radius • (y : Space))
  have hchart (θ : Angles) : 𝔸.seedInnerChart k (r, (θ, (y : Space))) = (q.1, (2 * Real.pi) • θ + c) := by
    unfold seedInnerChart
    dsimp only
    rw [hpos]
  have h (θ : Angles) := hread i hi' hlink hh hhp heq k hk' θ y r ⟨hr, hy₀, hz'⟩
  have hq : q ∈ 𝔸.dom k := ⟨by
    have h₁ := (h 0).1.1
    rw [show 𝔸.seedInnerChart k (r, ((0 : Angles), (y : Space))) = _ from hchart 0] at h₁
    exact h₁, mem_univ _⟩
  have hvel := (hs.graph.outerChartVel_good hw).reg
  obtain ⟨hp₁, hp₂⟩ := H.pot_periodic hT hs hw k hq.1
  refine ⟨hq, ?_, ?_⟩
  · refine outerSlowStartMean_eq (g := fun α ↦ T.outerSlowStartPot hs w k (q.1, α)) hp₁ hp₂ (c := c) fun θ ↦ ?_
    rw [(h θ).2.1, hchart]
  · refine outerSlowStartMean_eq (g := fun α ↦ hs.graph.outerChartVel w k (q.1, α)) (hvel.per₁ k _ hq.1)
      (hvel.per₂ k _ hq.1) (c := c) fun θ ↦ ?_
    rw [(h θ).2.2, hchart]

end SeedTaperHistory

end NLW
