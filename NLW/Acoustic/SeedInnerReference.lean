module

public import NLW.Acoustic.SeedInnerLayer
public import NLW.Acoustic.SeedInnerInward
public import NLW.Acoustic.SeedInnerScalars
public import NLW.Acoustic.OuterChartDataSeedApprox
public import NLW.Acoustic.OuterChartDataLayerMass
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.OuterChartDataSeedApprox
import all NLW.Acoustic.OuterDampingAmbient
import NLW.Acoustic.SeedInnerUniform
import NLW.Acoustic.OuterExactWords
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The comparison potential of the transition

Proposition 4.3, for an actual inward history. The comparison potential is the inward potential plus
the layer potential with cutoffs near the ends of the logarithmic interval. It is one smooth
function on the section with unit periods. Over the sphere and for null heights between the two
cutoffs of the inward potential it is read in the charts from the function `seedInnerRefChart`. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Plane" => Fin 3 × Fin 3
local notation "MixedLetter" => AcousticMixedLetter

/-- The layer potential on the section. -/
def SeedTaperGraph.seedInnerLayer {ι K : Type*} {A : SeedTaperAtlas ι K} {C : SeedTaperCoeff A} (g : SeedTaperGraph C)
    {w : K → Lift → ℝ} (hd : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.speed k q) (hw : A.Good w) (i : ι) :
    Phys → ℝ := (g.exists_seedInner_layer hd hw i).choose

theorem SeedTaperGraph.seedInnerLayer_spec {ι K : Type*} {A : SeedTaperAtlas ι K} {C : SeedTaperCoeff A}
    (g : SeedTaperGraph C) {w : K → Lift → ℝ} (hd : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.speed k q)
    (hw : A.Good w) (i : ι) : ContDiff ℝ ∞ (g.seedInnerLayer hd hw i) ∧ AcousticPhysicalPeriodic (g.seedInnerLayer hd hw i) ∧
      ∀ k, A.base k = i → ∀ z ∈ A.seedInnerDom k univ, ‖z.2.2‖ = 1 →
        g.seedInnerLayer hd hw i z = g.seedInnerExt w k (A.seedInnerChart k z) :=
  (g.exists_seedInner_layer hd hw i).choose_spec

namespace SeedTaperHistory

open SeedTaperAtlas

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d₀ : ℝ} {r₀ : ℕ} (H : SeedTaperHistory hN hΛ aStar d₀ r₀)

variable {T : SeedTaperTraces H.family.atlas} {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}
  (hs : T.Small M hi ε₀ hM hhi hε₀) {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
  (hw : (H.family.atlas.layer M hi ε₀ hM hhi hε₀).Good w)

local notation "𝔸" => H.family.atlas.layer M hi ε₀ hM hhi hε₀

/-- Proposition 4.3: the comparison potential of the transition on the section, the inward potential
plus the layer potential. -/
@[expose] def seedInnerReference (i : {u : H.Index // H.family.atlas.eps u ≤ ε₀}) (z : Phys) : ℝ :=
  H.seedInnerInward i.1 z + hs.graph.seedInnerLayer hs.speed_le hw i z

theorem contDiff_seedInnerReference (hℓ : 0 < seedTaperEll N Λ aStar) (i) : ContDiff ℝ ∞ (H.seedInnerReference hs hw i) :=
  (H.contDiff_seedInnerInward hℓ i.1).add (hs.graph.seedInnerLayer_spec hs.speed_le hw i).1

theorem seedInnerReference_periodic (i) : AcousticPhysicalPeriodic (H.seedInnerReference hs hw i) := fun j z ↦
  congrArg₂ (· + ·) (H.seedInnerInward_periodic i.1 j z) ((hs.graph.seedInnerLayer_spec hs.speed_le hw i).2.1 j z)

/-- The comparison potential in a chart. -/
@[expose] def seedInnerRefChart (hs : T.Small M hi ε₀ hM hhi hε₀)
    (w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ)
    (k : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀}) (p : Lift) : ℝ :=
  T.inward k.1 p + hs.graph.seedInnerExt w k p

/-- Over the sphere the comparison potential is the one in the charts, for the null heights
`(1 + start) / 2 < κ < K / 4`. The traces have the inward potential of the history. -/
theorem seedInnerReference_eq (hT : T.inward = H.potential) {i} {k} (hk : (𝔸).base k = i) {z : Phys}
    (hz : z ∈ (𝔸).seedInnerDom k (Ioo ((1 + i.1.start) / 2) (radialCut i.1.eps / 4))) (hz₁ : ‖z.2.2‖ = 1) :
    H.seedInnerReference hs hw i z = H.seedInnerRefChart hs w k ((𝔸).seedInnerChart k z) := by
  subst hk
  have hz₀ : z ∈ (𝔸).seedInnerDom k univ := ⟨mem_univ _, hz.2⟩
  refine congrArg₂ (· + ·) ?_ ((hs.graph.seedInnerLayer_spec hs.speed_le hw _).2.2 k rfl z hz₀ hz₁)
  rw [hT]
  exact H.seedInnerInward_eq_potential (k := k.1) hz hz₁

theorem contDiffAt_seedInnerRefChart (hT : T.inward = H.potential) (hℓ : 0 < seedTaperEll N Λ aStar) (hw : (𝔸).Good w) {k}
    {p : Lift} (hp : p.1.2 ∈ (𝔸).disk k) (h : k.1.1.start < p.1.1) : ContDiffAt ℝ ∞ (H.seedInnerRefChart hs w k) p := by
  refine ContDiffAt.add ?_ (SeedTaperGraph.contDiffAt_seedInnerExt hs.speed_le hw hp)
  rw [hT]
  exact H.potential_contDiffAt hℓ hp h

end SeedTaperHistory

end NLW
