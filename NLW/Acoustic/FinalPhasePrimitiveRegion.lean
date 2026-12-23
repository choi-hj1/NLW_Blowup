module

public import NLW.Acoustic.FinalPhasePrimitiveSlow
public import NLW.Acoustic.FinalPhaseBoundsChart
public import NLW.Acoustic.OuterPhaseLayerAt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The references of the exact phase in the regions of Section 6.3

Theorem 2 (Sections 6.3 and 6.4). At a point below the height `1 + ε^(1/8)` the exact undamped phase
is compared with one of four references: the tapered inward potential (the inner solution `G^in` in
(3.31)), the comparison potential of the transition (Proposition 4.3), a solution of Lemma 4.7, or a
matched outgoing solution on a chart (Proposition 4.6). This module defines the four cases with the
conditions which are used for (2.11), and shows that the third one implies the predicate which is
used for the other bounds of the theorem.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => ℝ × (ℝ × ℝ) × Space

/-- A slow reference satisfies `OuterPhaseExpandSlowAt`, for `R > 0` and `ρ ≤ 1`. -/
theorem FinalPhaseSlowAt.slowAt {ε J C R Γ₀ ρ : ℝ} {ref : Phys → ℝ} {θ : Angles} {κ : ℝ} {n : UnitSphere}
    (h : FinalPhaseSlowAt ε J C R Γ₀ ρ ref θ κ n) (hR : 0 < R) (hρ : ρ ≤ 1) :
    OuterPhaseExpandSlowAt ε J C R Γ₀ ref θ κ n := by
  obtain ⟨c₀, ℓ, b, Γ, k, m, D, Ri, Gi, V, P, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h
  refine ⟨c₀, ℓ, b, Γ, k, m, D, Ri, Gi, V, P, h₁, h₂, h₃, h₄, h₅, h₆, h₇, ?_, h₉⟩
  refine le_trans ?_ one_le_outerPhaseExpandConst
  rw [div_le_one (by positivity)]
  have h := mul_le_mul_of_nonneg_right hρ hR.le
  linarith only [h, h₈]

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r)
  {T : SeedTaperTraces H.family.atlas} {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}
  (hs : T.Small M hi ε₀ hM hhi hε₀) {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
  (hw : (H.family.atlas.layer M hi ε₀ hM hhi hε₀).Good w)

/-- The function `ref` is one of the references of Section 6.3 at the point `(κ, θ, n)`, for angles
`θ` of the period `2 π`. The four cases are:

* `κ > 1`, and `ref` is the tapered inward potential;
* `ref` is the comparison potential `seedInnerReference` of the transition, and
  `-(hi - 2 - X) ≤ (κ - 1) / ε² ≤ M log (1 / ε) - 1 - X` with `X = 2 |BB 0| + 1`;
* `κ < 1 - ε²`, `n` is in the set `𝒪` of the directions at distance at least `d / 4` from the packets, and `ref` is a
  slow reference with `FinalPhaseSlowAt`, which starts at `ε² Rs`;
* `κ < 1 - ε²`, and `ref` is a matched solution on a chart with `FinalPhaseBoundsChartAt`, which starts at `ε² R₀`.

This is a definition, not an assertion. -/
@[expose] def FinalPhaseRegionAt (BB : ℕ → ℝ) {P : Type*} (I : P → OuterChartInput) (g : P → H.OuterChartPackets)
    (μ : P → ℝ × ℝ → ℝ) (j : ℕ) (Q D R₀ Cs Rs Γ₀ ρ : ℝ) (u : H.Index) (hu : H.family.atlas.eps u ≤ ε₀) (ref : Phys → ℝ)
    (θ : Angles) (κ : ℝ) (n : UnitSphere) : Prop :=
  (1 < κ ∧ ref = H.outerPhaseExpandTapered u) ∨
  (ref = H.seedInnerReference hs hw ⟨u, hu⟩ ∧ -(hi - 2 - (2 * |BB 0| + 1)) ≤ (u.eps ^ 2)⁻¹ * (κ - 1) ∧
    (u.eps ^ 2)⁻¹ * (κ - 1) ≤ M * Real.log u.eps⁻¹ - 1 - (2 * |BB 0| + 1)) ∨
  (κ < 1 - u.eps ^ 2 ∧ n ∈ outerSlowCenters (H.packet u) ∧ FinalPhaseSlowAt u.eps u.radius Cs Rs Γ₀ ρ ref θ κ n) ∨
  (κ < 1 - u.eps ^ 2 ∧ H.FinalPhaseBoundsChartAt I g μ j Q D R₀ u ref θ κ n)

end SeedTaperHistory

end NLW
