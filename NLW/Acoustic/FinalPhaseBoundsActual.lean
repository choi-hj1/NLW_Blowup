module

public import NLW.Acoustic.FinalPhaseBoundsFacts
public import NLW.Acoustic.FinalPhaseBoundsGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The phase bounds of an exact graph from the references of the final composition

Theorem 2, (2.7), (2.8) and (2.9), in the form of `FinalAssemblyPhaseFacts`, for a function which is
close to the references of the final composition along the graphs and to the tapered inward
potential (the inner solution `G^in` in (3.31)) above them. The constants are chosen in the order of
the final composition, before the history.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => ℝ × (ℝ × ℝ) × Space
local notation "Cover" => (ℝ × ℝ) × ℝ × Space

namespace SeedTaperHistory

/-- **The first two properties of `FinalAssemblyPhaseFacts` for an exact graph.** There is a numerical `Λ₀` such that the following
holds for `N ≥ 56033280` and `Λ ≥ Λ₀`. Fix the order `m ≥ 6` and the constant `K ≥ 0` of the outgoing solutions; then there is
`Rmin ≥ 1`. Fix `R₀ = n₀ + 2 ≥ Rmin` with `R₀ ≥ K + 1`, the constants `C₀ ≥ 0`, `Rs ≥ 1`, `0 < Γ₀ ≤ Γ` of the slow solution with
`Rs + 1 ≤ R₀` and `9 Γ ≤ 8 ϱ Rs` for a number `ϱ ≤ 1`, the bounds `BB` and `c > 0` of the traces with `|BB 0| + 2 ≤ R₀`, and the right end
`hi ≥ R₀ + 2 X + 3`, `X = 2 |BB 0| + 1`; then there is `c₀ > 0`. None of these depends on a history.

Let a history with `d ≥ 85` and `ℓ > 0` be given, traces with its outgoing primitive and with the bounds `BB` and `c`, a transition layer `D`
with the right end `hi`, and a family `I` of outgoing data with `OuterChartLayerInput` for the scales at most `t₁`, whose correction of the
mean is given by smooth functions `μ` with uniformly bounded derivatives; let `M₁ < D.M` and `Cg` be real numbers. For all small `ε`,
depending on all of these, for parameters `q` of the joined problem which belong to `u`, for `C ≥ 80 · 491520⁹` and `0 < 2 cs ≤ c₀`, let `graph` be
a function of the height, of angles of the period one and of the position. Hypotheses: it is twice differentiable at the unit
directions for `-1/4 ≤ κ ≤ K_ε`, with the radial cutoff `K_ε` of `ε`; it has the property `OuterFinalClose` for references with
`OuterFinalRefs`; and it is close to the tapered inward potential for `low₁ < κ ≤ K_ε`, where `low₁ ≥ 1` is a height which is at most the
height of the first graph `s₀` at every direction, with `(low₁ - 1) / ε² ≤ M₁ log (1/ε) + Cg`. Then in the units of the angles of the period
`2 π` it satisfies `RayPhaseBounds` with the constants `C / 2` and `2 cs`, and the strict bounds `-2 / κ² < R_κ < -1 / (2 κ²)` for
`2 ≤ κ ≤ K_ε`. -/
theorem exists_finalPhaseBounds_of_refs : ∃ Λ₀ ≥ (1 : ℝ), ∀ {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ},
    56033280 ≤ N → Λ₀ ≤ Λ → ∀ {m : ℕ} {K : ℝ}, 6 ≤ m → 0 ≤ K →
      ∃ Rmin ≥ (1 : ℝ), ∀ n₀ : ℕ, Rmin ≤ outerChartStart n₀ → K + 1 ≤ outerChartStart n₀ →
        ∀ {C₀ Rs Γ₀ Γ ϱ : ℝ}, 0 ≤ C₀ → 1 ≤ Rs → 0 < Γ₀ → Rs + 1 ≤ outerChartStart n₀ → Γ₀ ≤ Γ → ϱ ≤ 1 →
        9 * Γ ≤ 8 * ϱ * Rs →
        ∀ {BB : ℕ → ℝ} {c hi : ℝ}, 0 < c → |BB 0| + 2 ≤ outerChartStart n₀ →
        outerChartStart n₀ + 2 * (2 * |BB 0| + 1) + 3 ≤ hi → ∃ c₀ > (0 : ℝ),
        ∀ {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r), 85 ≤ d → 0 < seedTaperEll N Λ aStar →
        ∀ {T : SeedTaperTraces H.family.atlas}, T.outgoing = H.family.outgoing → T.SeedInnerBounds BB c →
        ∀ {J₀ : ℕ} (D : OuterChartLayer T J₀ n₀), D.hi = hi →
        ∀ {ℓ t₁ : ℝ}, 0 < t₁ → ∀ {I : H.OuterChartPackets → OuterChartInput} {μ : H.OuterChartPackets → ℝ × ℝ → ℝ},
        OuterChartLayerInput H.family.atlas (outerChartPacketEnvelope H.family) H.outerChartMean H.outerChartIndex
          H.outerChartRadiusOf ℓ t₁ I →
        (∀ i, outerChartScale H.family.atlas (H.outerChartIndex i) ≤ t₁ →
          ∀ y ∈ outerChartInner (3 / 4) H.outerChartRadiusOf i, (I i).mean y =
            H.outerChartMean (H.outerChartIndex i) y +
              outerChartScale H.family.atlas (H.outerChartIndex i) ^ 3 * μ i y) →
        (∀ i, ContDiff ℝ ∞ (μ i)) → (∀ j : ℕ, ∃ C, ∀ i y, ‖iteratedFDeriv ℝ j (μ i) y‖ ≤ C) →
        ∀ {M₁ : ℝ}, M₁ < D.M → ∀ Cg : ℝ, ∃ δ₀ > (0 : ℝ),
        ∀ (u : H.Index) (hu : H.family.atlas.eps u ≤ D.ε₀), u.eps < δ₀ →
        ∀ (q : JoinedParams) (hm : H.SeedSourceMatch u q), ∀ C ≥ 80 * outerPhaseExpandConst ^ 3,
        ∀ cs > (0 : ℝ), 2 * cs ≤ c₀ →
        ∀ {C₁ J s₀ low₁ : ℝ} {M q₁ : ℕ} {height Gs : Phys → ℝ} {Gl : Fin (H.packet u).count → Phys → ℝ}
          {graph : Phys → ℝ},
        H.OuterFinalRefs D I ℓ K C₁ Rs C₀ Γ m M q₁ u J height Gs Gl → H.OuterFinalClose D u hu s₀ height Gs Gl graph →
        1 ≤ low₁ → (u.eps ^ 2)⁻¹ * (low₁ - 1) ≤ M₁ * Real.log u.eps⁻¹ + Cg →
        (∀ (θ : Angles) (n : UnitSphere), low₁ ≤ height (s₀, (θ, (n : Space)))) →
        (∀ (θ : Angles), ∀ κ ∈ Icc (-(1 / 4 : ℝ)) (radialCut u.eps), ∀ n : UnitSphere,
          ContDiffAt ℝ 2 graph (κ, (θ, (n : Space)))) →
        (∀ (θ : Angles), ∀ κ ∈ Ioc low₁ (radialCut u.eps), ∀ n : UnitSphere,
          OuterPhaseExpandClose u.radius u.eps graph (H.outerPhaseExpandTapered u) (κ, (θ, (n : Space)))) →
        let G₀ : Cover → ℝ := rayPhaseScaleAngles (2 * Real.pi)⁻¹ fun x ↦ graph (x.2.1, x.1, x.2.2)
        RayPhaseBounds (nullSphereRadius (q.α * q.L)) q.K q.ε Λ d (C / 2) (2 * cs) (q.ε⁻¹ • angularTime N)
            (finalAssemblyCenter hm.radius.symm (H.packet u)) G₀ ∧
          ∀ θ : Angles, ∀ κ ∈ Icc (2 : ℝ) q.K, ∀ n : UnitSphere,
            let R := phaseGraphRadial (rayGeomSlice (q.ε⁻¹ • angularTime N) θ G₀)
            let x : ℝ × ℝ × Space := (0, κ, (n : Space))
            (-(2 / κ ^ 2) : ℝ) < fderiv ℝ R x (0, 1, 0) ∧ fderiv ℝ R x (0, 1, 0) < -(1 / (2 * κ ^ 2)) := by
  obtain ⟨Λ₀, hΛ₀, h⟩ := exists_finalPhaseBounds_facts
  refine ⟨Λ₀, hΛ₀, ?_⟩
  intro N Λ hN hΛ hN' hΛ' m K hm₆ hK
  obtain ⟨Rmin, hRmin, h⟩ := h (hN := hN) (hΛ := hΛ) hN' hΛ' hm₆ hK (by linarith only [hK] : 0 ≤ 1 + K)
  refine ⟨Rmin, hRmin, ?_⟩
  intro n₀ hn₀ hKR C₀ Rs Γ₀ Γ ϱ hC₀ hRs hΓ₀ hRsR hΓ hϱ hΓR BB c hi hc hBR hhi
  obtain ⟨c₀, hc₀, h⟩ := h _ hn₀ hC₀ hRs hΓ₀ (BB := BB) (hi := hi) hc
  refine ⟨c₀, hc₀, ?_⟩
  intro aStar d r H hd hℓ T hTo hT J₀ D hDhi ℓ t₁ ht₁ I μ hI hμ hμs hμb M₁ hM₁ Cg
  subst hDhi
  have hbounds : OuterChartInputBounds
      (fun i : {i : H.OuterChartPackets // outerChartScale H.family.atlas (H.outerChartIndex i) ≤ t₁} ↦ i.1.1.eps)
        fun i ↦ I i.1 := hI.bounds
  obtain ⟨δ₁, hδ₁, h⟩ := h H (by linarith only [hd]) hℓ D.small D.good hT
    (P := {i : H.OuterChartPackets // outerChartScale H.family.atlas (H.outerChartIndex i) ≤ t₁}) Subtype.val
      (μ := fun i ↦ μ i.1) hbounds (fun i ↦ hμs i.1) fun k ↦ (hμb k).imp fun C hC i y ↦ hC i.1 y
  obtain ⟨δ₂, hδ₂, hgraph⟩ := H.exists_finalPhaseBounds_graph ((by norm_num : 2457600 ≤ 56033280).trans hN') hd hTo D hT hhi
    ht₁ hI hμ hK hKR hBR hRsR hΓ hΓR hM₁ Cg
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro u hu huδ q hm C hC cs hcs hcs₀ C₁ J s₀ low₁ M q₁ height Gs Gl graph hrefs hclose hlow hlow₁ hs₀ hreg habove
  obtain ⟨hupper, hlower⟩ := hgraph u hu (huδ.trans_le (min_le_right _ _)) hrefs hclose hlow hs₀ hlow₁ habove
  exact h u hu (huδ.trans_le (min_le_left _ _)) q hm C hC cs hcs hcs₀ ϱ hϱ graph hreg hupper hlower

end SeedTaperHistory

end NLW
