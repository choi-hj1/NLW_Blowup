module

public import NLW.Acoustic.OuterChartBudgetGraph
public import NLW.Acoustic.OuterFinalRefs
public import NLW.Acoustic.OuterPhaseExpandOutHigher
import NLW.Acoustic.OuterChartRefActual
import NLW.Acoustic.OuterChartRefPacket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The graphs of the sphere in the charts about the packets

Sections 4.1, 4.4 and 6.3. Over the disk of radius twice the packet scale about the center of a
packet, the graphs (4.8) of the sphere are the graphs of the profile of the outgoing solution in the
chart. So the points of the sphere at which the budget of the comparison is needed are the points at
which the phase of the chart solution is described.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => ℝ × Angles × Space

/-- The chart point of the comparison at the angle `θ` of period one is the chart point of the description of
the phase at the angle `2 π θ`. -/
theorem outerChartBudget_refMap_eq (N Λ : ℕ) (Q ε : ℝ) (c : UnitSphere) (θ : Angles) (t : ℝ) (x : Space) :
    outerChartRefMap ε Q (outerChartRefFrame c) (outerChartActualFrame N Λ) (t, (θ, x)) =
      outerPhaseExpandOutPoint N Λ Q ε c ((2 * Real.pi) • θ) (0, t, x) := by
  rw [outerChartRefMap_packet]
  simp only [outerPhaseExpandOutPoint, zero_smul, zero_add]

/-- A direction at scaled distance at most `X` from `c` has a chart position with radius coordinate at most
`1 + X`. -/
theorem outerChartBudget_bootRadius_le {Q X : ℝ} (hQ : 0 ≤ Q) (hX : 0 ≤ X) {c y : UnitSphere}
    (hy : Q * ‖(y : Space) - c‖ ≤ X) : bootRadius 0 (frameProjection c (Q • (y : Space))) ≤ 1 + X := by
  have h := (outerChartRef_planarNorm_le Q c y).trans
    (pow_le_pow_left₀ (mul_nonneg hQ (norm_nonneg _)) hy 2)
  unfold bootRadius
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [sub_zero]
  change 1 + ((frameProjection c (Q • (y : Space))).1 ^ 2 + (frameProjection c (Q • (y : Space))).2 ^ 2) ≤ _
  linarith only [h, hX]

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ} {H : SeedTaperHistory hN hΛ aStar d r}
  {T : SeedTaperTraces H.family.atlas} {J₀ n : ℕ} {D : OuterChartLayer T J₀ n}

/-- Section 4.1, (4.8), over the chart about the packet `l`: let `O` be the profile of an exact
outgoing solution which starts from the layer, with the bound `B ≤ R₀`, `R₀ = n + 2`. Let `height`
be the graph height of the sphere for `ε² R₀ < t < 3 / 2`. At every direction `y` at scaled distance
at most twice the packet scale from the center of the packet, the height at the angle `θ` of period
one is the height of `O` at the chart point of `y` for the angle `2 π θ`, it is below one, and the
chart position of `y` has radius coordinate at most one plus twice the packet scale. -/
theorem outerChartBudget_height (hNl : 2457600 ≤ N) {u : H.Index} (l : Fin (H.packet u).count) {ℓ B C Q J η : ℝ}
    {m : ℕ} {O : OuterProfile} {Gout G : OuterChartPoint → ℝ} {w₀ g₀ : InwardTraceParameters → ℝ}
    {W : Set OuterChartPoint} {w : OuterChartPoint → ℝ} {p : Fin 2 → OuterChartPoint → ℝ}
    (h : OuterChartLayerSolution N Λ (outerChartPacketEnvelope H.family) ℓ m D ⟨u, .inl l⟩
      (15 / 4 * u.packetScale) B C Q (5 / 2 * u.packetScale - 2) 0 O Gout G w₀ g₀ W w p)
    (hB : B ≤ outerChartStart n) (hJ : u.eps * J = u.radius) (hη : 0 < η) {Hs : Angles × Space → ℝ}
    {e height : Phys → ℝ} (hlink : OuterExactQuietLink T u Hs)
    (hheight : ∀ t ∈ Ioo (u.eps ^ 2 * outerChartStart n) (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
      height (t, (θ, (y : Space))) = outerExactGraphHeight u.eps T.shift
        (outerGlobalPrimitive (H.packet u) u.eps η hη) Hs e (t, (θ, (y : Space))))
    {t : ℝ} (ht : t ∈ Ioo (u.eps ^ 2 * outerChartStart n) (3 / 2)) (θ : Angles) {y : UnitSphere}
    (hy : u.radius * ‖(y : Space) - (H.packet u).centers l‖ ≤ 2 * u.packetScale) :
    height (t, (θ, (y : Space))) = O.height u.eps (outerPhaseExpandOutPoint N Λ u.radius u.eps
        ((H.packet u).centers l) ((2 * Real.pi) • θ) (0, t, (y : Space))) ∧
      height (t, (θ, (y : Space))) < 1 ∧
      bootRadius 0 (frameProjection ((H.packet u).centers l) (u.radius • (y : Space))) ≤
        1 + 2 * u.packetScale := by
  have hε := u.eps_pos
  have hD : 20 ≤ u.packetScale := (H.scales u).twenty_le
  have hR₀ : 1 ≤ outerChartStart n := by
    have h : (0 : ℝ) ≤ n := n.cast_nonneg
    change (1 : ℝ) ≤ n + 2
    linarith only [h]
  have hr : 0 ≤ u.radius := zero_le_one.trans (H.one_le_radius u)
  have hgraph := H.outerChartRef_graph hNl hlink l (O := O) (b := 15 / 4 * u.packetScale) hJ
    (by linarith only [hD]) h.height hη e (t := t) (y := y)
    ⟨(le_mul_of_one_le_right (sq_nonneg _) hR₀).trans_lt ht.1, ht.2⟩ (by linarith only [hy, hD])
  have heq : height (t, (θ, (y : Space))) = O.height u.eps (outerPhaseExpandOutPoint N Λ u.radius u.eps
      ((H.packet u).centers l) ((2 * Real.pi) • θ) (0, t, (y : Space))) := by
    rw [hheight t ht θ y, hgraph.self_of_nhds θ, hJ, outerChartBudget_refMap_eq]
  refine ⟨heq, ?_, outerChartBudget_bootRadius_le hr (by linarith only [hD]) hy⟩
  rw [heq]
  exact h.profile.outerChartBudget_height_lt hε hR₀ hB ht

end SeedTaperHistory

end NLW
