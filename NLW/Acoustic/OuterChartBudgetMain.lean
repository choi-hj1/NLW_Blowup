module

public import NLW.Acoustic.OuterChartBudgetHeight
public import NLW.Acoustic.OuterChartDataLayerInput
import NLW.Acoustic.FinalPhaseBoundsPacket
import NLW.Acoustic.OuterChartBudgetClose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The budget of the chart solutions of the comparison

Proposition 4.6 and Section 6.4. The comparison functions about the packets are exact outgoing
solutions on charts, read on the sphere. This file gives the bounds of their first derivatives along
the graphs (4.8), with a gap, over the disks about the packets.
-/

public section

open Filter Function Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => ℝ × Angles × Space

namespace SeedTaperHistory

/-- Theorem 2, the signs and sizes of the first derivatives of the chart solutions, in the form of
the field `budget` of `OuterExactPieceSigns`. Let `N ≥ 2457600` and `Λ ≥ 4`, let `m ≥ 6` be the
order of the control and `B ≥ 0` the bound of the solutions. There is `Rm ≥ 1`, which depends on
these numbers only, with the following property for every history `H`, every layer with `R₀ = n₀ + 2
≥ Rm` and every family `I` of outgoing data with `OuterChartLayerInput`, for all small `ε`.

Let `G` be an exact outgoing solution on the chart about the packet `l`, with the outgoing potential of
`I`, which starts from the layer, with constants at most `B` and with initial difference at most `ε³` in the words
of length at most two, and let `g` be a smooth function which is `G` near its graph over the slow positions with
radius coordinate at most one plus twice the packet scale. Let `height` be the graph height of the sphere for
`ε² R₀ < t < 3 / 2`. Then `g`, read on the sphere, has the budget `DampingBudget` at all points of these graphs
with `κ ≥ -1 / 4` over the support of the cutoff of every disk of radius `R` whose double lies in the disk of
radius twice the packet scale about the center of the packet. The constants are `1 / (2 C)` and `4 C` with the
number `C = outerChartBudgetConst`; every gap `0 ≤ ς ≤ 1 / (8 C)` and every `A ≥ 1` are allowed. -/
theorem exists_outerChartBudget_packet {N Λ : ℕ} (hN' : 2457600 ≤ N) {hN : 0 < N} {hΛ : 4 ≤ Λ} {m : ℕ}
    (hm : 6 ≤ m) {B : ℝ} (hB : 0 ≤ B) : ∃ Rm ≥ (1 : ℝ), ∀ {aStar d : ℝ} {r : ℕ}
      (H : SeedTaperHistory hN hΛ aStar d r) {T : SeedTaperTraces H.family.atlas} {J₀ n₀ : ℕ}
      (D : OuterChartLayer T J₀ n₀) {ℓ ε₁ : ℝ} {I : H.OuterChartPackets → OuterChartInput}, 0 < ε₁ →
      OuterChartLayerInput H.family.atlas (outerChartPacketEnvelope H.family) H.outerChartMean H.outerChartIndex
        H.outerChartRadiusOf ℓ ε₁ I → Rm ≤ outerChartStart n₀ → ∃ δ₀ > (0 : ℝ), ∀ u : H.Index, u.eps < δ₀ →
      ∀ {α L J η : ℝ} {Hs : Angles × Space → ℝ} (hη : 0 < η) {e height : Phys → ℝ}, 0 ≤ α → α ≤ 1 →
      nullSphereRadius (α * L) = u.radius → u.eps * J = u.radius → OuterExactQuietLink T u Hs →
      (∀ t ∈ Ioo (u.eps ^ 2 * outerChartStart n₀) (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
        height (t, (θ, (y : Space))) = outerExactGraphHeight u.eps T.shift
          (outerGlobalPrimitive (H.packet u) u.eps η hη) Hs e (t, (θ, (y : Space)))) →
      ∀ (l : Fin (H.packet u).count) {C Q : ℝ} {O : OuterProfile} {G : OuterChartPoint → ℝ}
        {w₀ g₀ : InwardTraceParameters → ℝ} {W : Set OuterChartPoint} {w : OuterChartPoint → ℝ}
        {p : Fin 2 → OuterChartPoint → ℝ} {g : OuterChartPoint → ℝ}, 0 ≤ C → C ≤ B → Q ≤ B →
      OuterChartLayerSolution N Λ (outerChartPacketEnvelope H.family) ℓ m D ⟨u, .inl l⟩ (15 / 4 * u.packetScale)
        B C Q (5 / 2 * u.packetScale - 2) 0 O (outerChartPhysical N Λ u.eps (I ⟨u, l⟩)) G w₀ g₀ W w p →
      (∀ (Y : InwardTraceParameters) (v : List BootLetter), v.length ≤ 2 →
        |outerChartWord outerChartDirection v g₀ Y| ≤ u.eps ^ 3) → ContDiff ℝ ∞ g →
      (∀ ζ : OuterChartPoint, ζ.1 ∈ Icc (u.eps ^ 2 * outerChartStart n₀) (3 / 2) →
        bootRadius 0 ζ.2.1 ≤ 1 + 2 * u.packetScale → g =ᶠ[𝓝 (O.graphPoint u.eps ζ)] G) →
      ∀ {κ : Type} [Fintype κ] {R ς A : ℝ} {cen : κ → UnitSphere} {k : κ}, 0 < R →
        u.radius * ‖(cen k : Space) - (H.packet u).centers l‖ + 2 * R ≤ 2 * u.packetScale →
        0 ≤ ς → 8 * outerChartBudgetConst * ς ≤ 1 → 1 ≤ A →
        ∀ y ∈ {y : UnitSphere | (y : Space) ∈ tsupport (outerExactPartition (u.eps * J) R cen (some k))},
          ∀ t ∈ Ioo (u.eps ^ 2 * outerChartStart n₀) (3 / 2), ∀ θ : Angles,
            -(1 / 4) ≤ height (t, θ, (y : Space)) →
            DampingBudget u.eps α L (1 / (2 * outerChartBudgetConst)) (4 * outerChartBudgetConst) A ς
              (outerGlobalClock N) (fun z ↦ g (outerChartRefMap u.eps (u.eps * J)
                (outerChartRefFrame ((H.packet u).centers l)) (outerChartActualFrame N Λ) z)) θ
                (height (t, θ, (y : Space))) y := by
  obtain ⟨Rmin, hRmin, hphase⟩ := exists_finalPhaseBounds_chartData hN' (hN := hN) (hΛ := hΛ) hm hB
    (add_nonneg zero_le_one hB)
  refine ⟨max Rmin (B + 1), hRmin.trans (le_max_left _ _), ?_⟩
  intro aStar d r H T J₀ n₀ D ℓ ε₁ I hε₁ hI hR₀
  obtain ⟨μ, hμ, hμb, hμe⟩ := hI.mean
  obtain ⟨δ₁, hδ₁, hphase⟩ := hphase H
    (P := {i : H.OuterChartPackets // outerChartScale H.family.atlas (H.outerChartIndex i) ≤ ε₁})
    (I := fun i ↦ I i.1) Subtype.val (μ := fun i ↦ μ i.1) hI.bounds (fun i ↦ hμ i.1)
    (fun k ↦ (hμb k).imp fun _ h i ↦ h i.1)
  have hscale : Tendsto (fun ε : ℝ ↦ ε ^ (-1 / 256 : ℝ)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by norm_num)
  obtain ⟨δ₂, hδ₂, hev⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((eventually_outerChartBudget_pieces.and (hscale.eventually_gt_atTop (8 * B + 6))).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (2 * (B + 1)) by positivity)))
  replace hδ₂ : 0 < δ₂ := hδ₂
  refine ⟨min ε₁ (min δ₁ δ₂), by positivity, fun u hu ↦ ?_⟩
  have hu₁ : u.eps < ε₁ := hu.trans_le (min_le_left _ _)
  have hu₂ : u.eps < δ₁ := hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨⟨hpieces, hscale⟩, hsmall⟩ := hev (show u.eps ∈ Ioo 0 δ₂ from
    ⟨u.eps_pos, hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩)
  intro α L J η Hs hη e height hα hα₁ hnull hJ hlink hheight l C Q O G w₀ g₀ W w p g hC hCB hQB hsol hg₀ hgs hg
    κ _ R ς A cen k hR hdist hς hgap hA
  have hRB : B + 1 ≤ outerChartStart n₀ := (le_max_right _ _).trans hR₀
  have hBR : B ≤ outerChartStart n₀ := by linarith only [hRB]
  have hr : 0 ≤ u.radius := zero_le_one.trans (H.one_le_radius u)
  have hεB : u.eps * (B + 1) ≤ 1 / 2 := by
    have h := (lt_div_iff₀ (show (0 : ℝ) < 2 * (B + 1) by positivity)).1 hsmall.2
    linarith only [h]
  have hΛ₁ : (1 : ℝ) ≤ Λ := by exact_mod_cast le_trans (by norm_num) hΛ
  have hN₁ : (0 : ℝ) < N := by exact_mod_cast hN
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  set Gc : Phys → ℝ := fun z ↦ g (outerChartRefMap u.eps (u.eps * J)
    (outerChartRefFrame ((H.packet u).centers l)) (outerChartActualFrame N Λ) z) with hGc
  have hGs : ContDiff ℝ 2 Gc := (hgs.of_le (by simp)).comp (ContinuousLinearMap.contDiff _)
  refine hpieces (ι := AngularIndex N) (N := N) (Q := u.eps * J) (X := 2 * u.packetScale) (Λ := Λ) (M := N)
    (G := Gc) (height := height) (p := (H.packet u).centers l) hΛ₁ hN₁ hα hα₁ (by rw [hJ]; exact hr) hς hgap hA
      (fun t ht θ y hy hκ ↦ ?_) hR (by rw [hJ]; exact hdist)
  rw [hJ] at hy
  obtain ⟨heq, hlt, -⟩ := outerChartBudget_height hN' l hsol hBR hJ hη hlink hheight ht θ hy
  refine ⟨by linarith only [hlt], ?_⟩
  rw [hnull]
  refine hphase _ ((le_max_left _ _).trans hR₀) u hu₂ (U := Gc) (ref := Gc) ⟨by linarith only [hκ], hlt⟩
    hGs.contDiffAt (outerChartBudget_close_self u.eps_pos.le hGs.contDiffAt) ?_
  exact H.finalPhaseBounds_chartData_of_solution hN' hI hμe hu₁.le hC hCB hQB hRB hεB hscale hsol hg₀ hg hy
    (Ioo_subset_Icc_self ht) heq (Filter.Eventually.of_forall fun z _ ↦
      congrArg (fun x ↦ g (outerChartRefMap u.eps x (outerChartRefFrame ((H.packet u).centers l))
        (outerChartActualFrame N Λ) z)) hJ)

end SeedTaperHistory

end NLW
