module

public import NLW.Acoustic.OuterChartRefGlobal
public import NLW.Acoustic.OuterChartRefLocal
public import NLW.Acoustic.OuterExactQuietCubic
public import NLW.Acoustic.OuterExactGraph
public import NLW.Acoustic.OuterChartDataHistoryScale
public import NLW.Acoustic.OuterChartDataSeedGraph
import all NLW.Acoustic.OuterExactGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The graphs of a history over the chart about a packet

Section 4.1, (4.8), and Section 4.4. Over the chart about a packet the graph of the comparison on
the sphere, built from the outgoing primitive of all packets, the constant `c₀` and the correction
`B₁`, is the graph of the profile of the chart. This is the hypothesis `OuterChartRefGraph` of the
chart solutions.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ} {H : SeedTaperHistory hN hΛ aStar d r}

private theorem eventually_near {Q b lo hi t : ℝ} {c y : UnitSphere} (ht : t ∈ Ioo lo hi)
    (hy : Q * ‖(y : Space) - c‖ < b) :
    ∀ᶠ p : ℝ × UnitSphere in 𝓝 (t, y), p.1 ∈ Ioo lo hi ∧ Q * ‖(p.2 : Space) - c‖ < b := by
  have h : Continuous fun p : ℝ × UnitSphere ↦ Q * ‖(p.2 : Space) - c‖ := by fun_prop
  exact ((isOpen_Ioo.preimage continuous_fst).inter (isOpen_lt h continuous_const)).mem_nhds ⟨ht, hy⟩

/-- Section 4.1, (4.8), over the chart of radius `b ≤ 5 d₁` about the packet `l` of the pair `u`.
The profile `O` has the height of `OuterChartLayerSolution` over the disk of radius `b`: the
outgoing primitive with the envelope of the packet, the constant of the traces `T` and the
correction of `T`. The function `Hs` is this correction on the sphere. Then the height of the
comparison is the one of `O` near every direction `y` whose chord to the center times the radius of
the sphere is less than `b`, for `ε² < t < 3 / 2`. The function `e` is arbitrary, since its cutoff
vanishes for `t ≥ 0`. -/
theorem SeedTaperHistory.outerChartRef_graph (hNl : 2457600 ≤ N) {T : SeedTaperTraces H.family.atlas} {u : H.Index}
    {Hs : Angles × Space → ℝ} (hlink : OuterExactQuietLink T u Hs) (l : Fin (H.packet u).count) {O : OuterProfile}
    {b J : ℝ} (hJ : u.eps * J = u.radius) (hb : b ≤ 5 * u.packetScale)
    (hQ : ∀ q : OuterChartPoint, q.1 ∈ Icc (u.eps ^ 2) (13 / 8) → q.2.1 ∈ outerChartDisk b →
      O.Q q = (outerPrimitive (10 * N) u.eps (outerChartFlatSource N Λ ((H.packet u).envelope l) u.eps) q +
        T.shift) + u.eps * outerChartSeedCorrection T ⟨u, .inl l⟩ q.2)
    {η : ℝ} (hη : 0 < η) (e : Phys → ℝ) {t : ℝ} (ht : t ∈ Ioo (u.eps ^ 2) (3 / 2)) {y : UnitSphere}
    (hy : u.radius * ‖(y : Space) - (H.packet u).centers l‖ < b) :
    OuterChartRefGraph u.eps J (outerChartRefFrame ((H.packet u).centers l)) (outerChartActualFrame N Λ) O
      (outerExactGraphHeight u.eps T.shift (outerGlobalPrimitive (H.packet u) u.eps η hη) Hs e) t y := by
  have hε := u.eps_pos
  have hr : 0 < u.radius := zero_lt_one.trans_le (H.packet u).radius_ge_one
  have hev := eventually_near ht hy
  filter_upwards [hev] with p ⟨hp, hpy⟩ θ
  have hp₀ : 0 < p.1 := (sq_pos_of_pos hε).trans hp.1
  set z := frameProjection ((H.packet u).centers l) (u.radius • (p.2 : Space)) with hz
  have hpy' : u.radius * ‖(p.2 : Space) - (H.packet u).centers l‖ ≤ 5 * u.packetScale := hpy.le.trans hb
  have hzb : z ∈ outerChartDisk b :=
    (outerChartRef_planarNorm_le u.radius ((H.packet u).centers l) p.2).trans_lt
      (pow_lt_pow_left₀ hpy (by positivity) two_ne_zero)
  have hb₀ : 0 ≤ b := le_trans (by positivity) hpy.le
  have hzd : z ∈ H.family.atlas.disk ⟨u, .inl l⟩ := by
    have h₁ := H.outerChart_disk_eq ⟨u, l⟩
    change H.family.atlas.disk ⟨u, .inl l⟩ = outerChartDisk (5 * u.packetScale) at h₁
    rw [h₁]
    exact outerChartDisk_subset hb₀ hb hzb
  have hhem := outerChartRef_mem_hemisphere (H.packet u) l hpy'
  have hpoint : H.family.atlas.point ⟨u, .inl l⟩ z = p.2 := H.family.atlas.point_projection hhem
  have hHs := hlink ⟨u, .inl l⟩ rfl z hzd θ
  rw [hpoint] at hHs
  have hcut : outerExactGraphCutoff u.eps p.1 = 0 := by
    unfold outerExactGraphCutoff
    exact Real.smoothTransition.zero_of_nonpos (neg_nonpos.mpr (div_nonneg hp₀.le (sq_nonneg _)))
  have hprim := outerChartRef_globalPrimitive hNl hΛ (H.packet u) (H.scales u).twenty_le
    ⟨hε, (H.scales u).eps_le_one⟩ hη l hpy' ⟨hp₀, hp.2.le⟩ θ
  have hO := hQ (p.1, (z, (2 * Real.pi) • θ + ((Λ : ℝ) / (10 * (N : ℝ)) / u.eps) • z))
    ⟨hp.1.le, by linarith only [hp.2]⟩ hzb
  have hHs' : Hs (θ, (p.2 : Space)) = outerChartSeedCorrection T ⟨u, .inl l⟩
      (z, (2 * Real.pi) • θ + ((Λ : ℝ) / (10 * (N : ℝ)) / u.eps) • z) := hHs
  rw [hJ, outerChartRefMap_packet]
  change 1 - p.1 + u.eps ^ 2 * (outerGlobalPrimitive (H.packet u) u.eps η hη (p.1, (θ, (p.2 : Space))) + T.shift) +
    u.eps ^ 3 * Hs (θ, (p.2 : Space)) - u.eps ^ 4 * (outerExactGraphCutoff u.eps p.1 * e _) =
      1 - p.1 + u.eps ^ 2 * O.Q (p.1, (z, (2 * Real.pi) • θ + ((Λ : ℝ) / (10 * (N : ℝ)) / u.eps) • z))
  rw [hO, hHs', hcut, hprim]
  ring

end NLW
