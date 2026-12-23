module

public import NLW.Acoustic.FinalPhaseBoundsChart
public import NLW.Acoustic.FinalPhaseBoundsSolution
public import NLW.Acoustic.OuterChartDataLayerInput
public import NLW.Acoustic.OuterChartRefPacket
import NLW.Acoustic.OuterChartBootMatched
import NLW.Acoustic.OuterPhaseExpandTaper
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The chart references of the actual histories

Theorem 2 on the charts about the packets. A function on the lifted section which is read from an
exact outgoing solution on the chart about a packet is a reference in the sense of
`FinalPhaseBoundsChartData` at the points near the packet, for the family of outgoing data of the
solutions.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Phys" => ℝ × (ℝ × ℝ) × Space

/-- The chart position of a direction is at most as large as its chord to the center, times the radius. -/
theorem finalPhaseBounds_position_le (c n : UnitSphere) {R : ℝ} (hR : 0 ≤ R) :
    planarNormSq (frameProjection c (R • (n : Space))) ≤ (R * ‖(n : Space) - c‖) ^ 2 := by
  have h₁ : frameProjection c (R • (n : Space)) = frameProjectionCLM c (R • ((n : Space) - c)) := by
    have h₂ : frameProjectionCLM c (c : Space) = 0 := by
      rw [frameProjectionCLM_apply, frameProjection, sphereFrame_apply_center]
      rfl
    rw [smul_sub, map_sub, map_smul (frameProjectionCLM c) R (c : Space), h₂, smul_zero, sub_zero]
    rfl
  have h₂ : ‖sphereFrame c (R • ((n : Space) - c))‖ = R * ‖(n : Space) - c‖ := by
    rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_of_nonneg hR]
  rw [h₁, ← h₂, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, sq_abs]
  change _ + _ ≤ _
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The radius coordinate of the chart position of a direction with chord times radius at most `2 D`. -/
theorem finalPhaseBounds_bootRadius_le {c n : UnitSphere} {R D : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D)
    (h : R * ‖(n : Space) - c‖ ≤ 2 * D) : bootRadius 0 (frameProjection c (R • (n : Space))) ≤ 1 + 2 * D := by
  unfold bootRadius
  rw [sub_zero]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h₁ := (finalPhaseBounds_position_le c n hR).trans (pow_le_pow_left₀ (by positivity) h 2)
  calc _ ≤ 1 + (2 * D) ^ 2 := by linarith only [h₁]
    _ ≤ (1 + 2 * D) ^ 2 := by
      have : (1 + 2 * D) ^ 2 = 1 + (2 * D) ^ 2 + 4 * D := by ring
      linarith only [this, hD]

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r)
  {T : SeedTaperTraces H.family.atlas}

/-- **A chart reference satisfies `FinalPhaseBoundsChartData`.** Let `I` be the family of outgoing data of the charts about the
packets, with the properties `OuterChartLayerInput` for the scales at most `t₁`, for the envelopes and the mean of the
history, and let `μ` be the functions of its correction of the mean. Let `G` be an exact solution on the chart about the
packet `l` of `u`, `ε ≤ t₁`, which starts from the layer `D`, with the reach constant `0 ≤ C ≤ B`, constants at most
`B`, an order `m`, the potential of `I` as outgoing potential, and initial potential difference at most `ε³` with
two derivatives. Assume `R₀ ≥ B + 1`, `ε (B + 1) ≤ 1/2` and `8 B + 6 < packetScale`. Let `g` be equal to `G` near the points
of the graphs with radius coordinate at most `1 + 2 packetScale`. Let `n` be a direction whose chord to the center,
times the radius of the sphere, is at most `2 packetScale`, let `ε² R₀ ≤ t ≤ 3/2`, and let `κ` be the height of the graph
`t` there. Then a function `ref` which near the point `(κ, (2 π)⁻¹ θ, n)`, at unit directions, is `g` read on the chart
satisfies `FinalPhaseBoundsChartData`, for the family restricted to the scales at most `t₁`. -/
theorem finalPhaseBounds_chartData_of_solution (hN' : 2457600 ≤ N) {ℓ t₁ : ℝ} {I : H.OuterChartPackets → OuterChartInput}
    {μ : H.OuterChartPackets → ℝ × ℝ → ℝ}
    (hI : OuterChartLayerInput H.family.atlas (outerChartPacketEnvelope H.family) H.outerChartMean H.outerChartIndex
      H.outerChartRadiusOf ℓ t₁ I)
    (hμ : ∀ i, outerChartScale H.family.atlas (H.outerChartIndex i) ≤ t₁ →
      ∀ y ∈ outerChartInner (3 / 4) H.outerChartRadiusOf i, (I i).mean y =
        H.outerChartMean (H.outerChartIndex i) y + outerChartScale H.family.atlas (H.outerChartIndex i) ^ 3 * μ i y)
    {J₀ n₀ m : ℕ} {D : OuterChartLayer T J₀ n₀} {u : H.Index} (hu : u.eps ≤ t₁) {l : Fin (H.packet u).count}
    {B C Q : ℝ} (hC : 0 ≤ C) (hCB : C ≤ B) (hQB : Q ≤ B) (hR : B + 1 ≤ outerChartStart n₀)
    (hε : u.eps * (B + 1) ≤ 1 / 2) (hD : 8 * B + 6 < u.packetScale)
    {O : OuterProfile} {G : OuterChartPoint → ℝ} {w₀ g₀ : InwardTraceParameters → ℝ} {W : Set OuterChartPoint}
    {w : OuterChartPoint → ℝ} {p : Fin 2 → OuterChartPoint → ℝ}
    (hsol : OuterChartLayerSolution N Λ (outerChartPacketEnvelope H.family) ℓ m D ⟨u, .inl l⟩ (15 / 4 * u.packetScale) B C Q
      (5 / 2 * u.packetScale - 2) 0 O (outerChartPhysical N Λ u.eps (I ⟨u, l⟩)) G w₀ g₀ W w p)
    (hg₀ : ∀ (Y : InwardTraceParameters) (v : List BootLetter), v.length ≤ 2 →
      |outerChartWord outerChartDirection v g₀ Y| ≤ u.eps ^ 3)
    {g : OuterChartPoint → ℝ} (hg : ∀ ζ : OuterChartPoint, ζ.1 ∈ Icc (u.eps ^ 2 * outerChartStart n₀) (3 / 2) →
      bootRadius 0 ζ.2.1 ≤ 1 + 2 * u.packetScale → g =ᶠ[𝓝 (O.graphPoint u.eps ζ)] G)
    {n : UnitSphere}
    (hdist : u.radius * ‖(n : Space) - (H.packet u).centers l‖ ≤ 2 * u.packetScale) {θ : Angles} {t : ℝ}
    (ht : t ∈ Icc (u.eps ^ 2 * outerChartStart n₀) (3 / 2)) {κ : ℝ}
    (hκ : κ = O.height u.eps (outerPhaseExpandOutPoint N Λ u.radius u.eps ((H.packet u).centers l) θ (0, t, (n : Space))))
    {ref : Phys → ℝ} (href : ∀ᶠ z in 𝓝 ((κ, ((2 * Real.pi)⁻¹ • θ, (n : Space))) : Phys), ‖z.2.2‖ = 1 →
      ref z = g (outerChartRefMap u.eps u.radius (outerChartRefFrame ((H.packet u).centers l))
        (outerChartActualFrame N Λ) z)) :
    H.FinalPhaseBoundsChartData (P := {i : H.OuterChartPackets // outerChartScale H.family.atlas (H.outerChartIndex i) ≤ t₁})
      (fun i ↦ I i.1) Subtype.val (fun i ↦ μ i.1) m B (1 + B) (outerChartStart n₀) u ref θ κ n := by
  set c₀ := (H.packet u).centers l with hc₀
  have hε₀ := u.eps_pos
  have hs := H.scales u
  have hJ₁ : 1 ≤ u.radius := (H.packet u).radius_ge_one
  have hJ : 0 < u.radius := zero_lt_one.trans_le hJ₁
  have hD₀ : 0 < u.packetScale := lt_of_lt_of_le (by norm_num) hs.twenty_le
  have hB : 0 ≤ B := hC.trans hCB
  have hDJ : 120 * u.packetScale ≤ u.radius := hs.packet_le.trans hs.loss_le
  -- The chord is small.
  have hchord : ‖(n : Space) - c₀‖ ≤ 1 / 60 := by
    have h₁ : u.radius * ‖(n : Space) - c₀‖ ≤ u.radius * (1 / 60) := by linarith only [hdist, hDJ]
    exact le_of_mul_le_mul_left h₁ hJ
  have hinner : 0 < ⟪(n : Space), (c₀ : Space)⟫_ℝ := by
    have h₁ : ‖(n : Space) - c₀‖ ^ 2 = 2 - 2 * ⟪(n : Space), (c₀ : Space)⟫_ℝ := by
      rw [@norm_sub_sq_real, norm_eq_of_mem_sphere n, norm_eq_of_mem_sphere c₀]
      ring
    have h₂ : ‖(n : Space) - c₀‖ ^ 2 ≤ (1 / 60) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hchord 2
    linarith only [h₁, h₂]
  set y₀ := frameProjection c₀ (u.radius • (n : Space)) with hy₀
  have hboot : bootRadius 0 y₀ ≤ 1 + 2 * u.packetScale := finalPhaseBounds_bootRadius_le hJ.le hD₀.le hdist
  have hR₁ : 1 ≤ outerChartStart n₀ := one_le_two.trans (two_le_outerChartStart n₀)
  -- The position is in the shrinking disk.
  have hslow : y₀ ∈ slowDisk C u.eps (outerChartStart n₀) (5 / 2 * u.packetScale - 2) 0 t := by
    have h₁ := outgoingReach_le hC hε₀ hR₁ ht.1 ht.2
    change bootRadius 0 y₀ < 5 / 2 * u.packetScale - 2 - outgoingReach C u.eps (outerChartStart n₀) t
    linarith only [h₁, hboot, hD, hCB]
  -- The position is in the disk where the mean is known.
  have hmem : y₀ ∈ outerChartInner (3 / 4) H.outerChartRadiusOf ⟨u, l⟩ := by
    have h₁ := (finalPhaseBounds_position_le c₀ n hJ.le).trans
      (pow_le_pow_left₀ (by positivity) hdist 2)
    change y₀.1 ^ 2 + y₀.2 ^ 2 < (3 / 4 * (5 * u.packetScale)) ^ 2
    refine lt_of_le_of_lt h₁ (pow_lt_pow_left₀ ?_ (by positivity) two_ne_zero)
    linarith only [hD₀]
  have hopen : IsOpen (outerChartInner (3 / 4) H.outerChartRadiusOf ⟨u, l⟩) := isOpen_outerChartDisk _
  have hsmooth : ContDiffOn ℝ ∞ (outerChartPhysical N Λ u.eps (I ⟨u, l⟩)) outerChartPhysicalDomain :=
    outerChartPhysical_smooth hI.bounds hN' hΛ ⟨⟨u, l⟩, hu⟩
  have hs₁ : u.eps ^ 2 * outerChartStart n₀ ≤ 3 / 2 := ht.1.trans ht.2
  have hmatched := hsol.finalPhaseBounds_matched hC hQB hB hR hε hs₁ hsmooth
    (X₀ := u.eps ^ 3) fun Y _ v _ hv ↦ hg₀ Y v hv
  refine ⟨⟨⟨u, l⟩, hu⟩, rfl, ?_, mem_frameChartHemisphere_iff.mpr ⟨?_, ?_⟩, hI.envelope ⟨u, l⟩ hu,
    (hI.bounds.mean ⟨⟨u, l⟩, hu⟩).contDiffAt.of_le (by simp), ?_, O, C, 5 / 2 * u.packetScale - 2, 0, 10 * N, G, w, p, _, t,
    hC, hmatched, ht, hslow, hκ, ?_⟩
  · change dist (n : Space) (c₀ : Space) ≤ 4 * u.packetScale / u.radius
    rw [dist_eq_norm, le_div_iff₀ hJ, mul_comm]
    linarith only [hdist, hD₀]
  · change ‖u.radius • (n : Space)‖ = u.radius
    rw [norm_smul, norm_eq_of_mem_sphere n, mul_one, Real.norm_of_nonneg hJ.le]
  · change 0 < ⟪u.radius • (n : Space), (c₀ : Space)⟫_ℝ
    rw [real_inner_smul_left]
    exact mul_pos hJ hinner
  · filter_upwards [hopen.mem_nhds hmem] with y hy
    exact hμ ⟨u, l⟩ hu y hy
  · -- The reference on the orbit of the clock.
    have horbit := eventually_outerPhaseExpand_orbit (ε := u.eps) N href
    let z := outerPhaseExpandOutPoint N Λ u.radius u.eps c₀ θ
    have hz : Continuous z := by
      have h₁ : Continuous fun q : Profile ↦ frameProjection c₀ (u.radius • q.2.2) :=
        (frameProjectionCLM c₀).continuous.comp (by fun_prop)
      change Continuous fun q : Profile ↦ ((q.2.1, (frameProjection c₀ (u.radius • q.2.2),
        q.1 • (u.eps⁻¹ • angularTime N) + θ + ((Λ : ℝ) / (10 * N) / u.eps) •
          frameProjection c₀ (u.radius • q.2.2))) : OuterChartPoint)
      fun_prop
    have hpoint : z (0, κ, (n : Space)) = O.graphPoint u.eps (z (0, t, (n : Space))) := Prod.ext hκ rfl
    have hgG : ∀ᶠ q : Profile in 𝓝 (0, κ, (n : Space)), g (z q) = G (z q) := by
      have h₁ : ∀ᶠ ζ in 𝓝 (z (0, κ, (n : Space))), g ζ = G ζ := by
        rw [hpoint]
        exact hg (z (0, t, (n : Space))) ht hboot
      exact hz.continuousAt.eventually h₁
    filter_upwards [horbit, hgG] with q h₁ h₂ hq
    rw [rayGeomSlice_outerPhaseExpandSeed]
    refine (h₁ hq).trans (Eq.trans (congrArg g ?_) h₂)
    -- The chart point of the orbit.
    change outerChartRefMap u.eps u.radius (outerChartRefFrame c₀) (outerChartActualFrame N Λ)
      (q.2.1, (q.1 • (u.eps⁻¹ • ((2 * Real.pi)⁻¹ • seedTaperRates N)) + (2 * Real.pi)⁻¹ • θ, q.2.2)) = _
    rw [outerChartRefMap_packet]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change (2 * Real.pi) • (q.1 • (u.eps⁻¹ • ((2 * Real.pi)⁻¹ • seedTaperRates N)) + (2 * Real.pi)⁻¹ • θ) + _ =
      q.1 • (u.eps⁻¹ • angularTime N) + θ + _
    have hπ : (2 * Real.pi) ≠ 0 := by positivity
    have hrates : seedTaperRates N = angularTime N := seedTaperRates_eq_angularTime N
    congr 1
    rw [smul_add, smul_smul _ _ θ, mul_inv_cancel₀ hπ, one_smul, hrates, smul_comm (2 * Real.pi) q.1,
      smul_comm (2 * Real.pi) u.eps⁻¹, smul_smul (2 * Real.pi) _ (angularTime N), mul_inv_cancel₀ hπ, one_smul]

end SeedTaperHistory

end NLW
