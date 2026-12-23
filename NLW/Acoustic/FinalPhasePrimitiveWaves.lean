module

public import NLW.Acoustic.OuterPhasePrimitiveOutSide
public import NLW.Acoustic.OuterSlowPackets
public import NLW.Acoustic.OuterExactQuietGeom
import all NLW.Acoustic.OuterPhasePrimitiveInward
import NLW.Angular.ChartGeometry
import all NLW.Angular.ChartResidual
import NLW.Angular.LayerSphericalOutgoingPrimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outgoing waves of a history near a direction

Section 4.3, (4.15) and Theorem 2. The sum of the outgoing waves in `OuterPhaseOutgoingCloseAt` is,
at the unit directions near a point, the sum of the outgoing waves of one packet chart without the
spatial cutoff. It vanishes near the directions which are far from all packets.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space

/-- The outgoing primitive at the height `t` vanishes at the position `y` if the position moved back along
the wave is outside of the support of the envelope. -/
theorem outgoingAngularPrimitive_eq_zero {N : ℕ} {Λ : ℝ} {lam : ℝ × ℝ → ℝ} {y : ℝ × ℝ} {i : AngularIndex N} {t : ℝ}
    (h : y - outgoingIncidentTranslation (angularTemporal N i) (angularWaveVector N Λ i) t ∉ tsupport lam) (z : ℝ) :
    outgoingAngularPrimitive N Λ lam i (t, y, z) = 0 :=
  outgoingIncidentPrimitive_eq_zero_of_translated_amplitude
    (by rw [incidentAmplitude, image_eq_zero_of_notMem_tsupport h, mul_zero, zero_div])

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r)

/-- The sum of the outgoing waves in `OuterPhaseOutgoingCloseAt` at the direction `n`, on the orbit through
`θ`. -/
@[expose] def finalPhaseWaves (u : H.Index) (θ : Angles) (n : UnitSphere) (q : Profile) : ℝ :=
  ∑ x ∈ H.outerPhaseActiveSet u n, u.eps ^ 2 * outerPhaseProfile
    (outerPhaseExpandTerm u.radius (H.outerPhaseOutgoingProfile u x))
      (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.outerPhaseOutgoingPhase u x)) q

/-- The sum of the waves is twice differentiable at the points with `-1/2 ≤ κ ≤ 1`, for `N ≥ 2457600`. -/
theorem contDiffAt_finalPhaseWaves (hN' : 2457600 ≤ N) (u : H.Index) (θ : Angles) {κ : ℝ}
    (hκ : κ ∈ Icc (-(1 / 2) : ℝ) 1) (n : UnitSphere) :
    ContDiffAt ℝ 2 (H.finalPhaseWaves u θ n) (0, κ, (n : Space)) := by
  obtain ⟨K, -, h⟩ := H.exists_outerPhaseOutgoing_active hN'
  have hact := h u θ κ hκ n
  refine ContDiffAt.sum fun x hx ↦ contDiffAt_const.mul ?_
  have hb := hact.bound x hx
  exact ContDiffAt.comp (0, κ, (n : Space)) (f := fun q ↦ (q, rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ
    (H.outerPhaseOutgoingPhase u x) q)) hb.profile (contDiffAt_id.prodMk hb.phase)

/-- A direction within `4 D / J` of the center of a chart is in the open hemisphere of the chart, and so are the
unit directions near it. -/
private theorem eventually_hemisphere (u : H.Index) {n : UnitSphere} {k : Fin (H.packet u).count}
    (hn : dist (n : Space) ((H.packet u).centers k : Space) ≤ 4 * u.packetScale / u.radius) :
    ∀ᶠ x : Space in 𝓝 (n : Space), ‖x‖ = 1 →
      u.radius • x ∈ frameChartHemisphere ((H.packet u).centers k) u.radius := by
  have hJ : 0 < u.radius := zero_lt_one.trans_le (H.packet u).radius_ge_one
  have hD : 0 < u.packetScale := by linarith only [(H.packet u).chart_pos]
  have h₁ : 4 * u.packetScale / u.radius < 1 := by
    rw [div_lt_one hJ]
    linarith only [(H.packet u).chart_inside, hD]
  have h₂ : ‖(n : Space) - ((H.packet u).centers k : Space)‖ ^ 2 < 1 := by
    rw [← dist_eq_norm]
    exact pow_lt_one₀ dist_nonneg (hn.trans_lt h₁) two_ne_zero
  have h₃ : 0 < ⟪(n : Space), ((H.packet u).centers k : Space)⟫_ℝ := by
    rw [@norm_sub_sq_real, norm_eq_of_mem_sphere n, norm_eq_of_mem_sphere] at h₂
    linarith only [h₂]
  have h₄ : ContinuousAt (fun x : Space ↦ ⟪x, ((H.packet u).centers k : Space)⟫_ℝ) (n : Space) := by fun_prop
  filter_upwards [h₄.eventually (lt_mem_nhds h₃)] with x hx hx₁
  refine mem_frameChartHemisphere_iff.mpr ⟨?_, ?_⟩
  · rw [norm_smul, hx₁, mul_one, Real.norm_eq_abs, abs_of_pos hJ]
  · rw [real_inner_smul_left]
    exact mul_pos hJ hx

/-- The spatial cutoff of a chart is one at the positions where an outgoing wave does not vanish. -/
private theorem cut_mul (u : H.Index) {k : Fin (H.packet u).count} {x : Space} (hx₁ : ‖x‖ = 1)
    (hx : u.radius • x ∈ frameChartHemisphere ((H.packet u).centers k) u.radius) (i : AngularIndex N) {κ : ℝ} (z : ℝ)
    (hκ : frameChartPlanarNorm (outgoingIncidentTranslation (angularTemporal N i) (angularWaveVector N Λ i) κ) ≤ 2) :
    H.outerPhaseOutgoingProfile u (k, i) (κ, u.radius • x, z) = outgoingAngularPrimitive N Λ ((H.packet u).envelope k) i
      (κ, frameProjection ((H.packet u).centers k) (u.radius • x), z) := by
  have hJ : 0 < u.radius := zero_lt_one.trans_le (H.packet u).radius_ge_one
  change H.outerPhaseExpandCut u k (u.radius • x) * outgoingAngularPrimitive N Λ _ i _ = _
  by_cases h : frameProjection ((H.packet u).centers k) (u.radius • x) -
      outgoingIncidentTranslation (angularTemporal N i) (angularWaveVector N Λ i) κ ∈ tsupport ((H.packet u).envelope k)
  · have h₁ := ((H.packet u).eventually_chordCutoff_eq_one_of_outgoing_support (H.scales u).twenty_le k
      ⟨x, mem_sphere_zero_iff_norm.mpr hx₁⟩ _ hx hκ h).self_of_nhds
    have h₂ : H.outerPhaseExpandCut u k (u.radius • x) = 1 := by
      rw [outerPhaseExpandCut, inv_smul_smul₀ hJ.ne']
      exact h₁
    rw [h₂, one_mul]
  · rw [outgoingAngularPrimitive_eq_zero h, mul_zero]

/-- The heights near a point of `[-1/2, 1]` are in the range where the waves move by at most two. -/
private theorem eventually_translation (N Λ : ℕ) (hN : 0 < N) (hΛ : 4 ≤ Λ) {κ : ℝ} (hκ : κ ∈ Icc (-(1 / 2) : ℝ) 1)
    (n : Space) : ∀ᶠ q : Profile in 𝓝 (0, κ, n), ∀ i : AngularIndex N,
      frameChartPlanarNorm (outgoingIncidentTranslation (angularTemporal N i) (angularWaveVector N Λ i) q.2.1) ≤ 2 := by
  obtain ⟨δ, hδ, h⟩ := exists_layer_outgoing_translation_slab (N := N) (Λ := Λ) hN (by omega)
  have hc : ContinuousAt (fun q : Profile ↦ q.2.1) (0, κ, n) := continuous_snd.fst.continuousAt
  have hI : Icc (-1 : ℝ) (1 + δ) ∈ 𝓝 κ := Icc_mem_nhds (by linarith only [hκ.1]) (by linarith only [hκ.2, hδ])
  filter_upwards [hc.eventually hI] with q hq i
  exact h i q.2.1 hq

/-- Within `4 D / J` of the center of the chart `k` and for `-1/2 ≤ κ ≤ 1` the sum of the waves is, at the
unit directions near the point, the sum of the outgoing waves of this chart, without a spatial cutoff. -/
theorem eventually_finalPhaseWaves_eq_chart (u : H.Index) (θ : Angles) {κ : ℝ} (hκ : κ ∈ Icc (-(1 / 2) : ℝ) 1)
    {n : UnitSphere} {k : Fin (H.packet u).count}
    (hn : dist (n : Space) ((H.packet u).centers k : Space) ≤ 4 * u.packetScale / u.radius) :
    ∀ᶠ q : Profile in 𝓝 (0, κ, (n : Space)), ‖q.2.2‖ = 1 → H.finalPhaseWaves u θ n q =
      ∑ i : AngularIndex N, u.eps ^ 2 * outgoingAngularPrimitive N Λ ((H.packet u).envelope k) i (q.2.1,
        frameProjection ((H.packet u).centers k) (u.radius • q.2.2), outgoingAngularPhase N Λ u.eps i q.2.1
          (q.1 • (u.eps⁻¹ • angularTime N) + θ + ((Λ : ℝ) / (10 * N) / u.eps) •
            frameProjection ((H.packet u).centers k) (u.radius • q.2.2))) := by
  classical
  have hset : H.outerPhaseActiveSet u n = ({k} : Finset _) ×ˢ (Finset.univ : Finset (AngularIndex N)) := by
    rcases H.outerPhaseActiveSet_cases u n with ⟨k', hk', hs⟩ | ⟨hs, -⟩
    · by_cases h : k' = k
      · rw [hs, h]
      · exact absurd hn (not_le.mpr (H.center_unique u h hk'))
    · exact absurd hn (not_le.mpr (hs k))
  have hc : ContinuousAt (fun q : Profile ↦ q.2.2) (0, κ, (n : Space)) := continuous_snd.snd.continuousAt
  filter_upwards [hc.eventually (H.eventually_hemisphere u hn), eventually_translation N Λ hN hΛ hκ (n : Space)]
    with q hq hqκ hq₁
  rw [finalPhaseWaves, hset, Finset.sum_product, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (u.eps ^ 2 * ·) ?_
  rw [H.outerPhaseOutgoingPhase_slice hN u (k, i) θ, ← outerPhaseExpandOutPhase_eq hN]
  exact H.cut_mul u hq₁ (hq hq₁) i _ (hqκ i)

/-- The sum of the waves vanishes at the unit directions near a direction of `𝒪`, the set of the directions
at distance at least `d / 4` from all packets, for `d ≥ 60` and `-1/2 ≤ κ ≤ 1`. -/
theorem eventually_finalPhaseWaves_eq_zero (hd : 60 ≤ d) (u : H.Index) (θ : Angles) {κ : ℝ}
    (hκ : κ ∈ Icc (-(1 / 2) : ℝ) 1) {n : UnitSphere} (hn : n ∈ outerSlowCenters (H.packet u)) :
    ∀ᶠ q : Profile in 𝓝 (0, κ, (n : Space)), ‖q.2.2‖ = 1 → H.finalPhaseWaves u θ n q = 0 := by
  classical
  have hJ : 0 < u.radius := zero_lt_one.trans_le (H.packet u).radius_ge_one
  have hdD : d ≤ u.packetScale := (H.scales u).d_le
  have hdJ : 6 * d ≤ u.radius := by linarith only [(H.packet u).chart_inside, hdD]
  have hfar (i) (q) (hq : q ∈ (H.packet u).packets i) : 5 / 21 * d ≤ u.radius * dist n q := by
    have h₁ := hn i q hq
    by_cases h : dist n q ≤ 1 / 5
    · have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (sphericalArc_le_twentyOne_twentieth_mul_dist h) hJ.le)
      linarith only [h₂]
    · have h₂ := mul_le_mul_of_nonneg_left (not_le.mp h).le hJ.le
      linarith only [h₂, hdJ, hd]
  have hc : ContinuousAt (fun q : Profile ↦ q.2.2) (0, κ, (n : Space)) := continuous_snd.snd.continuousAt
  have hnear : ∀ᶠ q : Profile in 𝓝 (0, κ, (n : Space)), dist q.2.2 (n : Space) < 1 / u.radius :=
    hc.eventually (Metric.ball_mem_nhds _ (by positivity))
  have hhem : ∀ᶠ q : Profile in 𝓝 (0, κ, (n : Space)), ∀ x ∈ H.outerPhaseActiveSet u n, ‖q.2.2‖ = 1 →
      u.radius • q.2.2 ∈ frameChartHemisphere ((H.packet u).centers x.1) u.radius := by
    rw [Filter.eventually_all_finset]
    exact fun x hx ↦ hc.eventually (H.eventually_hemisphere u ((H.mem_outerPhaseActiveSet u n x).mp hx))
  filter_upwards [hnear, hhem, eventually_translation N Λ hN hΛ hκ (n : Space)] with q h₁ h₂ hqκ hq₁
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  let y : UnitSphere := ⟨q.2.2, mem_sphere_zero_iff_norm.mpr hq₁⟩
  have hquiet : OuterExactQuietAt ((H.packet u).envelope x.1)
      (frameProjection ((H.packet u).centers x.1) (u.radius • (y : Space))) := by
    have h₆ : u.radius * dist n y < 1 := by
      rw [dist_comm, mul_comm]
      exact (lt_div_iff₀ hJ).mp h₁
    have h₇ : u.radius * dist y ((H.packet u).centers x.1) ≤ 5 * u.packetScale := by
      have h₈ := mul_le_mul_of_nonneg_left (dist_triangle_left y ((H.packet u).centers x.1) n) hJ.le
      have h₉ : u.radius * dist n ((H.packet u).centers x.1) ≤ 4 * u.packetScale := by
        rw [mul_comm]
        exact (le_div_iff₀ hJ).mp ((H.mem_outerPhaseActiveSet u n x).mp hx)
      rw [mul_add] at h₈
      linarith only [h₆, h₈, h₉, hd, hdD]
    have h₈ : u.radius * dist y ((H.packet u).centers x.1) < u.radius :=
      h₇.trans_lt (by linarith only [(H.packet u).chart_inside, hd, hdD])
    refine outerExactQuietAt_of_far (H.packet u) y (fun i p hp ↦ ?_) x.1
      ((frameProjection_planarNorm_le_chord hJ h₈).trans h₇) (frameChart_frameProjection (h₂ x hx hq₁))
    have h₅ := mul_le_mul_of_nonneg_left (dist_triangle n y p) hJ.le
    rw [div_le_iff₀ hJ, mul_comm]
    rw [mul_add] at h₅
    linarith only [h₅, h₆, hfar i p hp, hd]
  change u.eps ^ 2 * H.outerPhaseOutgoingProfile u (x.1, x.2) (q.2.1, u.radius • q.2.2, _) = 0
  rw [H.cut_mul u hq₁ (h₂ x hx hq₁) x.2 _ (hqκ x.2),
    outgoingAngularPrimitive_eq_zero (hquiet.sub_notMem (hqκ x.2)), mul_zero]

end SeedTaperHistory

end NLW
