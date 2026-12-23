module

public import NLW.Acoustic.OuterExactQuietSet
public import NLW.Acoustic.OuterSlowPackets
public import NLW.Acoustic.OuterChartRefMatched
import all NLW.Acoustic.OuterExactPartition
import NLW.Acoustic.SeedTaperFamily
import NLW.Angular.ChartGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The disks about the packets

Section 4.4 and Section 6.3. The chart solutions are used on disks of scale `d / 6` about the single
packet centers. The slow set of these disks contains the set `𝒪` of the directions at distance at
least `d / 4` from all packet centers, and it is contained in the set of directions with chord
distance at least `7 d / 30`, where the graphs are simple. A direction outside of `𝒪` lies in one of
the disks. All distances are measured on the sphere of radius `ε J`, the radius of the packets.
-/

public section

open Set
open scoped Topology

namespace NLW

namespace InwardPacketData

variable {N Λ : ℕ} {aStar J D d : ℝ} (P : InwardPacketData N Λ aStar J D d)

/-- The index set of the disks: the packets of all charts. -/
abbrev OuterFinalIndex : Type := Σ i, {q // q ∈ P.packets i}

/-- The centers of the disks. -/
@[expose] def outerFinalCenter (k : P.OuterFinalIndex) : UnitSphere := k.2.1

/-- The directions with chord distance at least `(7 / 5) (d / 6)` from all packet centers. -/
@[expose] def outerFinalFar : Set UnitSphere :=
  {y | ∀ i q, q ∈ P.packets i → 7 / 5 * (d / 6) ≤ J * dist y q}

/-- The directions with slow chord distance at most `17` to a direction far from the packets. The overlaps of the slow solution and
the chart solutions are compared on disks of this radius. -/
@[expose] def outerFinalWide : Set UnitSphere := {y | ∃ p ∈ P.outerFinalFar, J * dist y p ≤ 17}

theorem outerFinal_far_subset_wide : P.outerFinalFar ⊆ P.outerFinalWide := fun y hy ↦
  ⟨y, hy, by rw [dist_self, mul_zero]; norm_num⟩

private theorem isClosed_far : IsClosed P.outerFinalFar := by
  have h : P.outerFinalFar = ⋂ i, ⋂ q, ⋂ (_ : q ∈ P.packets i), {y | 7 / 5 * (d / 6) ≤ J * dist y q} := by
    ext y
    simp only [outerFinalFar, mem_ofPred_eq, mem_iInter]
  rw [h]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun q ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const (continuous_const.mul (continuous_id.dist continuous_const))

theorem outerFinal_isClosed_wide : IsClosed P.outerFinalWide := by
  have : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  have h : IsCompact (P.outerFinalFar ×ˢ (univ : Set UnitSphere) ∩ {z | J * dist z.2 z.1 ≤ 17}) :=
    (P.isClosed_far.isCompact.prod isCompact_univ).inter_right
      (isClosed_le (continuous_const.mul (continuous_snd.dist continuous_fst)) continuous_const)
  have h' : P.outerFinalWide = Prod.snd '' (P.outerFinalFar ×ˢ (univ : Set UnitSphere) ∩ {z | J * dist z.2 z.1 ≤ 17}) := by
    ext y
    constructor
    · rintro ⟨p, hp, hy⟩
      exact ⟨(p, y), ⟨⟨hp, mem_univ _⟩, hy⟩, rfl⟩
    · rintro ⟨z, ⟨⟨hz, -⟩, hz'⟩, rfl⟩
      exact ⟨z.1, hz, hz'⟩
  rw [h']
  exact (h.image continuous_snd).isClosed

/-- The directions of the wide set are at distance at least `d / 10 + 3` from the packets, where the graphs are simple. -/
theorem outerFinal_wide_dist (hd : 150 ≤ d) {y : UnitSphere} (hy : y ∈ P.outerFinalWide) (i : Fin P.count) (q : UnitSphere)
    (hq : q ∈ P.packets i) : (d / 10 + 3) / J ≤ dist y q := by
  have hJ := zero_lt_one.trans_le P.radius_ge_one
  obtain ⟨p, hp, hyp⟩ := hy
  have h₁ := hp i q hq
  have h₂ := mul_le_mul_of_nonneg_left (dist_triangle_left p q y) hJ.le
  rw [div_le_iff₀ hJ, mul_comm (dist y q)]
  linarith only [h₁, h₂, hyp, hd]

/-- The disks of scale `d / 6` contain the packets in the sense of `OuterExactQuietDisks`. -/
theorem outerFinal_disks (hd : 85 ≤ d) : P.OuterExactQuietDisks (d / 6) P.outerFinalCenter :=
  P.outerExactQuietDisks_packets (by linarith only [hd]) (by linarith only [hd])

/-- The directions of the slow set are far from all packet centers. -/
theorem outerFinal_slowSet_subset (hd : 85 ≤ d) :
    outerExactSlowSet J (d / 6) P.outerFinalCenter ⊆ P.outerFinalFar := fun y hy i q hq ↦ by
  have hJ := zero_lt_one.trans_le P.radius_ge_one
  have h := outerExactQuiet_le_dist (by linarith only [hd]) hJ (P.outerFinal_disks hd).separated
    (S := {q | ∃ i, q ∈ P.packets i}) (ρ := 7 / 5 * (d / 6)) (fun q ⟨i, hq⟩ ↦ ⟨⟨i, q, hq⟩, by
      change J * dist q q + _ ≤ _
      rw [dist_self, mul_zero, zero_add]⟩) hy ⟨i, hq⟩
  rwa [div_le_iff₀ hJ, mul_comm (dist y q)] at h

private theorem disk_eq (R : ℝ) (p y : UnitSphere) : outerExactDisk J R p y =
    Real.smoothTransition (2 - (J * dist y p) ^ 2 / (2 * R ^ 2)) := by
  have h₁ : (1 : ℝ) - inner ℝ (y : Space) (p : Space) = ‖(y : Space) - p‖ ^ 2 / 2 := by
    rw [@norm_sub_sq_real, norm_eq_of_mem_sphere y, norm_eq_of_mem_sphere p]
    ring
  change Real.smoothTransition (2 - (J / R) ^ 2 * (1 - inner ℝ (y : Space) (p : Space))) = _
  rw [h₁, div_pow]
  change _ = Real.smoothTransition (2 - (J * ‖(y : Space) - p‖) ^ 2 / (2 * R ^ 2))
  congr 1
  ring

/-- The slow set contains the set `𝒪` of the directions with distance at least `d / 4` from all packet centers. -/
theorem outerFinal_centers_subset (hd : 85 ≤ d) (hdJ : 2 * d ≤ J) :
    outerSlowCenters P ⊆ outerExactSlowSet J (d / 6) P.outerFinalCenter := by
  intro y hy
  have hJ := zero_lt_one.trans_le P.radius_ge_one
  have hd₀ : 0 < d := by linarith only [hd]
  have hdist (k : P.OuterFinalIndex) : 5 / 21 * d ≤ J * dist y k.2.1 := by
    have h₁ := hy k.1 k.2.1 k.2.2
    by_cases h : dist y k.2.1 ≤ 1 / 5
    · have h₂ := mul_le_mul_of_nonneg_left (sphericalArc_le_twentyOne_twentieth_mul_dist h) hJ.le
      linarith only [h₁, h₂]
    · have h₂ := mul_le_mul_of_nonneg_left (not_le.mp h).le hJ.le
      linarith only [h₂, hdJ, hd₀]
  have hlt (k : P.OuterFinalIndex) : outerExactDisk J (d / 6) (P.outerFinalCenter k) y < 1 := by
    rw [disk_eq]
    refine Real.smoothTransition.lt_one_of_lt_one ?_
    have h₁ := pow_le_pow_left₀ (by positivity) (hdist k) 2
    have h₂ : 1 < (J * dist y k.2.1) ^ 2 / (2 * (d / 6) ^ 2) := by
      rw [one_lt_div (by positivity)]
      refine lt_of_lt_of_le ?_ h₁
      have h₃ := pow_pos hd₀ 2
      rw [mul_pow, div_pow]
      linarith only [h₃]
    change 2 - (J * dist y k.2.1) ^ 2 / (2 * (d / 6) ^ 2) < 1
    linarith only [h₂]
  refine subset_tsupport _ (Function.mem_support.mpr ?_)
  change 1 - ∑ k, outerExactDisk J (d / 6) (P.outerFinalCenter k) y ≠ 0
  by_cases h : ∃ k, outerExactDisk J (d / 6) (P.outerFinalCenter k) y ≠ 0
  · obtain ⟨k, hk⟩ := h
    rw [Finset.sum_eq_single k (fun l _ hl ↦ ?_) fun h ↦ (h (Finset.mem_univ k)).elim]
    · exact (sub_pos.mpr (hlt k)).ne'
    · by_contra h
      exact hl (outerExactDisk_unique (by linarith only [hd]) hJ.le (P.outerFinal_disks hd).separated
        (subset_tsupport _ h) (subset_tsupport _ hk))
  · push Not at h
    simp only [h, Finset.sum_const_zero, sub_zero, ne_eq, one_ne_zero, not_false_eq_true]

/-- A direction outside of `𝒪` lies in the support of the cutoff of the disk about a packet. -/
theorem exists_outerFinal_disk (hd : 85 ≤ d) {y : UnitSphere} (hy : y ∉ outerSlowCenters P) :
    ∃ k, (y : Space) ∈ tsupport (outerExactPartition J (d / 6) P.outerFinalCenter (some k)) := by
  have hJ := zero_lt_one.trans_le P.radius_ge_one
  have hd₀ : 0 < d := by linarith only [hd]
  change ¬ ∀ i q, q ∈ P.packets i → d / 4 ≤ J * sphericalArc y q at hy
  push Not at hy
  obtain ⟨i, q, hq, h⟩ := hy
  refine ⟨⟨i, q, hq⟩, subset_tsupport _ (Function.mem_support.mpr ?_)⟩
  change outerExactDisk J (d / 6) q y ≠ 0
  rw [disk_eq]
  refine (Real.smoothTransition.pos_of_pos ?_).ne'
  have h₁ := (mul_le_mul_of_nonneg_left (dist_le_sphericalArc y q) hJ.le).trans h.le
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  have h₃ : (J * dist y q) ^ 2 / (2 * (d / 6) ^ 2) < 2 := by
    rw [div_lt_iff₀ (by positivity)]
    refine h₂.trans_lt ?_
    have h₃ := pow_pos hd₀ 2
    rw [div_pow, div_pow]
    linarith only [h₃]
  linarith only [h₃]

/-- Every direction is in the slow set or in one of the disks. -/
theorem outerFinal_cover (y : UnitSphere) : y ∈ outerExactSlowSet J (d / 6) P.outerFinalCenter ∨
    ∃ k, (y : Space) ∈ tsupport (outerExactPartition J (d / 6) P.outerFinalCenter (some k)) := by
  by_contra h
  push Not at h
  have h₁ := sum_outerExactPartition (Q := J) (R := d / 6) (c := P.outerFinalCenter) (y : Space)
  rw [Fintype.sum_option, image_eq_zero_of_notMem_tsupport h.1, zero_add,
    Finset.sum_eq_zero fun k _ ↦ image_eq_zero_of_notMem_tsupport (h.2 k)] at h₁
  exact zero_ne_one h₁

end InwardPacketData

/-- The disks satisfy the condition on the charts of the exact outgoing solutions: the function of the chart `k.1`
can be used on the disk of the packet `k`. -/
theorem SeedTaperHistory.outerFinal_disk_le {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
    (H : SeedTaperHistory hN hΛ aStar d r) (hd : 0 < d) (u : H.Index) (k : (H.packet u).OuterFinalIndex) :
    u.radius * ‖((H.packet u).outerFinalCenter k : Space) - (H.packet u).centers k.1‖ + 2 * (d / 6) ≤
      2 * u.packetScale :=
  H.outerChartRef_packet_disk u k.1 k.2.2 (by linarith only [(H.scales u).d_le, hd])

end NLW
