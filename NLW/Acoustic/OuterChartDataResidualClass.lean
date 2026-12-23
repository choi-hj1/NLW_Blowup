module

public import NLW.Acoustic.OuterChartDataNearResidual
public import NLW.Acoustic.OuterChartDataSeedApprox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The residual of the inward potential as a power of `ε` times a function of the class

Proposition 3.9. The interpolation on the charts about the packets and on the other charts is
combined. The pointwise bounds of the residual are assumed here.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff Topology

namespace NLW

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The charts away from the packets. -/
private abbrev Empties : Type := (u : H.Index) × H.family.EmptyChart u

private def packetChart (i : (u : H.Index) × Fin (H.packet u).count) : H.family.ChartIndex :=
  ⟨i.1, .inl i.2⟩

private def emptyChart (i : H.Empties) : H.family.ChartIndex := ⟨i.1, .inr i.2⟩

private def wideChart (i : H.Empties) : H.Index × UnitSphere := (i.1, i.2.1.1)

/-- The disk of a chart away from the packets with a radius larger by one. -/
private def wideDisk (i : H.Empties) : Set (ℝ × ℝ) := {y | frameChartPlanarNorm y < i.2.1.2 + 1}

private def packetWindow : SeedTaperWindow ((u : H.Index) × Fin (H.packet u).count) :=
  outerChartSubWindow H.family.atlas.toSeedTaperWindow H.packetChart
    (fun i ↦ H.family.atlas.disk (H.packetChart i)) (fun _ ↦ H.family.atlas.disk_open _)
      fun _ ↦ H.family.atlas.disk_convex _

private def emptyWindow : SeedTaperWindow H.Empties :=
  outerChartSubWindow H.family.atlas.toSeedTaperWindow H.emptyChart H.wideDisk
    (fun _ ↦ isOpen_lt SeedTaperPacketFamily.continuous_planarNorm continuous_const)
      fun _ ↦ SeedTaperPacketFamily.convex_planarDisk _

/-- On the slices `|x| < 2` the weight is at most `5`. -/
private theorem wt_le_five {K : Type*} {W : SeedTaperWindow K} (hhi : W.hi = 2)
    (hlo : ∀ k, W.lo k = -2) (k : K) (q : Lift) (hq : q ∈ W.dom k) : W.wt q ≤ 5 := by
  have h₁ : W.lo k < q.1.1 := hq.1.1.1
  rw [hlo] at h₁
  unfold SeedTaperWindow.wt
  rw [hhi]
  linarith only [h₁]

private theorem scaled_small {u : H.Index} {a C X : ℝ} (h : |X| ≤ C * u.eps ^ a) :
    |u.eps ^ 2 * X| ≤ C * u.eps ^ (a + 2) := by
  have he := u.eps_pos
  have h₁ : u.eps ^ (a + 2) = u.eps ^ 2 * u.eps ^ a := by
    rw [Real.rpow_add he, mul_comm, ← Real.rpow_natCast]
    norm_num
  rw [abs_mul, abs_of_pos (pow_pos he 2), h₁, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (pow_pos he 2).le

private theorem eps_mem (u : H.Index) : 0 < u.eps ∧ u.eps ≤ 1 := ⟨u.eps_pos, (H.scales u).eps_le_one⟩

/-- The scaled residual on the charts about the packets. -/
private theorem packet_class (hℓ : 0 < seedTaperEll N Λ aStar) {a : ℝ} {m : ℕ} (hm : (m : ℝ) < a)
    (h : H.OuterChartResidualBounds a) : SeedTaperClass H.packetWindow fun i q ↦
      (i.1.eps ^ (m + 2))⁻¹ * (i.1.eps ^ 2 * H.family.atlas.model H.outerChartLevel H.potential
        (H.packetChart i) (outerChartNearPoint i.1.eps q)) := by
  obtain ⟨C, hC⟩ := h.small
  have h₁ : SeedTaperClass H.packetWindow fun i q ↦ i.1.eps ^ 2 *
      H.family.atlas.model H.outerChartLevel H.potential (H.packetChart i)
        (outerChartNearPoint i.1.eps q) :=
    (H.outerChart_model_good hℓ h.low).1.outerChart_sub (j := H.packetChart) fun _ ↦ subset_rfl
  refine h₁.outerChart_div_pow (ε := fun i ↦ i.1.eps) (B := 5) (b := a + 2) (C := C)
    (fun i ↦ H.eps_mem i.1) ?_ (wt_le_five rfl fun _ ↦ rfl) ?_ fun i q hq ↦
      H.scaled_small (hC (H.packetChart i) q hq)
  · refine outerChartStarry_of_disk (fun _ ↦ rfl) rfl (R := fun i ↦ 5 * i.1.packetScale)
      (fun i ↦ ?_) fun _ ↦ rfl
    linarith only [(H.scales i.1).twenty_le]
  · push_cast
    linarith only [hm]

/-- The scaled residual of the slow part on the enlarged charts away from the packets. -/
private theorem empty_class (hℓ : 0 < seedTaperEll N Λ aStar) {a : ℝ} {m : ℕ} (hm : (m : ℝ) < a)
    (h : H.OuterChartResidualBounds a) : SeedTaperClass H.emptyWindow fun i q ↦
      (i.1.eps ^ (m + 2))⁻¹ * (i.1.eps ^ 2 * H.family.outerChartWide.model H.outerChartLevel
        H.outerChartSlowPotential (H.wideChart i) (outerChartNearPoint i.1.eps q)) := by
  obtain ⟨C, hC⟩ := h.slow_small
  have hsub (i : H.Empties) : H.wideDisk i ⊆ H.family.outerChartWide.disk (H.wideChart i) := by
    intro y hy
    have h₁ : frameChartPlanarNorm y < i.2.1.2 + 1 := hy
    have h₂ : i.2.1.2 ≤ i.1.packetScale := i.2.2.2.1
    change frameChartPlanarNorm y < 5 * i.1.packetScale
    linarith only [h₁, h₂, (H.scales i.1).twenty_le]
  have h₁ : SeedTaperClass H.emptyWindow fun i q ↦ i.1.eps ^ 2 *
      H.family.outerChartWide.model H.outerChartLevel H.outerChartSlowPotential (H.wideChart i)
        (outerChartNearPoint i.1.eps q) :=
    (H.outerChart_slow_model_good hℓ h.slow_low).1.outerChart_sub (j := H.wideChart)
      (hY := fun _ ↦ isOpen_lt SeedTaperPacketFamily.continuous_planarNorm continuous_const)
      (hc := fun _ ↦ SeedTaperPacketFamily.convex_planarDisk _) hsub
  refine h₁.outerChart_div_pow (ε := fun i ↦ i.1.eps) (B := 5) (b := a + 2) (C := C)
    (fun i ↦ H.eps_mem i.1) ?_ (wt_le_five rfl fun _ ↦ rfl) ?_ fun i q hq ↦
      H.scaled_small (hC (H.wideChart i) q ⟨⟨hq.1.1, hsub i hq.1.2⟩, hq.2⟩
        (H.outerChart_empty_far i.2 hq.1.2))
  · refine outerChartStarry_of_disk (fun _ ↦ rfl) rfl (R := fun i ↦ i.2.1.2 + 1)
      (fun i ↦ ?_) fun _ ↦ rfl
    linarith only [show 0 < i.2.1.2 from i.2.2.1]
  · push_cast
    linarith only [hm]

/-- Proposition 3.9, near `κ = 1`: the model residual of the inward potential of a history is `ε^m`
times a function of the class on the slices `|x| < 2`, for every `m < a`, if it is `O(ε^a)`
pointwise. The same pointwise bound is assumed for the slow part at distance at least `3 d₁` from
the packet centers, the velocities of both are at least `1/2`, and `L₀ > 0`. -/
theorem exists_outerChart_residual (hℓ : 0 < seedTaperEll N Λ aStar) {a : ℝ} {m : ℕ}
    (hm : (m : ℝ) < a) (h : H.OuterChartResidualBounds a) :
    ∃ E, H.family.atlas.Good E ∧ ∀ k, ∀ q ∈ H.family.atlas.dom k,
      H.family.atlas.model H.outerChartLevel H.potential k (outerChartNearPoint k.1.eps q) =
        k.1.eps ^ m * E k q := by
  let F : H.family.ChartIndex → Lift → ℝ := fun k q ↦ k.1.eps ^ 2 *
    H.family.atlas.model H.outerChartLevel H.potential k (outerChartNearPoint k.1.eps q)
  have hF : H.family.atlas.Good F := H.outerChart_model_good hℓ h.low
  have hr : SeedTaperReg H.family.atlas.toSeedTaperWindow fun k q ↦ (k.1.eps ^ (m + 2))⁻¹ * F k q :=
    ⟨fun k ↦ contDiffOn_const.mul (hF.reg.smooth k), fun k z hz t s ↦
      congrArg (_ * ·) (hF.reg.per₁ k z hz t s), fun k z hz s t ↦
        congrArg (_ * ·) (hF.reg.per₂ k z hz s t)⟩
  refine ⟨fun k q ↦ (k.1.eps ^ (m + 2))⁻¹ * F k q, ⟨?_,
    (H.family.atlas.global_const fun u ↦ (u.eps ^ (m + 2))⁻¹).mul hF.2⟩, fun k q _ ↦ ?_⟩
  · refine SeedTaperClass.outerChart_glue hr (H.packet_class hℓ hm h) (H.empty_class hℓ hm h) ?_
    rintro ⟨u, c | e⟩
    · exact Or.inl ⟨⟨u, c⟩, rfl, subset_rfl, fun _ _ ↦ rfl⟩
    · refine Or.inr ⟨⟨u, e⟩, rfl, fun y hy ↦ ?_, fun q hq ↦ ?_⟩
      · have h₁ : frameChartPlanarNorm y < e.1.2 := hy
        change frameChartPlanarNorm y < e.1.2 + 1
        linarith only [h₁]
      · have h₁ := H.outerChart_model_empty e (p := outerChartNearPoint u.eps q) hq.1.2
        exact congrArg (fun X ↦ (u.eps ^ (m + 2))⁻¹ * (u.eps ^ 2 * X)) h₁
  · have he := k.1.eps_pos.ne'
    change _ = k.1.eps ^ m * ((k.1.eps ^ (m + 2))⁻¹ * (k.1.eps ^ 2 * _))
    rw [pow_add]
    field_simp

/-- The hypothesis on the inward residual in `exists_exact_of_solves`, for traces with the inward
potential of a history which satisfies the pointwise bounds `O(ε^a)`, `a > m`. -/
theorem outerChart_inwardResidual (hℓ : 0 < seedTaperEll N Λ aStar) {a : ℝ} {m : ℕ}
    (hm : (m : ℝ) < a) (h : H.OuterChartResidualBounds a)
    {T : SeedTaperTraces H.family.atlas} (hin : T.inward = H.potential) :
    OuterChartInwardResidual T (seedTaperEll N Λ aStar) m := by
  obtain ⟨E, hE, he⟩ := H.exists_outerChart_residual hℓ hm h
  refine ⟨E, hE, fun k q hq ↦ ?_⟩
  rw [hin]
  exact he k q hq

end SeedTaperHistory

end NLW
