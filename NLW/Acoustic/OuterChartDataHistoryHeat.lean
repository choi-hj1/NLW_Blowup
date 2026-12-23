module

public import NLW.Acoustic.OuterChartDataHistoryOne
public import NLW.Acoustic.OuterChartDataSphereLaplace
import NLW.Angular.FirstHeatSolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The Laplacian of the first slow coefficient at `κ = 1`

Section 3.3, Lemma 3.8 and (3.26), and Section 3.4, (3.29). The first slow coefficient of a history
solves the heat equation on the sphere with the source of the leading interaction. At `κ = 1` its
Laplacian in the slow chart position is written with its radial derivative, the source and the
metric term of the chart. The source belongs to the class.
-/

public section

noncomputable section

open Set Filter
open scoped BigOperators Topology ContDiff

namespace NLW

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

/-- The slow unit directions in the layer coordinates. -/
@[expose] def outerChartSlowDir (v : Fin 2) : Lift := ((0, outerChartUnit v), 0)

/-- The Laplacian in the slow chart position of a family in the layer coordinates. -/
@[expose] def outerChartLap {K : Type*} (F : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  seedTaperDir (outerChartSlowDir 0) (seedTaperDir (outerChartSlowDir 0) F) k q +
    seedTaperDir (outerChartSlowDir 1) (seedTaperDir (outerChartSlowDir 1) F) k q

private def slice : ℝ × ℝ →L[ℝ] Lift :=
  (ContinuousLinearMap.inl ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))

section Slice

variable {K : Type*} {W : SeedTaperWindow K} {F : K → Lift → ℝ} (hF : SeedTaperReg W F)
  (h₀ : ∀ k, (0 : ℝ) ∈ Ioo (W.lo k) W.hi)
include hF h₀

omit hF in
private theorem slice_mem {k : K} {y : ℝ × ℝ} (hy : y ∈ W.disk k) :
    (((0, y), 0) : Lift) ∈ W.dom k := ⟨⟨h₀ k, hy⟩, mem_univ _⟩

theorem outerChart_fderiv_slice {k : K} {y : ℝ × ℝ} (hy : y ∈ W.disk k) (v : Fin 2) :
    fderiv ℝ (fun y ↦ F k ((0, y), 0)) y (outerChartUnit v) =
      seedTaperDir (outerChartSlowDir v) F k ((0, y), 0) := by
  have h₁ := ((hF.differentiableAt (slice_mem h₀ hy)).hasFDerivAt.comp y
    (f := slice) slice.hasFDerivAt).fderiv
  exact DFunLike.congr_fun h₁ (outerChartUnit v)

/-- The second derivatives in the slow position on the slice `κ = 1`. -/
theorem outerChartHess_slice {k : K} {y : ℝ × ℝ} (hy : y ∈ W.disk k) (u v : Fin 2) :
    outerChartHess (fun y ↦ F k ((0, y), 0)) u v y =
      seedTaperDir (outerChartSlowDir u) (seedTaperDir (outerChartSlowDir v) F) k ((0, y), 0) := by
  have h₁ : (fun y ↦ fderiv ℝ (fun y ↦ F k ((0, y), 0)) y (outerChartUnit v)) =ᶠ[𝓝 y]
      fun y ↦ seedTaperDir (outerChartSlowDir v) F k ((0, y), 0) := by
    filter_upwards [(W.disk_open k).mem_nhds hy] with z hz
    exact outerChart_fderiv_slice hF h₀ hz v
  unfold outerChartHess
  rw [h₁.fderiv_eq]
  exact outerChart_fderiv_slice (hF.dir _) h₀ hy u

theorem outerChart_slice_contDiffAt {k : K} {y : ℝ × ℝ} (hy : y ∈ W.disk k) :
    ContDiffAt ℝ ∞ (fun y ↦ F k ((0, y), 0)) y :=
  ContDiffAt.comp (g := F k) (f := slice) y (hF.contDiffAt (slice_mem h₀ hy))
    slice.contDiff.contDiffAt

/-- The Laplacian in the slow position on the slice `κ = 1`. -/
theorem outerChartSlowLaplacian_slice {k : K} {y : ℝ × ℝ} (hy : y ∈ W.disk k) :
    outerChartSlowLaplacian (fun y ↦ F k ((0, y), 0)) y = outerChartLap F k ((0, y), 0) := by
  rw [outerChartSlowLaplacian_eq_hess (outerChart_slice_contDiffAt hF h₀ hy),
    outerChartHess_slice hF h₀ hy, outerChartHess_slice hF h₀ hy]
  rfl

end Slice

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

theorem outerChart_zero_mem (k : H.family.ChartIndex) :
    (0 : ℝ) ∈ Ioo (H.family.atlas.lo k) H.family.atlas.hi :=
  ⟨by change (-2 : ℝ) < 0; norm_num, by change (0 : ℝ) < 2; norm_num⟩

private theorem packet_one_le (u : H.Index) : 1 ≤ u.packetScale :=
  le_trans (by norm_num) (H.scales u).twenty_le

/-- The source of the first heat equation at `κ = 1` in the charts. -/
@[expose] def outerChartSource (k : H.family.ChartIndex) (q : Lift) : ℝ :=
  globalFirstHeatSource N Λ (H.packet k.1).centers (H.packet k.1).envelope
    (H.packet k.1).radius_ge_one (le_trans (by norm_num) (H.scales k.1).twenty_le) 1
      (H.family.atlas.point k q.1.2 : Space)

theorem outerChartSource_class :
    SeedTaperClass H.family.atlas.toSeedTaperWindow H.outerChartSource := by
  obtain ⟨B, hB, henv⟩ := H.envelope_bound
  obtain ⟨A, hA, hbound⟩ := exists_globalFirstHeatSource_derivative_bounds
    (Nat.one_le_of_lt hN) (zero_lt_four.trans_le hΛ) B hB
  have hsm (u : H.Index) := contDiff_globalFirstHeatSource (N := N) (Λ := Λ)
    (p := (H.packet u).centers) (H.packet u).envelope_smooth (H.packet u).radius_ge_one
      (H.packet_one_le u)
  refine H.family.slow_class H.family_wide (a := fun k ↦ k.1.start) (fun k ↦ ?_)
    (G := fun k z ↦ globalFirstHeatSource N Λ (H.packet k.1).centers (H.packet k.1).envelope
      (H.packet k.1).radius_ge_one (H.packet_one_le k.1) 1 z.2)
    (fun k ↦ ((hsm k.1).comp (contDiff_const.prodMk contDiff_snd)).contDiffOn)
    (W := fun n ↦ A n 0 0) (fun n ↦ hA n 0 0) fun n k m w hw t ht y ↦ ?_
  · have h₁ := (H.scales k.1).start_le
    have h₂ := k.1.eps_pos
    change k.1.start ≤ 1 - 2 * k.1.eps
    linarith only [h₁, h₂]
  · rcases m with - | m
    · have h₁ := hbound (H.packet k.1).geometry (H.packet k.1).radius_ge_one (H.packet_one_le k.1)
        (H.packet k.1).envelope_smooth (fun i m y ↦ henv k.1 i m y) 0 le_rfl 1 zero_le_one
          n 0 0 0 le_rfl w (by omega) y
      simp only [iteratedDerivWithin_zero, pow_zero, inv_one, mul_one] at h₁ ⊢
      exact h₁
    · have h₁ : (fun x : UnitSphere ↦ iteratedDerivWithin (m + 1) (fun _ : ℝ ↦
          globalFirstHeatSource N Λ (H.packet k.1).centers (H.packet k.1).envelope
            (H.packet k.1).radius_ge_one (H.packet_one_le k.1) 1 (x : Space))
              (Ici k.1.start) t) = fun _ ↦ 0 * 0 := by
        funext x
        rw [iteratedDerivWithin_const, ite_eq_right (Nat.succ_ne_zero m), mul_zero]
      rw [h₁, scaledSphereWord_const_mul]
      beta_reduce
      rw [zero_mul, abs_zero]
      exact hA n 0 0

/-- The first slow coefficient at `κ = 1` in the charts. -/
private theorem slowPart_one (k : H.family.ChartIndex) (y : ℝ × ℝ) :
    H.slowPart 0 k ((0, y), 0) = (H.heat k.1).value (1, (H.family.atlas.point k y : Space)) := by
  unfold slowPart
  rw [H.slow_zero k.1 r le_rfl, mul_zero, add_zero]

/-- The heat equation at `κ = 1`: `J⁻²` times the Laplacian on the unit sphere of the first slow
coefficient is four times its radial derivative minus the source. -/
private theorem heat_one (k : H.family.ChartIndex) (y : ℝ × ℝ) :
    (k.1.radius ^ 2)⁻¹ * sphereLaplacian (fun v : UnitSphere ↦ (H.heat k.1).value (1, (v : Space)))
      (H.family.atlas.point k y) =
        4 * (H.slowRate 0 k ((0, y), 0) - H.outerChartSource k ((0, y), 0)) := by
  have ha : k.1.start ≤ 1 := (H.start_mem k.1).2.le
  have h₁ := H.first_heat k.1 (H.packet_one_le k.1) ⟨1, ha⟩ (H.family.atlas.point k y)
  have h₂ := h₁.derivWithin (uniqueDiffOn_Ici k.1.start 1 ha)
  have h₃ : H.slowRate 0 k ((0, y), 0) = derivWithin (fun s ↦ (H.heat k.1).value
      (s, (H.family.atlas.point k y : Space))) (Ici k.1.start) 1 := by
    unfold slowRate
    rw [H.slow_zero k.1 r le_rfl, mul_zero, add_zero]
  have hJ := (H.scales k.1).radius_pos.ne'
  rw [h₃, h₂]
  change _ = 4 * (H.outerChartSource k ((0, y), 0) + (1 / (2 * k.1.radius)) ^ 2 *
    sphereLaplacian (fun v : UnitSphere ↦ (H.heat k.1).value (1, (v : Space)))
      (H.family.atlas.point k y) - H.outerChartSource k ((0, y), 0))
  field_simp
  ring

/-- (3.26): the Laplacian in the slow chart position of the first slow coefficient at `κ = 1`. The
last term is the metric term of the chart. -/
theorem outerChart_laplacian_slowPart (k : H.family.ChartIndex) {y : ℝ × ℝ}
    (hy : y ∈ H.family.atlas.disk k) :
    outerChartSlowLaplacian (fun y ↦ H.slowPart 0 k ((0, y), 0)) y =
      4 * (H.slowRate 0 k ((0, y), 0) - H.outerChartSource k ((0, y), 0)) +
        (k.1.radius ^ 2)⁻¹ * outerChartPlaneRest (fun y ↦ H.slowPart 0 k ((0, y), 0)) y := by
  have ha : k.1.start ≤ 1 := (H.start_mem k.1).2.le
  have hu : ContDiff ℝ ∞ fun x : Space ↦ (H.heat k.1).value (1, x) :=
    (H.heat k.1).smooth.comp_contDiff (contDiff_const.prodMk contDiff_id)
      fun x ↦ ⟨ha, mem_univ _⟩
  have h₁ := SeedTaperAtlas.outerChart_slowLaplacian_point (A := H.family.atlas) hu hy
  have h₂ : (fun y ↦ H.slowPart 0 k ((0, y), 0)) = fun y ↦
      (H.heat k.1).value (1, (H.family.atlas.point k y : Space)) :=
    funext (H.slowPart_one k)
  rw [h₂]
  refine h₁.trans ?_
  change (k.1.radius ^ 2)⁻¹ * _ = _
  rw [mul_add, H.heat_one]

end SeedTaperHistory

end NLW
