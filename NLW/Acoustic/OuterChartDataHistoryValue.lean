module

public import NLW.Acoustic.OuterChartDataHistoryHeat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The heat trace with derivatives in the charts

Section 3.3, Lemma 3.8 and (3.26). The metric term in the Laplacian of the first slow coefficient of
a history is small: the coefficient grows at most like `ε^(-1/64)`, and the square of the chart
radius is at most `25 ε J²`. So the Laplacian in the slow chart position is bounded with all
derivatives, uniformly over the charts and over the pairs of a small `ε` and an odd exponent.
-/

public section

noncomputable section

open Set Filter
open scoped BigOperators Topology ContDiff

namespace NLW

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- Constants which depend on the parameters only and are bounded by one. -/
private theorem unit_class {c : H.Index → ℝ} (hc : ∀ u, |c u| ≤ 1) :
    SeedTaperClass H.family.atlas.toSeedTaperWindow fun k _ ↦ c k.1 :=
  seedTaperClass_const (C := 1) fun k ↦ hc k.1

private theorem rpow_le {a : ℝ} (ha : 0 ≤ a) (u : H.Index) : |u.eps ^ a| ≤ 1 := by
  rw [abs_of_pos (Real.rpow_pos_of_pos u.eps_pos _)]
  exact Real.rpow_le_one u.eps_pos.le (H.scales u).eps_le_one ha

/-- The square root of `ε` times the radius of the sphere is larger than the chart radius. -/
private theorem packet_le_sqrt (u : H.Index) : u.packetScale ≤ √u.eps * u.radius := by
  have h₁ := (H.scales u).packet_sq_le
  have h₂ : 0 ≤ √u.eps * u.radius :=
    mul_nonneg (Real.sqrt_nonneg _) (H.scales u).radius_pos.le
  refine (sq_le_sq₀ (le_trans (by norm_num) (H.scales u).twenty_le) h₂).mp ?_
  rwa [mul_pow, Real.sq_sqrt u.eps_pos.le]

private def coord (v : Fin 2) : Lift →L[ℝ] ℝ :=
  let Y := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))
  if v = 0 then (ContinuousLinearMap.fst ℝ ℝ ℝ).comp Y else (ContinuousLinearMap.snd ℝ ℝ ℝ).comp Y

/-- The chart position divided by `ε^(1/2) J`. -/
private def scaledCoord (v : Fin 2) (k : H.family.ChartIndex) (q : Lift) : ℝ :=
  (√k.1.eps * k.1.radius)⁻¹ * coord v q

private theorem scaledCoord_class (v : Fin 2) :
    SeedTaperClass H.family.atlas.toSeedTaperWindow (H.scaledCoord v) := by
  have hpos (u : H.Index) : 0 < √u.eps * u.radius :=
    mul_pos (Real.sqrt_pos.mpr u.eps_pos) (H.scales u).radius_pos
  have hone (u : H.Index) : 1 ≤ √u.eps * u.radius :=
    (le_trans (by norm_num) (H.scales u).twenty_le).trans (H.packet_le_sqrt u)
  refine seedTaperClass_linear (coord v) (fun w ↦ ?_) (C := 1) (D := 5) (fun k ↦ ?_)
    fun k q hq ↦ ?_
  · unfold coord
    split_ifs <;> rfl
  · rw [abs_of_pos (inv_pos.mpr (hpos k.1))]
    exact inv_le_one_of_one_le₀ (hone k.1)
  · have h₁ : q.1.2.1 ^ 2 + q.1.2.2 ^ 2 ≤ (5 * k.1.packetScale) ^ 2 := by
      have h₂ : frameChartPlanarNorm q.1.2 < H.family.chartRadius k := hq.1.2
      have h₃ := H.family.chartRadius_le k
      rw [← frameChart_pair_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (h₂.le.trans h₃) 2
    have h₂ : coord v q ^ 2 ≤ q.1.2.1 ^ 2 + q.1.2.2 ^ 2 := by
      unfold coord
      split_ifs
      · change q.1.2.1 ^ 2 ≤ _
        linarith only [sq_nonneg q.1.2.2]
      · change q.1.2.2 ^ 2 ≤ _
        linarith only [sq_nonneg q.1.2.1]
    have h₃ : 0 < k.1.packetScale := lt_of_lt_of_le (by norm_num) (H.scales k.1).twenty_le
    have h₄ : |coord v q| ≤ 5 * k.1.packetScale :=
      abs_le_of_sq_le_sq (h₂.trans h₁) (by positivity)
    rw [abs_mul, abs_of_pos (inv_pos.mpr (hpos k.1)), inv_mul_le_iff₀ (hpos k.1)]
    linarith only [h₄, H.packet_le_sqrt k.1]

/-- The first slow coefficient times a small power of `ε`. -/
private def slowUnit (k : H.family.ChartIndex) (q : Lift) : ℝ :=
  k.1.eps ^ (1 / 64 : ℝ) * H.slowPart 0 k q

/-- The metric term of the first slow coefficient, as a function of the class. -/
private def metricTerm (k : H.family.ChartIndex) (q : Lift) : ℝ :=
  k.1.eps ^ (63 / 64 : ℝ) *
      (H.scaledCoord 0 k q * H.scaledCoord 0 k q *
          seedTaperDir (outerChartSlowDir 0) (seedTaperDir (outerChartSlowDir 0) H.slowUnit) k q +
        H.scaledCoord 0 k q * H.scaledCoord 1 k q *
          (seedTaperDir (outerChartSlowDir 0) (seedTaperDir (outerChartSlowDir 1) H.slowUnit) k q +
            seedTaperDir (outerChartSlowDir 1) (seedTaperDir (outerChartSlowDir 0) H.slowUnit) k q) +
        H.scaledCoord 1 k q * H.scaledCoord 1 k q *
          seedTaperDir (outerChartSlowDir 1) (seedTaperDir (outerChartSlowDir 1) H.slowUnit) k q) +
    2 * (k.1.eps ^ (31 / 64 : ℝ) * k.1.radius⁻¹) *
      (H.scaledCoord 0 k q * seedTaperDir (outerChartSlowDir 0) H.slowUnit k q +
        H.scaledCoord 1 k q * seedTaperDir (outerChartSlowDir 1) H.slowUnit k q)

private theorem metricTerm_class :
    SeedTaperClass H.family.atlas.toSeedTaperWindow H.metricTerm := by
  have hU : SeedTaperClass H.family.atlas.toSeedTaperWindow H.slowUnit := H.slowPart_zero_good.1
  have hc := H.scaledCoord_class
  have h₁ := H.unit_class (H.rpow_le (a := 63 / 64) (by norm_num))
  have h₂ : SeedTaperClass H.family.atlas.toSeedTaperWindow
      fun (k : H.family.ChartIndex) (_ : Lift) ↦ 2 * (k.1.eps ^ (31 / 64 : ℝ) * k.1.radius⁻¹) := by
    refine seedTaperClass_const (C := 2) fun k ↦ ?_
    have hJ : 1 ≤ k.1.radius := (H.packet k.1).radius_ge_one
    have h₃ : |k.1.radius⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hJ))]
      exact inv_le_one_of_one_le₀ hJ
    have h₄ := H.rpow_le (a := 31 / 64) (by norm_num) k.1
    rw [abs_mul, abs_mul, abs_two]
    have h₅ := mul_le_mul h₄ h₃ (abs_nonneg _) zero_le_one
    linarith only [h₅]
  exact (h₁.mul (((((hc 0).mul (hc 0)).mul ((hU.dir _).dir _)).add (((hc 0).mul (hc 1)).mul
    (((hU.dir _).dir _).add ((hU.dir _).dir _)))).add (((hc 1).mul (hc 1)).mul
      ((hU.dir _).dir _)))).add (h₂.mul (((hc 0).mul (hU.dir _)).add ((hc 1).mul (hU.dir _))))

private theorem slowUnit_dir (e : Lift) {k : H.family.ChartIndex} {q : Lift}
    (hq : q ∈ H.family.atlas.dom k) : seedTaperDir e H.slowUnit k q =
      k.1.eps ^ (1 / 64 : ℝ) * seedTaperDir e (H.slowPart 0) k q :=
  seedTaperDir_const_mul (H.slowPart_reg (Nat.zero_le r)) (fun k ↦ k.1.eps ^ (1 / 64 : ℝ)) e hq

private theorem slowUnit_dir_dir (e e' : Lift) {k : H.family.ChartIndex} {q : Lift}
    (hq : q ∈ H.family.atlas.dom k) : seedTaperDir e (seedTaperDir e' H.slowUnit) k q =
      k.1.eps ^ (1 / 64 : ℝ) * seedTaperDir e (seedTaperDir e' (H.slowPart 0)) k q := by
  have h₁ := seedTaperDir_congr (W := H.family.atlas.toSeedTaperWindow)
    (fun k q hq ↦ H.slowUnit_dir e' (k := k) hq) e k hq
  exact h₁.trans (seedTaperDir_const_mul ((H.slowPart_reg (Nat.zero_le r)).dir e')
    (fun k ↦ k.1.eps ^ (1 / 64 : ℝ)) e hq)

/-- The metric term in `outerChart_laplacian_slowPart` is a function of the class. -/
private theorem metricTerm_eq (k : H.family.ChartIndex) {y : ℝ × ℝ}
    (hy : y ∈ H.family.atlas.disk k) : (k.1.radius ^ 2)⁻¹ *
      outerChartPlaneRest (fun y ↦ H.slowPart 0 k ((0, y), 0)) y = H.metricTerm k ((0, y), 0) := by
  have hr := H.slowPart_reg (Nat.zero_le r)
  have h₀ := H.outerChart_zero_mem
  have hq : (((0, y), 0) : Lift) ∈ H.family.atlas.dom k := ⟨⟨h₀ k, hy⟩, mem_univ _⟩
  have he := k.1.eps_pos
  have hJ := (H.scales k.1).radius_pos
  have hs := Real.sqrt_pos.mpr he
  have h₁ : k.1.eps ^ (63 / 64 : ℝ) * k.1.eps ^ (1 / 64 : ℝ) = √k.1.eps * √k.1.eps := by
    rw [← Real.rpow_add he, Real.mul_self_sqrt he.le]
    norm_num
  have h₂ : k.1.eps ^ (31 / 64 : ℝ) * k.1.eps ^ (1 / 64 : ℝ) = √k.1.eps := by
    rw [← Real.rpow_add he, Real.sqrt_eq_rpow]
    norm_num
  have hc₀ : H.scaledCoord 0 k ((0, y), 0) = (√k.1.eps * k.1.radius)⁻¹ * y.1 := rfl
  have hc₁ : H.scaledCoord 1 k ((0, y), 0) = (√k.1.eps * k.1.radius)⁻¹ * y.2 := rfl
  unfold outerChartPlaneRest metricTerm
  rw [outerChartHess_slice hr h₀ hy, outerChartHess_slice hr h₀ hy, outerChartHess_slice hr h₀ hy,
    outerChartHess_slice hr h₀ hy, outerChart_fderiv_slice hr h₀ hy,
    outerChart_fderiv_slice hr h₀ hy, H.slowUnit_dir_dir _ _ hq, H.slowUnit_dir_dir _ _ hq,
    H.slowUnit_dir_dir _ _ hq, H.slowUnit_dir_dir _ _ hq, H.slowUnit_dir _ hq,
    H.slowUnit_dir _ hq, hc₀, hc₁]
  generalize seedTaperDir (outerChartSlowDir 0) (seedTaperDir (outerChartSlowDir 0)
    (H.slowPart 0)) k ((0, y), 0) = a
  generalize seedTaperDir (outerChartSlowDir 0) (seedTaperDir (outerChartSlowDir 1)
    (H.slowPart 0)) k ((0, y), 0) = b
  generalize seedTaperDir (outerChartSlowDir 1) (seedTaperDir (outerChartSlowDir 0)
    (H.slowPart 0)) k ((0, y), 0) = c
  generalize seedTaperDir (outerChartSlowDir 1) (seedTaperDir (outerChartSlowDir 1)
    (H.slowPart 0)) k ((0, y), 0) = e
  generalize seedTaperDir (outerChartSlowDir 0) (H.slowPart 0) k ((0, y), 0) = f
  generalize seedTaperDir (outerChartSlowDir 1) (H.slowPart 0) k ((0, y), 0) = g
  have h₃ : (k.1.radius ^ 2)⁻¹ = (√k.1.eps * √k.1.eps) *
      ((√k.1.eps * k.1.radius)⁻¹ * (√k.1.eps * k.1.radius)⁻¹) := by
    field_simp
  have h₄ : (k.1.radius ^ 2)⁻¹ = √k.1.eps * k.1.radius⁻¹ * (√k.1.eps * k.1.radius)⁻¹ := by
    field_simp
  linear_combination (y.1 ^ 2 * a + y.1 * y.2 * (b + c) + y.2 ^ 2 * e) * h₃ +
    2 * (y.1 * f + y.2 * g) * h₄ - ((√k.1.eps * k.1.radius)⁻¹ * (√k.1.eps * k.1.radius)⁻¹) *
      (y.1 ^ 2 * a + y.1 * y.2 * (b + c) + y.2 ^ 2 * e) * h₁ -
        2 * k.1.radius⁻¹ * (√k.1.eps * k.1.radius)⁻¹ * (y.1 * f + y.2 * g) * h₂

/-- (3.26) with derivatives, on all charts of the packet atlas: the Laplacian in the slow chart
position of the first slow coefficient at `κ = 1` is the trace of a function of the class. -/
theorem exists_outerChart_laplacian_slowPart :
    ∃ E, SeedTaperClass H.family.atlas.toSeedTaperWindow E ∧ ∀ k, ∀ y ∈ H.family.atlas.disk k,
      outerChartSlowLaplacian (fun y ↦ H.slowPart 0 k ((0, y), 0)) y = E k ((0, y), 0) := by
  have h₁ : SeedTaperClass H.family.atlas.toSeedTaperWindow
      fun (_ : H.family.ChartIndex) (_ : Lift) ↦ (4 : ℝ) :=
    seedTaperClass_const (C := 4) fun _ ↦ by norm_num
  refine ⟨_, (h₁.mul (H.slowRate_zero_good.1.sub H.outerChartSource_class)).add
    H.metricTerm_class, fun k y hy ↦ ?_⟩
  rw [H.outerChart_laplacian_slowPart k hy, H.metricTerm_eq k hy]

end SeedTaperHistory

end NLW
