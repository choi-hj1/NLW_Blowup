module

public import NLW.Radial.WavePacketActualSphere

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The chart of the sphere at unit scale

Lemma 5.5, step 4 of the proof. The direction over the transverse coordinates `z` of a chart on the
sphere of radius `R` is a fixed smooth function of `z / R` followed by an isometry, and so is the
half density. Hence a function of the direction, cut off to `|z| ≤ 3 R / 4`, has derivatives bounded
uniformly in the chart and in `R ≥ 1`.
-/

public section

open Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The upper hemisphere of the unit sphere as a graph over the unit disk. -/
@[expose] noncomputable def wavePacketGraph (ζ : EuclideanSpace ℝ (Fin 2)) : Space :=
  !₂[ζ 0, ζ 1, Real.sqrt (1 - ‖ζ‖ ^ 2)]

private noncomputable def bump : ContDiffBump (0 : Plane) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

/-- A smooth function on the plane with support in the disk of radius `3 / 4`, equal to one on
the disk of radius `1 / 2`. -/
noncomputable def wavePacketDiskCutoff (ζ : EuclideanSpace ℝ (Fin 2)) : ℝ := bump ζ

theorem contDiff_wavePacketDiskCutoff : ContDiff ℝ ∞ wavePacketDiskCutoff := bump.contDiff

theorem wavePacketDiskCutoff_eq_one {ζ : Plane} (h : ‖ζ‖ ≤ 1 / 2) : wavePacketDiskCutoff ζ = 1 :=
  bump.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h)

theorem norm_wavePacketDiskCutoff_le (ζ : Plane) : ‖wavePacketDiskCutoff ζ‖ ≤ 1 := by
  rw [wavePacketDiskCutoff, Real.norm_of_nonneg bump.nonneg]
  exact bump.le_one

theorem hasCompactSupport_wavePacketDiskCutoff : HasCompactSupport wavePacketDiskCutoff :=
  bump.hasCompactSupport

theorem norm_lt_one_of_mem_tsupport {ζ : Plane} (h : ζ ∈ tsupport wavePacketDiskCutoff) :
    ‖ζ‖ < 1 := by
  have h₁ : ζ ∈ Metric.closedBall (0 : Plane) (3 / 4) := by
    have := bump.tsupport_eq
    exact this ▸ h
  exact (mem_closedBall_zero_iff.1 h₁).trans_lt (by norm_num)

private theorem radicand_pos {ζ : Plane} (h : ‖ζ‖ < 1) : 0 < 1 - ‖ζ‖ ^ 2 := by
  have := pow_lt_one₀ (norm_nonneg ζ) h two_ne_zero
  linarith only [this]

theorem contDiffAt_wavePacketGraph {ζ : Plane} (h : ‖ζ‖ < 1) :
    ContDiffAt ℝ ∞ wavePacketGraph ζ := by
  have h₂ : ContDiffAt ℝ ∞ (fun ζ : Plane => Real.sqrt (1 - ‖ζ‖ ^ 2)) ζ :=
    (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt (radicand_pos h).ne'
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i
  · exact (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.contDiffAt
  · exact (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.contDiffAt
  · exact h₂

/-- The direction of a chart is the graph at unit scale followed by the frame. -/
theorem wavePacketDirection_eq_graph {p : UnitSphere} {R : ℝ} (hR : 0 < R) (y : Space) :
    wavePacketDirection p R y =
      (sphereFrame p).symm (wavePacketGraph (R⁻¹ • wavePacketAngular y)) := by
  rw [wavePacketDirection, frameChart, ← map_smul]
  refine congrArg _ ?_
  have h : Real.sqrt (1 - ‖R⁻¹ • wavePacketAngular y‖ ^ 2) =
      R⁻¹ * Real.sqrt (R ^ 2 - ‖wavePacketAngular y‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le),
      show 1 - (R⁻¹ * ‖wavePacketAngular y‖) ^ 2 =
        R⁻¹ ^ 2 * (R ^ 2 - ‖wavePacketAngular y‖ ^ 2) by field_simp,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.2 hR.le)]
  ext i
  fin_cases i
  · rfl
  · rfl
  · change R⁻¹ * projectionChartHeight R !₂[y 1, y 2] = Real.sqrt _
    rw [h, projectionChartHeight, ← wavePacketAngular_eq]

/-- The half density of a chart at unit scale. -/
theorem wavePacketHalfDensity_eq_scale {R : ℝ} (hR : 0 < R) (y : Space) :
    wavePacketHalfDensity R y = (chartInvHalfDensity 1 (R⁻¹ • wavePacketAngular y))⁻¹ := by
  rw [wavePacketHalfDensity, chartInvHalfDensity, chartInvHalfDensity, chartHeightFactor,
    chartHeightFactor, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), mul_pow, one_pow,
    inv_one, one_mul, inv_pow]

/-- A compactly supported smooth function has bounded derivatives, uniformly over contractions
of the variable and bounded linear maps of the values. -/
theorem exists_wavePacket_comp_jets {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {H : V → F} (hH : ContDiff ℝ ∞ H)
    (hHc : HasCompactSupport H) (n : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
      {P : Space →L[ℝ] V}, ‖P‖ ≤ 1 → ∀ i ≤ n, ∀ y : Space,
        ‖iteratedFDeriv ℝ i (fun y : Space => L (H (P y))) y‖ ≤ ‖L‖ * B := by
  have hex (i : ℕ) : ∃ B : ℝ, ∀ ζ, ‖iteratedFDeriv ℝ i H ζ‖ ≤ B :=
    (hHc.iteratedFDeriv i).exists_bound_of_continuous
      (hH.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  choose B hB using hex
  refine ⟨∑ i ∈ Finset.range (n + 1), |B i|, Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  intro G _ _ L P hP i hi y
  have h₁ : ‖iteratedFDeriv ℝ i (H ∘ P) y‖ ≤ |B i| := by
    rw [P.iteratedFDeriv_comp_right hH y (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hP)).trans
      ((hB i _).trans (le_abs_self _))
  have h₂ := L.norm_iteratedFDeriv_comp_left ((hH.comp P.contDiff).contDiffAt (x := y)) (n := i)
    (by exact_mod_cast le_top)
  refine h₂.trans (mul_le_mul_of_nonneg_left (h₁.trans ?_) (norm_nonneg _))
  exact Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

theorem norm_inv_smul_wavePacketAngular_le {R : ℝ} (hR : 1 ≤ R) :
    ‖(R⁻¹ • wavePacketAngular : Space →L[ℝ] Plane)‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (zero_le_one.trans hR))]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hR)).trans
    norm_wavePacketAngular_le

/-- The bounds for functions of the scaled angular coordinates. -/
theorem exists_wavePacket_scaled_jets {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Plane → F} (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) (n : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
      {R : ℝ}, 1 ≤ R → ∀ i ≤ n, ∀ y : Space,
        ‖iteratedFDeriv ℝ i (fun y : Space => L (H (R⁻¹ • wavePacketAngular y))) y‖ ≤ ‖L‖ * B := by
  obtain ⟨B, hB, hb⟩ := exists_wavePacket_comp_jets hH hHc n
  refine ⟨B, hB, ?_⟩
  intro G _ _ L R hR i hi y
  exact hb L (norm_inv_smul_wavePacketAngular_le hR) i hi y

/-- Smoothness of a cut-off function on the disk. -/
theorem contDiff_wavePacketDiskCutoff_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Plane → F} (hH : ∀ ζ : Plane, ‖ζ‖ < 1 → ContDiffAt ℝ ∞ H ζ) :
    ContDiff ℝ ∞ fun ζ => wavePacketDiskCutoff ζ • H ζ := by
  rw [contDiff_iff_contDiffAt]
  intro ζ
  by_cases h : ζ ∈ tsupport wavePacketDiskCutoff
  · exact contDiff_wavePacketDiskCutoff.contDiffAt.smul (hH ζ (norm_lt_one_of_mem_tsupport h))
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h] with w hw
    rw [image_eq_zero_of_notMem_tsupport hw, zero_smul]

end NLW
