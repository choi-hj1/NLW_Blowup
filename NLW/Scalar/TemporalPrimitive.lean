module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Square-integrable temporal primitives on bounded intervals -/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem volume_real_restrict_Ioc {a b : ℝ} (hab : a ≤ b) :
    (volume.restrict (Ioc a b)).real univ = b - a := by
  rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- The norm of a Bochner primitive at time `t` is bounded by the square root of the
elapsed time times the input's `L²` norm on the cell. -/
theorem norm_intervalIntegral_le_sqrt_mul_lpNorm {h : ℝ → E} {a b t : ℝ}
    (hh : MemLp h 2 (volume.restrict (Ioc a b))) (hat : a ≤ t) (htb : t ≤ b) :
    ‖∫ x in a..t, h x‖ ≤ Real.sqrt (t - a) * lpNorm h 2 (volume.restrict (Ioc a b)) := by
  let μ := volume.restrict (Ioc a t)
  have hsub : Ioc a t ⊆ Ioc a b := fun _ hx ↦ ⟨hx.1, hx.2.trans htb⟩
  have hμ : μ ≤ volume.restrict (Ioc a b) := Measure.restrict_mono hsub le_rfl
  have hlocal : MemLp h 2 μ := hh.mono_measure hμ
  have hsize : μ univ ≠ ⊤ := measure_ne_top μ univ
  have hcompare :
      eLpNorm h 1 μ ≤ eLpNorm h 2 μ * μ univ ^ (1 / (2 : ℝ)) := by
    convert eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
      (by norm_num) hlocal.aestronglyMeasurable
    norm_num
  have hcompare_real : lpNorm h 1 μ ≤ lpNorm h 2 μ * Real.sqrt (t - a) := by
    have hfinite : eLpNorm h 2 μ * μ univ ^ (1 / (2 : ℝ)) ≠ ⊤ :=
      ENNReal.mul_ne_top hlocal.eLpNorm_ne_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hsize).ne
    have hreal := ENNReal.toReal_mono hfinite hcompare
    rw [toReal_eLpNorm, ENNReal.toReal_mul, toReal_eLpNorm, ← ENNReal.toReal_rpow,
      ← Real.sqrt_eq_rpow] at hreal
    change lpNorm h 1 μ ≤ lpNorm h 2 μ * Real.sqrt (μ.real univ) at hreal
    rwa [volume_real_restrict_Ioc hat] at hreal
  calc
    ‖∫ x in a..t, h x‖ ≤ lpNorm h 1 μ := by
      rw [intervalIntegral.integral_of_le hat,
        lpNorm_one_eq_integral_norm hlocal.aestronglyMeasurable]
      exact MeasureTheory.norm_integral_le_integral_norm h
    _ ≤ lpNorm h 2 μ * Real.sqrt (t - a) := hcompare_real
    _ ≤ Real.sqrt (t - a) * lpNorm h 2 (volume.restrict (Ioc a b)) := by
      rw [mul_comm (Real.sqrt (t - a))]
      exact mul_le_mul_of_nonneg_right
        (ENNReal.toReal_mono hh.eLpNorm_ne_top (eLpNorm_mono_measure h hμ))
        (Real.sqrt_nonneg _)

/-- The Bochner primitive based at the left endpoint is square-integrable on the cell, and its
`L²` norm is at most the cell length times the input's `L²` norm. -/
theorem memLp_intervalIntegral_and_lpNorm_le {h : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hh : MemLp h 2 (volume.restrict (Ioc a b))) :
    MemLp (fun t ↦ ∫ x in a..t, h x) 2 (volume.restrict (Ioc a b)) ∧
      lpNorm (fun t ↦ ∫ x in a..t, h x) 2 (volume.restrict (Ioc a b)) ≤
        (b - a) * lpNorm h 2 (volume.restrict (Ioc a b)) := by
  let μ := volume.restrict (Ioc a b)
  let P (t : ℝ) := ∫ x in a..t, h x
  let C := Real.sqrt (b - a) * lpNorm h 2 μ
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) lpNorm_nonneg
  have hi : IntervalIntegrable h volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 (hh.integrable (by norm_num))
  have hmeas : AEStronglyMeasurable P μ := by
    have hcont := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    rw [uIcc_of_le hab] at hcont
    exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hbound : ∀ᵐ t ∂μ, ‖P t‖ ≤ C :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
      (norm_intervalIntegral_le_sqrt_mul_lpNorm hh ht.1.le ht.2).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (sub_le_sub_right ht.2 a)) lpNorm_nonneg)
  have hc : MemLp (fun _ : ℝ ↦ C) 2 μ := memLp_const C
  have hP : MemLp P 2 μ := hc.mono' hmeas hbound
  refine ⟨hP, ?_⟩
  calc
    lpNorm P 2 μ ≤ lpNorm (fun _ : ℝ ↦ C) 2 μ :=
      ENNReal.toReal_mono hc.eLpNorm_ne_top (eLpNorm_mono_ae_real hmeas hbound)
    _ = (b - a) * lpNorm h 2 μ := by
      rw [lpNorm_const' (by norm_num) (by norm_num), Real.norm_of_nonneg hC,
        volume_real_restrict_Ioc hab]
      have hexp : ((2 : ℝ≥0∞).toReal)⁻¹ = 1 / (2 : ℝ) := by norm_num
      rw [hexp, ← Real.sqrt_eq_rpow]
      dsimp only [C]
      rw [mul_right_comm, ← sq, Real.sq_sqrt (sub_nonneg.mpr hab)]

end NLW
