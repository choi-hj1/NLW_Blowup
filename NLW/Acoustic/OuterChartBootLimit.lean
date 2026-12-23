module

public import NLW.Acoustic.OuterChartBootDisk
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From smooth cutoffs to the sharp chart disks

Section 4.4, Domains. The energy estimates are proved with a smooth inward cutoff of the disks of
(4.22). The constants do not depend on the cutoff, so the bounds pass to the sharp disks, also after
integration in time.
-/

public section

namespace NLW

open Filter Function MeasureTheory Set
open scoped Topology

variable {C ε R₀ r a b t : ℝ} {o y : ℝ × ℝ}

/-- The localized integral of (4.31) with cutoff `n`. -/
@[expose] noncomputable def chartCut (C ε R₀ r : ℝ) (o y : ℝ × ℝ) (n : ℕ) (t : ℝ)
    (φ : BootPlane → ℝ) : ℝ :=
  bootIntegral bootMeasure n (bootLevel C ε R₀ r) (fun x ↦ -bootRadius o x.2) (bootWeight y) t φ

theorem isChartSet_slab (C ε R₀ r : ℝ) (o : ℝ × ℝ) (t : ℝ) :
    IsChartSet (bootSlabDisk C ε R₀ r o t) := by
  rw [bootSlabDisk_eq]
  exact isChartSet_chartDisk _ _

private theorem cutoff_tendsto (C ε R₀ r : ℝ) (o : ℝ × ℝ) (t : ℝ) (f : BootPlane → ℝ)
    (x : BootPlane) :
    Tendsto (fun n : ℕ ↦ bootCutoff n (bootLevel C ε R₀ r) (fun x ↦ -bootRadius o x.2) t x * f x)
      atTop (𝓝 ((bootSlabDisk C ε R₀ r o t).indicator f x)) := by
  by_cases hx : x ∈ bootSlabDisk C ε R₀ r o t
  · rw [indicator_of_mem hx]
    have hpos : 0 < -bootRadius o x.2 - bootLevel C ε R₀ r t := sub_pos.mpr hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (-bootRadius o x.2 - bootLevel C ε R₀ r t)⁻¹] with n hn
    have h : bootCutoff n (bootLevel C ε R₀ r) (fun x ↦ -bootRadius o x.2) t x = 1 :=
      Real.smoothTransition.one_of_one_le ((inv_le_iff_one_le_mul₀ hpos).mp hn)
    rw [h, one_mul]
  · rw [indicator_of_notMem hx]
    refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [bootCutoff_eq_zero (height := fun x : BootPlane ↦ -bootRadius o x.2) n (not_lt.mp hx), zero_mul]

private theorem cutoff_abs_le (C ε R₀ r : ℝ) (o : ℝ × ℝ) (t : ℝ) (f : BootPlane → ℝ) (n : ℕ)
    (x : BootPlane) :
    ‖bootCutoff n (bootLevel C ε R₀ r) (fun x ↦ -bootRadius o x.2) t x * f x‖ ≤
      (bootSlabDisk C ε R₀ r o t).indicator (fun x ↦ |f x|) x := by
  obtain ⟨h₀, h₁⟩ := bootCutoff_mem n (bootLevel C ε R₀ r) (fun x : BootPlane ↦ -bootRadius o x.2) t x
  by_cases hx : x ∈ bootSlabDisk C ε R₀ r o t
  · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_mul, abs_of_nonneg h₀]
    exact mul_le_of_le_one_left (abs_nonneg _) h₁
  · rw [indicator_of_notMem hx, bootCutoff_eq_zero (height := fun x : BootPlane ↦ -bootRadius o x.2) n (not_lt.mp hx), zero_mul, norm_zero]

private theorem cutoff_continuous (C ε R₀ r : ℝ) (o : ℝ × ℝ) (t : ℝ) (n : ℕ) :
    Continuous (bootCutoff n (bootLevel C ε R₀ r) (fun x : BootPlane ↦ -bootRadius o x.2) t) :=
  Real.smoothTransition.continuous.comp (continuous_const.mul
    ((((continuous_bootRadius o).comp continuous_snd).neg).sub continuous_const))

/-- The cut off integrals converge to the integral over the disk. -/
theorem tendsto_chartCut (C ε R₀ r : ℝ) (o y : ℝ × ℝ) (t : ℝ) {φ : BootPlane → ℝ}
    (hφ : Continuous φ) :
    Tendsto (fun n ↦ chartCut C ε R₀ r o y n t φ) atTop
      (𝓝 (∫ x in bootSlabDisk C ε R₀ r o t, bootWeight y x * φ x ∂bootMeasure)) := by
  have hS := isChartSet_slab C ε R₀ r o t
  have hf : Continuous fun x ↦ bootWeight y x * φ x := (continuous_bootWeight y).mul hφ
  rw [← integral_indicator hS.1]
  exact tendsto_integral_of_dominated_convergence
    ((bootSlabDisk C ε R₀ r o t).indicator fun x ↦ |bootWeight y x * φ x|)
    (fun n ↦ ((cutoff_continuous C ε R₀ r o t n).mul hf).aestronglyMeasurable)
    ((integrable_indicator_iff hS.1).mpr (hS.integrableOn hf.abs))
    (fun n ↦ ae_of_all _ fun x ↦ cutoff_abs_le C ε R₀ r o t (fun x ↦ bootWeight y x * φ x) n x)
    (ae_of_all _ fun x ↦ cutoff_tendsto C ε R₀ r o t (fun x ↦ bootWeight y x * φ x) x)

theorem chartCut_nonneg (C ε R₀ r : ℝ) (o y : ℝ × ℝ) (n : ℕ) (t : ℝ) {φ : BootPlane → ℝ}
    (hφ : ∀ x, 0 ≤ φ x) : 0 ≤ chartCut C ε R₀ r o y n t φ :=
  bootIntegral_nonneg (fun x ↦ (bootWeight_pos y x).le) hφ

/-- The cut off integral of a nonnegative function is at most the integral. -/
theorem chartCut_le (C ε R₀ r : ℝ) (o y : ℝ × ℝ) (n : ℕ) (t : ℝ) {φ : BootPlane → ℝ}
    (hφ : Continuous φ) (hφ₀ : ∀ x, 0 ≤ φ x) :
    chartCut C ε R₀ r o y n t φ ≤
      ∫ x in bootSlabDisk C ε R₀ r o t, bootWeight y x * φ x ∂bootMeasure := by
  have hS := isChartSet_slab C ε R₀ r o t
  have hf : Continuous fun x ↦ bootWeight y x * φ x := (continuous_bootWeight y).mul hφ
  have hi := (integrable_indicator_iff hS.1).mpr (hS.integrableOn hf.abs)
  rw [← integral_indicator hS.1]
  have hle (x : BootPlane) := cutoff_abs_le C ε R₀ r o t (fun x ↦ bootWeight y x * φ x) n x
  have e : (fun x ↦ |bootWeight y x * φ x|) = fun x ↦ bootWeight y x * φ x :=
    funext fun x ↦ abs_of_nonneg (mul_nonneg (bootWeight_pos y x).le (hφ₀ x))
  rw [e] at hi
  simp only [e] at hle
  exact integral_mono (hi.mono' ((cutoff_continuous C ε R₀ r o t n).mul hf).aestronglyMeasurable
    (ae_of_all _ hle)) hi fun x ↦ (le_abs_self _).trans (hle x)

/-- Along the disks of one slab the cut off integrals are continuous in time. -/
theorem continuousOn_chartCut (hC : 0 ≤ C) (hε : 0 < ε) (hR : 0 < R₀) (r : ℝ) (o y : ℝ × ℝ) (n : ℕ)
    {φ : ℝ → BootPlane → ℝ}
    (hφ : ContinuousOn (fun z : ℝ × BootPlane ↦ φ z.1 z.2) (Icc (ε ^ 2 * R₀) b ×ˢ univ)) :
    ContinuousOn (fun t ↦ chartCut C ε R₀ r o y n t (φ t)) (Icc (ε ^ 2 * R₀) b) := by
  have hd := isBootDisk_chart (s := b) hC hε hR o r
  exact continuousOn_bootCutoff_integral (e := fun s x ↦ bootWeight y x * φ s x)
    (fun s hs ↦ (hd.level_deriv s hs).continuousAt.continuousWithinAt) hd.height_cont hd.compact
    hd.subset (((continuous_bootWeight y).comp continuous_snd).continuousOn.mul hφ) n

/-- A continuous field is bounded on the disks of one slab. -/
theorem exists_slab_bound (hC : 0 ≤ C) (hε : 0 < ε) (hR : 0 < R₀) (r b : ℝ) (o : ℝ × ℝ)
    {φ : ℝ → BootPlane → ℝ}
    (hφ : ContinuousOn (fun z : ℝ × BootPlane ↦ φ z.1 z.2) (Icc (ε ^ 2 * R₀) b ×ˢ univ)) :
    ∃ Q ≥ 0, ∀ t ∈ Icc (ε ^ 2 * R₀) b, ∀ x ∈ bootSlabDisk C ε R₀ r o t, |φ t x| ≤ Q := by
  have hd := isBootDisk_chart (s := b) hC hε hR o r
  obtain ⟨Q, hQ⟩ := (isCompact_Icc.prod hd.compact).exists_bound_of_continuousOn
    (hφ.mono (prod_mono le_rfl (subset_univ _)))
  refine ⟨max Q 0, le_max_right _ _, fun t ht x hx ↦ (hQ (t, x) ⟨ht, ?_⟩).trans (le_max_left _ _)⟩
  by_contra h
  exact absurd hx (not_lt.mpr (hd.subset t ht x h))

/-- The integrals over the sharp disks are integrable in time and limits of
the cut off integrals after integration in time. -/
theorem tendsto_integral_chartCut (hC : 0 ≤ C) (hε : 0 < ε) (hR : 0 < R₀) (r : ℝ) (o y : ℝ × ℝ)
    (hb : ε ^ 2 * R₀ ≤ b) {φ : ℝ → BootPlane → ℝ}
    (hφ : ContinuousOn (fun z : ℝ × BootPlane ↦ φ z.1 z.2) (Icc (ε ^ 2 * R₀) b ×ˢ univ)) :
    IntervalIntegrable (fun t ↦ ∫ x in bootSlabDisk C ε R₀ r o t, bootWeight y x * φ t x ∂bootMeasure)
        volume (ε ^ 2 * R₀) b ∧
      Tendsto (fun n : ℕ ↦ ∫ t in (ε ^ 2 * R₀)..b, chartCut C ε R₀ r o y n t (φ t)) atTop
        (𝓝 (∫ t in (ε ^ 2 * R₀)..b,
          ∫ x in bootSlabDisk C ε R₀ r o t, bootWeight y x * φ t x ∂bootMeasure)) := by
  obtain ⟨Q, hQ₀, hQ⟩ := exists_slab_bound hC hε hR r b o hφ
  have hslice {t : ℝ} (ht : t ∈ Icc (ε ^ 2 * R₀) b) : Continuous (φ t) :=
    continuousOn_univ.mp (hφ.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ _ ↦ ⟨ht, mem_univ _⟩)
  -- A uniform bound, by the total mass of the weight.
  have hbound {t : ℝ} (ht : t ∈ Icc (ε ^ 2 * R₀) b) (n : ℕ) :
      ‖chartCut C ε R₀ r o y n t (φ t)‖ ≤ 16 * Q := by
    have hS := isChartSet_slab C ε R₀ r o t
    have hf : Continuous fun x ↦ bootWeight y x * φ t x :=
      (continuous_bootWeight y).mul (hslice ht)
    have h₁ : ‖chartCut C ε R₀ r o y n t (φ t)‖ ≤ ∫ x, (bootSlabDisk C ε R₀ r o t).indicator
        (fun x ↦ |bootWeight y x * φ t x|) x ∂bootMeasure :=
      norm_integral_le_of_norm_le ((integrable_indicator_iff hS.1).mpr (hS.integrableOn hf.abs))
        (ae_of_all _ fun x ↦ cutoff_abs_le C ε R₀ r o t (fun x ↦ bootWeight y x * φ t x) n x)
    rw [integral_indicator hS.1] at h₁
    have h₂ : (∫ x in bootSlabDisk C ε R₀ r o t, |bootWeight y x * φ t x| ∂bootMeasure) ≤
        ∫ x in bootSlabDisk C ε R₀ r o t, Q * (bootWeight y x * 1 ^ 2) ∂bootMeasure := by
      refine setIntegral_mono_on (hS.integrableOn hf.abs) (hS.integrableOn (continuous_const.mul
        ((continuous_bootWeight y).mul continuous_const))) hS.1 fun x hx ↦ ?_
      rw [abs_mul, abs_of_pos (bootWeight_pos y x), one_pow, mul_one, mul_comm]
      exact mul_le_mul_of_nonneg_right (hQ t ht x hx) (bootWeight_pos y x).le
    have h₃ := chartNorm_const_le hS y (u := fun _ ↦ 1) continuous_const zero_le_one
      fun x _ ↦ abs_one.le
    have h₄ := pow_le_pow_left₀ (chartNorm_nonneg _ _ _) h₃ 2
    rw [sq_chartNorm] at h₄
    rw [integral_const_mul] at h₂
    have h₅ := mul_le_mul_of_nonneg_left h₄ hQ₀
    linarith only [h₁, h₂, h₅]
  have hmem {t : ℝ} (ht : t ∈ uIoc (ε ^ 2 * R₀) b) : t ∈ Icc (ε ^ 2 * R₀) b := by
    rw [uIoc_of_le hb] at ht
    exact Ioc_subset_Icc_self ht
  have hlim : ∀ᵐ t ∂volume, t ∈ uIoc (ε ^ 2 * R₀) b → Tendsto
      (fun n ↦ chartCut C ε R₀ r o y n t (φ t)) atTop
      (𝓝 (∫ x in bootSlabDisk C ε R₀ r o t, bootWeight y x * φ t x ∂bootMeasure)) :=
    ae_of_all _ fun t ht ↦ tendsto_chartCut C ε R₀ r o y t (hslice (hmem ht))
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun t ↦ chartCut C ε R₀ r o y n t (φ t))
      (volume.restrict (uIoc (ε ^ 2 * R₀) b)) :=
    ((continuousOn_chartCut hC hε hR r o y n hφ).mono fun t ht ↦ hmem ht).aestronglyMeasurable
      measurableSet_uIoc
  refine ⟨?_, intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 16 * Q)
    (Eventually.of_forall hmeas)
    (Eventually.of_forall fun n ↦ ae_of_all _ fun t ht ↦ hbound (hmem ht) n)
    intervalIntegrable_const hlim⟩
  rw [intervalIntegrable_iff]
  have hlim' := (ae_restrict_iff' measurableSet_uIoc).mpr hlim
  refine Integrable.mono' (g := fun _ ↦ 16 * Q)
    ((intervalIntegrable_iff.mp intervalIntegrable_const))
    (aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim') ?_
  filter_upwards [hlim', ae_restrict_mem measurableSet_uIoc] with t ht ht'
  exact le_of_tendsto ht.norm (Eventually.of_forall fun n ↦ hbound (hmem ht') n)

end NLW
