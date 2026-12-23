module

public import NLW.Acoustic.OuterChartBootLimit

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Single derivatives in the outgoing slab estimates

Section 4.4, (4.25). The norms of the vectors `W_ml`, `P_ml` with a smooth cutoff are compared with
the norms of their entries over the sharp disks.
-/

public section

namespace NLW

open Filter Function MeasureTheory Set
open scoped Topology

variable {ι : Type*} [Fintype ι] {C ε R₀ r b t : ℝ} {o y : ℝ × ℝ}

private theorem slab_sq (C ε R₀ r : ℝ) (o y : ℝ × ℝ) (n : ℕ) (t : ℝ) (u : BootPlane → ι → ℝ) :
    bootSlabNorm C ε R₀ r o y n t u ^ 2 = chartCut C ε R₀ r o y n t fun x ↦ bootLen (u x) ^ 2 :=
  Real.sq_sqrt (chartCut_nonneg C ε R₀ r o y n t fun _ ↦ sq_nonneg _)

private theorem slab_sq₂ (C ε R₀ r : ℝ) (o y : ℝ × ℝ) (n : ℕ) (t : ℝ)
    (u : BootPlane → Fin 2 → ι → ℝ) : bootSlabNorm₂ C ε R₀ r o y n t u ^ 2 =
      chartCut C ε R₀ r o y n t fun x ↦ bootLen₂ (u x) ^ 2 :=
  Real.sq_sqrt (chartCut_nonneg C ε R₀ r o y n t fun _ ↦ sq_nonneg _)

theorem bootSlabNorm_nonneg (C ε R₀ r : ℝ) (o y : ℝ × ℝ) (n : ℕ) (t : ℝ) (u : BootPlane → ι → ℝ) :
    0 ≤ bootSlabNorm C ε R₀ r o y n t u := Real.sqrt_nonneg _

theorem bootSlabNorm₂_nonneg (C ε R₀ r : ℝ) (o y : ℝ × ℝ) (n : ℕ) (t : ℝ)
    (u : BootPlane → Fin 2 → ι → ℝ) : 0 ≤ bootSlabNorm₂ C ε R₀ r o y n t u := Real.sqrt_nonneg _

private theorem abs_le_bootLen (u : ι → ℝ) (i : ι) : |u i| ≤ bootLen u := by
  refine Real.abs_le_sqrt ?_
  exact Finset.single_le_sum (f := fun i ↦ u i ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

private theorem abs_le_bootLen₂ (u : Fin 2 → ι → ℝ) (v : Fin 2) (i : ι) : |u v i| ≤ bootLen₂ u := by
  refine Real.abs_le_sqrt ?_
  refine (Finset.single_le_sum (f := fun i ↦ u v i ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ i)).trans ?_
  exact Finset.single_le_sum (f := fun v ↦ ∑ i, u v i ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ v)

theorem bootLen_le_sum (u : ι → ℝ) : bootLen u ≤ ∑ i, |u i| := by
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  refine (Finset.sum_congr rfl fun i _ ↦ (sq_abs (u i)).symm).trans_le ?_
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _

theorem bootLen₂_le_sum (u : Fin 2 → ι → ℝ) : bootLen₂ u ≤ ∑ v, ∑ i, |u v i| := by
  refine Real.sqrt_le_iff.mpr
    ⟨Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  refine (Finset.sum_le_sum fun v _ ↦ ((Finset.sum_congr rfl fun i _ ↦
    (sq_abs (u v i)).symm).trans_le (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦
      abs_nonneg _))).trans ?_
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem abs_apply_le_bootLen (u : ι → ℝ) (i : ι) : |u i| ≤ bootLen u := abs_le_bootLen u i

theorem abs_apply_le_bootLen₂ (u : Fin 2 → ι → ℝ) (v : Fin 2) (i : ι) : |u v i| ≤ bootLen₂ u :=
  abs_le_bootLen₂ u v i

private theorem sqrt_cut_le (n : ℕ) {φ : BootPlane → ℝ} (hφ : Continuous φ) :
    √(chartCut C ε R₀ r o y n t fun x ↦ φ x ^ 2) ≤ chartNorm (bootSlabDisk C ε R₀ r o t) y φ :=
  Real.sqrt_le_sqrt (chartCut_le C ε R₀ r o y n t (hφ.pow 2) fun _ ↦ sq_nonneg _)

/-- The norm of a vector is at most the sum of the norms of the entries. -/
theorem bootSlabNorm_le_sum (n : ℕ) {u : BootPlane → ι → ℝ} (hu : ∀ i, Continuous fun x ↦ u x i) :
    bootSlabNorm C ε R₀ r o y n t u ≤
      ∑ i, chartNorm (bootSlabDisk C ε R₀ r o t) y fun x ↦ u x i := by
  have hc : Continuous u := continuous_pi hu
  have hS := isChartSet_slab C ε R₀ r o t
  refine (sqrt_cut_le n (continuous_bootLen.comp hc)).trans ?_
  have habs (i : ι) : chartNorm (bootSlabDisk C ε R₀ r o t) y (fun x ↦ |u x i|) =
      chartNorm (bootSlabDisk C ε R₀ r o t) y fun x ↦ u x i := by
    simp only [chartNorm, sq_abs]
  have h := chartNorm_sum_le hS y Finset.univ fun i _ ↦ (hu i).abs
  simp only [habs] at h
  refine (chartNorm_mono hS y (continuous_bootLen.comp hc)
    (continuous_finsetSum _ fun i _ ↦ (hu i).abs) fun x _ ↦ ?_).trans h
  refine (abs_of_nonneg (bootLen_nonneg (u x))).trans_le ?_
  exact (bootLen_le_sum _).trans (le_abs_self _)

theorem bootSlabNorm₂_le_sum (n : ℕ) {u : BootPlane → Fin 2 → ι → ℝ}
    (hu : ∀ v i, Continuous fun x ↦ u x v i) :
    bootSlabNorm₂ C ε R₀ r o y n t u ≤
      ∑ v, ∑ i, chartNorm (bootSlabDisk C ε R₀ r o t) y fun x ↦ u x v i := by
  have hc : Continuous u := continuous_pi fun v ↦ continuous_pi (hu v)
  have hS := isChartSet_slab C ε R₀ r o t
  refine (sqrt_cut_le n (continuous_bootLen₂.comp hc)).trans ?_
  have habs (v : Fin 2) (i : ι) : chartNorm (bootSlabDisk C ε R₀ r o t) y (fun x ↦ |u x v i|) =
      chartNorm (bootSlabDisk C ε R₀ r o t) y fun x ↦ u x v i := by
    simp only [chartNorm, sq_abs]
  have hci (v : Fin 2) : Continuous fun x ↦ ∑ i, |u x v i| :=
    continuous_finsetSum _ fun i _ ↦ (hu v i).abs
  have h := (chartNorm_sum_le hS y Finset.univ fun v _ ↦ hci v).trans (Finset.sum_le_sum fun v _ ↦
    chartNorm_sum_le hS y Finset.univ fun i _ ↦ (hu v i).abs)
  simp only [habs] at h
  refine (chartNorm_mono hS y (continuous_bootLen₂.comp hc)
    (continuous_finsetSum _ fun v _ ↦ hci v) fun x _ ↦ ?_).trans h
  refine (abs_of_nonneg (bootLen₂_nonneg (u x))).trans_le ?_
  exact (bootLen₂_le_sum _).trans (le_abs_self _)

private theorem cut_mono (n : ℕ) {φ ψ : BootPlane → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hC : 0 ≤ C) (hε : 0 < ε) (hR : 0 < R₀) (ht : ε ^ 2 * R₀ ≤ t) (h : ∀ x, φ x ≤ ψ x) :
    chartCut C ε R₀ r o y n t φ ≤ chartCut C ε R₀ r o y n t ψ := by
  have hd := isBootDisk_chart (s := t) hC hε hR o r
  exact bootIntegral_mono hd.height_cont (continuous_bootWeight y)
    (fun x ↦ (bootWeight_pos y x).le) hd.compact (hd.subset t ⟨ht, le_rfl⟩) hφ hψ fun x _ ↦ h x

/-- A bound with every cutoff bounds each entry on the sharp disk. -/
theorem chartNorm_le_of_slabNorm (hC : 0 ≤ C) (hε : 0 < ε) (hR : 0 < R₀) (ht : ε ^ 2 * R₀ ≤ t)
    {u : BootPlane → ι → ℝ} (hu : ∀ i, Continuous fun x ↦ u x i) {B : ℝ}
    (hB : ∀ n, bootSlabNorm C ε R₀ r o y n t u ≤ B) (i : ι) :
    chartNorm (bootSlabDisk C ε R₀ r o t) y (fun x ↦ u x i) ≤ B := by
  have hB₀ : 0 ≤ B := (bootSlabNorm_nonneg C ε R₀ r o y 0 t u).trans (hB 0)
  have hc : Continuous fun x ↦ bootLen (u x) := continuous_bootLen.comp (continuous_pi hu)
  refine le_of_sq_le_sq ?_ hB₀
  rw [sq_chartNorm]
  refine le_of_tendsto (tendsto_chartCut C ε R₀ r o y t ((hu i).pow 2)) (Eventually.of_forall
    fun n ↦ ?_)
  refine (cut_mono n ((hu i).pow 2) (hc.pow 2) hC hε hR ht fun x ↦ ?_).trans
    ((slab_sq C ε R₀ r o y n t u).symm.trans_le
      (pow_le_pow_left₀ (bootSlabNorm_nonneg C ε R₀ r o y n t u) (hB n) 2))
  exact sq_le_sq' (abs_le.mp (abs_le_bootLen _ i)).1 (abs_le.mp (abs_le_bootLen _ i)).2

theorem chartNorm_le_of_slabNorm₂ (hC : 0 ≤ C) (hε : 0 < ε) (hR : 0 < R₀) (ht : ε ^ 2 * R₀ ≤ t)
    {u : BootPlane → Fin 2 → ι → ℝ} (hu : ∀ v i, Continuous fun x ↦ u x v i) {B : ℝ}
    (hB : ∀ n, bootSlabNorm₂ C ε R₀ r o y n t u ≤ B) (v : Fin 2) (i : ι) :
    chartNorm (bootSlabDisk C ε R₀ r o t) y (fun x ↦ u x v i) ≤ B := by
  have hB₀ : 0 ≤ B := (bootSlabNorm₂_nonneg C ε R₀ r o y 0 t u).trans (hB 0)
  have hc : Continuous fun x ↦ bootLen₂ (u x) :=
    continuous_bootLen₂.comp (continuous_pi fun v ↦ continuous_pi (hu v))
  refine le_of_sq_le_sq ?_ hB₀
  rw [sq_chartNorm]
  refine le_of_tendsto (tendsto_chartCut C ε R₀ r o y t ((hu v i).pow 2)) (Eventually.of_forall
    fun n ↦ ?_)
  refine (cut_mono n ((hu v i).pow 2) (hc.pow 2) hC hε hR ht fun x ↦ ?_).trans
    ((slab_sq₂ C ε R₀ r o y n t u).symm.trans_le
      (pow_le_pow_left₀ (bootSlabNorm₂_nonneg C ε R₀ r o y n t u) (hB n) 2))
  exact sq_le_sq' (abs_le.mp (abs_le_bootLen₂ _ v i)).1 (abs_le.mp (abs_le_bootLen₂ _ v i)).2

/-- Squares of the norms over the shrinking disks are integrable in time. -/
theorem intervalIntegrable_sq_chartNorm (hC : 0 ≤ C) (hε : 0 < ε) (hR : 0 < R₀) (r : ℝ)
    (o y : ℝ × ℝ) (hb : ε ^ 2 * R₀ ≤ b) {φ : ℝ → BootPlane → ℝ}
    (hφ : ContinuousOn (fun z : ℝ × BootPlane ↦ φ z.1 z.2) (Icc (ε ^ 2 * R₀) b ×ˢ univ)) :
    IntervalIntegrable (fun t ↦ chartNorm (bootSlabDisk C ε R₀ r o t) y (φ t) ^ 2) volume
      (ε ^ 2 * R₀) b := by
  have h := (tendsto_integral_chartCut (φ := fun t x ↦ φ t x ^ 2) hC hε hR r o y hb
    (hφ.pow 2)).1
  simpa only [sq_chartNorm] using h

/-- A bound with every cutoff after integration in time bounds each entry on
the sharp disks after integration in time. -/
theorem integral_sq_chartNorm_le (hC : 0 ≤ C) (hε : 0 < ε) (hR : 0 < R₀) (hb : ε ^ 2 * R₀ ≤ b)
    {u : ℝ → BootPlane → ι → ℝ}
    (hu : ContinuousOn (fun z : ℝ × BootPlane ↦ u z.1 z.2) (Icc (ε ^ 2 * R₀) b ×ˢ univ)) {B : ℝ}
    (hB : ∀ n, (∫ t in (ε ^ 2 * R₀)..b, bootSlabNorm C ε R₀ r o y n t (u t) ^ 2) ≤ B) (i : ι) :
    (∫ t in (ε ^ 2 * R₀)..b,
      chartNorm (bootSlabDisk C ε R₀ r o t) y (fun x ↦ u t x i) ^ 2) ≤ B := by
  have hui : ContinuousOn (fun z : ℝ × BootPlane ↦ u z.1 z.2 i) (Icc (ε ^ 2 * R₀) b ×ˢ univ) :=
    (continuous_apply i).comp_continuousOn hu
  have hul : ContinuousOn (fun z : ℝ × BootPlane ↦ bootLen (u z.1 z.2))
      (Icc (ε ^ 2 * R₀) b ×ˢ univ) := continuous_bootLen.comp_continuousOn hu
  have hslice {t : ℝ} (ht : t ∈ Icc (ε ^ 2 * R₀) b) : Continuous (u t) :=
    continuousOn_univ.mp (hu.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ _ ↦ ⟨ht, mem_univ _⟩)
  have h := (tendsto_integral_chartCut (φ := fun t x ↦ u t x i ^ 2) hC hε hR r o y hb
    (hui.pow 2)).2
  simp only [sq_chartNorm]
  refine le_of_tendsto h (Eventually.of_forall fun n ↦ le_trans ?_ (hB n))
  simp only [slab_sq]
  refine intervalIntegral.integral_mono_on hb
    (ContinuousOn.intervalIntegrable_of_Icc hb (continuousOn_chartCut (φ := fun t x ↦ u t x i ^ 2)
      hC hε hR r o y n (hui.pow 2)))
    (ContinuousOn.intervalIntegrable_of_Icc hb (continuousOn_chartCut
      (φ := fun t x ↦ bootLen (u t x) ^ 2) hC hε hR r o y n (hul.pow 2)))
    fun t ht ↦ ?_
  have hc := hslice ht
  refine cut_mono n (((continuous_apply i).comp hc).pow 2) ((continuous_bootLen.comp hc).pow 2)
    hC hε hR ht.1 fun x ↦ ?_
  exact sq_le_sq' (abs_le.mp (abs_le_bootLen _ i)).1 (abs_le.mp (abs_le_bootLen _ i)).2

/-- Time continuity of the cut off norms along one slab. -/
theorem continuousOn_bootSlabNorm (hC : 0 ≤ C) (hε : 0 < ε) (hR : 0 < R₀) (r : ℝ) (o y : ℝ × ℝ)
    (n : ℕ) {u : ℝ → BootPlane → ι → ℝ}
    (hu : ContinuousOn (fun z : ℝ × BootPlane ↦ u z.1 z.2) (Icc (ε ^ 2 * R₀) b ×ˢ univ)) :
    ContinuousOn (fun t ↦ bootSlabNorm C ε R₀ r o y n t (u t)) (Icc (ε ^ 2 * R₀) b) :=
  Real.continuous_sqrt.comp_continuousOn (continuousOn_chartCut (φ := fun t x ↦ bootLen (u t x) ^ 2)
    hC hε hR r o y n ((continuous_bootLen.comp_continuousOn hu).pow 2))

theorem continuousOn_bootSlabNorm₂ (hC : 0 ≤ C) (hε : 0 < ε) (hR : 0 < R₀) (r : ℝ) (o y : ℝ × ℝ)
    (n : ℕ) {u : ℝ → BootPlane → Fin 2 → ι → ℝ}
    (hu : ContinuousOn (fun z : ℝ × BootPlane ↦ u z.1 z.2) (Icc (ε ^ 2 * R₀) b ×ˢ univ)) :
    ContinuousOn (fun t ↦ bootSlabNorm₂ C ε R₀ r o y n t (u t)) (Icc (ε ^ 2 * R₀) b) :=
  Real.continuous_sqrt.comp_continuousOn (continuousOn_chartCut (φ := fun t x ↦ bootLen₂ (u t x) ^ 2)
    hC hε hR r o y n ((continuous_bootLen₂.comp_continuousOn hu).pow 2))

end NLW
