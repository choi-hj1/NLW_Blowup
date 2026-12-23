module

public import NLW.Acoustic.BaseFamilyOuterBootSlab
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The weighted norm on a chart disk

Proposition 4.6, Step 2 of the proof: the norm `‖·‖_*` in `L²(dΘ dy)` on a disk times the torus with
a localization weight about an arbitrary center `y_*`. Here the disk is sharp; no cutoff enters.
-/

public section

namespace NLW

open MeasureTheory Set

/-- The norm `‖u‖_*` over the set `S` with the weight about `y`. -/
@[expose] noncomputable def chartNorm (S : Set BootPlane) (y : ℝ × ℝ) (u : BootPlane → ℝ) : ℝ :=
  √(∫ x in S, bootWeight y x * u x ^ 2 ∂bootMeasure)

/-- A bounded measurable set of the chart. -/
@[expose] def IsChartSet (S : Set BootPlane) : Prop :=
  MeasurableSet S ∧ ∃ K : Set BootPlane, IsCompact K ∧ S ⊆ K

theorem continuous_bootWeight (y : ℝ × ℝ) : Continuous (bootWeight y) :=
  Real.continuous_exp.comp ((continuous_bootRadius y).comp continuous_snd).neg

theorem bootWeight_pos (y : ℝ × ℝ) (x : BootPlane) : 0 < bootWeight y x := Real.exp_pos _

theorem bootWeight_le_one (y : ℝ × ℝ) (x : BootPlane) : bootWeight y x ≤ 1 := by
  unfold bootWeight
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (zero_le_one.trans (one_le_bootRadius y x.2)))

variable {S : Set BootPlane} {y : ℝ × ℝ}

theorem IsChartSet.integrableOn (hS : IsChartSet S) {f : BootPlane → ℝ} (hf : Continuous f) :
    IntegrableOn f S bootMeasure := by
  obtain ⟨_, K, hK, hSK⟩ := hS
  exact (hf.continuousOn.integrableOn_compact hK).mono_set hSK

theorem chartNorm_nonneg (S : Set BootPlane) (y : ℝ × ℝ) (u : BootPlane → ℝ) :
    0 ≤ chartNorm S y u := Real.sqrt_nonneg _

theorem sq_chartNorm (S : Set BootPlane) (y : ℝ × ℝ) (u : BootPlane → ℝ) :
    chartNorm S y u ^ 2 = ∫ x in S, bootWeight y x * u x ^ 2 ∂bootMeasure :=
  Real.sq_sqrt (integral_nonneg fun x ↦ mul_nonneg (bootWeight_pos y x).le (sq_nonneg _))

private theorem chart_memLp (hS : IsChartSet S) (y : ℝ × ℝ) {u : BootPlane → ℝ} (hu : Continuous u) :
    MemLp (fun x ↦ √(bootWeight y x) * u x) 2 (bootMeasure.restrict S) := by
  have hc : Continuous fun x ↦ √(bootWeight y x) * u x :=
    (Real.continuous_sqrt.comp (continuous_bootWeight y)).mul hu
  exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr (hS.integrableOn (hc.pow 2))

private theorem chart_sq (y : ℝ × ℝ) (u : BootPlane → ℝ) (x : BootPlane) :
    (√(bootWeight y x) * u x) ^ 2 = bootWeight y x * u x ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (bootWeight_pos y x).le]

private theorem chartNorm_eq_lpNorm (S : Set BootPlane) (y : ℝ × ℝ) {u : BootPlane → ℝ}
    (hu : Continuous u) :
    chartNorm S y u = lpNorm (fun x ↦ √(bootWeight y x) * u x) 2 (bootMeasure.restrict S) := by
  have hc : Continuous fun x ↦ √(bootWeight y x) * u x :=
    (Real.continuous_sqrt.comp (continuous_bootWeight y)).mul hu
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top
    hc.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow, chartNorm,
    Real.norm_eq_abs, sq_abs, chart_sq]

/-- Monotonicity in the integrand, with a constant factor. -/
theorem chartNorm_le_mul (hS : IsChartSet S) (y : ℝ × ℝ) {u v : BootPlane → ℝ} (hu : Continuous u)
    (hv : Continuous v) {r : ℝ} (hr : 0 ≤ r) (h : ∀ x ∈ S, |u x| ≤ r * |v x|) :
    chartNorm S y u ≤ r * chartNorm S y v := by
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hr (chartNorm_nonneg _ _ _), ?_⟩
  rw [mul_pow, sq_chartNorm, ← integral_const_mul]
  refine setIntegral_mono_on (hS.integrableOn ((continuous_bootWeight y).mul (hu.pow 2)))
    (hS.integrableOn (continuous_const.mul ((continuous_bootWeight y).mul (hv.pow 2)))) hS.1
    fun x hx ↦ ?_
  have h₁ : u x ^ 2 ≤ r ^ 2 * v x ^ 2 := by
    rw [← sq_abs (u x), ← sq_abs (v x), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (h x hx) 2
  calc
    _ ≤ bootWeight y x * (r ^ 2 * v x ^ 2) :=
      mul_le_mul_of_nonneg_left h₁ (bootWeight_pos y x).le
    _ = _ := by ring

theorem chartNorm_mono (hS : IsChartSet S) (y : ℝ × ℝ) {u v : BootPlane → ℝ} (hu : Continuous u)
    (hv : Continuous v) (h : ∀ x ∈ S, |u x| ≤ |v x|) : chartNorm S y u ≤ chartNorm S y v := by
  simpa only [one_mul] using
    chartNorm_le_mul hS y hu hv zero_le_one fun x hx ↦ (h x hx).trans_eq (one_mul _).symm

/-- The triangle inequality. -/
theorem chartNorm_add_le (hS : IsChartSet S) (y : ℝ × ℝ) {u v : BootPlane → ℝ} (hu : Continuous u)
    (hv : Continuous v) :
    chartNorm S y (fun x ↦ u x + v x) ≤ chartNorm S y u + chartNorm S y v := by
  rw [chartNorm_eq_lpNorm S y (show Continuous fun x ↦ u x + v x from hu.add hv), chartNorm_eq_lpNorm S y hu, chartNorm_eq_lpNorm S y hv]
  refine le_trans (le_of_eq ?_) (lpNorm_add_le (chart_memLp hS y hu) (by norm_num))
  congr 1
  funext x
  simp only [Pi.add_apply]
  ring

/-- The triangle inequality for a finite family of fields. -/
theorem chartNorm_multiset_sum_le (hS : IsChartSet S) (y : ℝ × ℝ) {κ : Type*} (m : Multiset κ)
    {f : κ → BootPlane → ℝ} (hf : ∀ i ∈ m, Continuous (f i)) :
    Continuous (fun x ↦ (m.map fun i ↦ f i x).sum) ∧
      chartNorm S y (fun x ↦ (m.map fun i ↦ f i x).sum) ≤ (m.map fun i ↦ chartNorm S y (f i)).sum := by
  induction m using Multiset.induction_on with
  | empty =>
    refine ⟨by simpa using continuous_const, ?_⟩
    simp [chartNorm]
  | cons i m ih =>
    obtain ⟨hc, hle⟩ := ih fun k hk ↦ hf k (Multiset.mem_cons_of_mem hk)
    have hi := hf i (Multiset.mem_cons_self i m)
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact ⟨hi.add hc, (chartNorm_add_le hS y hi hc).trans (add_le_add le_rfl hle)⟩

theorem chartNorm_sum_le (hS : IsChartSet S) (y : ℝ × ℝ) {κ : Type*} (F : Finset κ)
    {f : κ → BootPlane → ℝ} (hf : ∀ i ∈ F, Continuous (f i)) :
    chartNorm S y (fun x ↦ ∑ i ∈ F, f i x) ≤ ∑ i ∈ F, chartNorm S y (f i) :=
  (chartNorm_multiset_sum_le hS y F.val hf).2

/-- The weight has mass at most sixteen on every set of the chart. -/
theorem chartNorm_const_le (hS : IsChartSet S) (y : ℝ × ℝ) {u : BootPlane → ℝ} (hu : Continuous u)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ x ∈ S, |u x| ≤ r) : chartNorm S y u ≤ 4 * r := by
  have h₁ : chartNorm S y (fun _ ↦ 1) ≤ 4 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    have hw : Integrable (fun x : BootPlane ↦ localDiskWeight y x.2) bootMeasure :=
      (integrable_localDiskWeight y).comp_snd outerTorusMeasure
    have hi : (∫ x : BootPlane, localDiskWeight y x.2 ∂bootMeasure) ≤ 16 := by
      have := integral_fun_snd (μ := outerTorusMeasure) (ν := (volume : Measure (ℝ × ℝ)))
        (localDiskWeight y)
      unfold bootMeasure
      rw [this]
      simpa using integral_localDiskWeight_le y
    calc
      _ = ∫ x in S, bootWeight y x ∂bootMeasure := by simp only [one_pow, mul_one]
      _ ≤ ∫ x in S, localDiskWeight y x.2 ∂bootMeasure :=
        integral_mono (hS.integrableOn (continuous_bootWeight y)) hw.integrableOn
          fun x ↦ (bootWeight_comparable y x).2
      _ ≤ ∫ x, localDiskWeight y x.2 ∂bootMeasure :=
        setIntegral_le_integral hw (ae_of_all _ fun x ↦ (localDiskWeight_pos y x.2).le)
      _ ≤ 4 ^ 2 := hi.trans (by norm_num)
  have h₂ := chartNorm_le_mul hS y hu continuous_const hr (v := fun _ ↦ 1)
    fun x hx ↦ (h x hx).trans_eq (by rw [abs_one, mul_one])
  have h₃ := mul_le_mul_of_nonneg_left h₁ hr
  linarith only [h₂, h₃]

end NLW
