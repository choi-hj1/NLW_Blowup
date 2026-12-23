module

public import NLW.Acoustic.GraphJoinSignedMetric

import all NLW.Acoustic.GraphJoinRealizedSigned
import all NLW.Acoustic.GraphJoinSignedMetric
import all NLW.Scalar.FreeFrequency
import all NLW.Scalar.GraphMetricGradientSaturation
import NLW.Acoustic.VanishCloseRowsEvolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The metric displacement at bounded magnitudes

Section 8.3: the first field of the signed pair is the metric root applied to the displacement. The
root has order one, so at frequencies with `H ⟨ξ⟩ < c` its norm is at most `c` times a constant
times the inverse-scale norm of the displacement.

* `exists_basicNull_metric_low_le`: the bound, uniform in a family of metrics.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Fo" => scalarSpatialFourier
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))

/-- The bracket at the output frequency against the bracket at the midpoint. -/
private theorem bracket_midpoint_le (z x : Space) :
    japaneseBracket x ≤ 2 * japaneseBracket z * japaneseBracket (x + (1 / 2 : ℝ) • z) := by
  have h := japaneseBracket_add_smul_rpow_le (x + (1 / 2 : ℝ) • z) z (s := -(1 / 2 : ℝ)) (by norm_num) 1
  simp only [neg_smul, ← sub_eq_add_neg, abs_one, Real.rpow_one, add_sub_cancel_right] at h
  exact h

/-- The metric displacement at frequencies with `H ⟨ξ⟩ < c`. -/
theorem exists_basicNull_metric_low_le (g : ℕ → ℝ → Fin 3 → Fin 3 → Space → ℝ)
    {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K) {B κ : ℝ} (hB : 0 < B) (hκ : 0 < κ)
    (hg : ∀ i a j k, ContDiff ℝ ∞ (g i a j k))
    (hgm : ∀ i j k, Measurable (fun p : ST ↦ g i p.1 j k p.2))
    (hext : ∀ i a j k y, y ∉ K → g i a j k y = if j = k then 1 else 0)
    (hj : ∀ i a j k n, n ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ n (g i a j k) y‖ ≤ B)
    (hell : ∀ i a y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ j, ∑ k, g i a j k y * (ξ j * ξ k)) :
    ∃ C, 0 ≤ C ∧ ∀ (F : AdjointProfiles 3 (2 * Real.pi)) (δ k c : ℝ) (n : ℕ) (v : CT → ℂ), 0 < k → 0 ≤ c →
      ContDiff ℝ ∞ v → HasCompactSupport v →
      lpNorm ({x : ST | carrierScale k δ x.1 * japaneseBracket x.2 < c}.indicator
        (graphJoinMetricSignedPair (g n) F δ k v).1) 2 MST ≤
          c * (C * adjointInverseScaleNorm (carrierScale k δ) v) := by
  obtain ⟨A, hA, hamp⟩ := exists_graph_join_metric_root_amplitude_bounds
    (fun q : ℕ × ℝ ↦ g q.1 q.2) hK hy₀ hB hκ
    (fun q ↦ hg q.1 q.2) (fun q ↦ hext q.1 q.2) (fun q ↦ hj q.1 q.2) (fun q ↦ hell q.1 q.2)
  let C := ∫ z, A * (2 * japaneseBracket z) ∂graphMetricShiftMeasure
  have hC : 0 ≤ C := integral_nonneg fun z ↦ by positivity [japaneseBracket_pos z]
  refine ⟨C, hC, fun F δ k c n v hk hc hv hvc ↦ ?_⟩
  let H := carrierScale k δ
  have hH (t : ℝ) : 0 < H t := scale_pos hk δ t
  have hHc : Continuous H := scale_continuous k δ
  let U := Fo v
  let χ (z : ST) := graphJoinSignedCutoff (H z.1) z.2
  have hχc : Continuous χ :=
    continuous_graph_join_signed_cutoff.comp ((hHc.comp continuous_fst).prodMk continuous_snd)
  let q (p : ℝ × Space × Space) := graphMetricRootShift (g n p.1) p.2.1 p.2.2 / (graphMetricShiftWeight p.2.1 : ℂ)
  have hqm : Measurable q := (measurable_graphMetricRootShift_family (g n) (hgm n)).div
    (Complex.continuous_ofReal.measurable.comp (measurable_graphMetricShiftWeight.comp measurable_snd.fst))
  have hqA (a z ξ) : ‖q (a, z, ξ)‖ ≤ A * japaneseBracket ξ := by
    obtain ⟨hq, h₀, _, _⟩ := hamp (n, a)
    simpa only [q, Real.rpow_one, h₀] using hq.norm_le z ξ
  let X := (graphJoinMetricSignedPair (g n) F δ k v).1
  have hX : X = timeWeylShiftIntegral graphMetricShiftMeasure q fun z ↦ χ z • U z := by
    funext z
    exact (congrFun (weylFourierOp_weighted_graphMetricRootShift (g n z.1) (fun ξ ↦ χ (z.1, ξ) • U (z.1, ξ)))
      z.2).symm
  -- the amplitude divided by the bracket of the output frequency
  let e (p : ℝ × Space × Space) : ℂ := ((japaneseBracket (p.2.2 + (1 / 2 : ℝ) • p.2.1))⁻¹ : ℝ) * q p
  have hem : Measurable e := (Complex.measurable_ofReal.comp ((lipschitzWith_japaneseBracket.continuous.measurable.comp
    (measurable_snd.snd.add (measurable_snd.fst.const_smul (1 / 2 : ℝ)))).inv)).mul hqm
  have heA (a z x) : ‖e (a, z, x)‖ ≤ A * (2 * japaneseBracket z) := by
    have h₁ := japaneseBracket_pos (x + (1 / 2 : ℝ) • z)
    simp only [e, norm_mul, Complex.norm_real, norm_inv, Real.norm_of_nonneg h₁.le]
    rw [inv_mul_le_iff₀ h₁]
    refine (hqA a z x).trans ((mul_le_mul_of_nonneg_left (bracket_midpoint_le z x) hA).trans_eq ?_)
    ring
  -- the displacement divided by the scale
  let f (x : CT) : ℂ := (H x.1)⁻¹ • v x
  have hHi : Continuous fun x : CT ↦ (H x.1)⁻¹ := (hHc.comp continuous_fst).inv₀ fun x ↦ (hH _).ne'
  obtain ⟨hfm, -, hf₂, hfn⟩ := memLp_scalarSpatialFourier_of_continuous (u := f) (hHi.smul hv.continuous)
    (hvc.mono fun x hx hz ↦ hx (by simp only [f, hz, smul_zero]))
  have hfF (p : ST) : Fo f p = (H p.1)⁻¹ • U p := scalarSpatialFourier_time_smul (fun t ↦ (H t)⁻¹) v p
  let P (p : ST) : ℂ := χ p • Fo f p
  have hPm : Measurable P := hχc.measurable.smul hfm
  obtain ⟨hP₂, hPn⟩ := memLp_and_lpNorm_le_of_bound (C := 1) hPm.aestronglyMeasurable hf₂ zero_le_one fun z ↦ by
    simp only [P]
    rw [norm_smul, Real.norm_of_nonneg (graph_join_signed_cutoff_mem _ _).1, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (graph_join_signed_cutoff_mem _ _).2
  have hT := memLp_timeWeylShiftIntegral (τ := (volume : Measure ℝ)) (ν := graphMetricShiftMeasure) (q := e)
    (A := fun z ↦ A * (2 * japaneseBracket z)) 0 0 hem hPm
    (.of_forall fun a ↦ .of_forall fun z x ↦ by simpa only [Real.rpow_zero, mul_one] using heA a z x)
    (by simpa only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one] using
      integrable_graph_join_metric_linear_moment.const_mul A)
    hC (by simp only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one, C, le_refl])
    (by simpa only [spatialFourierWeight_zero] using hP₂)
  simp only [sub_zero, spatialFourierWeight_zero] at hT
  let T := timeWeylShiftIntegral graphMetricShiftMeasure e P
  have hXT (p : ST) : X p = ((H p.1 * japaneseBracket p.2 : ℝ) : ℂ) * T p := by
    rw [hX]
    simp only [T, timeWeylShiftIntegral, weylShiftIntegral]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    have h₁ := (hH p.1).ne'
    have h₂ := (japaneseBracket_pos p.2).ne'
    have h₃ : p.2 - (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z = p.2 := sub_add_cancel _ _
    simp only [e, P, hfF, h₃, Complex.real_smul]
    push_cast
    field_simp
  have hS : MeasurableSet {x : ST | H x.1 * japaneseBracket x.2 < c} := measurableSet_lt
    ((hHc.measurable.comp measurable_fst).mul
      (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd)) measurable_const
  have hTm : Measurable T := measurable_timeWeylShiftIntegral hem hPm
  have hXm : Measurable X := by
    rw [show X = fun p ↦ ((H p.1 * japaneseBracket p.2 : ℝ) : ℂ) * T p from funext hXT]
    exact (Complex.measurable_ofReal.comp ((hHc.measurable.comp measurable_fst).mul
      (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd))).mul hTm
  refine (memLp_and_lpNorm_le_of_bound (hXm.indicator hS).aestronglyMeasurable hT.1 hc fun p ↦ ?_).2.trans ?_
  · by_cases hp : p ∈ {x : ST | H x.1 * japaneseBracket x.2 < c}
    · rw [indicator_of_mem hp, hXT, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (hH _).le (japaneseBracket_pos _).le)]
      exact mul_le_mul_of_nonneg_right (le_of_lt hp) (norm_nonneg _)
    · rw [indicator_of_notMem hp, norm_zero]
      positivity
  · refine mul_le_mul_of_nonneg_left (hT.2.trans (mul_le_mul_of_nonneg_left ?_ hC)) hc
    rw [one_mul, hfn] at hPn
    exact hPn

end NLW
