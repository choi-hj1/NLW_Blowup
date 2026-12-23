module

public import NLW.Acoustic.GraphJoinSignedMetric

import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Acoustic.GraphJoinRealizedSigned
import all NLW.Acoustic.GraphJoinSignedMetric
import all NLW.Scalar.FreeFrequency
import all NLW.Scalar.GraphMetricGradientSaturation
import NLW.Acoustic.VanishCloseFixedRowsLinear
import NLW.Acoustic.VanishCloseRowsEvolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The metric displacement below its cutoff

Sections 8.3 and 8.11: the first field of the signed pair is the metric root applied to the
displacement at frequencies `H Λ ≥ 1`. The root is not local in the frequency, but its shifts decay,
so its part with `H ⟨ξ⟩ < 1 / (4 π)` is at most `C k` times the inverse-scale norm `‖H⁻¹v‖`.

* `exists_lowActual_root_low_le`: the bound, uniform in a family of metrics.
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

/-- The cutoff at an input frequency vanishes if the output frequency and the shift are small. -/
private theorem cutoff_eq_zero {H : ℝ} (hH : 0 < H) {x z : Space} (hx : H * japaneseBracket x < 1 / (4 * Real.pi))
    (hz : ¬ 1 ≤ 4 * Real.pi * H * (1 + ‖z‖)) : graphJoinSignedCutoff H (x - z) = 0 := by
  refine graph_join_signed_cutoff_zero ?_
  have hπ := Real.pi_pos
  have h₁ := fixedRows_bracket_le_two_pi (x - z)
  have h₂ : japaneseBracket (x - z) ≤ japaneseBracket x + ‖z‖ := by
    have h := lipschitzWith_japaneseBracket.dist_le_mul (x - z) x
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg] at h
    linarith only [h, le_abs_self (japaneseBracket (x - z) - japaneseBracket x)]
  have h₃ : 4 * Real.pi * (H * japaneseBracket x) < 1 := by
    have h := mul_lt_mul_of_pos_left hx (by positivity : 0 < 4 * Real.pi)
    rwa [mul_one_div_cancel (by positivity)] at h
  have h₄ := mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2 * Real.pi)))
    hH.le
  have h₅ : 0 < 4 * Real.pi * H := by positivity
  push Not at hz
  linarith only [h₃, h₄, h₅, hz]

/-- The metric displacement at frequencies with `H ⟨ξ⟩ < 1 / (4 π)`. -/
theorem exists_lowActual_root_low_le (g : ℕ → ℝ → Fin 3 → Fin 3 → Space → ℝ)
    {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K) {B κ : ℝ} (hB : 0 < B) (hκ : 0 < κ)
    (hg : ∀ i a j k, ContDiff ℝ ∞ (g i a j k))
    (hgm : ∀ i j k, Measurable (fun p : ST ↦ g i p.1 j k p.2))
    (hext : ∀ i a j k y, y ∉ K → g i a j k y = if j = k then 1 else 0)
    (hj : ∀ i a j k n, n ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ n (g i a j k) y‖ ≤ B)
    (hell : ∀ i a y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ j, ∑ k, g i a j k y * (ξ j * ξ k)) :
    ∃ C, 0 ≤ C ∧ ∀ (F : AdjointProfiles 3 (2 * Real.pi)) {δ k outer : ℝ} (n : ℕ) {v : CT → ℂ}, 0 < k → 0 ≤ δ →
      IsAdjointTest (graphJoinTestBall outer) v →
      lpNorm ({x : ST | carrierScale k δ x.1 * japaneseBracket x.2 < 1 / (4 * Real.pi)}.indicator
        (graphJoinMetricSignedPair (g n) F δ k v).1) 2 MST ≤
          k * (C * adjointInverseScaleNorm (carrierScale k δ) v) := by
  obtain ⟨A, hA, hamp⟩ := exists_graph_join_metric_root_amplitude_bounds
    (fun q : ℕ × ℝ ↦ g q.1 q.2) hK hy₀ hB hκ
    (fun q ↦ hg q.1 q.2) (fun q ↦ hext q.1 q.2) (fun q ↦ hj q.1 q.2) (fun q ↦ hell q.1 q.2)
  have hπ := Real.pi_pos
  let C := ∫ z, 2 * A * (1 + ‖z‖) ^ 2 ∂graphMetricShiftMeasure
  have hC : 0 ≤ C := integral_nonneg fun z ↦ by positivity
  refine ⟨C, hC, fun F δ k outer n v hk hδ hvt ↦ ?_⟩
  obtain ⟨hv, hvc, -⟩ := id hvt
  let H := carrierScale k δ
  have hH (t : ℝ) : 0 < H t := scale_pos hk δ t
  have hHk {t : ℝ} (ht : 0 < t) : H t ≤ k := (carrierScale_mem_Icc hk.le hδ ht.le).2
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
  -- the shifts which reach the low output frequencies
  let W : Set (ℝ × Space × Space) := {p | 0 < p.1 ∧ 1 ≤ 4 * Real.pi * H p.1 * (1 + ‖p.2.1‖)}
  have hW : MeasurableSet W := (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_le measurable_const (((hHc.measurable.comp measurable_fst).const_mul _).mul
      (measurable_snd.fst.norm.const_add 1)))
  -- the amplitude divided by the bracket of the output frequency and by the scale
  let e₀ (p : ℝ × Space × Space) : ℂ := ((k * (4 * Real.pi) * japaneseBracket (p.2.2 + (1 / 2 : ℝ) • p.2.1))⁻¹ : ℝ) * q p
  let e := W.indicator e₀
  have he₀m : Measurable e₀ := (Complex.measurable_ofReal.comp (((lipschitzWith_japaneseBracket.continuous.measurable.comp
    (measurable_snd.snd.add (measurable_snd.fst.const_smul (1 / 2 : ℝ)))).const_mul _).inv)).mul hqm
  have hem : Measurable e := he₀m.indicator hW
  have heA (a z x) : ‖e (a, z, x)‖ ≤ 2 * A * (1 + ‖z‖) ^ 2 := by
    by_cases hp : (a, z, x) ∈ W
    · have h₁ := japaneseBracket_pos (x + (1 / 2 : ℝ) • z)
      have h₂ : 1 ≤ k * (4 * Real.pi) * (1 + ‖z‖) := by
        refine hp.2.trans ?_
        have h := mul_le_mul_of_nonneg_left (hHk hp.1) (by positivity : 0 ≤ 4 * Real.pi * (1 + ‖z‖))
        linarith only [h]
      have h₃ := japaneseBracket_le_one_add_norm z
      simp only [e, e₀, indicator_of_mem hp]
      rw [norm_mul, Complex.norm_real, norm_inv, Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ (by positivity)]
      have h₄ := (hqA a z x).trans (mul_le_mul_of_nonneg_left (bracket_midpoint_le z x) hA)
      have h₅ : A * (2 * japaneseBracket z * japaneseBracket (x + (1 / 2 : ℝ) • z)) ≤
          A * (2 * (1 + ‖z‖) * japaneseBracket (x + (1 / 2 : ℝ) • z)) := by gcongr
      have h₆ := mul_le_mul_of_nonneg_right h₂
        (by positivity : 0 ≤ A * (2 * (1 + ‖z‖) * japaneseBracket (x + (1 / 2 : ℝ) • z)))
      refine (h₄.trans h₅).trans ?_
      rw [one_mul] at h₆
      refine h₆.trans_eq ?_
      ring
    · simp only [e, indicator_of_notMem hp, norm_zero]
      positivity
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
    (A := fun z ↦ 2 * A * (1 + ‖z‖) ^ 2) 0 0 hem hPm
    (.of_forall fun a ↦ .of_forall fun z x ↦ by simpa only [Real.rpow_zero, mul_one] using heA a z x)
    (by simpa only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one] using
      integrable_graphMetricShiftMeasure_shift_square.const_mul (2 * A))
    hC (by simp only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one, C, le_refl])
    (by simpa only [spatialFourierWeight_zero] using hP₂)
  simp only [sub_zero, spatialFourierWeight_zero] at hT
  let T := timeWeylShiftIntegral graphMetricShiftMeasure e P
  let S : Set ST := {x | H x.1 * japaneseBracket x.2 < 1 / (4 * Real.pi)}
  have hXT (p : ST) (hp : p ∈ S) :
      X p = ((H p.1 * (k * (4 * Real.pi) * japaneseBracket p.2) : ℝ) : ℂ) * T p := by
    rw [hX]
    simp only [T, timeWeylShiftIntegral, weylShiftIntegral]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    have h₁ := (hH p.1).ne'
    have h₂ := (japaneseBracket_pos p.2).ne'
    have h₃ : p.2 - (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z = p.2 := sub_add_cancel _ _
    by_cases hz : (p.1, z, p.2 - (1 / 2 : ℝ) • z) ∈ W
    · simp only [e, indicator_of_mem hz, e₀, P, hfF, h₃, Complex.real_smul]
      push_cast
      field_simp
    · have h₄ : χ (p.1, p.2 - z) • U (p.1, p.2 - z) = 0 := by
        by_cases ht : 0 < p.1
        · rw [show χ (p.1, p.2 - z) = 0 from cutoff_eq_zero (hH _) hp fun h ↦ hz ⟨ht, h⟩, zero_smul]
        · rw [show U (p.1, p.2 - z) = 0 from graph_join_signed_fourier_zero hvt (not_lt.mp ht), smul_zero]
      simp only [e, indicator_of_notMem hz, zero_mul, mul_zero]
      rw [h₄, mul_zero]
  have hS : MeasurableSet S := measurableSet_lt
    ((hHc.measurable.comp measurable_fst).mul
      (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd)) measurable_const
  have hTm : Measurable T := measurable_timeWeylShiftIntegral hem hPm
  have hXm : Measurable X := by
    rw [hX]
    exact measurable_timeWeylShiftIntegral hqm (hχc.measurable.smul (measurable_scalarSpatialFourier hv.continuous))
  refine (memLp_and_lpNorm_le_of_bound (hXm.indicator hS).aestronglyMeasurable hT.1 hk.le fun p ↦ ?_).2.trans ?_
  · by_cases hp : p ∈ S
    · have h₁ := mul_pos (hH p.1) (japaneseBracket_pos p.2)
      rw [indicator_of_mem hp, hXT p hp, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (hH _).le (mul_nonneg (by positivity) (japaneseBracket_pos _).le))]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h₂ := mul_le_mul_of_nonneg_left (le_of_lt (show H p.1 * japaneseBracket p.2 < 1 / (4 * Real.pi) from hp))
        (by positivity : 0 ≤ k * (4 * Real.pi))
      refine (le_of_eq (by ring)).trans (h₂.trans_eq ?_)
      field_simp
    · rw [indicator_of_notMem hp, norm_zero]
      positivity
  · refine mul_le_mul_of_nonneg_left (hT.2.trans (mul_le_mul_of_nonneg_left ?_ hC)) hk.le
    rw [one_mul, hfn] at hPn
    exact hPn

end NLW
