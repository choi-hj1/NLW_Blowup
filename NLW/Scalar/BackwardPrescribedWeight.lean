module

public import NLW.Scalar.BackwardWeightedTests

import all NLW.Scalar.BackwardWeightedTests

/-! # Backward test bounds at a prescribed baseline

The unit-rate Volterra estimate applies at any baseline once the logarithmic
slopes of the four weights dominate the growth rates of the slice energies.
-/

public section

open Filter FourierTransform MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform

namespace NLW

variable {h δ γ a : ℝ} {A t : ℕ → ℝ} {C : ℤ → ℝ}

local notation "U" => backwardWaveWeight h δ γ A t

/-- For a compact smooth wave test, the pointwise backward slice estimate
gives the four weighted joint estimates at a prescribed baseline. The
logarithmic slope bound provides unit-rate decay of the weighted kernel. -/
theorem backward_wave_test_weighted_pair_bounds_of_slope
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (ha : Real.log h / δ < a) (hC : ∀ p ∈ backwardWavePairs, 0 ≤ C p.1)
    (hslope : ∀ p ∈ backwardWavePairs, ∀ b ∈ Ioi a,
      C p.1 + 1 ≤ deriv (fun s ↦ Real.log (U p.2 s)) b)
    {B : ℝ × Space → Space} {c : ℝ × Space → ℝ} {d : Fin 3 → Fin 3 → ℝ × Space → ℝ}
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (v : backwardWaveTestSpace) :
    let P := fun q : ℝ × Space ↦ 𝓕 (fun y ↦ backwardTestWave B c d v.val (q.1, y)) q.2
    let u := fun q : ℝ × Space ↦ 𝓕 (fun y ↦ v.val (q.1, y)) q.2
    let du := fun q : ℝ × Space ↦ 𝓕 (fun y ↦ fderiv ℝ v.val (q.1, y) (1, 0)) q.2
    (∀ p ∈ backwardWavePairs, ∀ b ∈ Ioi a,
      backwardSobolevSliceNorm p.1 u b + backwardSobolevSliceNorm (p.1 - 1) du b ≤
        C p.1 * ∫ s in Ioi b, Real.exp (C p.1 * (s - b)) *
          backwardSobolevSliceNorm (p.1 - 1) P s) →
    ∀ p ∈ backwardWavePairs,
      MemLp (fun q ↦ backwardCoordinateWeight U 0 p q • u q) 2 (sourceTailMeasure a) ∧
      MemLp (fun q ↦ backwardCoordinateWeight U 1 p q • du q) 2 (sourceTailMeasure a) ∧
      lpNorm (fun q ↦ backwardCoordinateWeight U 0 p q • u q) 2 (sourceTailMeasure a) +
        lpNorm (fun q ↦ backwardCoordinateWeight U 1 p q • du q) 2 (sourceTailMeasure a) ≤
        (2 * C p.1) * lpNorm (fun q ↦ backwardCoordinateWeight U 1 p q • P q) 2
          (sourceTailMeasure a) := by
  intro P u du hback
  have hv : ContDiff ℝ ∞ v.val ∧ HasCompactSupport v.val := v.property
  have hvd : ContDiff ℝ ∞ (fun q ↦ fderiv ℝ v.val q (1, 0)) :=
    (hv.1.fderiv_right (by simp)).clm_apply contDiff_const
  have hvdc := hv.2.fderiv_apply ℝ (1, 0)
  have hw := contDiff_backwardTestWave hB hc hd hv.1
  have hsource : MemLp (backwardEncode U 1 P) 2 (sourceTailMeasure a) := by
    rw [← backwardSourceMeasure_eq_sourceTailMeasure]
    have hmem := memLp_encoded_backwardWaveTestOperator (γ := γ)
      hB hc hd hh hδ ht hA ha v.val hv.1 hv.2
    refine hmem.ae_eq (.of_forall fun q ↦ ?_)
    rw [backwardEncode, backwardEncode, SchwartzMap.fourier_coe]
    congr 1
    exact congrArg (fun f : Space → ℂ ↦ 𝓕 f q.2)
      (funext (backwardWaveTestOperator_apply hB hc hd hv.1 hv.2 q.1))
  have hU (p : ℤ × ℤ) (_ : p ∈ backwardWavePairs) : Measurable (U p.2) :=
    measurable_backwardWaveWeight ht hA p.2
  have hpos := ae_backwardWaveWeight_pos_sourceTail (γ := γ) (A := A) (t := t) hh hδ ha.le
  have hsub : Ioi a ⊆ Ioi (Real.log h / δ) := Ioi_subset_Ioi ha.le
  intro p hp
  refine backward_coordinate_memLp_and_norm_le_of_slice_bound (hC p hp) (hU p hp)
    (fun _ hb ↦ backwardWaveWeight_pos hh hδ (hsub hb))
    (((contDiffOn_log_backwardWaveWeight hh hδ ht hA).differentiableOn (by simp)).mono hsub)
    (hslope p hp)
    (measurable_test_fourier hw.continuous.measurable)
    (measurable_test_fourier hv.1.continuous.measurable)
    (measurable_test_fourier hvd.continuous.measurable)
    (.of_forall fun b ↦ ⟨compact_fourier_slice_memLp hv.1 hv.2 b p.1,
      compact_fourier_slice_memLp hvd hvdc b (p.1 - 1)⟩)
    ((memLp_backwardEncode_iff hU hpos).mp hsource p hp)
    ((ae_restrict_mem measurableSet_Ioi).mono fun b hb ↦ hback p hp b hb)

/-- At the paper baseline `100 * δ`, one common start beyond any prescribed time suffices for all
four coordinate bounds on every later tail. The start depends on the schedule and the slice growth
constants. -/
theorem exists_backward_wave_test_weighted_pair_bounds_tail
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (hC : ∀ p ∈ backwardWavePairs, 0 ≤ C p.1) (a₀ : ℝ) :
    ∃ a ≥ a₀, ∀ b ≥ a,
      ∀ {B : ℝ × Space → Space} {c : ℝ × Space → ℝ} {d : Fin 3 → Fin 3 → ℝ × Space → ℝ},
      ContDiff ℝ ∞ B → ContDiff ℝ ∞ c → (∀ i j, ContDiff ℝ ∞ (d i j)) →
      ∀ v : backwardWaveTestSpace,
      let weight := backwardWaveWeight h δ (100 * δ) A t
      let P := fun q : ℝ × Space ↦ 𝓕 (fun y ↦ backwardTestWave B c d v.val (q.1, y)) q.2
      let u := fun q : ℝ × Space ↦ 𝓕 (fun y ↦ v.val (q.1, y)) q.2
      let du := fun q : ℝ × Space ↦ 𝓕 (fun y ↦ fderiv ℝ v.val (q.1, y) (1, 0)) q.2
      (∀ p ∈ backwardWavePairs, ∀ r ∈ Ioi b,
        backwardSobolevSliceNorm p.1 u r + backwardSobolevSliceNorm (p.1 - 1) du r ≤
          C p.1 * ∫ s in Ioi r, Real.exp (C p.1 * (s - r)) *
            backwardSobolevSliceNorm (p.1 - 1) P s) →
      ∀ p ∈ backwardWavePairs,
        MemLp (fun q ↦ backwardCoordinateWeight weight 0 p q • u q) 2 (sourceTailMeasure b) ∧
        MemLp (fun q ↦ backwardCoordinateWeight weight 1 p q • du q) 2 (sourceTailMeasure b) ∧
        lpNorm (fun q ↦ backwardCoordinateWeight weight 0 p q • u q) 2 (sourceTailMeasure b) +
          lpNorm (fun q ↦ backwardCoordinateWeight weight 1 p q • du q) 2 (sourceTailMeasure b) ≤
          (2 * C p.1) * lpNorm (fun q ↦ backwardCoordinateWeight weight 1 p q • P q) 2
            (sourceTailMeasure b) := by
  obtain ⟨a, ha, htail⟩ := exists_backward_wave_weight_tail (γ := 100 * δ) hh hδ ht hA C
    (max a₀ (Real.log h / δ + 1))
  refine ⟨a, (le_max_left _ _).trans ha, ?_⟩
  intro b hb B c d hB hc hd v
  have hlate : Real.log h / δ < b :=
    (lt_add_one _).trans_le ((le_max_right _ _).trans (ha.trans hb))
  exact backward_wave_test_weighted_pair_bounds_of_slope (γ := 100 * δ) hh hδ ht hA hlate hC
    (fun p hp r hr ↦ ((htail p hp).2.2 r (Ioi_subset_Ioi hb hr)).le) hB hc hd v

end NLW
