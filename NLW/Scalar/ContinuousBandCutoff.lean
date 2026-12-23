module

public import NLW.Scalar.LiftedStationary
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! # Smooth band localization for continuous selectors

A smooth cutoff on the ambient space is locally constant off the two
frequency gaps. When both gaps are null, multiplying a test by this cutoff
recovers the first-order stationary pairing on the closed band.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous frequency selector has a smooth cutoff supported strictly
inside the expanded band. Outside both open gaps the cutoff agrees on a
neighborhood with the value of the closed-band indicator at the center. -/
theorem exists_smooth_continuous_band_cutoff [FiniteDimensional ℝ E]
    {k : E → ℝ} {a b wa wb : ℝ} (hk : Continuous k)
    (hwa : 0 < wa) (hwb : 0 < wb) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ range χ ⊆ Icc 0 1 ∧
      tsupport χ ⊆ {x | a - wa < k x ∧ k x < b + wb} ∧
      ∀ x, wa ≤ |k x - a| → wb ≤ |k x - b| →
        χ =ᶠ[𝓝 x] fun _ ↦ {y | a ≤ k y ∧ k y ≤ b}.indicator (fun _ ↦ (1 : ℝ)) x := by
  let U : Set E := {x | a - wa / 2 < k x ∧ k x < b + wb / 2}
  let K : Set E := {x | a - wa / 4 ≤ k x ∧ k x ≤ b + wb / 4}
  let S : Set E := {x | a - wa / 2 ≤ k x ∧ k x ≤ b + wb / 2}
  have hU : IsOpen U := (isOpen_lt continuous_const hk).inter (isOpen_lt hk continuous_const)
  have hK : IsClosed K := (isClosed_le continuous_const hk).inter (isClosed_le hk continuous_const)
  have hS : IsClosed S := (isClosed_le continuous_const hk).inter (isClosed_le hk continuous_const)
  have hKU : K ⊆ U := by
    rintro x ⟨hl, hu⟩
    exact ⟨by linarith only [hl, hwa], by linarith only [hu, hwb]⟩
  obtain ⟨χ, hχ, hχrange, hχsupp, hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hU hK hKU
  have hχS : tsupport χ ⊆ S := by
    change closure (Function.support χ) ⊆ S
    rw [hχsupp]
    exact closure_minimal (fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩) hS
  refine ⟨χ, hχ, hχrange, hχS.trans ?_, ?_⟩
  · rintro x ⟨hl, hu⟩
    exact ⟨by linarith only [hl, hwa], by linarith only [hu, hwb]⟩
  · intro x hxa hxb
    by_cases hx : x ∈ {y | a ≤ k y ∧ k y ≤ b}
    · rw [indicator_of_mem hx]
      have hl : a - wa / 4 < k x := by linarith only [hx.1, hwa]
      have hu : k x < b + wb / 4 := by linarith only [hx.2, hwb]
      filter_upwards [continuousAt_const.eventually_lt hk.continuousAt hl,
        hk.continuousAt.eventually_lt continuousAt_const hu] with y hyl hyu
      exact (hχone y).mp ⟨hyl.le, hyu.le⟩
    · rw [indicator_of_notMem hx]
      have hxS : x ∈ Sᶜ := by
        intro hSx
        apply hx
        rcases le_abs.mp hxa with ha | ha
        · rcases le_abs.mp hxb with hb | hb
          · exfalso
            linarith only [hb, hSx.2, hwb]
          · exact ⟨by linarith only [ha, hwa], by linarith only [hb, hwb]⟩
        · exfalso
          linarith only [ha, hSx.1, hwa]
      filter_upwards [hS.isOpen_compl.mem_nhds hxS] with y hy
      exact Function.notMem_support.mp fun h ↦ hy (hχS (subset_tsupport χ h))

variable [MeasurableSpace E] [BorelSpace E]

/-- A cutoff with the closed-band indicator's local values off two null gaps
localizes the stationary pairing for every test. Local equality of tests
gives equality of their Fréchet derivatives at the point of evaluation. -/
theorem integral_stationaryIntegrand_mul_eq_restrict_band
    {μ : Measure E} {Z : E → E} {q f k χ : E → ℝ} {a b wa wb : ℝ}
    (hk : Continuous k)
    (ha : μ {x | |k x - a| < wa} = 0) (hb : μ {x | |k x - b| < wb} = 0)
    (hχ : ∀ x, wa ≤ |k x - a| → wb ≤ |k x - b| →
      χ =ᶠ[𝓝 x] fun _ ↦ {y | a ≤ k y ∧ k y ≤ b}.indicator (fun _ ↦ (1 : ℝ)) x) :
    (∫ x, stationaryIntegrand Z q (χ * f) x ∂μ) =
      ∫ x in {x | a ≤ k x ∧ k x ≤ b}, stationaryIntegrand Z q f x ∂μ := by
  let B : Set E := {x | a ≤ k x ∧ k x ≤ b}
  have hB : MeasurableSet B :=
    (measurableSet_le measurable_const hk.measurable).inter
      (measurableSet_le hk.measurable measurable_const)
  have hgap {c w : ℝ} (h : μ {x | |k x - c| < w} = 0) :
      ∀ᵐ x ∂μ, w ≤ |k x - c| := by
    rw [ae_iff]
    simpa only [not_le] using h
  change (∫ x, stationaryIntegrand Z q (χ * f) x ∂μ) =
    ∫ x in B, stationaryIntegrand Z q f x ∂μ
  rw [← integral_indicator hB]
  apply integral_congr_ae
  filter_upwards [hgap ha, hgap hb] with x hxa hxb
  have hnear := hχ x hxa hxb
  change χ =ᶠ[𝓝 x] (fun _ ↦ B.indicator (fun _ ↦ (1 : ℝ)) x) at hnear
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx] at hnear
    have htest : χ * f =ᶠ[𝓝 x] f := by
      filter_upwards [hnear] with y hy
      change χ y * f y = f y
      rw [hy, one_mul]
    rw [indicator_of_mem hx, stationaryIntegrand, stationaryIntegrand,
      htest.fderiv_eq, htest.eq_of_nhds]
  · rw [indicator_of_notMem hx] at hnear
    have htest : χ * f =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [hnear] with y hy
      change χ y * f y = 0
      rw [hy, zero_mul]
    rw [indicator_of_notMem hx, stationaryIntegrand, htest.fderiv_eq,
      htest.eq_of_nhds, fderiv_const_apply]
    simp only [zero_apply, mul_zero, add_zero]

end NLW
