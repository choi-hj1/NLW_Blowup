module

public import NLW.Acoustic.OuterChartDataLocal
import NLW.Acoustic.OuterChartDataEquation
import NLW.Acoustic.OuterChartDataInitial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Derivatives of the potential difference by integration

Section 4.4 and the proof of Theorem 2. On the moving graphs the potential difference `g` satisfies
`∂ₛ g = -(d_B / 2) w₁`. Its spatial derivatives at a time `t` are those at the time `s₀` plus the
integral of those of `-(d_B / 2) w₁`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

variable {Ω : Set OuterChartPoint} {g d w : OuterChartPoint → ℝ} {ε : ℝ}

/-- The words in the spatial letters, with these letters as the alphabet. -/
theorem outerPhaseExpand_spatial_word (ε : ℝ) (v : List BootLetter) (f : OuterChartPoint → ℝ) :
    outerChartWord (outerChartLetter ε) (v.map some) f =
      outerChartWord (fun j ↦ ((0 : ℝ), outerChartDirection j)) v f := by
  unfold outerChartWord
  rw [List.map_map]
  rfl

/-- The product rule for the spatial words at one point. -/
theorem outerPhaseExpand_word_mul_le (hd : ContDiff ℝ ∞ d) (hw : ContDiff ℝ ∞ w) {n : ℕ} {A X : ℝ}
    {z : OuterChartPoint} (hA : 0 ≤ A) (hX : 0 ≤ X)
    (hdA : ∀ v : List BootLetter, v.length ≤ n →
      |outerChartWord (outerChartLetter ε) (v.map some) d z| ≤ A)
    (hwX : ∀ v : List BootLetter, v.length ≤ n →
      |outerChartWord (outerChartLetter ε) (v.map some) w z| ≤ X)
    {v : List BootLetter} (hv : v.length ≤ n) :
    |outerChartWord (outerChartLetter ε) (v.map some) (fun q ↦ d q * w q) z| ≤ 2 ^ n * (A * X) := by
  rw [outerPhaseExpand_spatial_word]
  refine abs_outerChartWord_mul_le hd hw hA hX (fun u hu ↦ ?_) (fun u hu ↦ ?_) hv
  · rw [← outerPhaseExpand_spatial_word ε]
    exact hdA u hu
  · rw [← outerPhaseExpand_spatial_word ε]
    exact hwX u hu

/-- The equation `∂ₛ g = -(d w) / 2` commutes with the spatial words: at the points of the open set
`Ω`, where `g` is smooth and satisfies it, for smooth `d` and `w`. -/
theorem outerPhaseExpand_word_hasDerivAt (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ ∞ g Ω) (hd : ContDiff ℝ ∞ d)
    (hw : ContDiff ℝ ∞ w) (hgt : ∀ z ∈ Ω, outerChartTime g z = -(d z * w z) / 2)
    (v : List BootLetter) {z : OuterChartPoint} (hz : z ∈ Ω) :
    HasDerivAt (fun t ↦ outerChartWord (outerChartLetter ε) (v.map some) g (t, z.2))
      (-(1 / 2) * outerChartWord (outerChartLetter ε) (v.map some) (fun q ↦ d q * w q) z) z.1 := by
  obtain ⟨f, hf, he⟩ := outerChart_exists_germ hΩ hg hz
  obtain ⟨V, hV, hVo, hzV⟩ := eventually_nhds_iff.mp (he.and (hΩ.mem_nhds hz))
  set δ := outerChartLetter ε
  set u := v.map some
  -- Near the point `g` is a smooth function, for which the derivatives commute.
  have hword : EqOn (outerChartWord δ u f) (outerChartWord δ u g) V :=
    outerChartWord_congr_of_isOpen hVo (fun x hx ↦ (hV x hx).1) u
  have htime : EqOn (outerChartTime f) (fun q ↦ -(1 / 2) * (d q * w q)) V := by
    intro x hx
    have h₁ : f =ᶠ[𝓝 x] g := by
      filter_upwards [hVo.mem_nhds hx] with y hy using (hV y hy).1
    have h₂ : outerChartTime f x = outerChartTime g x :=
      congrArg (fun L : OuterChartPoint →L[ℝ] ℝ ↦ L (1, 0)) h₁.fderiv_eq
    rw [h₂, hgt x (hV x hx).2]
    ring
  have hdw : ContDiff ℝ ∞ fun q ↦ d q * w q := hd.mul hw
  have h₁ : outerChartTime (outerChartWord δ u f) z =
      -(1 / 2) * outerChartWord δ u (fun q ↦ d q * w q) z := by
    have h₂ : outerChartWord δ u (outerChartTime f) z = outerChartTime (outerChartWord δ u f) z :=
      congrFun (outerChartWord_directional hf u (1, 0)) z
    rw [← h₂, outerChartWord_congr_of_isOpen hVo htime u hzV, outerChartWord_const_mul _ hdw]
  have h₃ := hasDerivAt_outerChartTime (contDiff_outerChartWord (δ := δ) hf u) z
  rw [h₁] at h₃
  refine h₃.congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun t : ℝ ↦ ((t, z.2) : OuterChartPoint)) z.1 := by fun_prop
  filter_upwards [hc.eventually (hVo.mem_nhds hzV)] with t ht
  exact (hword ht).symm

/-- The spatial words of length at most `n` of the potential difference at the time `t` are at most
those at `s₀` plus `2^n A X (t - s₀)`, where `A` and `X` bound the spatial words of length at most
`n` of `d` and `w` for the times between `s₀` and `t`. The segment lies in the open set where the
equation holds. -/
theorem outerPhaseExpand_word_le (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ ∞ g Ω) (hd : ContDiff ℝ ∞ d)
    (hw : ContDiff ℝ ∞ w) (hgt : ∀ z ∈ Ω, outerChartTime g z = -(d z * w z) / 2) {s₀ t : ℝ} (hst : s₀ ≤ t)
    {Y : InwardTraceParameters} (hseg : ∀ s ∈ Icc s₀ t, ((s, Y) : OuterChartPoint) ∈ Ω) {n : ℕ} {A X : ℝ}
    (hA : 0 ≤ A) (hX : 0 ≤ X)
    (hdA : ∀ s ∈ Icc s₀ t, ∀ v : List BootLetter, v.length ≤ n →
      |outerChartWord (outerChartLetter ε) (v.map some) d (s, Y)| ≤ A)
    (hwX : ∀ s ∈ Icc s₀ t, ∀ v : List BootLetter, v.length ≤ n →
      |outerChartWord (outerChartLetter ε) (v.map some) w (s, Y)| ≤ X)
    {v : List BootLetter} (hv : v.length ≤ n) :
    |outerChartWord (outerChartLetter ε) (v.map some) g (t, Y)| ≤
      |outerChartWord (outerChartLetter ε) (v.map some) g (s₀, Y)| + 2 ^ n * (A * X) * (t - s₀) := by
  let φ : ℝ → ℝ := fun s ↦ outerChartWord (outerChartLetter ε) (v.map some) g (s, Y)
  have hφ (s : ℝ) (hs : s ∈ Icc s₀ t) := outerPhaseExpand_word_hasDerivAt (ε := ε) hΩ hg hd hw hgt v
    (hseg s hs)
  have hbound (s : ℝ) (hs : s ∈ Icc s₀ t) : ‖-(1 / 2) * outerChartWord (outerChartLetter ε) (v.map some)
      (fun q ↦ d q * w q) (s, Y)‖ ≤ 2 ^ n * (A * X) := by
    have h₁ := outerPhaseExpand_word_mul_le (ε := ε) hd hw hA hX (hdA s hs) (hwX s hs) hv
    rw [Real.norm_eq_abs, abs_mul]
    have h₂ : |(-(1 / 2) : ℝ)| = 1 / 2 := by norm_num
    rw [h₂]
    have h₃ := abs_nonneg (outerChartWord (outerChartLetter ε) (v.map some) (fun q ↦ d q * w q) (s, Y))
    linarith only [h₁, h₃]
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := φ) (C := 2 ^ n * (A * X))
    (fun s hs ↦ (hφ s hs).hasDerivWithinAt) (fun s hs ↦ hbound s ⟨hs.1, hs.2.le⟩) t ⟨hst, le_rfl⟩
  rw [Real.norm_eq_abs] at h
  have h₁ := abs_sub_abs_le_abs_sub (φ t) (φ s₀)
  change |φ t| ≤ |φ s₀| + _
  linarith only [h, h₁]

end NLW
