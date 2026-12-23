module

public import NLW.Acoustic.VanishCloseHighFaceActual
public import NLW.Acoustic.VanishCloseHighFaceUniform

import all NLW.Acoustic.VanishCloseHighFaceActual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Limits of the two pairings of the signed equation

Section 8.7, (8.13) on the face `k = ∞`: the pairings of the signed modes with the bracket of the
root of the metric with the test, and with the slow derivative of the test with the damping,
converge to the integrals of the limiting symbols against the two sign measures, under the
hypotheses on the coefficients, the signed modes and the cutoffs.

* `VanishCloseHighModes`: the hypotheses on the signed modes which are used.
* `tendsto_highFamily_pairing`: the limit for symbols which are functions of the chart point.
* `tendsto_highRoot_pairing`, `tendsto_highSlow_pairing`: the two limits.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "RayR" => ResolvedRayPhase Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "νs" => highSignedShiftMeasure
local notation "Slice" => ℝ → Space → Space → ℂ
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- The conditions on a test of the states: it is smooth, zero for slot `r < r₀` and outside the
ball of radius `outer + 1`, and it vanishes together with its derivative where the spatial cutoff of
the extraction is zero. -/
structure VanishCloseHighTest {outer : ℝ} (ho : 0 < outer) (r₀ : ℝ) (f : RayR → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  radius : ∀ q : RayR, q.2.2.1 < r₀ → f q = 0
  ball : ∀ q : RayR, q.2.1 ∉ closedBall (0 : Space) (outer + 1) → f q = 0
  cutoff : ∀ q : RayR, graphSourceCutoff ho (lt_add_one outer) q.2.1 = 0 →
    f q = 0 ∧ fderiv ℝ f q = 0

namespace VanishCloseHighTest

variable {outer : ℝ} {ho : 0 < outer} {r₀ : ℝ} {f : RayR → ℝ} (hf : VanishCloseHighTest ho r₀ f)

include hf

theorem fderiv_radius {q : RayR} (hq : q.2.2.1 < r₀) : fderiv ℝ f q = 0 := by
  have h : f =ᶠ[𝓝 q] fun _ ↦ 0 := by
    filter_upwards [continuous_snd.snd.fst.continuousAt.eventually (gt_mem_nhds hq)] with q' hq'
    exact hf.radius q' hq'
  rw [h.fderiv_eq]
  exact fderiv_const_apply 0

omit hf in
/-- The chart functions are zero where the test and its derivative are zero. -/
theorem chart_zero {c : ℝ} (Ω : ℝ × ℝ) (δ d : ℝ) {x : HighChart} (h : f (x.point c) = 0)
    (h' : fderiv ℝ f (x.point c) = 0) :
    highChartRoot c f x = 0 ∧ highChartSlow c Ω δ d f x = 0 := by
  unfold highChartRoot highChartSlow
  rw [h, h']
  change _ * (0 : ℝ) - 0 * _ = 0 ∧ _ * (0 : ℝ) - 0 * _ + _ * (_ * 0) = 0
  simp only [mul_zero, zero_mul, sub_zero, add_zero, and_self]

end VanishCloseHighTest

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g)

/-- The hypotheses on the comparison metric and on the signed modes which enter the limits: the
comparison metric is smooth and elliptic, the fields are square integrable, the modes are measurable
and leave every bounded set of
frequencies, and the sign measures are carried by unit directions and by the ball of the tests. -/
structure VanishCloseHighModes (κc : ℝ) : Prop where
  κ_pos : 0 < κc
  smooth : ContDiff ℝ ∞ Bcomp
  elliptic : ∀ p ∈ weylPhaseTorus, ∀ y x, κc * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x)
  fields : ∀ m, let l := S.σ m
    let X := (graphJoinMetricSignedPair (g (S.h l) (S.s l)) (F (S.h l)) δ (S.k l) (S.v l)).1
    let Y := (graphJoinSignedBracketPair (F (S.h l)) δ (S.k l) (S.v l)).2
    (Measurable X ∧ MemLp X 2 MFT) ∧ (Measurable Y ∧ MemLp Y 2 MFT)
  measurable : ∀ plus m, Measurable (S.bandMode m plus)
  free : ∀ plus, free_of_bounded_frequencies MFT fun m ↦ S.bandMode m plus
  direction : ∀ᵐ x ∂(S.μPlus + S.μMinus), ‖x.val.2.2.1‖ = 1
  ball : ∀ᵐ x ∂(S.μPlus + S.μMinus), ‖x.val.2.1‖ ≤ outer

/-- The conditions on the cutoffs in time and in the frequency: `χ m` is smooth, compactly supported
in `highTimes` and at most one in absolute value; for large `m` it is one near the times of the
member; it is zero at the members with `k₀ < k (σ m)`; and `T m ≥ 1` are frequencies with the tail
property of `exists_frequency_tail`. -/
structure VanishCloseHighCutoffs (k₀ : ℝ) (χ : ℕ → ℝ → ℝ) (T : ℕ → ℝ) : Prop where
  smooth : ∀ m, ContDiff ℝ ∞ (χ m)
  compact : ∀ m, HasCompactSupport (χ m)
  times : ∀ m, tsupport (χ m) ⊆ S.highTimes m
  bounded : ∀ m t, |χ m t| ≤ 1
  one : ∀ᶠ m in atTop, ∀ t ∈ S.bandTimeSupport m, χ m =ᶠ[𝓝 t] fun _ ↦ 1
  small : ∀ m, k₀ < S.k (S.σ m) → χ m = 0
  one_le : ∀ m, 1 ≤ T m
  tail : ∀ (plus : Bool) (q : ℕ → Slice) (A : ℝ),
    (∀ n t z ξ, ‖q n t z ξ‖ ≤ A) → (∀ n t z ξ, J ξ < T n → q n t z ξ = 0) →
      Tendsto (fun n ↦ graphJoinMidpointPairing νs (q n) (S.bandMode n plus) (S.bandMode n plus))
        atTop (𝓝 0)

variable {S} {L : GraphJoinPlateauLimitSymbols (outer + 1)} {M κ κc : ℝ}

theorem VanishCloseHighCutoffs.positive {k₀ : ℝ} {χ : ℕ → ℝ → ℝ} {T : ℕ → ℝ}
    (hT : S.VanishCloseHighCutoffs k₀ χ T) (m : ℕ) : tsupport (χ m) ⊆ Ioi (0 : ℝ) :=
  fun _ ht ↦ (hT.times m ht).1

/-- Section 8.7, for (8.13) on the face `k = ∞`: the pairings of a signed mode with a symbol which
is a fixed smooth function `Ψ` of the chart point, vanishing where the test and its derivative
vanish and independent of the cutoff where it is one, converge to the integral of its limit on the
carrier. -/
theorem tendsto_highFamily_pairing (hL : S.VanishCloseHighCoefficients L M κ)
    (hS : S.VanishCloseHighModes κc) (hδ : 0 < δ) (hκ : 0 < κ) (hM : 0 ≤ M) {c r₀ : ℝ} (hc : 0 < c)
    (hr₀ : 0 < r₀) {f : RayR → ℝ} (hf : VanishCloseHighTest ho r₀ f) {χ : ℕ → ℝ → ℝ} {T : ℕ → ℝ}
    (hT : S.VanishCloseHighCutoffs (highSmall δ c r₀ M) χ T) (D : HighLimitData L δ Bcomp M κ c r₀)
    {Ψ : HighChart → ℝ} (hΨ : ∀ x ∈ highChartRegular c, ContDiffAt ℝ ∞ Ψ x)
    (hΨ₀ : ∀ x : HighChart, f (x.point c) = 0 → fderiv ℝ f (x.point c) = 0 → Ψ x = 0)
    (hflat : ∀ x : HighChart, 1 < 4 * ((1 - x.2.1.2.2.2.1) ^ 2 / x.cutoffDen) - 1 → Ψ x = Ψ x.flat)
    {Q : ℕ → PT → ℝ}
    (hQ : ∀ m, S.k (S.σ m) ≤ highSmall δ c r₀ M → ∀ t, 0 < t → ∀ r, 0 < r → ∀ w : Space × Space,
      w.2 ≠ 0 → Q m (t, w.1, r • w.2) = Ψ (S.highChartPoint (fun m ↦ 2 * T m) m t r w))
    (hQ₀ : ∀ m, S.k (S.σ m) ≤ highSmall δ c r₀ M → ∀ p : PT, 0 < p.1 →
      (∀ᶠ p' : PT in 𝓝 p, S.highTestAt c f (fun m ↦ 2 * T m) m p'.1 p'.2 = 0) →
        ∀ᶠ p' : PT in 𝓝 p, Q m p' = 0) (plus : Bool) :
    Tendsto (fun m ↦ (graphJoinMidpointPairing νs (vanishCloseHighAmp fun p ↦ χ m p.1 * Q m p)
      (S.bandMode m plus) (S.bandMode m plus)).re) atTop
        (𝓝 (∫ x : Carrier outer, highCarrierLimit L δ Bcomp Ψ D.l₀ x
          ∂(if plus then S.μPlus else S.μMinus))) := by
  have hN (m : ℕ) : 1 ≤ 2 * T m := by linarith only [hT.one_le m]
  obtain ⟨hs, hss⟩ := hL.exists_highFamily hδ hκ hc hr₀ hf.radius hf.ball hN hΨ hQ hQ₀ hT.smooth
    hT.positive hT.bounded hT.small
  have hΨr (x : HighChart) (hx : x.radius c < r₀) : Ψ x = 0 :=
    hΨ₀ x (hf.radius _ hx) (hf.fderiv_radius hx)
  have hΨc : ∀ x ∈ highChartRegular c, ContinuousAt Ψ x := fun x hx ↦ (hΨ x hx).continuousAt
  have hsm := highSmall_pos (δ := δ) (M := M) hc hr₀ hM
  obtain ⟨hdP, hdM⟩ := ae_add_measure_iff.mp hS.direction
  obtain ⟨hbP, hbM⟩ := ae_add_measure_iff.mp hS.ball
  refine S.tendsto_highSymbol_pairing hδ hS.κ_pos hS.smooth hS.elliptic hS.fields plus
    (hS.measurable plus) (hS.free plus) hT.smooth hT.compact hT.positive hT.bounded
    (hT.one.mono fun m hm t ht ↦ (hm t ht).eq_of_nhds) hT.one_le (hT.tail plus) hs hss
    (continuousOn_highCarrierLimit D hΨc hΨr hc) (fun p y d u l ↦ rfl) D.l₀_pos
    (fun x hx ↦ highCarrierLimit_zero D Ψ hx) (fun x hx hχ ↦ ?_) (fun m p hp ↦ ?_)
    (fun ε hε ↦ ?_) ?_ ?_
  · rw [highCarrierLimit_eq D hΨr hc hx]
    obtain ⟨h₁, h₂⟩ := hf.cutoff ((highCarrierChart L δ Bcomp x).point c) hχ
    exact hΨ₀ _ h₁ h₂
  · rw [image_eq_zero_of_notMem_tsupport hp, zero_mul]
  · have hz : ∀ m, S.k (S.σ m) ≤ highSmall δ c r₀ M → ∀ p : PT, 0 < p.1 → p.2.2 = 0 → Q m p = 0 := by
      intro m hm p ht hξ
      rcases hL.test_cases hδ hc hr₀ hf.radius hf.ball (fun m ↦ 2 * T m) m hm ht with h | h
      · exact (hQ₀ m hm p ht h).self_of_nhds
      · have h1 := h.2.1
        rw [hξ, norm_zero] at h1
        exact absurd h1 (by norm_num)
    filter_upwards [S.eventually_highLimit_close hL D hδ hc hS.smooth.continuous hN hΨc hΨr hflat
      hsm hQ hz hε] with m hm p ht hy hJ
    rw [← mul_sub, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hT.bounded m p.1)).trans
      (hm p (hT.times m ht) hy hJ)
  · cases plus
    · exact hdM
    · exact hdP
  · cases plus
    · exact hbM
    · exact hbP

section Symbols

variable (hL : S.VanishCloseHighCoefficients L M κ) (hS : S.VanishCloseHighModes κc) (hδ : 0 < δ)
  (hκ : 0 < κ) (hM : 0 ≤ M) {c r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀) {f : RayR → ℝ}
  (hf : VanishCloseHighTest ho r₀ f) {χ : ℕ → ℝ → ℝ} {T : ℕ → ℝ}
  (hT : S.VanishCloseHighCutoffs (highSmall δ c r₀ M) χ T) (D : HighLimitData L δ Bcomp M κ c r₀)

include hL hS hδ hκ hM hc hr₀ hf hT

/-- The limit of the pairings with the bracket of the root of the metric with the test. -/
theorem tendsto_highRoot_pairing (plus : Bool) :
    Tendsto (fun m ↦ (graphJoinMidpointPairing νs
      (vanishCloseHighAmp fun p ↦ χ m p.1 * S.highRootSym c f (fun m ↦ 2 * T m) m p)
      (S.bandMode m plus) (S.bandMode m plus)).re) atTop
        (𝓝 (∫ x : Carrier outer, highCarrierLimit L δ Bcomp (highChartRoot c f) D.l₀ x
          ∂(if plus then S.μPlus else S.μMinus))) := by
  have hN (m : ℕ) : 1 ≤ 2 * T m := by linarith only [hT.one_le m]
  exact S.tendsto_highFamily_pairing hL hS hδ hκ hM hc hr₀ hf hT D
    (fun _ hx ↦ contDiffAt_highChartRoot hx hf.smooth)
    (fun _ h h' ↦ (VanishCloseHighTest.chart_zero (0, 0) 0 0 h h').1)
    (fun _ hx ↦ highChartRoot_flat hx)
    (fun _ _ _ _ _ hr _ hw ↦ highRootSym_chart hL hκ hc hf.smooth hN hr hw)
    (fun _ _ _ _ h ↦ (germ_zero h).mono fun _ hp ↦ hp.2.1 _) plus

/-- The limit of the pairings with the slow derivative of the test with the damping. -/
theorem tendsto_highSlow_pairing (d : ℝ) (plus : Bool) :
    Tendsto (fun m ↦ (graphJoinMidpointPairing νs
      (vanishCloseHighAmp fun p ↦ χ m p.1 * S.highSlowSym c f (fun m ↦ 2 * T m) d m p)
      (S.bandMode m plus) (S.bandMode m plus)).re) atTop
        (𝓝 (∫ x : Carrier outer, highCarrierLimit L δ Bcomp (highChartSlow c L.Ω δ d f) D.l₀ x
          ∂(if plus then S.μPlus else S.μMinus))) := by
  have hN (m : ℕ) : 1 ≤ 2 * T m := by linarith only [hT.one_le m]
  exact S.tendsto_highFamily_pairing hL hS hδ hκ hM hc hr₀ hf hT D
    (fun _ hx ↦ contDiffAt_highChartSlow hx hf.smooth L.Ω δ d)
    (fun _ h h' ↦ (VanishCloseHighTest.chart_zero L.Ω δ d h h').2)
    (fun _ hx ↦ highChartSlow_flat hx)
    (fun _ hm _ ht _ hr _ hw ↦ highSlowSym_chart hL hδ hκ hc hf.smooth hN d hm ht hr hw)
    (fun _ _ _ _ h ↦ (germ_zero h).mono fun _ hp ↦ by
      simp only [highSlowSym, hp.1, hp.2.1, hp.2.2, mul_zero, add_zero]) plus

end Symbols

end GraphJoinFailureSequence

end NLW
