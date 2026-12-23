module

public import NLW.Acoustic.VanishCloseLowActualChartLimit
public import NLW.Acoustic.VanishCloseLowActualReadout

import all NLW.Acoustic.VanishCloseHighFaceFormula
import all NLW.Acoustic.VanishCloseHighFaceTransport
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The symbols of the energy identity and the readouts, in the compact chart

(7.1) and step 3 of the proof of Lemma 8.11. The symbols of the energy identity for a test of the
low window are functions of the compact chart. On the frozen charts they are the readouts of the
evolution. Here the differences of the symbols and of smooth approximations of the readouts are
continuous functions of the chart, and they are small on the frozen charts.

* `lowChartMain`, `lowChartRate`, `lowChartValue`: the differences.
* `continuousOn_lowChart`: the continuity.
* `lowChart_frozen_le`: the bounds on the frozen charts.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "RayR" => ResolvedRayPhase Space

/-- The ray state of a chart point; the direction is not normalized. -/
@[expose] def lowChartState (g : HighChart) : Ray :=
  logFaceResolvedToRay (g.2.1.1, g.2.1.2.1, lowChartMagnitude (g.radius (2 * Real.pi)⁻¹), g.2.2.1)

variable {R : ℝ}

/-- The diagonal symbol minus the approximate readout. -/
@[expose] def lowChartMain (L : GraphJoinPlateauLimitSymbols R) (δ c : ℝ) (om : ℝ → ℝ) (φ : Space → ℝ)
    (f G : Ray → ℝ) (g : HighChart) : ℝ :=
  highChartSlow (2 * Real.pi)⁻¹ L.Ω δ c (lowChartTest φ f) g -
    om (2 * Real.pi * lowChartState g 10) * highChartRoot (2 * Real.pi)⁻¹ (lowChartTest φ f) g -
      φ g.2.1.2.1 * G (lowChartState g)

/-- The test times the rate of the root, minus the approximate readout. -/
@[expose] def lowChartRate (φ : Space → ℝ) (f G : Ray → ℝ) (g : HighChart) : ℝ :=
  lowChartTest φ f (g.point (2 * Real.pi)⁻¹) * g.rate - φ g.2.1.2.1 * G (lowChartState g)

/-- The test with the normalized direction minus the test. -/
@[expose] def lowChartValue (φ : Space → ℝ) (f : Ray → ℝ) (g : HighChart) : ℝ :=
  lowChartTest φ f (g.point (2 * Real.pi)⁻¹) - φ g.2.1.2.1 * f (lowChartState g)

variable {φ : Space → ℝ} {f G : Ray → ℝ} {om : ℝ → ℝ}

theorem continuousOn_lowChart (L : GraphJoinPlateauLimitSymbols R) (δ c : ℝ) (hom : Continuous om)
    (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f) (hG : Continuous G) :
    ContinuousOn (lowChartMain L δ c om φ f G) (highChartRegular (2 * Real.pi)⁻¹) ∧
      ContinuousOn (lowChartRate φ f G) (highChartRegular (2 * Real.pi)⁻¹) ∧
        ContinuousOn (lowChartValue φ f) (highChartRegular (2 * Real.pi)⁻¹) := by
  have hF := contDiff_lowChartTest hφ hf
  have hstate {g : HighChart} (hg : g ∈ highChartRegular (2 * Real.pi)⁻¹) :
      ContinuousAt lowChartState g := by
    have h₁ : ContinuousAt (fun g : HighChart ↦ lowChartMagnitude (g.radius (2 * Real.pi)⁻¹)) g :=
      (contDiff_lowChartMagnitude.continuous.continuousAt).comp (contDiffAt_radius hg).continuousAt
    exact logFaceResolvedToRay.continuous.continuousAt.comp
      (continuous_snd.fst.fst.continuousAt.prodMk (continuous_snd.fst.snd.fst.continuousAt.prodMk
        (h₁.prodMk continuous_snd.snd.fst.continuousAt)))
  have hy {g : HighChart} : ContinuousAt (fun g : HighChart ↦ φ g.2.1.2.1) g :=
    (hφ.continuous.comp continuous_snd.fst.snd.fst).continuousAt
  have hF' {g : HighChart} (hg : g ∈ highChartRegular (2 * Real.pi)⁻¹) :
      ContinuousAt (fun g : HighChart ↦ lowChartTest φ f (g.point (2 * Real.pi)⁻¹)) g :=
    hF.continuous.continuousAt.comp (contDiffAt_point hg).continuousAt
  refine ⟨fun g hg ↦ ?_, fun g hg ↦ ?_, fun g hg ↦ ?_⟩
  · have h₁ : ContinuousAt (fun g ↦ om (2 * Real.pi * lowChartState g 10)) g :=
      hom.continuousAt.comp (continuousAt_const.mul
        ((continuous_apply (10 : Fin 11)).continuousAt.comp (hstate hg)))
    exact ((((contDiffAt_highChartSlow hg hF L.Ω δ c).continuousAt).sub
      (h₁.mul (contDiffAt_highChartRoot hg hF).continuousAt)).sub
        (hy.mul (hG.continuousAt.comp (hstate hg)))).continuousWithinAt
  · exact (((hF' hg).mul (contDiffAt_rate hg).continuousAt).sub
      (hy.mul (hG.continuousAt.comp (hstate hg)))).continuousWithinAt
  · exact ((hF' hg).sub (hy.mul (hf.continuous.continuousAt.comp (hstate hg)))).continuousWithinAt

/-- A function with values in `[0, 1]` has derivative zero where it is one. -/
private theorem fderiv_eq_zero_of_one (h₁ : ∀ y, φ y ∈ Icc (0 : ℝ) 1) {y : Space} (hy : φ y = 1) :
    fderiv ℝ φ y = 0 :=
  (IsLocalMax.fderiv_eq_zero (.of_forall fun z ↦ by rw [hy]; exact (h₁ z).2))

/-- (7.1). The symbols on the frozen charts are the readouts. -/
theorem lowChart_frozen (L : GraphJoinPlateauLimitSymbols R) (hp₀ : L.p₀ = 0) (δ c : ℝ) (om : ℝ → ℝ)
    {r : ℝ} (hpos : ∀ θ ∈ torusPhaseSet, ∀ y ∈ closedBall (0 : Space) r, ∀ d ∈ sphere (0 : Space) 1,
      0 < ⟪L.b (L.p₀, θ, y) d, d⟫_ℝ) (hφ : ContDiff ℝ ∞ φ) (hφ₀ : ∀ y, φ y ∈ Icc (0 : ℝ) 1)
    (hφ₁ : ∀ y ∈ closedBall (0 : Space) r, φ y = 1) (hf : ContDiff ℝ ∞ f)
    (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) {g : HighChart}
    (hg : g ∈ lowFrozenCharts L δ r) :
    let x := lowChartState g
    (2 * Real.pi * x 10 < classTwoThreshold → x ∈ vanishCloseRayBox r 0 1) ∧ φ g.2.1.2.1 = 1 ∧
      highChartSlow (2 * Real.pi)⁻¹ L.Ω δ c (lowChartTest φ f) g -
        om (2 * Real.pi * x 10) * highChartRoot (2 * Real.pi)⁻¹ (lowChartTest φ f) g =
          lowRayDiagonal L δ c om f x ∧
      lowChartTest φ f (g.point (2 * Real.pi)⁻¹) * g.rate = lowRayRate L f x ∧
        lowChartTest φ f (g.point (2 * Real.pi)⁻¹) = f x := by
  obtain ⟨⟨θ, y, s, d⟩, ⟨hθ, hy, hs, hd⟩, rfl⟩ := hg
  let g := highFrozenChart L δ θ y s d
  have hd₁ : ‖d‖ = 1 := mem_sphere_zero_iff_norm.1 hd
  have hp := hpos θ hθ y hy d hd
  have hreg := lowFrozenCharts_subset L hp₀ δ hpos (c₀ := (2 * Real.pi)⁻¹)
    (inv_pos.2 Real.two_pi_pos) ⟨(θ, y, s, d), ⟨hθ, hy, hs, hd⟩, rfl⟩
  have hl : 0 < g.length := length_pos hreg
  let u := g.radius (2 * Real.pi)⁻¹
  let q : RayR := (θ, y, u, d)
  let x := lowChartState g
  have hxq : x = lowChartRay q := rfl
  have hφy : φ y = 1 := hφ₁ y hy
  have hdφ := fderiv_eq_zero_of_one hφ₀ hφy
  obtain ⟨hpt, -, -, -, hrate⟩ := frozen_common (δ := δ) hp₀ s hd₁ hp (2 * Real.pi)⁻¹
  have hFx : lowChartTest φ f q = f x := by
    rw [lowChartTest, show φ q.2.1 = 1 from hφy, one_mul, hxq]
  have herr : lowRayError L x = -g.rate := by
    rw [← hrate, lowRayError, show logFaceRayToResolved x = _ from logFaceRayToResolved_resolvedToRay _]
    rfl
  have hT (v : ℝ) : vanishCloseHighTransport L δ c (lowChartTest φ f) q v =
      vanishCloseTransport (L.field δ c) f x v := by
    rw [highTransport_lowChartTest L δ c hφ hf hfs q v, show φ q.2.1 = 1 from hφy, one_mul,
      show fderiv ℝ φ q.2.1 = 0 from hdφ]
    exact (congrArg (_ + ·) (mul_zero _)).trans (add_zero _)
  refine ⟨fun hx ↦ ?_, hφy, ?_, ?_, ?_⟩
  · refine ⟨(θ, y, lowChartMagnitude u, d), ⟨hθ, hy, ?_, hd⟩, rfl⟩
    have hu₀ : 0 ≤ u := by
      have h₁ : 0 ≤ s * ((2 * Real.pi)⁻¹ * g.length) :=
        mul_nonneg hs.1 (mul_pos (inv_pos.2 Real.two_pi_pos) hl).le
      exact div_nonneg h₁ (add_nonneg (sub_nonneg.2 hs.2) h₁)
    have hu : u < 1 / 2 := by
      by_contra h
      exact lowChartRay_notMem (q := q) (not_lt.1 h) hx
    change lowChartMagnitude u ∈ Icc (0 : ℝ) 1
    rw [lowChartMagnitude_eq hu.le]
    have h₁ : 0 < 1 - u := by linarith only [hu]
    exact ⟨div_nonneg hu₀ h₁.le, (div_le_one h₁).2 (by linarith only [hu])⟩
  · rw [highChartSlow_eq_transport hp₀ s hd₁ hp (2 * Real.pi)⁻¹ c (lowChartTest φ f),
      highChartRoot_eq_transport hp₀ s hd₁ hp (2 * Real.pi)⁻¹ c (lowChartTest φ f)]
    change -(vanishCloseHighTransport L δ c (lowChartTest φ f) q 1 -
      vanishCloseHighTransport L δ c (lowChartTest φ f) q 0) - om (2 * Real.pi * x 10) *
        vanishCloseHighTransport L δ c (lowChartTest φ f) q 0 = lowRayDiagonal L δ c om f x
    have h₀ : (L.field δ c x 0).2 = 0 := logFaceRayField_action_zero L.k L.mom L.Ω δ c x
    have h₁ : (L.field δ c x 1).2 = (2 * c + lowRayError L x) * 1 :=
      logFaceRayField_action L.k L.mom L.Ω δ c x 1
    rw [hT, hT, vanishCloseTransport, vanishCloseTransport, h₀, h₁, lowRayDiagonal, map_sub, map_sub,
      map_smul, smul_eq_mul]
    ring
  · rw [lowRayRate, herr, neg_neg, show g.point (2 * Real.pi)⁻¹ = q from hpt, hFx]
    exact mul_comm _ _
  · rw [show g.point (2 * Real.pi)⁻¹ = q from hpt, hFx]

/-- Approximations of the readouts on the box of the frozen charts give small differences there. -/
theorem lowChart_frozen_le (L : GraphJoinPlateauLimitSymbols R) (hp₀ : L.p₀ = 0) (δ c : ℝ)
    (om : ℝ → ℝ) {r : ℝ}
    (hpos : ∀ θ ∈ torusPhaseSet, ∀ y ∈ closedBall (0 : Space) r, ∀ d ∈ sphere (0 : Space) 1,
      0 < ⟪L.b (L.p₀, θ, y) d, d⟫_ℝ) (hφ : ContDiff ℝ ∞ φ) (hφ₀ : ∀ y, φ y ∈ Icc (0 : ℝ) 1)
    (hφ₁ : ∀ y ∈ closedBall (0 : Space) r, φ y = 1) (hf : ContDiff ℝ ∞ f)
    (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) {G₁ G₂ : Ray → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hG₁ : tsupport G₁ ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold})
    (hG₂ : tsupport G₂ ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold})
    (h₁ : ∀ x ∈ vanishCloseRayBox r 0 1, |G₁ x - lowRayDiagonal L δ c om f x| ≤ ε)
    (h₂ : ∀ x ∈ vanishCloseRayBox r 0 1, |G₂ x - lowRayRate L f x| ≤ ε) {g : HighChart}
    (hg : g ∈ lowFrozenCharts L δ r) :
    |lowChartMain L δ c om φ f G₁ g| ≤ ε ∧ |lowChartRate φ f G₂ g| ≤ ε ∧ |lowChartValue φ f g| ≤ ε := by
  obtain ⟨hx, hφg, e₁, e₂, e₃⟩ := lowChart_frozen L hp₀ δ c om hpos hφ hφ₀ hφ₁ hf hfs hg
  have hoff {F : Ray → ℝ} (hF : tsupport F ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) {x : Ray}
      (hx : ¬2 * Real.pi * x 10 < classTwoThreshold) : x ∉ tsupport F := fun h ↦ hx (hF h)
  refine ⟨?_, ?_, ?_⟩
  · rw [lowChartMain, e₁, hφg, one_mul, abs_sub_comm]
    by_cases h : 2 * Real.pi * lowChartState g 10 < classTwoThreshold
    · exact h₁ _ (hx h)
    · rw [lowRayDiagonal_eq_zero L δ c om (hoff hfs h),
        image_eq_zero_of_notMem_tsupport (hoff hG₁ h), sub_zero, abs_zero]
      exact hε
  · rw [lowChartRate, e₂, hφg, one_mul, abs_sub_comm]
    by_cases h : 2 * Real.pi * lowChartState g 10 < classTwoThreshold
    · exact h₂ _ (hx h)
    · rw [lowRayRate_eq_zero L (hoff hfs h),
        image_eq_zero_of_notMem_tsupport (hoff hG₂ h), sub_zero, abs_zero]
      exact hε
  · rw [lowChartValue, e₃, hφg, one_mul, sub_self, abs_zero]
    exact hε

end NLW
