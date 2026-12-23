module

public import NLW.Acoustic.VanishCloseLowActualTestSlot
public import NLW.Acoustic.VanishCloseHighFaceParameters

import NLW.Acoustic.VanishCloseHighFaceIdentity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The symbols of the energy identity at high frequencies

Section 8.8, step 3 of the proof of Lemma 8.11. At frequencies of length above one the symbols of
the energy identity, minus `φ(y)` times functions of the slots of the limiting measures with support
in the low window, are the functions `lowChartMain`, `lowChartRate`, `lowChartValue` of the compact
chart.

* `lowRayPoint_eq`: the slots of the limiting measures.
* `lowActual_chart_symbols`: the three identities.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Ray" => (Fin 11 → ℝ)

/-- The slots of the limiting measures are the ray state of the phase, the position, the direction and
the magnitude. -/
theorem lowRayPoint_eq (p : WeylPhaseAmbient) (y d : Space) (r : ℝ) :
    vanishCloseLowRayPoint p y d r = logFaceResolvedToRay (graphJoinChartPhase p, y, r, d) := by
  funext i
  fin_cases i <;> rfl

variable {φ : Space → ℝ} {f : Ray → ℝ}

/-- The bracket of the root with the test vanishes outside the support of the test. -/
private theorem root_test_eq_zero {g : HighChart} {c : ℝ} (h : lowChartRay (g.point c) ∉ tsupport f) :
    highChartRoot c (lowChartTest φ f) g = 0 := by
  have h₁ : lowChartTest φ f =ᶠ[𝓝 (g.point c)] fun _ ↦ 0 := by
    filter_upwards [contDiff_lowChartRay.continuous.continuousAt.eventually_mem
      ((isClosed_tsupport f).isOpen_compl.mem_nhds h)] with q hq
    rw [lowChartTest, image_eq_zero_of_notMem_tsupport hq, mul_zero]
  have h₂ : fderiv ℝ (lowChartTest φ f) (g.point c) = 0 := by
    rw [h₁.fderiv_eq]
    exact fderiv_const_apply 0
  rw [highChartRoot, h₂, h₁.eq_of_nhds, zero_mul, sub_zero]
  exact mul_zero _

variable {K : Set Space} {y₀ : Space} {κ D δ : ℝ} {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space}
  {H θ : ℝ → ℝ} {ϑ : ℝ → TorusPhase} {R : ℝ}

/-- Section 8.8, step 3 of the proof of Lemma 8.11. The diagonal symbol of the energy identity, the
rate of the root times the test, and the test itself, each minus a function of the slots of the
limiting measures with support in the low window, in the compact chart. -/
theorem lowActual_chart_symbols (L : GraphJoinPlateauLimitSymbols R)
    (h : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ) (hκ : 0 < κ)
    (hsym : ∀ t y i j, highEntry i j (A t y) = highEntry j i (A t y))
    (hb : Differentiable ℝ (lowChartDrift b)) {ζ : ℝ → ℝ} (hζ : Differentiable ℝ ζ) {t : ℝ}
    (hϑ : HasDerivAt ϑ (torusAngularVelocity L.Ω (ϑ t)) t) {phase : WeylPhaseAmbient}
    (hph : ϑ t = graphJoinChartPhase phase) (c : ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφK : ∀ y ∉ K, φ y = 0) (hf : ContDiff ℝ ∞ f)
    (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) {G₁ G₂ : Ray → ℝ}
    (hG₁ : tsupport G₁ ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold})
    (hG₂ : tsupport G₂ ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) (y : Space) {ξ : Space}
    (hξ : 1 < ‖ξ‖) (i : Bool) :
    let q := vanishCloseLowActualSlot (lowTestSlot φ f) ϑ A H
    let q' := vanishCloseLowActualSlotRate δ (torusAngularVelocity L.Ω) (lowTestSlot φ f) ϑ A A' H
    let g := (highChartAt (lowChartMetric A) (lowChartDrift b) (ϑ t) (H t) (‖ξ‖ + 1) 0 (J ξ) t
      (y, (J ξ)⁻¹ • ξ)).flat
    let x := vanishCloseLowRayPoint phase y ((J ξ)⁻¹ • ξ)
      ((2 * Real.pi)⁻¹ * (H t * vanishCloseLowActualRoot (A t y) ξ))
    q' t y ξ + vanishCloseLowActualPoisson (vanishCloseLowActualGenerator ζ i A b H θ) q t y ξ +
        (vanishCloseLowActualTransport A A' b t y ξ - 2 * c) * q t y ξ - ((φ y * G₁ x : ℝ) : ℂ) =
      ((lowChartMain L δ c (fun k ↦ lowSheetSign i * (ζ k + k * deriv ζ k)) φ f G₁ g : ℝ) : ℂ) ∧
    vanishCloseLowActualTransport A A' b t y ξ * q t y ξ - ((φ y * G₂ x : ℝ) : ℂ) =
      ((lowChartRate φ f G₂ g : ℝ) : ℂ) ∧
    q t y ξ - ((φ y * f x : ℝ) : ℂ) = ((lowChartValue φ f g : ℝ) : ℂ) := by
  intro q q' g x
  let c₀ : ℝ := (2 * Real.pi)⁻¹
  have hc₀ : 0 < c₀ := inv_pos.2 Real.two_pi_pos
  have hJ := japaneseBracket_pos ξ
  have hH := h.scale_pos t
  let k := H t * vanishCloseLowActualRoot (A t y) ξ
  have hk : 0 < k := mul_pos hH (vanishCloseLowActualRoot_pos hκ (h.elliptic t y) ξ)
  let g₀ := highChartAt (lowChartMetric A) (lowChartDrift b) (ϑ t) (H t) (‖ξ‖ + 1) 0 (J ξ) t
    (y, (J ξ)⁻¹ • ξ)
  have hw : (J ξ) • ((J ξ)⁻¹ • ξ) = ξ := smul_inv_smul₀ hJ.ne' ξ
  have hlt := HighChart.lt_of_frequency (b := lowChartMetric A) (B := lowChartDrift b) (θ := ϑ t)
    (h := H t) (N := ‖ξ‖ + 1) (ν := 0) (t := t) (by positivity) hJ (w := (y, (J ξ)⁻¹ • ξ)) (by
      rw [show J ξ • (y, (J ξ)⁻¹ • ξ).2 = ξ from hw]
      exact lt_add_one _)
  -- the radius and the state
  have hrad : g.radius c₀ = c₀ * k / (1 + c₀ * k) := by
    have h₁ := highChartAt_radius (b := lowChartMetric A) (B := lowChartDrift b) (θ := ϑ t)
      (R := ‖ξ‖ + 1) (ν := 0) (t := t) hH hJ c₀ (y, (J ξ)⁻¹ • ξ)
    rw [show ((y, (J ξ)⁻¹ • ξ).1, J ξ • (y, (J ξ)⁻¹ • ξ).2) = (y, ξ) from Prod.ext rfl hw,
      highRootAt_lowChartMetric, mul_assoc] at h₁
    exact h₁
  have hr₀ : 0 ≤ c₀ * k := by positivity
  have hstate {G : Ray → ℝ} (hG : tsupport G ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) :
      G (lowChartState g) = G x := by
    have h₁ : lowChartState g = logFaceResolvedToRay (ϑ t, y, lowChartMagnitude (g.radius c₀),
      (J ξ)⁻¹ • ξ) := rfl
    have h₂ : x = logFaceResolvedToRay (ϑ t, y, c₀ * k, (J ξ)⁻¹ • ξ) := by
      rw [hph]
      exact lowRayPoint_eq _ _ _ _
    rw [h₁, hrad, lowState_apply hG _ _ _ hr₀, h₂]
  -- the test
  have hq (s : ℝ) (y ξ : Space) (hξ : 1 < ‖ξ‖) := lowTestSlot_eq (φ := φ) (ϑ := ϑ) h hκ hfs s y hξ.le
  have hdir : ‖(J ξ)⁻¹ • ξ‖⁻¹ • ((J ξ)⁻¹ • ξ) = ‖ξ‖⁻¹ • ξ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hJ.le), mul_inv, inv_inv, smul_smul]
    congr 1
    field_simp
  have hqg : q t y ξ = ((lowChartTest φ f (g.point c₀) : ℝ) : ℂ) := by
    refine (hq t y ξ hξ).trans ?_
    have h₁ : g.point c₀ = (ϑ t, y, g.radius c₀, ‖(J ξ)⁻¹ • ξ‖⁻¹ • ((J ξ)⁻¹ • ξ)) := rfl
    rw [h₁, hrad, hdir, ← mul_assoc]
  have hrate := vanishCloseLowActualTransport_eq_rate h hκ hb (ϑ t) (H t) (‖ξ‖ + 1) 0 t y ξ
  have hrate' : vanishCloseLowActualTransport A A' b t y ξ = (g.rate : ℂ) := hrate
  refine ⟨?_, ?_, ?_⟩
  · have hF := (contDiff_lowChartTest hφ hf).differentiable (by simp)
    have hd := hasDerivAt_vanishCloseLowActualSlot hκ h (lowTestSlot_function hφ hφK hf hfs).smooth hϑ
      y ξ
    have h₁ := lowActual_diagonal_eq_chart h hκ hsym hb hζ hϑ hF hc₀ c hq hξ (q' := q') hd i
      (lt_add_one ‖ξ‖)
    have h₂ := highChartRoot_flat (c := c₀) (f := lowChartTest φ f) hlt
    have h₃ := highChartSlow_flat (c := c₀) (f := lowChartTest φ f) (Ω := L.Ω) (δ := δ)
      (d := c) hlt
    have h₄ : lowSheetSign i * (ζ k + k * deriv ζ k) * highChartRoot c₀ (lowChartTest φ f) g =
        (fun k ↦ lowSheetSign i * (ζ k + k * deriv ζ k)) (2 * Real.pi * lowChartState g 10) *
          highChartRoot c₀ (lowChartTest φ f) g := by
      by_cases hm : lowChartRay (g.point c₀) ∈ tsupport f
      · have hu : g.radius c₀ < 1 / 2 := by
          by_contra h'
          exact lowChartRay_notMem (q := g.point c₀) (not_lt.1 h') (hfs hm)
        have h₅ : 0 < 1 + c₀ * k := by positivity
        have h₆ : 1 - c₀ * k / (1 + c₀ * k) = 1 / (1 + c₀ * k) := by
          field_simp
          ring
        have h₇ : 2 * Real.pi * lowChartState g 10 = k := by
          change 2 * Real.pi * lowChartMagnitude (g.radius c₀) = k
          rw [lowChartMagnitude_eq hu.le, hrad, h₆, div_div_div_cancel_right₀ h₅.ne', div_one]
          exact mul_inv_cancel_left₀ Real.two_pi_pos.ne' k
        rw [h₇]
      · rw [root_test_eq_zero hm, mul_zero, mul_zero]
    refine (congrArg (· - ((φ y * G₁ x : ℝ) : ℂ)) h₁).trans ?_
    rw [← Complex.ofReal_sub, h₂, h₃, lowChartMain, hstate hG₁]
    exact congrArg (fun z : ℝ ↦ ((highChartSlow c₀ L.Ω δ c (lowChartTest φ f) g - z - φ y * G₁ x : ℝ) : ℂ))
      h₄
  · rw [hrate', hqg, ← Complex.ofReal_mul, ← Complex.ofReal_sub, lowChartRate, hstate hG₂]
    exact congrArg (fun z : ℝ ↦ ((z - φ y * G₂ x : ℝ) : ℂ)) (mul_comm _ _)
  · rw [hqg, ← Complex.ofReal_sub, lowChartValue, hstate hfs]
    rfl

end NLW
