module

public import NLW.Acoustic.VanishCloseLowActualChartForm
public import NLW.Acoustic.VanishCloseLowActualForm
public import NLW.Acoustic.VanishCloseLowActualSlowSymbol

import NLW.Acoustic.VanishCloseHighFaceParameters
import NLW.Acoustic.VanishCloseLowActualPhysical
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The test of the energy identity

Step 3 of the proof of Lemma 8.11. The test of the energy identity is `φ(y) f(θ, y, H λ / (2 π), ξ /
|ξ|)`, for a test `f` of the ray states in the low window; it is cut off at bounded frequencies.
Here it is written as a smooth function of the slots `(θ, y, ξ / ⟨ξ⟩, H λ)`, and the symbols of the
energy identity at high frequencies are expressed in the compact chart.

* `lowTestSlot`: the function of the slots, with `lowTestSlot_function` and `lowTestSlot_eq`.
* `contDiff_vanishCloseLowActualSlot`: joint regularity in time and position.
* `lowState_apply`: tests of the low window at the state of the compact chart.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Ray" => (Fin 11 → ℝ)

variable {φ : Space → ℝ} {f : Ray → ℝ}

/-- The test as a function of the slots `(θ, y, ξ / ⟨ξ⟩, H λ)`. -/
@[expose] def lowTestSlot (φ : Space → ℝ) (f : Ray → ℝ) (x : TorusPhase × Space × Space × ℝ) : ℂ :=
  ((Real.smoothTransition (4 * ‖x.2.2.1‖ ^ 2 - 1) * (φ x.2.1 * f (logFaceResolvedToRay
    (x.1, x.2.1, (2 * Real.pi)⁻¹ * x.2.2.2, ‖x.2.2.1‖⁻¹ • x.2.2.1))) : ℝ) : ℂ)

/-- Tests of the low window vanish at magnitudes with `2 π r ≥ 1 / 8`. -/
theorem lowRay_eq_zero (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold})
    (θ : TorusPhase) (y d : Space) {r : ℝ} (hr : 1 / 8 ≤ 2 * Real.pi * r) :
    f (logFaceResolvedToRay (θ, y, r, d)) = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun h ↦ ?_
  have h₁ : 2 * Real.pi * r < 1 / 8 := hfs h
  linarith only [h₁, hr]

/-- A test of the low window at the state of the compact chart with radius `r / (1 + r)`. -/
theorem lowState_apply (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold})
    (θ : TorusPhase) (y d : Space) {r : ℝ} (hr : 0 ≤ r) :
    f (logFaceResolvedToRay (θ, y, lowChartMagnitude (r / (1 + r)), d)) =
      f (logFaceResolvedToRay (θ, y, r, d)) := by
  have h₁ : 0 < 1 + r := by linarith only [hr]
  have h₂ : 1 - r / (1 + r) = 1 / (1 + r) := by
    field_simp
    ring
  rcases le_or_gt r 1 with h | h
  · rw [lowChartMagnitude_eq (by rw [div_le_iff₀ h₁]; linarith only [h]), h₂]
    congr 5
    field_simp
  · have h₃ : 1 ≤ lowChartMagnitude (r / (1 + r)) := one_le_lowChartMagnitude (by
      rw [le_div_iff₀ h₁]
      linarith only [h])
    have h₄ := Real.two_le_pi
    have h₅ {s : ℝ} (hs : 1 ≤ s) : 1 / 8 ≤ 2 * Real.pi * s := by
      have := mul_le_mul_of_nonneg_left hs Real.two_pi_pos.le
      linarith only [this, h₄]
    rw [lowRay_eq_zero hfs θ y d (h₅ h₃), lowRay_eq_zero hfs θ y d (h₅ h.le)]

/-- The test is a smooth function of the slots with support in `K` and in the low window. -/
theorem lowTestSlot_function {K : Set Space} (hφ : ContDiff ℝ ∞ φ) (hφK : ∀ y ∉ K, φ y = 0)
    (hf : ContDiff ℝ ∞ f) (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) :
    VanishCloseLowActualSlotFunction K (1 / 8) (lowTestSlot φ f) where
  smooth := by
    refine Complex.ofRealCLM.contDiff.comp (contDiff_iff_contDiffAt.2 fun x ↦ ?_)
    have hd : ContDiff ℝ ∞ fun x : TorusPhase × Space × Space × ℝ ↦ x.2.2.1 := contDiff_snd.snd.fst
    have hχ : ContDiff ℝ ∞ fun x : TorusPhase × Space × Space × ℝ ↦
        Real.smoothTransition (4 * ‖x.2.2.1‖ ^ 2 - 1) :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul (hd.norm_sq ℝ)).sub contDiff_const)
    by_cases hx : x.2.2.1 = 0
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have h₁ : ∀ᶠ z in 𝓝 x, ‖z.2.2.1‖ < 1 / 2 :=
        hd.continuous.norm.continuousAt.eventually_lt_const (by
          change ‖x.2.2.1‖ < 1 / 2
          rw [hx, norm_zero]
          norm_num)
      filter_upwards [h₁] with z hz
      have h₂ : ‖z.2.2.1‖ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz.le 2
      rw [Real.smoothTransition.zero_of_nonpos (by linarith only [h₂])]
      exact zero_mul _
    · have h₁ : ContDiffAt ℝ ∞ (fun x : TorusPhase × Space × Space × ℝ ↦ ‖x.2.2.1‖⁻¹ • x.2.2.1) x :=
        ((hd.contDiffAt.norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul hd.contDiffAt
      have h₂ : ContDiffAt ℝ ∞ (fun x : TorusPhase × Space × Space × ℝ ↦ logFaceResolvedToRay
          (x.1, x.2.1, (2 * Real.pi)⁻¹ * x.2.2.2, ‖x.2.2.1‖⁻¹ • x.2.2.1)) x :=
        logFaceResolvedToRay.contDiff.contDiffAt.comp x (contDiffAt_fst.prodMk
          (contDiff_snd.fst.contDiffAt.prodMk
            ((contDiff_const.mul contDiff_snd.snd.snd).contDiffAt.prodMk h₁)))
      exact hχ.contDiffAt.mul ((hφ.comp contDiff_snd.fst).contDiffAt.mul
        (hf.contDiffAt.comp x h₂))
  position x hx := by rw [lowTestSlot, hφK _ hx, zero_mul, mul_zero, Complex.ofReal_zero]
  scale x hx := by
    rw [lowTestSlot, lowRay_eq_zero hfs _ _ _ (by
      rw [mul_inv_cancel_left₀ Real.two_pi_pos.ne']
      exact hx.le), mul_zero, mul_zero, Complex.ofReal_zero]

section Symbol

variable {K : Set Space} {y₀ : Space} {κ D δ : ℝ} {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space}
  {H θ : ℝ → ℝ} {ϑ : ℝ → TorusPhase}

private theorem bracket_direction {ξ : Space} (hξ : 1 ≤ ‖ξ‖) :
    1 / 2 ≤ ‖(J ξ)⁻¹ • ξ‖ ^ 2 ∧ ‖(J ξ)⁻¹ • ξ‖⁻¹ • ((J ξ)⁻¹ • ξ) = ‖ξ‖⁻¹ • ξ := by
  have hJ := japaneseBracket_pos ξ
  have h₁ : (1 : ℝ) ≤ ‖ξ‖ ^ 2 := one_le_pow₀ hξ
  have h₂ : J ξ ^ 2 = 1 + ‖ξ‖ ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hJ.le), mul_pow, inv_pow, h₂, inv_mul_eq_div,
      div_le_div_iff₀ two_pos (by positivity)]
    linarith only [h₁]
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hJ.le), mul_inv, inv_inv, smul_smul]
    congr 1
    field_simp

/-- At frequencies of length at least one the test is the test of the compact chart. -/
theorem lowTestSlot_eq (h : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ) (hκ : 0 < κ)
    (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) (t : ℝ) (y : Space) {ξ : Space}
    (hξ : 1 ≤ ‖ξ‖) :
    vanishCloseLowActualSlot (lowTestSlot φ f) ϑ A H t y ξ =
      ((lowChartTest φ f (ϑ t, y, (2 * Real.pi)⁻¹ * H t * vanishCloseLowActualRoot (A t y) ξ /
        (1 + (2 * Real.pi)⁻¹ * H t * vanishCloseLowActualRoot (A t y) ξ), ‖ξ‖⁻¹ • ξ) : ℝ) : ℂ) := by
  have hr := vanishCloseLowActualRoot_pos hκ (h.elliptic t y) ξ
  have hH := h.scale_pos t
  have h₀ : 0 ≤ (2 * Real.pi)⁻¹ * H t * vanishCloseLowActualRoot (A t y) ξ := by positivity
  obtain ⟨h₁, h₂⟩ := bracket_direction hξ
  have h₃ := lowState_apply hfs (ϑ t) y (‖ξ‖⁻¹ • ξ) h₀
  unfold vanishCloseLowActualSlot lowTestSlot lowChartTest lowChartRay
  dsimp only
  rw [h₂, Real.smoothTransition.one_of_one_le (by linarith only [h₁]), one_mul, h₃, ← mul_assoc]

/-- The test is real. -/
theorem conj_lowTestSlot (t : ℝ) (y ξ : Space) :
    (starRingEnd ℂ) (vanishCloseLowActualSlot (lowTestSlot φ f) ϑ A H t y ξ) =
      vanishCloseLowActualSlot (lowTestSlot φ f) ϑ A H t y ξ :=
  Complex.conj_ofReal _

/-- Joint regularity of a slot in time and position. -/
theorem contDiff_vanishCloseLowActualSlot
    (h : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ) (hκ : 0 < κ)
    {F : TorusPhase × Space × Space × ℝ → ℂ} (hF : ContDiff ℝ ∞ F) (hϑ : ContDiff ℝ ∞ ϑ) (ξ : Space) :
    ContDiff ℝ 1 fun p : ℝ × Space ↦ vanishCloseLowActualSlot F ϑ A H p.1 p.2 ξ := by
  have hH := contDiff_vanishCloseLowActual_scale h.hasDerivAt_scale
  have h₁ : ContDiff ℝ ∞ fun p : ℝ × Space ↦ vanishCloseLowActualRoot (A p.1 p.2) ξ := by
    refine ContDiff.sqrt (contDiff_const.add (contDiff_const.inner ℝ
      (h.smooth.clm_apply contDiff_const))) fun p ↦ ne_of_gt ?_
    have h₂ := h.elliptic p.1 p.2 ξ
    have h₃ : 0 ≤ κ * ‖ξ‖ ^ 2 := by positivity
    exact add_pos_of_pos_of_nonneg one_pos (h₃.trans h₂)
  exact ((hF.comp ((hϑ.comp contDiff_fst).prodMk (contDiff_snd.prodMk (contDiff_const.prodMk
    ((hH.comp contDiff_fst).mul h₁))))).of_le (by exact_mod_cast le_top))

end Symbol

end NLW
