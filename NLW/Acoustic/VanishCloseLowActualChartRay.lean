module

public import NLW.Acoustic.VanishCloseHighFaceTransport
public import NLW.Acoustic.VanishCloseLowCopyMass

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Tests of the low window in the compact chart

Step 3 of the proof of Lemma 8.11, and Section 7. A test of the ray states with support in the low
window is a smooth function of the compact radius `u = r / (1 + r)`. Its transport in the compact
chart is the transport along the ray field, up to the derivative of the cutoff in the position.

* `lowChartMagnitude`: a smooth function equal to `u / (1 - u)` for `u ≤ 1 / 2`.
* `lowChartTest`: the test in the compact chart.
* `highTransport_lowChartTest`: the transport.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "RayR" => ResolvedRayPhase Space

/-- A smooth function equal to `u / (1 - u)` for `u ≤ 1 / 2` and at least one for `u ≥ 1 / 2`. -/
@[expose] def lowChartMagnitude (u : ℝ) : ℝ :=
  (1 - Real.smoothTransition (4 * u - 2)) * (u / (1 - u)) + Real.smoothTransition (4 * u - 2)

theorem lowChartMagnitude_eq {u : ℝ} (hu : u ≤ 1 / 2) : lowChartMagnitude u = u / (1 - u) := by
  rw [lowChartMagnitude, Real.smoothTransition.zero_of_nonpos (by linarith only [hu]), sub_zero,
    one_mul, add_zero]

private theorem lowChartMagnitude_one {u : ℝ} (hu : 3 / 4 ≤ u) : lowChartMagnitude u = 1 := by
  rw [lowChartMagnitude, Real.smoothTransition.one_of_one_le (by linarith only [hu]), sub_self,
    zero_mul, zero_add]

theorem one_le_lowChartMagnitude {u : ℝ} (hu : 1 / 2 ≤ u) : 1 ≤ lowChartMagnitude u := by
  rcases le_or_gt (3 / 4) u with h | h
  · exact (lowChartMagnitude_one h).ge
  · have h₁ : 1 ≤ u / (1 - u) := by
      rw [le_div_iff₀ (by linarith only [h])]
      linarith only [hu]
    have h₂ := Real.smoothTransition.le_one (4 * u - 2)
    rw [lowChartMagnitude]
    have h₃ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 h₂)
    linarith only [h₃]

theorem contDiff_lowChartMagnitude : ContDiff ℝ ∞ lowChartMagnitude := by
  refine contDiff_iff_contDiffAt.2 fun u ↦ ?_
  rcases lt_or_ge u 1 with h | h
  · have hs : ContDiffAt ℝ ∞ (fun u : ℝ ↦ Real.smoothTransition (4 * u - 2)) u :=
      (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt
    exact ((contDiffAt_const.sub hs).mul (contDiffAt_id.div (contDiffAt_const.sub contDiffAt_id)
      (sub_pos.2 h).ne')).add hs
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (show 3 / 4 < u by linarith only [h])] with v hv
    exact lowChartMagnitude_one hv.le

private theorem hasDerivAt_lowChartMagnitude {u : ℝ} (hu : u < 1 / 2) :
    HasDerivAt lowChartMagnitude (((1 - u) ^ 2)⁻¹) u := by
  have h₁ : (1 : ℝ) - u ≠ 0 := by linarith only [hu]
  have h₂ := (hasDerivAt_id u).div ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)) h₁
  refine (h₂.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [id, Pi.sub_apply]
    field_simp
    ring
  · filter_upwards [gt_mem_nhds hu] with v hv
    exact lowChartMagnitude_eq hv.le

/-- The ray state of a state of the compact chart. -/
@[expose] def lowChartRay (q : RayR) : Ray :=
  logFaceResolvedToRay (q.1, q.2.1, lowChartMagnitude q.2.2.1, q.2.2.2)

/-- The test `φ(y) f` in the compact chart. -/
@[expose] def lowChartTest (φ : Space → ℝ) (f : Ray → ℝ) (q : RayR) : ℝ :=
  φ q.2.1 * f (lowChartRay q)

theorem lowChartRay_magnitude (q : RayR) : lowChartRay q 10 = lowChartMagnitude q.2.2.1 := rfl

theorem contDiff_lowChartRay : ContDiff ℝ ∞ lowChartRay :=
  logFaceResolvedToRay.contDiff.comp (contDiff_fst.prodMk (contDiff_snd.fst.prodMk
    ((contDiff_lowChartMagnitude.comp contDiff_snd.snd.fst).prodMk contDiff_snd.snd.snd)))

variable {φ : Space → ℝ} {f : Ray → ℝ}

theorem contDiff_lowChartTest (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (lowChartTest φ f) :=
  (hφ.comp contDiff_snd.fst).mul (hf.comp contDiff_lowChartRay)

/-- Beyond the compact radius `1 / 2` the state is outside the low window. -/
theorem lowChartRay_notMem {q : RayR} (hq : 1 / 2 ≤ q.2.2.1) :
    ¬2 * Real.pi * lowChartRay q 10 < classTwoThreshold := by
  rw [lowChartRay_magnitude, not_lt]
  have h₁ := one_le_lowChartMagnitude hq
  have h₂ := Real.two_le_pi
  have h₃ : classTwoThreshold = 1 / 8 := rfl
  have h₄ := mul_le_mul_of_nonneg_left h₁ Real.two_pi_pos.le
  rw [h₃]
  linarith only [h₂, h₄]

/-- Step 3 of the proof of Lemma 8.11. The transport of a test of the low window in the compact
chart. -/
theorem highTransport_lowChartTest {R : ℝ} (L : GraphJoinPlateauLimitSymbols R) (δ c : ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f)
    (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) (q : RayR) (v : ℝ) :
    vanishCloseHighTransport L δ c (lowChartTest φ f) q v =
      φ q.2.1 * vanishCloseTransport (L.field δ c) f (lowChartRay q) v +
        f (lowChartRay q) * fderiv ℝ φ q.2.1 (resolvedRayVelocity L.k L.mom L.Ω δ q v).2.1 := by
  let x := lowChartRay q
  let W := resolvedRayVelocity L.k L.mom L.Ω δ q v
  let e := resolvedRayError L.k L.mom L.Ω q
  let u := q.2.2.1
  have hx : logFaceRayToResolved x = (q.1, q.2.1, lowChartMagnitude u, q.2.2.2) :=
    logFaceRayToResolved_resolvedToRay _
  have hfield : L.field δ c x v = (logFaceResolvedToRay (W.1, W.2.1, ((δ + e) * v) * x 10, W.2.2.2),
      (2 * c + e) * v) := by
    refine (logFaceRayField_apply L.k L.mom L.Ω δ c x v).trans ?_
    dsimp only
    rw [hx]
    rfl
  let Z : RayR := (W.1, W.2.1, u * (1 - u) * (δ + e) * v, W.2.2.2)
  have hfd := (hf.differentiable (by simp)) x
  have hφd := (hφ.differentiable (by simp)) q.2.1
  -- the derivative of the state
  have hstate (hu : u < 1 / 2) : HasFDerivAt lowChartRay (fderiv ℝ lowChartRay q) q ∧
      fderiv ℝ lowChartRay q Z = (L.field δ c x v).1 := by
    have h₀ := (contDiff_lowChartRay.differentiable (by simp) q).hasFDerivAt
    refine ⟨h₀, ?_⟩
    have hs : HasFDerivAt (Prod.snd : RayR → Space × ℝ × Space) _ q := hasFDerivAt_snd (𝕜 := ℝ)
    have h₁ := logFaceResolvedToRay.hasFDerivAt.comp q ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk
      (hs.fst.prodMk (((hasDerivAt_lowChartMagnitude hu).comp_hasFDerivAt q hs.snd.fst).prodMk
        hs.snd.snd)))
    rw [h₀.unique h₁, hfield]
    change logFaceResolvedToRay (W.1, W.2.1, ((1 - u) ^ 2)⁻¹ * (u * (1 - u) * (δ + e) * v),
      W.2.2.2) = _
    have h₂ : x 10 = u / (1 - u) := lowChartMagnitude_eq hu.le
    have h₃ : (1 : ℝ) - u ≠ 0 := by linarith only [hu]
    have h₄ : ((1 - u) ^ 2)⁻¹ * (u * (1 - u) * (δ + e) * v) = (δ + e) * v * x 10 := by
      rw [h₂]
      field_simp
    rw [h₄]
  have hd : fderiv ℝ (lowChartTest φ f) q Z = φ q.2.1 * fderiv ℝ f x (fderiv ℝ lowChartRay q Z) +
      f x * fderiv ℝ φ q.2.1 W.2.1 := by
    have hs : HasFDerivAt (Prod.snd : RayR → Space × ℝ × Space) _ q := hasFDerivAt_snd (𝕜 := ℝ)
    have h₁ := (hφd.hasFDerivAt.comp q hs.fst).mul
      (hfd.hasFDerivAt.comp q (contDiff_lowChartRay.differentiable (by simp) q).hasFDerivAt)
    exact congrArg (fun N ↦ N Z) h₁.fderiv
  change fderiv ℝ (lowChartTest φ f) q Z + (2 * c + e) * v * (φ q.2.1 * f x) = _
  rw [hd, vanishCloseTransport]
  change _ = φ q.2.1 * (fderiv ℝ f x (L.field δ c x v).1 + (L.field δ c x v).2 * f x) + _
  rcases lt_or_ge u (1 / 2) with hu | hu
  · rw [(hstate hu).2, hfield]
    ring
  · have hnot : x ∉ tsupport f := fun hm ↦ lowChartRay_notMem hu (hfs hm)
    have h₁ : f x = 0 := image_eq_zero_of_notMem_tsupport hnot
    have h₂ : fderiv ℝ f x = 0 := by
      by_contra h
      exact hnot (support_fderiv_subset ℝ h)
    rw [h₁, h₂]
    change φ q.2.1 * 0 + 0 * _ + _ = φ q.2.1 * (0 + _) + _
    ring

end NLW
