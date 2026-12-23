module

public import NLW.Acoustic.VanishClosePathEstJet
public import NLW.Acoustic.GraphFullConeMargin
public import NLW.Acoustic.GraphTrialGluedBase
public import NLW.Radial.HyperboloidCartesian

import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The clock and the gradient of the hyperbolic radius over the perturbed radial background

(7.25). In hyperboloid variables the interior phase is the radial reference with slope `v_b` plus
the correction `(α ε / 2) f`. If `V` is the radial component of its differential and `O` the squared
angular component, the two scalars of the core motion are

`w V / (1 - V² - O)` and `w² (1 - O) / (1 - V² - O)²`.

For the radial background they are `v_b / (1 - v_b²)` and `1 / (1 - v_b²)²`. After multiplication
by `1 - v_b²`, the correction changes the first scalar, and the square root of the second, by
`O(ε B)`, because `α ≤ 1 - v_b²`. The second scalar itself is the squared length, so for it the
normalizing factor is `(1 - v_b²)²`.

* `core_scalar_bounds`: the scalar perturbation estimate.
* `gradient_hyperboloidReferenceHeight`: the gradient of the radial reference.
* `interior_jet_components`: the components `V` and `O` for the interior graph of the seed.
* `interior_core_scalars_le`: the estimate for the interior graph of the seed.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

/-- Perturbation of the two scalars of the core motion by a differential of size `T`, where
`T ≤ τ (1 - v²)`. -/
theorem core_scalar_bounds {v T τ V O w : ℝ} (hs : 0 < 1 - v ^ 2) (hT : 0 ≤ T)
    (hTτ : T ≤ τ * (1 - v ^ 2)) (hτ : τ ≤ 1 / 12) (hV : |V - v| ≤ T) (hO : 0 ≤ O)
    (hOT : O ≤ T ^ 2) (hw : |w - 1| ≤ T) :
    3 / 4 * (1 - v ^ 2) ≤ 1 - (V ^ 2 + O) ∧
      |(1 - v ^ 2) * (w * V / (1 - (V ^ 2 + O))) - v| ≤ 7 * τ ∧
      |(1 - v ^ 2) * Real.sqrt ((w * V / (1 - (V ^ 2 + O))) ^ 2 + w ^ 2 / (1 - (V ^ 2 + O))) - 1| ≤
        7 * τ := by
  set s := 1 - v ^ 2 with hsdef
  set N := 1 - (V ^ 2 + O) with hN
  have hs₁ : s ≤ 1 := sub_le_self _ (sq_nonneg v)
  have hτ₀ : 0 ≤ τ := by
    by_contra h
    exact absurd (hT.trans hTτ) (not_le.mpr (mul_neg_of_neg_of_pos (not_le.mp h) hs))
  have hTτ₁ : T ≤ τ := hTτ.trans (mul_le_of_le_one_right hτ₀ hs₁)
  have hT₁ : T ≤ 1 / 12 := hTτ₁.trans hτ
  have hv : |v| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by
    have h : 0 < 1 - v ^ 2 := hs
    linarith only [h, sq v])
  have hTT : T ^ 2 ≤ T / 12 := by
    have h := mul_le_mul_of_nonneg_left hT₁ hT
    linarith only [h, sq T]
  have hVv : |V ^ 2 - v ^ 2| ≤ T * (2 + T) := by
    rw [show V ^ 2 - v ^ 2 = (V - v) * ((V - v) + 2 * v) by ring, abs_mul]
    refine mul_le_mul hV ((abs_add_le _ _).trans ?_) (abs_nonneg _) hT
    rw [abs_mul, abs_two]
    linarith only [hV, hv]
  have hNs : |s - N| ≤ 3 * T := by
    have e : s - N = (V ^ 2 - v ^ 2) + O := by
      rw [hsdef, hN]
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hO]
    linarith only [hVv, hOT, hTT, hT, sq T]
  have hNlo : 3 / 4 * s ≤ N := by
    have h1 := (abs_le.mp hNs).2
    have h2 := mul_le_mul_of_nonneg_right hτ hs.le
    linarith only [h1, h2, hTτ]
  have hN₀ : 0 < N := lt_of_lt_of_le (by linarith only [hs]) hNlo
  have hρ : |s / N - 1| ≤ 4 * τ := by
    rw [div_sub_one hN₀.ne', abs_div, abs_of_pos hN₀, div_le_iff₀ hN₀]
    have h := mul_le_mul_of_nonneg_left hNlo (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hτ₀)
    linarith only [hNs, hTτ, h]
  have hw₁ : |w| ≤ 13 / 12 := by
    have h := abs_add_le (w - 1) 1
    rw [sub_add_cancel, abs_one] at h
    linarith only [h, hw, hT₁]
  have hV₁ : |V| ≤ 13 / 12 := by
    have h := abs_add_le (V - v) v
    rw [sub_add_cancel] at h
    linarith only [h, hV, hv, hT₁]
  refine ⟨hNlo, ?_, ?_⟩
  · have e : s * (w * V / N) - v = (s / N - 1) * (w * V) + (w - 1) * V + (V - v) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have h1 : |s / N - 1| * (|w| * |V|) ≤ 4 * τ * (13 / 12 * (13 / 12)) :=
      mul_le_mul hρ (mul_le_mul hw₁ hV₁ (abs_nonneg _) (by norm_num)) (by positivity)
        (by positivity)
    have h2 : |w - 1| * |V| ≤ T * (13 / 12) := mul_le_mul hw hV₁ (abs_nonneg _) hT
    linarith only [h1, h2, hV, hTτ₁, hτ₀]
  · have hwpos : 0 < w := by linarith only [(abs_le.mp hw).1, hT₁]
    have hO₁ : O ≤ 1 := by linarith only [hOT, hTT, hT₁]
    have e : (w * V / N) ^ 2 + w ^ 2 / N = (w / N) ^ 2 * (1 - O) := by
      have h : 1 - O = V ^ 2 + N := by
        rw [hN]
        ring
      rw [h]
      have := hN₀.ne'
      field_simp
    have hr₁ : Real.sqrt (1 - O) ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by
      rw [one_pow]
      linarith only [hO]⟩
    have hr₂ : 1 - O ≤ Real.sqrt (1 - O) :=
      Real.le_sqrt_of_sq_le (by
        have h := mul_le_mul_of_nonneg_left (sub_le_self 1 hO) (sub_nonneg.mpr hO₁)
        linarith only [h, sq (1 - O)])
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_pos hwpos hN₀).le]
    set ρ := Real.sqrt (1 - O) with hρdef
    have hρ₀ : 0 ≤ ρ := Real.sqrt_nonneg _
    have e₂ : s * (w / N * ρ) - 1 = (s / N - 1) * (w * ρ) + (w - 1) * ρ + (ρ - 1) := by ring
    rw [e₂]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hρ₀]
    have h1 : |s / N - 1| * (|w| * ρ) ≤ 4 * τ * (13 / 12 * 1) :=
      mul_le_mul hρ (mul_le_mul hw₁ hr₁ hρ₀ (by norm_num)) (by positivity) (by positivity)
    have h2 : |w - 1| * ρ ≤ T * 1 := mul_le_mul hw hr₁ hρ₀ hT
    have h3 : |ρ - 1| ≤ T := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr₁)]
      linarith only [hr₂, hOT, hTT, hT]
    linarith only [h1, h2, h3, hTτ₁, hτ₀]

/-- The gradient of the radial reference away from the axis. -/
theorem gradient_hyperboloidReferenceHeight {g : ℝ → ℝ} {x : Space} (hx : x ≠ 0)
    (hg : DifferentiableAt ℝ g (Real.arsinh ‖x‖)) :
    gradient (hyperboloidReferenceHeight g) x =
      (deriv g (Real.arsinh ‖x‖) * (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ * ‖x‖⁻¹) • x := by
  have h := (hg.hasDerivAt.comp ‖x‖ (Real.hasDerivAt_arsinh ‖x‖)).comp_hasFDerivAt x
    (hasFDerivAt_norm_eq_innerSL_sphereNormalize hx)
  change HasFDerivAt (hyperboloidReferenceHeight g) _ x at h
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [inner_gradient_left, h.fderiv, real_inner_smul_left]
  change deriv g (Real.arsinh ‖x‖) * (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ *
    ⟪(sphereNormalize x : Space), u⟫_ℝ = _
  rw [coe_sphereNormalize_of_ne_zero hx, real_inner_smul_left]
  ring

/-- The hyperbolic radius of the hyperboloid point over `y`. -/
theorem arsinh_norm_similarityToHyperboloid {y : Space} (hy : ‖y‖ < 1) :
    Real.arsinh ‖similarityToHyperboloid y‖ = Real.log ((1 + ‖y‖) / (1 - ‖y‖)) / 2 := by
  have hm : 0 < 1 - ‖y‖ := sub_pos.mpr hy
  have hp : 0 < 1 + ‖y‖ := by positivity
  have hs : 0 < 1 - ‖y‖ ^ 2 := by
    have h := mul_pos hm hp
    linarith only [h, show (1 - ‖y‖) * (1 + ‖y‖) = 1 - ‖y‖ ^ 2 by ring]
  set d := Real.sqrt (1 - ‖y‖ ^ 2) with hd
  have hd₀ : 0 < d := Real.sqrt_pos.2 hs
  have hd₂ : d ^ 2 = 1 - ‖y‖ ^ 2 := Real.sq_sqrt hs.le
  have hn : ‖similarityToHyperboloid y‖ = d⁻¹ * ‖y‖ := by
    rw [similarityToHyperboloid, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd₀)]
  have hsq : Real.sqrt (1 + (d⁻¹ * ‖y‖) ^ 2) = d⁻¹ := by
    rw [show 1 + (d⁻¹ * ‖y‖) ^ 2 = (d⁻¹) ^ 2 by
      have := hd₀.ne'
      field_simp
      linarith only [hd₂]]
    exact Real.sqrt_sq (inv_pos.mpr hd₀).le
  rw [hn, Real.arsinh, hsq]
  have e : (1 + ‖y‖) / (1 - ‖y‖) = (d⁻¹ * ‖y‖ + d⁻¹) ^ 2 := by
    have h1 := hd₀.ne'
    have h2 := hm.ne'
    rw [← mul_add_one, mul_pow, inv_pow, hd₂, show 1 - ‖y‖ ^ 2 = (1 - ‖y‖) * (1 + ‖y‖) by ring]
    field_simp
    ring
  rw [e, Real.log_pow]
  push_cast
  ring

/-- The radial component `V` and the squared angular component `O` of the hyperbolic
differential of the interior graph of the seed, and their distance to the radial background.
Here `v` is the slope of the radial reference at the hyperbolic radius of the point and `B`
bounds the first jet of the correction. -/
theorem interior_jet_components {α ε B : ℝ} {g : ℝ → ℝ} {f : ℝ × Space → ℝ} {y : Space}
    (hy : y ≠ 0) (hy₁ : ‖y‖ < 1) (hα : 0 ≤ α) (hε : 0 ≤ ε) (hB : 0 ≤ B) (hg : ContDiff ℝ 2 g)
    (hf : DifferentiableAt ℝ f (0, similarityToHyperboloid y))
    (hspace : ‖hyperboloidDualVector (similarityToHyperboloid y)
      (gradient (fun u ↦ f (0, u)) (similarityToHyperboloid y))‖ ≤ B)
    (htime : |fderiv ℝ f (0, similarityToHyperboloid y) (1, 0)| ≤ B)
    (hψ : DifferentiableAt ℝ
      (interiorSimilarityGraph (seedBallGraph α ε (hyperboloidReferenceHeight g) f)) (0, y)) :
    let ψ := interiorSimilarityGraph (seedBallGraph α ε (hyperboloidReferenceHeight g) f)
    let w := phaseGraphSlope 1 ψ (0, y)
    let p := gradient (fun u ↦ ψ (0, u)) y
    let N := pathJetRadicand p y * (1 - ‖y‖ ^ 2)
    let v := deriv g (Real.log ((1 + ‖y‖) / (1 - ‖y‖)) / 2)
    ∃ V O : ℝ, ⟪p, y⟫_ℝ = ‖y‖ * (V - ‖y‖) / (1 - ‖y‖ ^ 2) ∧ N = 1 - (V ^ 2 + O) ∧
      |V - v| ≤ α * ε / 2 * B ∧ 0 ≤ O ∧ O ≤ (α * ε / 2 * B) ^ 2 ∧ |w - 1| ≤ α * ε / 2 * B := by
  intro ψ w p N v
  set x := similarityToHyperboloid y with hx
  set t := α * ε / 2 with ht
  set gb := hyperboloidReferenceHeight g with hgb
  set G : ℝ × Space → ℝ := seedBallGraph α ε gb f with hG
  set u := gradient (fun z ↦ f (0, z)) x with hu
  set P := gradient (fun z ↦ G (0, z)) x with hP
  have hm : 0 < 1 - ‖y‖ := sub_pos.mpr hy₁
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hs : 0 < 1 - ‖y‖ ^ 2 := by
    have h := mul_pos hm (show 0 < 1 + ‖y‖ by positivity)
    linarith only [h, show (1 - ‖y‖) * (1 + ‖y‖) = 1 - ‖y‖ ^ 2 by ring]
  set d := Real.sqrt (1 - ‖y‖ ^ 2) with hd
  have hd₀ : 0 < d := Real.sqrt_pos.2 hs
  have hd₂ : d ^ 2 = 1 - ‖y‖ ^ 2 := Real.sq_sqrt hs.le
  have hxy : x = d⁻¹ • y := rfl
  have hx₀ : x ≠ 0 := smul_ne_zero (inv_pos.mpr hd₀).ne' hy
  have hxn : ‖x‖ = d⁻¹ * ‖y‖ := by
    rw [hxy, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd₀)]
  have hxs : Real.sqrt (1 + ‖x‖ ^ 2) = d⁻¹ := by
    rw [hxn, show 1 + (d⁻¹ * ‖y‖) ^ 2 = (d⁻¹) ^ 2 by
      have := hd₀.ne'
      field_simp
      linarith only [hd₂]]
    exact Real.sqrt_sq (inv_pos.mpr hd₀).le
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hgbd : DifferentiableAt ℝ gb x := by
    have h := (hgd (Real.arsinh ‖x‖)).hasDerivAt.comp ‖x‖ (Real.hasDerivAt_arsinh ‖x‖)
    exact (h.comp_hasFDerivAt x (hasFDerivAt_norm_eq_innerSL_sphereNormalize hx₀)).differentiableAt
  have hg₀ : gradient gb x = (v * d / ‖y‖) • y := by
    rw [hgb, gradient_hyperboloidReferenceHeight hx₀ (hgd _), hxs, hx,
      arsinh_norm_similarityToHyperboloid hy₁, ← hx, hxn, hxy, smul_smul]
    congr 1
    have h1 := hd₀.ne'
    have h2 := hr.ne'
    field_simp
    rfl
  have hslice := hf.hasFDerivAt.comp x ((hasFDerivAt_const (0 : ℝ) x).prodMk (hasFDerivAt_id x))
  have hPeq : P = (v * d / ‖y‖) • y + t • u := by
    rw [← hg₀]
    refine ext_inner_right ℝ fun z ↦ ?_
    rw [inner_add_left, real_inner_smul_left, inner_gradient_left, inner_gradient_left,
      inner_gradient_left]
    have h := hgbd.hasFDerivAt.add (hslice.const_mul t)
    change HasFDerivAt (fun z ↦ G (0, z)) _ x at h
    change HasFDerivAt (fun z ↦ f (0, z)) _ x at hslice
    rw [h.fderiv, hslice.fderiv]
    rfl
  have hGfull : HasFDerivAt G ((fderiv ℝ gb x).comp (ContinuousLinearMap.snd ℝ ℝ Space) +
      t • fderiv ℝ f (0, x)) (0, x) := by
    have h1 := hgbd.hasFDerivAt.comp ((0 : ℝ), x)
      (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), x)))
    have h := h1.add (hf.hasFDerivAt.const_mul t)
    change HasFDerivAt G _ (0, x) at h
    exact h
  have hw : w = 1 + t * fderiv ℝ f (0, x) (1, 0) := by
    change phaseGraphSlope 1 (interiorSimilarityGraph G) (0, y) = _
    rw [phaseGraphSlope_one_interiorSimilarityGraph hGfull.differentiableAt hψ, phaseGraphSlope,
      hGfull.fderiv]
    change 1 + 1 * (fderiv ℝ gb x 0 + t * fderiv ℝ f (0, x) (1, 0)) = _
    rw [map_zero, zero_add, one_mul]
  obtain ⟨hnum, hrad⟩ := interiorSimilarityGraph_numerator_radicand hy₁ hGfull.differentiableAt
  have hnum' : 1 - ⟪p, y⟫_ℝ = (1 - ⟪P, x⟫_ℝ) / (1 - ‖y‖ ^ 2) := hnum
  have hN : N = 1 - ‖hyperboloidDualVector x P‖ ^ 2 := by
    change physicalGraphRadicand (interiorSimilarityGraph G) (0, y) * (1 - ‖y‖ ^ 2) = _
    rw [hrad]
    exact div_mul_cancel₀ _ hs.ne'
  -- radial and angular components
  set a := ⟪u, y⟫_ℝ with ha
  let V : ℝ := v + t * (d⁻¹ * a / ‖y‖)
  let O : ℝ := t ^ 2 * (‖u‖ ^ 2 - (a / ‖y‖) ^ 2)
  have hPx : ⟪P, x⟫_ℝ = ‖y‖ * V := by
    rw [hPeq, hxy, real_inner_smul_right, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    change d⁻¹ * (v * d / ‖y‖ * ‖y‖ ^ 2 + t * a) = ‖y‖ * (v + t * (d⁻¹ * a / ‖y‖))
    have h1 := hd₀.ne'
    have h2 := hr.ne'
    field_simp
  have hPn : ‖P‖ ^ 2 = (v * d) ^ 2 + 2 * t * (v * d / ‖y‖) * a + t ^ 2 * ‖u‖ ^ 2 := by
    rw [hPeq, norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm u y, ← ha]
    have h2 := hr.ne'
    field_simp
  have hdual : ‖hyperboloidDualVector x P‖ ^ 2 = V ^ 2 + O := by
    rw [norm_hyperboloidDualVector_sq, hPx, hPn]
    change _ = (v + t * (d⁻¹ * a / ‖y‖)) ^ 2 + t ^ 2 * (‖u‖ ^ 2 - (a / ‖y‖) ^ 2)
    change (v * d) ^ 2 + 2 * t * (v * d / ‖y‖) * a + t ^ 2 * ‖u‖ ^ 2 +
      (‖y‖ * (v + t * (d⁻¹ * a / ‖y‖))) ^ 2 = _
    have h1 := hd₀.ne'
    have h2 := hr.ne'
    have h3 : ‖y‖ ^ 2 = 1 - d ^ 2 := by linarith only [hd₂]
    rw [mul_pow ‖y‖, h3]
    field_simp
    ring
  have hc : ⟪p, y⟫_ℝ = ‖y‖ * (V - ‖y‖) / (1 - ‖y‖ ^ 2) := by
    have hi : ⟪p, y⟫_ℝ = 1 - (1 - ⟪P, x⟫_ℝ) / (1 - ‖y‖ ^ 2) := by linarith only [hnum']
    rw [hi, hPx]
    have h1 := hs.ne'
    field_simp
    ring
  have hub : ‖u‖ ^ 2 + (d⁻¹ * a) ^ 2 ≤ B ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hspace 2
    rw [norm_hyperboloidDualVector_sq] at h
    have e : ⟪u, x⟫_ℝ = d⁻¹ * a := by rw [hxy, real_inner_smul_right]
    rwa [e] at h
  have hcs : (a / ‖y‖) ^ 2 ≤ ‖u‖ ^ 2 := by
    refine sq_le_sq' ?_ ?_
    · rw [le_div_iff₀ hr]
      linarith only [(abs_le.mp (abs_real_inner_le_norm u y)).1]
    · rw [div_le_iff₀ hr]
      exact real_inner_le_norm u y
  have hrad₁ : |d⁻¹ * a / ‖y‖| ≤ B := by
    refine abs_le_of_sq_le_sq ?_ hB
    have e : (d⁻¹ * a / ‖y‖) ^ 2 = (a / ‖y‖) ^ 2 + (d⁻¹ * a) ^ 2 := by
      have h1 := hd₀.ne'
      have h2 := hr.ne'
      field_simp
      linear_combination (-1 : ℝ) * a ^ 2 * hd₂
    rw [e]
    linarith only [hub, hcs]
  have ht₀ : 0 ≤ t := by positivity
  have hVv : |V - v| ≤ t * B := by
    change |v + t * (d⁻¹ * a / ‖y‖) - v| ≤ _
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht₀]
    exact mul_le_mul_of_nonneg_left hrad₁ ht₀
  have hO₀ : 0 ≤ O := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hcs)
  have hO : O ≤ (t * B) ^ 2 := by
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    linarith only [hub, sq_nonneg (a / ‖y‖), sq_nonneg (d⁻¹ * a)]
  have hw₁ : |w - 1| ≤ t * B := by
    rw [hw, add_sub_cancel_left, abs_mul, abs_of_nonneg ht₀]
    exact mul_le_mul_of_nonneg_left htime ht₀
  exact ⟨V, O, hc, by rw [hN, hdual], hVv, hO₀, hO, hw₁⟩

/-- (7.25): for the interior graph of the seed, the first scalar of the motion of the hyperbolic
radius and the square root of the second (the squared length), each multiplied by `1 - v_b²`, agree
with those of the radial background up to `7 ε B / 2`. -/
theorem interior_core_scalars_le {α ε B : ℝ} {g : ℝ → ℝ} {f : ℝ × Space → ℝ} {y : Space}
    (hy : y ≠ 0) (hy₁ : ‖y‖ < 1) (hα : 0 ≤ α) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hsmall : ε * B ≤ 1 / 6) (hg : ContDiff ℝ 2 g)
    (hgap : let v := deriv g (Real.log ((1 + ‖y‖) / (1 - ‖y‖)) / 2)
      α ≤ 1 - v ^ 2 ∧ 0 < 1 - v ^ 2)
    (hf : DifferentiableAt ℝ f (0, similarityToHyperboloid y))
    (hspace : ‖hyperboloidDualVector (similarityToHyperboloid y)
      (gradient (fun u ↦ f (0, u)) (similarityToHyperboloid y))‖ ≤ B)
    (htime : |fderiv ℝ f (0, similarityToHyperboloid y) (1, 0)| ≤ B)
    (hψ : DifferentiableAt ℝ
      (interiorSimilarityGraph (seedBallGraph α ε (hyperboloidReferenceHeight g) f)) (0, y)) :
    let ψ := interiorSimilarityGraph (seedBallGraph α ε (hyperboloidReferenceHeight g) f)
    let w := phaseGraphSlope 1 ψ (0, y)
    let p := gradient (fun u ↦ ψ (0, u)) y
    let N := pathJetRadicand p y * (1 - ‖y‖ ^ 2)
    let c := w * ((1 - ⟪p, y⟫_ℝ) * ‖y‖ + ⟪p, y⟫_ℝ / ‖y‖) / N
    let v := deriv g (Real.log ((1 + ‖y‖) / (1 - ‖y‖)) / 2)
    |(1 - v ^ 2) * c - v| ≤ 7 * (ε * B / 2) ∧
      |(1 - v ^ 2) * Real.sqrt (c ^ 2 + w ^ 2 / N) - 1| ≤ 7 * (ε * B / 2) := by
  intro ψ w p N c v
  obtain ⟨V, O, hA, hN, hV, hO₀, hO, hw⟩ :=
    interior_jet_components hy hy₁ hα hε hB hg hf hspace htime hψ
  have hr : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hs : 1 - ‖y‖ ^ 2 ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ (norm_nonneg y) hy₁ two_ne_zero)).ne'
  have hc : c = w * V / (1 - (V ^ 2 + O)) := by
    change w * ((1 - ⟪p, y⟫_ℝ) * ‖y‖ + ⟪p, y⟫_ℝ / ‖y‖) / N = _
    rw [show N = 1 - (V ^ 2 + O) from hN]
    congr 2
    rw [show ⟪p, y⟫_ℝ = _ from hA]
    field_simp
    ring
  have hT₀ : 0 ≤ α * ε / 2 * B := by positivity
  have hTτ : α * ε / 2 * B ≤ ε * B / 2 * (1 - v ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hgap.1 (div_nonneg (mul_nonneg hε hB) zero_le_two)
    linarith only [h]
  obtain ⟨-, h1, h2⟩ := core_scalar_bounds hgap.2 hT₀ hTτ (by linarith only [hsmall]) hV hO₀ hO hw
  rw [hc, show N = 1 - (V ^ 2 + O) from hN]
  exact ⟨h1, h2⟩

end NLW
