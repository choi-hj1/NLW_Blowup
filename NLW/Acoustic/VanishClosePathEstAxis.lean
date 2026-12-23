module

public import NLW.Acoustic.VanishClosePathEstSymbols
public import NLW.Acoustic.VanishClosePathEstMotion

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The core cosine near the axis

Lemma 7.6, the passage through the center. Near the center the inverse metric of the frozen symbols
is close to the identity, so the cosine of the hyperbolic radius is close to the Cartesian radial
cosine.

* `GraphJoinPlateauLimitSymbols.exists_axis_cosine_le`: the comparison on a small ball, from the
  size of the inverse metric at the center.
* `frozen_center_metric_sub_id_le`: the inverse metric of the frozen symbols at the center.
* `frozen_exists_axis_cosine_le`: the field `axis_cosine` of `VanishClosePathEstimates`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Base" => TorusPhase × Space
local notation "RayT" => TorusRayPhase Space

/-- Cosines in an operator close to the identity are close to Euclidean cosines. -/
theorem abs_operator_cosine_sub_le {T : Space →L[ℝ] Space} {σ : ℝ} (hσ : σ ≤ 1 / 2)
    (hT : ‖T - ContinuousLinearMap.id ℝ Space‖ ≤ σ) {u v : Space} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    |⟪T u, v⟫_ℝ / (Real.sqrt ⟪T u, u⟫_ℝ * Real.sqrt ⟪T v, v⟫_ℝ) - ⟪u, v⟫_ℝ| ≤ 4 * σ := by
  have hσ₀ : 0 ≤ σ := (norm_nonneg _).trans hT
  have hb {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : |⟪T a, b⟫_ℝ - ⟪a, b⟫_ℝ| ≤ σ := by
    rw [← inner_sub_left]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hb, mul_one]
    refine ((T - ContinuousLinearMap.id ℝ Space).le_opNorm a).trans ?_
    rwa [ha, mul_one]
  have hq {a : Space} (ha : ‖a‖ = 1) : 1 - σ ≤ ⟪T a, a⟫_ℝ ∧ ⟪T a, a⟫_ℝ ≤ 1 + σ := by
    have h := abs_le.mp (hb ha ha)
    rw [real_inner_self_eq_norm_sq, ha, one_pow] at h
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  set s := Real.sqrt ⟪T u, u⟫_ℝ * Real.sqrt ⟪T v, v⟫_ℝ with hs
  have hlo : 1 - σ ≤ s := by
    have h := mul_le_mul (Real.sqrt_le_sqrt (hq hu).1) (Real.sqrt_le_sqrt (hq hv).1)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rwa [Real.mul_self_sqrt (by linarith only [hσ])] at h
  have hhi : s ≤ 1 + σ := by
    have h := mul_le_mul (Real.sqrt_le_sqrt (hq hu).2) (Real.sqrt_le_sqrt (hq hv).2)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rwa [Real.mul_self_sqrt (by linarith only [hσ₀])] at h
  have hs₀ : 0 < s := by linarith only [hlo, hσ]
  have hc : |⟪u, v⟫_ℝ| ≤ 1 := by
    have h := abs_real_inner_le_norm u v
    rwa [hu, hv, one_mul] at h
  rw [div_sub' hs₀.ne', abs_div, abs_of_pos hs₀, div_le_iff₀ hs₀]
  have e : ⟪T u, v⟫_ℝ - s * ⟪u, v⟫_ℝ = (⟪T u, v⟫_ℝ - ⟪u, v⟫_ℝ) + (1 - s) * ⟪u, v⟫_ℝ := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h1 : |1 - s| * |⟪u, v⟫_ℝ| ≤ σ * 1 :=
    mul_le_mul (abs_le.mpr ⟨by linarith only [hhi], by linarith only [hlo]⟩) hc (abs_nonneg _) hσ₀
  have h2 := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ s by linarith only [hlo, hσ])
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hσ₀)
  linarith only [hb hu hv, h1, h2]

variable {R : ℝ}

/-- If the inverse metric at the center is within `σ` of the identity, then on a small ball the
cosine of the hyperbolic radius is within `4 σ` of the Cartesian radial cosine. -/
theorem GraphJoinPlateauLimitSymbols.exists_axis_cosine_le (L : GraphJoinPlateauLimitSymbols R)
    {σ : ℝ} (hσ : σ ≤ 1 / 2) (h : ∀ θ ∈ torusPhaseSet,
      ‖L.b (L.p₀, θ, 0) - ContinuousLinearMap.id ℝ Space‖ < σ) :
    ∃ ρ > 0, ∀ q : RayT, q.1 ∈ torusPhaseSet → q.2.1 ≠ 0 → q.2.2 ≠ 0 → ‖q.2.1‖ < ρ →
      |L.pathCosine pathCoreCoordinate q - graphBandCartesianCosine q| ≤ 4 * σ := by
  have hcont : Continuous fun z : Space × TorusPhase ↦
      ‖L.b (L.p₀, z.2, z.1) - ContinuousLinearMap.id ℝ Space‖ :=
    ((L.smooth_metric.continuous.comp
      (continuous_const.prodMk (continuous_snd.prodMk continuous_fst))).sub continuous_const).norm
  have hev : ∀ᶠ y in 𝓝 (0 : Space), ∀ θ ∈ torusPhaseSet,
      ‖L.b (L.p₀, θ, y) - ContinuousLinearMap.id ℝ Space‖ < σ :=
    isCompact_torusPhaseSet.eventually_forall_of_forall_eventually fun θ hθ ↦
      Tendsto.eventually_lt_const (h θ hθ) (hcont.tendsto ((0 : Space), θ))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min ρ 1, lt_min hρ one_pos, fun q hθ hy hζ hr ↦ ?_⟩
  have hy₁ : ‖q.2.1‖ < 1 := hr.trans_le (min_le_right _ _)
  have hT := (hball (y := q.2.1) (by rw [dist_zero_right]; exact hr.trans_le (min_le_left _ _))
    q.1 hθ).le
  set T := L.b (L.p₀, q.1, q.2.1) with hTdef
  have hyn : 0 < ‖q.2.1‖ := norm_pos_iff.mpr hy
  have hζn : 0 < ‖q.2.2‖ := norm_pos_iff.mpr hζ
  have hs : 0 < 1 - ‖q.2.1‖ ^ 2 := sub_pos.mpr (pow_lt_one₀ hyn.le hy₁ two_ne_zero)
  let u := ‖q.2.2‖⁻¹ • q.2.2
  let v := ‖q.2.1‖⁻¹ • q.2.1
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hζn.ne']
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hyn.ne']
  have hgrad : pathGradient pathCoreCoordinate (q.1, q.2.1) = (1 - ‖q.2.1‖ ^ 2)⁻¹ • v := by
    refine ext_inner_right ℝ fun z ↦ ?_
    rw [inner_pathGradient, (hasFDerivAt_pathCoreCoordinate (z := (q.1, q.2.1)) hy hy₁).2,
      real_inner_smul_left, real_inner_smul_left]
  have hζu : q.2.2 = ‖q.2.2‖ • u := by
    rw [smul_smul, mul_inv_cancel₀ hζn.ne', one_smul]
  have hscale {c : ℝ} (hc : 0 < c) (z : Space) :
      Real.sqrt ⟪T (c • z), c • z⟫_ℝ = c * Real.sqrt ⟪T z, z⟫_ℝ := by
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc.le]
  have hcos : L.pathCosine pathCoreCoordinate q =
      ⟪T u, v⟫_ℝ / (Real.sqrt ⟪T u, u⟫_ℝ * Real.sqrt ⟪T v, v⟫_ℝ) := by
    have hk : L.k q = ‖q.2.2‖ * Real.sqrt ⟪T u, u⟫_ℝ := by
      rw [← hscale hζn, ← hζu]
      rfl
    rw [pathCosine, pathGradientSq, hk, hgrad, ← hTdef, hscale (inv_pos.mpr hs)]
    have e : ⟪T q.2.2, (1 - ‖q.2.1‖ ^ 2)⁻¹ • v⟫_ℝ =
        (‖q.2.2‖ * (1 - ‖q.2.1‖ ^ 2)⁻¹) * ⟪T u, v⟫_ℝ := by
      conv_lhs => rw [hζu]
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [e, show ‖q.2.2‖ * Real.sqrt ⟪T u, u⟫_ℝ *
      ((1 - ‖q.2.1‖ ^ 2)⁻¹ * Real.sqrt ⟪T v, v⟫_ℝ) = (‖q.2.2‖ * (1 - ‖q.2.1‖ ^ 2)⁻¹) *
        (Real.sqrt ⟪T u, u⟫_ℝ * Real.sqrt ⟪T v, v⟫_ℝ) by ring]
    exact mul_div_mul_left _ _ (mul_pos hζn (inv_pos.mpr hs)).ne'
  have hcart : graphBandCartesianCosine q = ⟪u, v⟫_ℝ := by
    rw [graphBandCartesianCosine, graphBandAxisDirection, real_inner_smul_right, div_eq_inv_mul]
  rw [hcos, hcart]
  exact abs_operator_cosine_sub_le hσ hT hu hv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

section Frozen

variable (eG : E ≃L[ℝ] (ℝ × ℝ) × Space) (rate : Angles) {L₁ L₂ : ℝ} (δ : ℝ)
  {margin q r : ℝ} {base : E → ℝ} {corr : ℕ → E → ℝ} (hq : 0 < q) (hqr : q < r)
  (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) {η w₀ : ℝ} (hmar : 0 < margin) (hη : 0 ≤ η)
  (hmη : margin ≤ η ^ 2) (hw₀ : 0 < w₀)
  (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199),
    ContDiff ℝ (2 + 1 : ℕ) (trialGraphCoefficient base corr i))
  (h₁ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
    Periodic (trialGraphCoefficient base corr i) (eG.symm ((L₁, 0), 0)))
  (h₂ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
    Periodic (trialGraphCoefficient base corr i) (eG.symm ((0, L₂), 0)))
  (hgeom : ∀ θ y, y ∈ ball (0 : Space) r →
    (let g := gradient (fun x ↦ (base ∘ eG.symm) (θ, x)) y
     ‖g‖ + η ≤ 1 - ⟪g, y⟫_ℝ) ∧
    w₀ ≤ phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, y))
  (R : ℝ) {β : ℝ} (hβ : β ≤ 1 / 16)
  (hgrad : ∀ θ, ‖gradient (fun x ↦ (base ∘ eG.symm) (θ, x)) 0‖ ≤ β)
  (hslow : ∀ θ,
    |fderiv ℝ (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, 0) (1, 0)| ≤ β)

include hβ hgrad hslow in
/-- At the center the inverse metric of the frozen symbols is within `5 β` of the identity, if
`β` bounds the first jet of the base there. -/
theorem frozen_center_metric_sub_id_le {p : TorusPhase} (hp : p ∈ torusPhaseSet) :
    let L := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R
    ‖L.b (L.p₀, p, 0) - ContinuousLinearMap.id ℝ Space‖ ≤ 5 * β := by
  intro L
  obtain ⟨θ, h⟩ := graphJoinFrozenSymbols_exists_jet eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf
    h₁ h₂ hgeom R hp
  obtain ⟨-, -, -, -, hb, -, -⟩ := h 0 (mem_closedBall_self hq.le)
  set g := gradient (fun x ↦ (base ∘ eG.symm) (θ, x)) 0 with hg
  set w := phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, 0) with hw
  have hgβ : ‖g‖ ≤ β := hgrad θ
  have hβ₀ : 0 ≤ β := (norm_nonneg g).trans hgβ
  have hwβ : |w - 1| ≤ β := by
    rw [hw, phaseGraphSlope, one_mul, add_sub_cancel_left]
    exact hslow θ
  have hw' := abs_le.mp hwβ
  have hN : pathJetRadicand g 0 = 1 - ‖g‖ ^ 2 := by
    rw [pathJetRadicand, inner_zero_right, sub_zero, one_pow]
  have hg₂ : ‖g‖ ^ 2 ≤ β * (1 / 16) := by
    rw [pow_two]
    exact mul_le_mul hgβ (hgβ.trans hβ) (norm_nonneg _) hβ₀
  have hN₁ : 15 / 16 ≤ 1 - ‖g‖ ^ 2 := by linarith only [hg₂, hβ]
  have hN₀ : 0 < 1 - ‖g‖ ^ 2 := by linarith only [hN₁]
  have hD : ‖pathJetDrift w g 0‖ ≤ 2 * β := by
    rw [pathJetDrift, hN, smul_zero, zero_add, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_pos hN₀]
    have h1 : |w| / (1 - ‖g‖ ^ 2) ≤ 2 := (div_le_iff₀ hN₀).mpr (abs_le.mpr
      ⟨by linarith only [hw'.1, hN₁, hβ], by linarith only [hw'.2, hN₁, hβ]⟩)
    exact mul_le_mul h1 hgβ (norm_nonneg _) zero_le_two
  have hW : |w ^ 2 / (1 - ‖g‖ ^ 2) - 1| ≤ 4 * β := by
    have hww : (w - 1) ^ 2 ≤ β * (1 / 16) := by
      rw [← sq_abs, pow_two]
      exact mul_le_mul hwβ (hwβ.trans hβ) (abs_nonneg _) hβ₀
    have h3 := mul_le_mul_of_nonneg_left hN₁ hβ₀
    rw [div_sub_one hN₀.ne', abs_div, abs_of_pos hN₀, div_le_iff₀ hN₀]
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith only [hw'.1, sq_nonneg (w - 1), sq_nonneg ‖g‖, h3, hβ₀, show w ^ 2 =
        (w - 1) ^ 2 + 2 * (w - 1) + 1 by ring]
    · linarith only [hw'.2, hww, hg₂, h3, hβ₀, show w ^ 2 = (w - 1) ^ 2 + 2 * (w - 1) + 1 by ring]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ζ ↦ ?_
  rw [sub_apply, ContinuousLinearMap.id_apply, hb, pathJetMetric, hN, inner_zero_left, zero_smul,
    sub_zero, add_sub_assoc, show (w ^ 2 / (1 - ‖g‖ ^ 2)) • ζ - ζ =
      (w ^ 2 / (1 - ‖g‖ ^ 2) - 1) • ζ by rw [sub_smul, one_smul]]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 : |⟪pathJetDrift w g 0, ζ⟫_ℝ| * ‖pathJetDrift w g 0‖ ≤ 2 * β * ‖ζ‖ * (2 * β) :=
    mul_le_mul ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hD (norm_nonneg ζ))) hD (norm_nonneg _) (by positivity)
  have h2 := mul_le_mul_of_nonneg_right hW (norm_nonneg ζ)
  have h3 := mul_le_mul_of_nonneg_left hβ (mul_nonneg hβ₀ (norm_nonneg ζ))
  linarith only [h1, h2, h3, mul_nonneg hβ₀ (norm_nonneg ζ)]

include hβ hgrad hslow in
/-- The field `axis_cosine` for the frozen symbols: near the axis the core cosine is within
`4 σ` of the Cartesian cosine, for every `σ > 5 β`. -/
theorem frozen_exists_axis_cosine_le {σ : ℝ} (hβσ : 5 * β < σ) (hσ : σ ≤ 1 / 2) :
    let L := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R
    ∃ ρ > 0, ∀ x : RayT, x.1 ∈ torusPhaseSet → x.2.1 ≠ 0 → x.2.2 ≠ 0 → ‖x.2.1‖ < ρ →
      |L.pathCosine pathCoreCoordinate x - graphBandCartesianCosine x| ≤ 4 * σ :=
  GraphJoinPlateauLimitSymbols.exists_axis_cosine_le _ hσ fun _ hp ↦
    (frozen_center_metric_sub_id_le eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R hβ
      hgrad hslow hp).trans_lt hβσ

end Frozen

end NLW
