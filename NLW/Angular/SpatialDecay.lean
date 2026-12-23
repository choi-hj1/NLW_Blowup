module

public import NLW.Angular.SpatialTransport

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import NLW.Angular.TransportDecay

/-! # Weighted decay and spatial differentiation of damped transport -/

public section

open scoped ContDiff
open MeasureTheory Set

namespace NLW

/-- For a continuous source, damped transport preserves the time weight `(1 + t)^j`
on every forward slab, with a constant depending only on the damping floor and the exponent. -/
theorem exists_nonneg_abs_dampedTransport_mul_pow_le {B : ℝ} (hB : 0 < B) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {b κ₀ κ M : ℝ} (v : ℝ × ℝ) {f : ℝ × (ℝ × ℝ) → ℝ},
      B ≤ b → 0 ≤ κ₀ → κ₀ ≤ κ → Continuous f →
      (∀ t ∈ Icc κ₀ κ, ∀ y, |f (t, y)| * (1 + t) ^ j ≤ M) →
      ∀ y, |dampedTransport b κ₀ v f (κ, y)| * (1 + κ) ^ j ≤ C * M := by
  obtain ⟨C, hC, hscalar⟩ := exists_nonneg_abs_dampedIntegral_mul_pow_le hB j
  refine ⟨C, hC, ?_⟩
  intro b κ₀ κ M v f hb hκ₀ hκ hf hbound y
  have hM : 0 ≤ M :=
    (mul_nonneg (abs_nonneg (f (κ₀, 0))) (pow_nonneg (add_nonneg zero_le_one hκ₀) j)).trans
      (hbound κ₀ ⟨le_rfl, hκ⟩ 0)
  have hchar : Continuous (fun t => f (t, y - (κ - t) • v)) := by fun_prop
  exact hscalar hκ₀ hκ hb hM hchar (fun t ht => hbound t ht _)

/-- The derivative in the constant spatial direction `w`, with time held fixed. -/
@[expose] noncomputable def spatialDirectionalDeriv (w : ℝ × ℝ)
    (f : ℝ × (ℝ × ℝ) → ℝ) (p : ℝ × (ℝ × ℝ)) : ℝ :=
  fderiv ℝ f p (0, w)

/-- A spatial directional derivative of a smooth function is smooth. -/
theorem contDiff_spatialDirectionalDeriv (w : ℝ × ℝ) {f : ℝ × (ℝ × ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (spatialDirectionalDeriv w f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem hasFDerivAt_intervalIntegral_spatial
    {F : (ℝ × ℝ) → ℝ → ℝ} (hF : ContDiff ℝ 1 (Function.uncurry F))
    (a b : ℝ) (y : ℝ × ℝ) :
    HasFDerivAt (fun z => ∫ t in a..b, F z t)
      (∫ t in a..b, fderiv ℝ (fun z => F z t) y) y := by
  have hset (c d : ℝ) :
      HasFDerivAt (fun z => ∫ t in Ioc c d, F z t)
        (∫ t in Ioc c d, fderiv ℝ (fun z => F z t) y) y :=
    hasFDerivAt_integral_of_contDiffOn (u := univ) Filter.univ_mem
      isCompact_Icc (measure_Ioc_lt_top (μ := volume)).ne Ioc_subset_Icc_self hF.contDiffOn
  exact (hset a b).sub (hset b a)

/-- The constant spatial directional derivative commutes with damped transport.
The integration endpoints are held fixed in the spatial differentiation. -/
theorem spatialDirectionalDeriv_dampedTransport (b κ₀ : ℝ) (v w : ℝ × ℝ)
    {f : ℝ × (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f) :
    spatialDirectionalDeriv w (dampedTransport b κ₀ v f) =
      dampedTransport b κ₀ v (spatialDirectionalDeriv w f) := by
  funext p
  let F (z : ℝ × ℝ) (t : ℝ) :=
    Real.exp (-b * (p.1 - t)) * f (t, z - (p.1 - t) • v)
  have hF : ContDiff ℝ 1 (Function.uncurry F) := by
    dsimp only [Function.uncurry, F]
    fun_prop
  have hslice :
      fderiv ℝ (fun z => dampedTransport b κ₀ v f (p.1, z)) p.2 =
        (∫ t in κ₀..p.1, fderiv ℝ (fun z => F z t) p.2) :=
    (hasFDerivAt_intervalIntegral_spatial hF κ₀ p.1 p.2).fderiv
  have hparam : ContDiff ℝ 1 (Function.uncurry (fun t z => F z t)) :=
    hF.comp (contDiff_snd.prodMk contDiff_fst)
  have hcont : Continuous (fun t => fderiv ℝ (fun z => F z t) p.2) :=
    Continuous.fderiv_one hparam continuous_const
  have hrestrict :
      fderiv ℝ (fun z => dampedTransport b κ₀ v f (p.1, z)) p.2 w =
        spatialDirectionalDeriv w (dampedTransport b κ₀ v f) p := by
    have hd := ((contDiff_dampedTransport b κ₀ v hf).differentiable one_ne_zero p).hasFDerivAt
    simpa only [Function.comp_def, Prod.mk.eta, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, spatialDirectionalDeriv] using
      congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L w)
        (hd.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv
  rw [← hrestrict, hslice, ContinuousLinearMap.intervalIntegral_apply
    (hcont.intervalIntegrable _ _)]
  unfold dampedTransport dampedIntegral
  apply intervalIntegral.integral_congr
  intro t _
  have hshift := (hasFDerivAt_id (𝕜 := ℝ) p.2).sub_const ((p.1 - t) • v)
  have hcurve := (hasFDerivAt_prodMk_right t (p.2 - (p.1 - t) • v)).comp p.2 hshift
  have hd := (hf.differentiable one_ne_zero (t, p.2 - (p.1 - t) • v)).hasFDerivAt
  have hpoint := ((hd.comp p.2 hcurve).const_mul (Real.exp (-b * (p.1 - t)))).fderiv
  exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L w) hpoint

/-- Apply a list of constant spatial directional derivatives, with the head outermost. -/
@[expose] noncomputable def iteratedSpatialDirectionalDeriv (directions : List (ℝ × ℝ))
    (f : ℝ × (ℝ × ℝ) → ℝ) : ℝ × (ℝ × ℝ) → ℝ :=
  directions.foldr spatialDirectionalDeriv f

/-- Any finite list of constant spatial derivatives preserves smoothness. -/
theorem contDiff_iteratedSpatialDirectionalDeriv (directions : List (ℝ × ℝ))
    {f : ℝ × (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (iteratedSpatialDirectionalDeriv directions f) := by
  induction directions with
  | nil => exact hf
  | cons w directions ih => exact contDiff_spatialDirectionalDeriv w ih

/-- Any finite list of constant spatial directional derivatives commutes with damped
transport of a smooth source. -/
theorem iteratedSpatialDirectionalDeriv_dampedTransport (b κ₀ : ℝ) (v : ℝ × ℝ)
    (directions : List (ℝ × ℝ)) {f : ℝ × (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    iteratedSpatialDirectionalDeriv directions (dampedTransport b κ₀ v f) =
      dampedTransport b κ₀ v (iteratedSpatialDirectionalDeriv directions f) := by
  induction directions with
  | nil => rfl
  | cons w directions ih =>
    change spatialDirectionalDeriv w
        (iteratedSpatialDirectionalDeriv directions (dampedTransport b κ₀ v f)) =
      dampedTransport b κ₀ v
        (spatialDirectionalDeriv w (iteratedSpatialDirectionalDeriv directions f))
    rw [ih]
    exact spatialDirectionalDeriv_dampedTransport b κ₀ v w
      ((contDiff_iteratedSpatialDirectionalDeriv directions hf).of_le (by simp))

end NLW
