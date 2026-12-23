module

public import NLW.Acoustic.VanishCloseHighFaceProducer
public import NLW.Acoustic.VanishCloseHighFaceSignedLimit
public import NLW.Acoustic.VanishCloseLowPreMetricSymbol

import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # (8.13) for the sign measures on the face `k = ∞`

Section 8.7, (8.13) on the face `k = ∞`: the limiting symbols at a carrier point are the transport
of the test at the state of that point. The spatial cutoff of the extraction is removed, since the
sign measures are carried by the ball of the tests.

* `exists_highCutoff_test`: a test of the states times the squared spatial cutoff.
* `highCarrierLimit_eq_transport`: the limiting symbols at a carrier point.
* `highCarrier_law`: the identity for the sign measures on the carrier.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayR" => ResolvedRayPhase Space
local notation "Rad" => highCompactRadius (E := Space)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- A smooth compactly supported test supported in `l > 0`, times the square of the spatial cutoff
of the extraction, satisfies `VanishCloseHighTest`. Over the ball of the tests it has the same value
and derivative. -/
theorem exists_highCutoff_test {outer : ℝ} (ho : 0 < outer) {f : RayR → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ {x | 0 < Rad x}) :
    ∃ r₀ > (0 : ℝ), (∀ q : RayR, q.2.2.1 < r₀ → f q = 0) ∧ ∃ f' : RayR → ℝ,
      VanishCloseHighTest ho r₀ f' ∧
        ∀ q : RayR, ‖q.2.1‖ ≤ outer → f' q = f q ∧ fderiv ℝ f' q = fderiv ℝ f q := by
  obtain ⟨hχ, -, hχK, hχb, hχ₁⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  let χ := graphSourceCutoff ho (lt_add_one outer)
  obtain ⟨r₀, hr₀, hfr⟩ : ∃ r₀ > (0 : ℝ), ∀ q : RayR, q.2.2.1 < r₀ → f q = 0 := by
    rcases (tsupport f).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun q _ ↦ image_eq_zero_of_notMem_tsupport (h ▸ notMem_empty q)⟩
    · obtain ⟨q₀, hq₀, hmin⟩ := hfc.isCompact.exists_isMinOn h
        (continuous_snd.snd.fst : Continuous fun q : RayR ↦ q.2.2.1).continuousOn
      exact ⟨q₀.2.2.1, hfs hq₀, fun q hq ↦ image_eq_zero_of_notMem_tsupport fun h ↦
        (not_lt.mpr (hmin h)) hq⟩
  let p : RayR → Space := fun q ↦ q.2.1
  have hp : ContDiff ℝ ∞ p := contDiff_snd.fst
  let c (q : RayR) : ℝ := χ (p q) ^ 2
  have hc : ContDiff ℝ ∞ c := (hχ.comp hp).pow 2
  have hD (q : RayR) : fderiv ℝ (fun q ↦ c q * f q) q = c q • fderiv ℝ f q + f q • fderiv ℝ c q :=
    fderiv_mul (hc.differentiable (by simp) q) (hf.differentiable (by simp) q)
  have hDc (q : RayR) (h : fderiv ℝ χ (p q) = 0 ∨ χ (p q) = 0) : fderiv ℝ c q = 0 := by
    have h₁ : HasFDerivAt (fun q ↦ χ (p q)) ((fderiv ℝ χ (p q)).comp (fderiv ℝ p q)) q :=
      (hχ.differentiable (by simp) (p q)).hasFDerivAt.comp q
        (hp.differentiable (by simp) q).hasFDerivAt
    have h₂ := (h₁.pow 2).fderiv
    have h₃ : fderiv ℝ c q = (2 * χ (p q)) • (fderiv ℝ χ (p q)).comp (fderiv ℝ p q) := by
      refine h₂.trans (ContinuousLinearMap.ext fun v ↦ ?_)
      change ((2 : ℕ) • χ (p q) ^ (2 - 1)) * _ = 2 * χ (p q) * _
      norm_num
    rw [h₃]
    rcases h with h | h
    · rw [h, ContinuousLinearMap.zero_comp, smul_zero]
    · rw [h, mul_zero, zero_smul]
  refine ⟨r₀, hr₀, hfr, fun q ↦ c q * f q, ⟨hc.mul hf, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩,
    fun q hq ↦ ?_⟩
  · simp only [hfr q hq, mul_zero]
  · have hz : χ (p q) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
      hq (ball_subset_closedBall (hχK h))
    simp only [c, hz, zero_pow two_ne_zero, zero_mul]
  · have hz : c q = 0 := by
      change graphSourceCutoff ho (lt_add_one outer) q.2.1 ^ 2 = 0
      rw [hq, zero_pow two_ne_zero]
    exact ⟨by simp only [hz, zero_mul], by rw [hD, hz, hDc q (.inr hq), zero_smul, smul_zero,
      add_zero]⟩
  · have h₁ : χ (p q) = 1 := hχ₁ _ (mem_closedBall_zero_iff.mpr hq)
    have hc₁ : c q = 1 := by simp only [c, h₁, one_pow]
    have hmax : IsLocalMax χ (p q) := .of_forall fun y ↦ by
      rw [h₁]
      exact (hχb y).2
    exact ⟨by simp only [hc₁, one_mul], by rw [hD, hc₁, hDc q (.inl hmax.fderiv_eq_zero), one_smul,
      smul_zero, add_zero]⟩

/-- The ratio of the frozen and the comparison length in the slot, with the factor `c = τ / (2 π)`. -/
theorem highCarrier_radius {outer : ℝ} (L : GraphJoinPlateauLimitSymbols (outer + 1)) (hp₀ : L.p₀ = 0)
    (δ : ℝ) {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ} (hκ : 0 < κ)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x)) {τ : ℝ} (hτ : 0 < τ)
    (x : Carrier outer) (hx : ‖x.val.2.2.1‖ = 1) :
    (highCarrierChart L δ B x.val).radius (τ / (2 * Real.pi)) =
      compactScaleMul (vanishCloseRescale L B x).val.2.2.2.2 τ := by
  have hl : x.val.2.2.2.2 ∈ Icc (0 : ℝ) 1 := x.property.2.2.2.2
  let d := x.val.2.2.1
  let a := ⟪L.b (L.p₀, (graphJoinChartPhase x.val.1, x.val.2.1)) d, d⟫_ℝ
  let b := ⟪B (x.val.1, x.val.2.1) d, d⟫_ℝ
  have ha : 0 < a := L.metric_pos _ (vanishClose_chartPhase_mem x) _ x.property.2.1 _
    (mem_sphere_zero_iff_norm.mpr hx)
  have hb : 0 < b := by
    have h := hell x.val.1 x.property.1 x.val.2.1 d
    rw [hx, one_pow, mul_one, real_inner_comm] at h
    exact hκ.trans_le h
  have hF : vanishCloseFactor L B x.val = √(a / b) := vanishCloseFactor_eq L B hκ hell x hx
  have hlen : (highCarrierChart L δ B x.val).length = √a := by
    change √((0 : ℝ) ^ 2 + HighChart.quad (fun i j ↦ highEntry i j
      (L.b (0, (graphJoinChartPhase x.val.1, x.val.2.1)))) d) = _
    rw [quad_highEntry, zero_pow two_ne_zero, zero_add, real_inner_comm, ← hp₀]
  have hπ : (0 : ℝ) < (2 * Real.pi)⁻¹ := inv_pos.mpr Real.two_pi_pos
  have hk : highCompareLength B x.val = (2 * Real.pi)⁻¹ * √b := by
    unfold highCompareLength
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← pow_two,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hπ.le, real_inner_comm]
  have hsa := Real.sqrt_pos.mpr ha
  have hsb := Real.sqrt_pos.mpr hb
  have hk₀ : 0 < highCompareLength B x.val := by rw [hk]; positivity
  change compactScaleMul (compactScaleMul x.val.2.2.2.2 (highCompareLength B x.val)⁻¹)
    (τ / (2 * Real.pi) * (highCarrierChart L δ B x.val).length) =
      compactScaleMul (compactScaleMul x.val.2.2.2.2 (vanishCloseFactor L B x.val)) τ
  rw [hlen, hF, compactScaleMul_compactScaleMul hl (inv_pos.mpr hk₀) (by positivity),
    compactScaleMul_compactScaleMul hl (Real.sqrt_pos.mpr (div_pos ha hb)) hτ, hk,
    Real.sqrt_div ha.le]
  congr 1
  field_simp

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g}
  {L : GraphJoinPlateauLimitSymbols (outer + 1)} {M κ κc : ℝ}

/-- Section 8.7, (8.13) on the face `k = ∞`: at a carrier point with unit direction the limit of the
brackets with the root is the transport of the test at control zero, and the limit of the slow
symbols is minus its increment to control one, at the state of the point with `l = τ r / (1 - r)`.
-/
theorem highCarrierLimit_eq_transport (hp₀ : L.p₀ = 0) (hκc : 0 < κc)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κc * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x)) {τ : ℝ}
    (hτ : 0 < τ) {r₀ : ℝ} (D : HighLimitData L δ Bcomp M κ (τ / (2 * Real.pi)) r₀) {f : RayR → ℝ}
    (hfr : ∀ q : RayR, q.2.2.1 < r₀ → f q = 0) (c' : ℝ) (x : Carrier outer)
    (hx : ‖x.val.2.2.1‖ = 1) :
    let q := S.vanishCloseInfiniteState L τ x
    highCarrierLimit L δ Bcomp (highChartRoot (τ / (2 * Real.pi)) f) D.l₀ x =
        vanishCloseHighTransport L δ c' f q 0 ∧
      highCarrierLimit L δ Bcomp (highChartSlow (τ / (2 * Real.pi)) L.Ω δ c' f) D.l₀ x =
        -(vanishCloseHighTransport L δ c' f q 1 - vanishCloseHighTransport L δ c' f q 0) := by
  intro q
  have hc : 0 < τ / (2 * Real.pi) := div_pos hτ Real.two_pi_pos
  have hw : x.val ∈ highUnitCarrier (outer + 1) :=
    ⟨x.property.1, x.property.2.1, mem_sphere_zero_iff_norm.mpr hx, x.property.2.2.2⟩
  have hz (Ω : ℝ × ℝ) (d : ℝ) (g : HighChart) (hg : g.radius (τ / (2 * Real.pi)) < r₀) :
      highChartRoot (τ / (2 * Real.pi)) f g = 0 ∧
        highChartSlow (τ / (2 * Real.pi)) Ω δ d f g = 0 := by
    refine VanishCloseHighTest.chart_zero Ω δ d (hfr _ hg) ?_
    have h : f =ᶠ[𝓝 (g.point (τ / (2 * Real.pi)))] fun _ ↦ 0 := by
      filter_upwards [(continuous_snd.snd.fst : Continuous fun q : RayR ↦
        q.2.2.1).continuousAt.eventually (gt_mem_nhds hg)] with q' hq'
      exact hfr q' hq'
    rw [h.fderiv_eq]
    exact fderiv_const_apply 0
  have hpos := L.metric_pos _ (vanishClose_chartPhase_mem x) _ x.property.2.1 _
    (mem_sphere_zero_iff_norm.mpr hx)
  have hq : (graphJoinChartPhase x.val.1, x.val.2.1,
      (highCarrierChart L δ Bcomp x.val).radius (τ / (2 * Real.pi)), x.val.2.2.1) = q := by
    rw [highCarrier_radius L hp₀ δ hκc hell hτ x hx]
    rfl
  have h₁ := highChartRoot_eq_transport (δ := δ) hp₀
    (compactScaleMul x.val.2.2.2.2 (highCompareLength Bcomp x.val)⁻¹) hx hpos
      (τ / (2 * Real.pi)) c' f
  have h₂ := highChartSlow_eq_transport (δ := δ) hp₀
    (compactScaleMul x.val.2.2.2.2 (highCompareLength Bcomp x.val)⁻¹) hx hpos
      (τ / (2 * Real.pi)) c' f
  rw [highCarrierLimit_eq D (fun g hg ↦ (hz (0, 0) 0 g hg).1) hc hw,
    highCarrierLimit_eq D (fun g hg ↦ (hz L.Ω c' g hg).2) hc hw]
  change highChartRoot _ f (highCarrierChart L δ Bcomp x.val) =
    vanishCloseHighTransport L δ c' f (graphJoinChartPhase x.val.1, x.val.2.1,
      (highCarrierChart L δ Bcomp x.val).radius (τ / (2 * Real.pi)), x.val.2.2.1) 0 at h₁
  change highChartSlow _ _ _ _ f (highCarrierChart L δ Bcomp x.val) =
    -(vanishCloseHighTransport L δ c' f (graphJoinChartPhase x.val.1, x.val.2.1,
      (highCarrierChart L δ Bcomp x.val).radius (τ / (2 * Real.pi)), x.val.2.2.1) 1 -
        vanishCloseHighTransport L δ c' f (graphJoinChartPhase x.val.1, x.val.2.1,
          (highCarrierChart L δ Bcomp x.val).radius (τ / (2 * Real.pi)), x.val.2.2.1) 0) at h₂
  rw [hq] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- Section 8.7, (8.13) on the face `k = ∞`, for the sign measures `μ₊`, `μ₋` of the failure
sequence on the carrier: `∫ {k, Q} d(μ₊ + μ₋) = ∫ (𝒯 Q - (2 c + 𝔢) Q) d(μ₊ - μ₋)` for the smooth
compactly supported tests with support in `l > 0`, with `l = ∞` included (`l` is the relative
frequency `k̂` of the paper), under the hypotheses on the coefficients, the signed modes and the
background. -/
theorem highCarrier_law (hL : S.VanishCloseHighCoefficients L M κ) (hS : S.VanishCloseHighModes κc)
    {K : Set Space} (hG : S.VanishCloseHighBackground K) (hδ : 0 < δ) (hc₀ : 0 ≤ c₀) (hκ : 0 < κ)
    (hM : 0 ≤ M) {τ : ℝ} (hτ : 0 < τ) {f : RayR → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ {x | 0 < Rad x}) :
    let r (x : Carrier outer) := vanishCloseHighTransport L δ S.cStar f
      (S.vanishCloseInfiniteState L τ x) 0
    let s (x : Carrier outer) := vanishCloseHighTransport L δ S.cStar f
      (S.vanishCloseInfiniteState L τ x) 1 - r x
    ((∫ x, r x ∂S.μPlus) + ∫ x, r x ∂S.μMinus) + ((∫ x, s x ∂S.μPlus) - ∫ x, s x ∂S.μMinus) = 0 := by
  intro r s
  have hc : 0 < τ / (2 * Real.pi) := div_pos hτ Real.two_pi_pos
  obtain ⟨r₀, hr₀, -, f', hf', hff⟩ := exists_highCutoff_test ho hf hfc hfs
  obtain ⟨D⟩ := nonempty_highLimitData L hL.symbols.frozen δ hS.smooth.continuous hS.κ_pos
    hS.elliptic hκ (M := M) hc hr₀
  have h := highCarrier_identity hL hS hG hδ hc₀ hκ hM hc hr₀ hf' D
  obtain ⟨hdP, hdM⟩ := ae_add_measure_iff.mp hS.direction
  obtain ⟨hbP, hbM⟩ := ae_add_measure_iff.mp hS.ball
  have hpt (x : Carrier outer) (hd : ‖x.val.2.2.1‖ = 1) (hb : ‖x.val.2.1‖ ≤ outer) :
      highCarrierLimit L δ Bcomp (highChartRoot (τ / (2 * Real.pi)) f') D.l₀ x = r x ∧
        highCarrierLimit L δ Bcomp (highChartSlow (τ / (2 * Real.pi)) L.Ω δ S.cStar f') D.l₀ x =
          -s x := by
    obtain ⟨h₁, h₂⟩ := highCarrierLimit_eq_transport (S := S) hL.symbols.frozen hS.κ_pos hS.elliptic
      hτ D hf'.radius S.cStar x hd
    obtain ⟨e₁, e₂⟩ := hff (S.vanishCloseInfiniteState L τ x) hb
    have ht (v : ℝ) : vanishCloseHighTransport L δ S.cStar f' (S.vanishCloseInfiniteState L τ x) v =
        vanishCloseHighTransport L δ S.cStar f (S.vanishCloseInfiniteState L τ x) v := by
      unfold vanishCloseHighTransport
      rw [e₁, e₂]
    exact ⟨h₁.trans (ht 0), h₂.trans (by rw [ht 1, ht 0])⟩
  have hrP := integral_congr_ae ((hdP.and hbP).mono fun x hx ↦ (hpt x hx.1 hx.2).1)
  have hrM := integral_congr_ae ((hdM.and hbM).mono fun x hx ↦ (hpt x hx.1 hx.2).1)
  have hsP := integral_congr_ae ((hdP.and hbP).mono fun x hx ↦ (hpt x hx.1 hx.2).2)
  have hsM := integral_congr_ae ((hdM.and hbM).mono fun x hx ↦ (hpt x hx.1 hx.2).2)
  dsimp only at h
  rw [hrP, hrM, hsP, hsM, integral_neg, integral_neg] at h
  linarith only [h]

end GraphJoinFailureSequence

end NLW
