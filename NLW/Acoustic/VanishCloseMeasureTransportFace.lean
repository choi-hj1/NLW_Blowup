module

public import NLW.Acoustic.VanishCloseMeasureTransportTest
public import NLW.Acoustic.VanishCloseReadoutMagnitude
public import NLW.Acoustic.VanishCloseGapExtractionFace

import all NLW.Acoustic.VanishCloseGapExtractionFace
import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two symbols on the finite face

Lemma 8.10 and (8.13). At a unit direction `d` of the finite face the ratio `ρ = ⟨b d, d⟩ ^ (1 / 2)`
of the magnitude to the Euclidean length of the covector gives the weights: the symbol of the
current has the weight `ρ` and the symbol of the position has the weight `ρ ^ 2`.

* `measureTransport_density_eq`: the two symbols of the test in ray coordinates.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "PS" => ℝ × WeylPhaseAmbient × Space
local notation "WS" => WeylPhaseAmbient × Space
local notation "Ray" => (Fin 11 → ℝ)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

variable {outer : ℝ} {L : GraphJoinPlateauLimitSymbols (outer + 1)}
  {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ} (hκ : 0 < κ)
  (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x))

include hκ hell

/-- The covector of a point of the finite face with unit direction, and its magnitude. -/
theorem measureTransportCovector_eq (x : Carrier outer) (hx : ‖x.val.2.2.1‖ = 1)
    (hf : x ∈ graphJoinFiniteLogFace outer) :
    measureTransportCovector B x.val = ‖measureTransportCovector B x.val‖ • x.val.2.2.1 ∧
    measureTransportChart (measureTransportPoint B x.val) =
      logFaceRayToTorus L.k (graphJoinRayCoordinates (vanishCloseFrozenMagnitude L B) x.val) ∧
    L.k (measureTransportChart (measureTransportPoint B x.val)) =
      ‖measureTransportCovector B x.val‖ * vanishCloseGapMetricRatio L x ∧
    vanishCloseFrozenMagnitude L B x.val =
      ‖measureTransportCovector B x.val‖ * vanishCloseGapMetricRatio L x := by
  have hu : x.val.2.2.2.1 ∈ Icc (0 : ℝ) 1 := vanishCloseGap_carrier_u x
  have hk : 0 ≤ graphJoinCompactMagnitude x.val := div_nonneg hu.1 (sub_nonneg.mpr hf.2.le)
  let s := graphJoinCompactMagnitude x.val / √(vanishCloseQuad (B (x.val.1, x.val.2.1)) x.val.2.2.1)
  have hs : 0 ≤ s := div_nonneg hk (Real.sqrt_nonneg _)
  have hz : measureTransportCovector B x.val = s • x.val.2.2.1 := rfl
  have hn : ‖measureTransportCovector B x.val‖ = s := by
    rw [hz, norm_smul, hx, mul_one, Real.norm_of_nonneg hs]
  have hρ : vanishCloseGapMetricRatio L x =
      √⟪L.b (L.p₀, graphJoinChartPhase x.val.1, x.val.2.1) x.val.2.2.1, x.val.2.2.1⟫_ℝ := by
    unfold vanishCloseGapMetricRatio
    rw [vanishCloseQuad_of_unit _ hx]
  refine ⟨by rw [hn, hz], ?_, ?_, ?_⟩
  · rw [logFaceRayToTorus_frozenMagnitude L hκ hell x hx, ← vanishCloseQuad_of_unit _ hx]
    rfl
  · rw [hn, hρ]
    change √⟪L.b (L.p₀, graphJoinChartPhase x.val.1, x.val.2.1) (s • x.val.2.2.1), s • x.val.2.2.1⟫_ℝ = _
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
      Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]
  · rw [hn, hρ, vanishCloseFrozenMagnitude, vanishCloseFactor_eq L B hκ hell x hx]
    have hq : 0 ≤ ⟪L.b (L.p₀, graphJoinChartPhase x.val.1, x.val.2.1) x.val.2.2.1, x.val.2.2.1⟫_ℝ := by
      have h := vanishCloseGap_quad_metric_pos L x
      rw [vanishCloseQuad_of_unit _ hx] at h
      exact h.le
    rw [Real.sqrt_div hq, ← vanishCloseQuad_of_unit (B (x.val.1, x.val.2.1)) hx]
    change _ / _ * _ = _ / _ * _
    ring

/-- Lemma 8.10 and (8.13): the two symbols of the test of a function `f` of the ray coordinates, at
a unit direction of the finite face, are the transport form of `f` with the weights `ρ` and `ρ ^ 2`.
-/
theorem measureTransport_density_eq {r : ℝ} (hL : VanishCloseMeasureTransportSymbols L r)
    {χ : ℝ × WS → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₁ : ∀ p ∈ weylPhaseTorus, ∀ y : Space, ‖y‖ ≤ outer → χ (0, p, y) = 1 ∧ fderiv ℝ χ (0, p, y) = 0)
    {a d : ℝ} (ha : 0 < a) {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f) (hf₀ : ∀ x, x 10 ∉ Icc a d → f x = 0)
    (δ c : ℝ) (x : Carrier outer) (hx : ‖x.val.2.2.1‖ = 1) (hy : ‖x.val.2.1‖ ≤ outer)
    (hxf : x ∈ graphJoinFiniteLogFace outer) :
    let T := vanishCloseTransport (L.field δ c) f
      (graphJoinRayCoordinates (vanishCloseFrozenMagnitude L B) x.val)
    measureTransportDensity B 1 (measureTransportFirst L δ c (measureTransportTest L χ f)) x.val =
        -(vanishCloseGapMetricRatio L x * (T 1 - T 0)) / (2 * Real.pi) ∧
      measureTransportDensity B 2 (measureTransportSecond L (measureTransportTest L χ f)) x.val =
        vanishCloseGapMetricRatio L x ^ 2 * T 0 / (2 * Real.pi) ^ 2 := by
  intro T
  obtain ⟨hz, hΦ, hkz, hslot⟩ := measureTransportCovector_eq (L := L) hκ hell x hx hxf
  have hρ := vanishCloseGapMetricRatio_pos L x
  have hπ := Real.two_pi_pos
  let r₀ := graphJoinRayCoordinates (vanishCloseFrozenMagnitude L B) x.val
  have hr₀ : r₀ 10 = ‖measureTransportCovector B x.val‖ * vanishCloseGapMetricRatio L x := hslot
  unfold measureTransportDensity
  rcases (norm_nonneg (measureTransportCovector B x.val)).eq_or_lt with h₀ | h₀
  · -- the slot zero lies below the window
    have hT (v : ℝ) : T v = 0 := vanishCloseTransport_eq_zero hf₀ _ (by
      change r₀ 10 < a
      rw [hr₀, ← h₀, zero_mul]
      exact ha) v
    rw [hT, hT, ← h₀]
    simp
  · have hk : 0 < L.k (measureTransportChart (measureTransportPoint B x.val)) := by
      rw [hkz]
      exact mul_pos h₀ hρ
    have hp : x.val.1 ∈ weylPhaseTorus := (vanishCloseGap_carrier_mem x).1
    obtain ⟨h₁, h₂⟩ := hχ₁ x.val.1 hp x.val.2.1 hy
    have hray : measureTransportRay L.k (measureTransportChart (measureTransportPoint B x.val)) = r₀ := by
      have h : r₀ = logFaceResolvedToRay (logFaceRayToResolved r₀) :=
        (logFaceResolvedToRay_rayToResolved r₀).symm
      rw [h, logFaceRayToResolved_graphJoinRayCoordinates, hx, inv_one, one_smul, hslot, ← hkz]
      unfold measureTransportRay
      have hd : ‖(measureTransportChart (measureTransportPoint B x.val)).2.2‖⁻¹ •
          (measureTransportChart (measureTransportPoint B x.val)).2.2 = x.val.2.2.1 := by
        change ‖measureTransportCovector B x.val‖⁻¹ • measureTransportCovector B x.val = _
        nth_rw 2 [hz]
        rw [smul_smul, inv_mul_cancel₀ h₀.ne', one_smul]
      rw [hd]
      rfl
    obtain ⟨e₁, e₂⟩ := measureTransportTest_symbols hL hχ hf δ c (x := measureTransportPoint B x.val) h₁ h₂ hk
    rw [hray] at e₁ e₂
    rw [e₁, e₂, hkz]
    change -(_ * (T 1 - T 0)) / _ = _ ∧ _ ^ 2 * T 0 / _ = _
    constructor <;> field_simp

end NLW
