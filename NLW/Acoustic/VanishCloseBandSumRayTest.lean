module

public import NLW.Acoustic.VanishCloseBandSumTarget
public import NLW.Acoustic.VanishCloseHighFacePairings

import all NLW.Scalar.ResolvedRay
import all NLW.Scalar.HighCompactTransport
import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Tests in ray coordinates as tests in the compact radius

(8.14): a test in the eleven ray coordinates, whose last slot is the relative magnitude, defines a
test in the compact radius near `1 / 2`. At relative magnitude one the transports of the two tests
along the limiting fields agree.

* `vanishCloseBandRayTest`: the test.
* `vanishCloseTransport_bandRayTest`: the transports.
* `exists_bandCutoff_test`: the test with the spatial cutoff of the extraction.
* `vanishCloseBandSumValue_eq_transport`: the frozen symbols of the band sums.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "RayR" => ResolvedRayPhase Space

/-- A test in ray coordinates, near the relative magnitude one, as a test in the compact radius. -/
@[expose] def vanishCloseBandRayTest (f : Ray → ℝ) (q : RayR) : ℝ :=
  Real.smoothTransition (8 * q.2.2.1 - 2) *
    f (logFaceResolvedToRay (q.1, q.2.1, 4 * q.2.2.1 - 1, q.2.2.2))

variable {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f)

theorem vanishCloseBandRayTest_radius (f : Ray → ℝ) {q : RayR} (hq : q.2.2.1 < 1 / 4) :
    vanishCloseBandRayTest f q = 0 := by
  rw [vanishCloseBandRayTest, Real.smoothTransition.zero_of_nonpos (by linarith only [hq]), zero_mul]

include hf

theorem contDiff_vanishCloseBandRayTest : ContDiff ℝ ∞ (vanishCloseBandRayTest f) := by
  have hρ : ContDiff ℝ ∞ fun q : RayR ↦ q.2.2.1 := contDiff_snd.snd.fst
  exact (Real.smoothTransition.contDiff.comp ((contDiff_const.mul hρ).sub contDiff_const)).mul
    (hf.comp (logFaceResolvedToRay.contDiff.comp (contDiff_fst.prodMk (contDiff_snd.fst.prodMk
      (((contDiff_const.mul hρ).sub contDiff_const).prodMk contDiff_snd.snd.snd)))))

/-- The value and the derivative at the compact radius `1 / 2`. -/
theorem vanishCloseBandRayTest_half (θ : TorusPhase) (y d : Space) :
    vanishCloseBandRayTest f (θ, y, 1 / 2, d) = f (logFaceResolvedToRay (θ, y, 1, d)) ∧
      ∀ v : RayR, fderiv ℝ (vanishCloseBandRayTest f) (θ, y, 1 / 2, d) v =
        fderiv ℝ f (logFaceResolvedToRay (θ, y, 1, d))
          (logFaceResolvedToRay (v.1, v.2.1, 4 * v.2.2.1, v.2.2.2)) := by
  let q₀ : RayR := (θ, y, 1 / 2, d)
  let κ (q : RayR) : RayR := (q.1, q.2.1, 4 * q.2.2.1 - 1, q.2.2.2)
  have hκ₀ : κ q₀ = (θ, y, 1, d) := by
    simp only [κ, q₀]
    norm_num
  have hκ (v : RayR) : HasFDerivAt κ ((ContinuousLinearMap.fst ℝ _ _).prod
      (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).prod
        (((4 : ℝ) • (ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
          (ContinuousLinearMap.snd ℝ _ _))).prod ((ContinuousLinearMap.snd ℝ _ _).comp
            ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))))) q₀ :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.fst.prodMk
      (((hasFDerivAt_snd.snd.fst.const_mul (4 : ℝ)).sub_const 1).prodMk hasFDerivAt_snd.snd.snd))
  have he : vanishCloseBandRayTest f =ᶠ[𝓝 q₀] fun q ↦ f (logFaceResolvedToRay (κ q)) := by
    have hc : Continuous fun q : RayR ↦ q.2.2.1 := continuous_snd.snd.fst
    have h₁ : (3 / 8 : ℝ) < q₀.2.2.1 := by
      change (3 / 8 : ℝ) < 1 / 2
      norm_num
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h₁)] with q hq
    rw [vanishCloseBandRayTest, Real.smoothTransition.one_of_one_le (by linarith only [hq]), one_mul]
  refine ⟨?_, fun v ↦ ?_⟩
  · have h := he.eq_of_nhds
    rwa [hκ₀] at h
  · have h₁ : HasFDerivAt f (fderiv ℝ f (logFaceResolvedToRay (κ q₀))) (logFaceResolvedToRay (κ q₀)) :=
      (hf.differentiable (by simp) _).hasFDerivAt
    have h₂ := h₁.comp q₀ (logFaceResolvedToRay.hasFDerivAt.comp q₀ (hκ v))
    have h₃ : fderiv ℝ (vanishCloseBandRayTest f) q₀ = _ := he.fderiv_eq.trans h₂.fderiv
    change fderiv ℝ (vanishCloseBandRayTest f) q₀ v = _
    rw [h₃, ← hκ₀]
    rfl

/-- (8.14): at relative magnitude one the transport along the field in ray coordinates is the
transport of the test in the compact radius `1 / 2`. -/
theorem vanishCloseTransport_bandRayTest {R : ℝ} (L : GraphJoinPlateauLimitSymbols R) (δ c : ℝ)
    (θ : TorusPhase) (y d : Space) (v : ℝ) :
    vanishCloseTransport (L.field δ c) f (logFaceResolvedToRay (θ, y, 1, d)) v =
      vanishCloseHighTransport L δ c (vanishCloseBandRayTest f) (θ, y, 1 / 2, d) v := by
  obtain ⟨h₁, h₂⟩ := vanishCloseBandRayTest_half hf θ y d
  unfold vanishCloseTransport vanishCloseHighTransport
  rw [h₁, h₂]
  have h₃ := logFaceRayField_apply L.k L.mom L.Ω δ c (logFaceResolvedToRay (θ, y, 1, d)) v
  dsimp only at h₃
  rw [logFaceRayToResolved_resolvedToRay] at h₃
  change fderiv ℝ f _ (logFaceRayField L.k L.mom L.Ω δ c _ v).1 +
    (logFaceRayField L.k L.mom L.Ω δ c _ v).2 * _ = _
  rw [h₃]
  have h₄ : (logFaceResolvedToRay (θ, y, 1, d) : Ray) 10 = 1 := rfl
  rw [h₄, mul_one]
  congr 2
  refine congrArg logFaceResolvedToRay (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)))
  change (δ + resolvedRayError L.k L.mom L.Ω (θ, y, 1, d)) * v =
    4 * (1 / 2 * (1 - 1 / 2) * (δ + resolvedRayError L.k L.mom L.Ω (θ, y, 1 / 2, d)) * v)
  have h₅ : resolvedRayError L.k L.mom L.Ω (θ, y, 1 / 2, d) =
      resolvedRayError L.k L.mom L.Ω (θ, y, 1, d) := rfl
  rw [h₅]
  ring

omit hf in
/-- A test which vanishes for small compact radii, times the square of the spatial cutoff of the
extraction, satisfies `VanishCloseHighTest`. Over the ball of the tests it has the same value and
derivative. -/
theorem exists_bandCutoff_test {outer : ℝ} (ho : 0 < outer) {f : RayR → ℝ} (hf : ContDiff ℝ ∞ f)
    {r₀ : ℝ} (hfr : ∀ q : RayR, q.2.2.1 < r₀ → f q = 0) : ∃ f' : RayR → ℝ,
      VanishCloseHighTest ho r₀ f' ∧
        ∀ q : RayR, ‖q.2.1‖ ≤ outer → f' q = f q ∧ fderiv ℝ f' q = fderiv ℝ f q := by
  obtain ⟨hχ, -, hχK, hχb, hχ₁⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  let χ := graphSourceCutoff ho (lt_add_one outer)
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
  refine ⟨fun q ↦ c q * f q, ⟨hc.mul hf, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩, fun q hq ↦ ?_⟩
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

omit hf in
/-- (8.14): in the frozen coefficients at relative magnitude one the bracket with the root is the
transport at control zero, and the slow symbol is minus the increment of the transport to control
one. -/
theorem vanishCloseBandSumValue_eq_transport {outer : ℝ} (L : GraphJoinPlateauLimitSymbols (outer + 1))
    (hp₀ : L.p₀ = 0) (δ c : ℝ) (f : RayR → ℝ) {x : WeylTestAmbient}
    (hx : x ∈ highUnitCarrier (outer + 1)) :
    let q : RayR := (graphJoinChartPhase x.1, x.2.1, 1 / 2, x.2.2.1)
    vanishCloseBandSumValue L δ (highChartRoot 1 f) x = vanishCloseHighTransport L δ c f q 0 ∧
      vanishCloseBandSumValue L δ (highChartSlow 1 L.Ω δ c f) x =
        -(vanishCloseHighTransport L δ c f q 1 - vanishCloseHighTransport L δ c f q 0) := by
  intro q
  have hx' : x.1 ∈ weylPhaseTorus ∧ x.2.1 ∈ closedBall (0 : Space) (outer + 1) ∧
      x.2.2.1 ∈ sphere (0 : Space) 1 ∧ x.2.2.2 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := hx
  obtain ⟨hx₁, hx₂, hx₃, -⟩ := hx'
  have hd : ‖x.2.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp hx₃
  have hθ := chartPhase_mem_torus hx₁
  have hpos := L.metric_pos _ hθ _ hx₂ _ hx₃
  let z := vanishCloseBandSumFrozen L δ (graphJoinChartPhase x.1) x.2.1 x.2.2.1
  obtain ⟨M, -, κ, hκ, hfr⟩ := exists_vanishCloseBandSumFrozen_mem L hp₀ δ
  have hz := hfr _ hθ _ hx₂ _ hd
  have hrad : (vanishCloseBandSumRadial z).radius 1 = 1 / 2 :=
    vanishCloseBandSumRadial_radius hz.2.2.1.2.2.1 (highParameters_length_pos hκ hz)
  let s := compactScaleMul (1 / 2) z.length⁻¹
  have h₁ := highChartRoot_eq_transport (δ := δ) hp₀ s hd hpos 1 c f
  have h₂ := highChartSlow_eq_transport (δ := δ) hp₀ s hd hpos 1 c f
  have hs : highFrozenChart L δ (graphJoinChartPhase x.1) x.2.1 s x.2.2.1 =
      vanishCloseBandSumRadial z := rfl
  dsimp only at h₁ h₂
  rw [hs, hrad] at h₁ h₂
  exact ⟨h₁, h₂⟩

end NLW
