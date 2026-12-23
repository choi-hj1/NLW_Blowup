module

public import NLW.Acoustic.VanishCloseMeasureTransportCutoff
public import NLW.Acoustic.VanishCloseMeasureTransportRay

import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The test on phase space of a test of the ray coordinates

(8.13): the test `|ζ|_b f`, `f` a function of the phase, the position, the magnitude in the limiting
metric and the unit direction, with a window in the magnitude. It has class `C¹` since the metric
has two derivatives.

* `measureTransportTest`: the localized test.
* `contDiff_measureTransportTest`, `tsupport_measureTransportTest`: regularity and support.
* `measureTransportTest_symbols`: its two symbols are the transport form of `f`.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "PS" => ℝ × WeylPhaseAmbient × Space
local notation "WS" => WeylPhaseAmbient × Space
local notation "Ray" => (Fin 11 → ℝ)

variable {R : ℝ}

/-- The test `|ζ|_b f` with a cutoff in the scale, the phase and the position. -/
@[expose] def measureTransportTest (L : GraphJoinPlateauLimitSymbols R) (χ : ℝ × WS → ℝ) (f : Ray → ℝ)
    (x : PS × Space) : ℝ :=
  χ (x.1.1, x.1.2.1, x.2) * measureTransportLift L.k f (measureTransportChart x)

/-- The limiting metric is elliptic and bounded on the support of the cutoff. -/
@[expose] def measureTransportElliptic (L : GraphJoinPlateauLimitSymbols R) (κ M : ℝ) (χ : ℝ × WS → ℝ) : Prop :=
  ∀ z ∈ tsupport χ, ∀ ζ : Space, κ * ‖ζ‖ ^ 2 ≤ ⟪L.b (L.p₀, graphJoinChartPhase z.2.1, z.2.2) ζ, ζ⟫_ℝ ∧
    ⟪L.b (L.p₀, graphJoinChartPhase z.2.1, z.2.2) ζ, ζ⟫_ℝ ≤ M * ‖ζ‖ ^ 2

/-- The scale, the phase and the position of a point of phase space. -/
@[expose] def measureTransportBase : PS × Space →L[ℝ] ℝ × WS :=
  ((ContinuousLinearMap.fst ℝ ℝ (WeylPhaseAmbient × Space)).comp (ContinuousLinearMap.fst ℝ PS Space)).prod
    (((ContinuousLinearMap.fst ℝ WeylPhaseAmbient Space).comp ((ContinuousLinearMap.snd ℝ ℝ
      (WeylPhaseAmbient × Space)).comp (ContinuousLinearMap.fst ℝ PS Space))).prod
        (ContinuousLinearMap.snd ℝ PS Space))

theorem measureTransportBase_apply (x : PS × Space) :
    measureTransportBase x = (x.1.1, x.1.2.1, x.2) := rfl

variable {L : GraphJoinPlateauLimitSymbols R} {κ M a d : ℝ} {χ : ℝ × WS → ℝ} {f : Ray → ℝ}

theorem continuous_magnitude (L : GraphJoinPlateauLimitSymbols R) : Continuous L.k := by
  have h : Continuous fun q : TorusRayPhase Space ↦ ⟪L.b (L.p₀, (q.1, q.2.1)) q.2.2, q.2.2⟫_ℝ :=
    ((L.smooth_metric.continuous.comp (continuous_const.prodMk (continuous_fst.prodMk
      continuous_snd.fst))).clm_apply continuous_snd.snd).inner continuous_snd.snd
  exact h.sqrt

theorem magnitude_sq {q : TorusRayPhase Space} (h : 0 < L.k q) :
    0 < ⟪L.b (L.p₀, (q.1, q.2.1)) q.2.2, q.2.2⟫_ℝ ∧ q.2.2 ≠ 0 ∧
      L.k q ^ 2 = ⟪L.b (L.p₀, (q.1, q.2.1)) q.2.2, q.2.2⟫_ℝ := by
  have h₁ : 0 < ⟪L.b (L.p₀, (q.1, q.2.1)) q.2.2, q.2.2⟫_ℝ := Real.sqrt_pos.mp h
  refine ⟨h₁, fun h₂ ↦ ?_, Real.sq_sqrt h₁.le⟩
  rw [h₂, inner_zero_right] at h₁
  exact lt_irrefl _ h₁

theorem contDiffAt_magnitude {q : TorusRayPhase Space} (h : 0 < L.k q) : ContDiffAt ℝ 2 L.k q :=
  contDiffAt_graph_hamiltonianK (b := fun w ↦ L.b (L.p₀, w))
    (L.smooth_metric.comp (contDiff_const.prodMk contDiff_id)).contDiffAt (magnitude_sq h).1

theorem contDiffAt_momentum (q : TorusRayPhase Space) : ContDiffAt ℝ 2 L.mom q :=
  contDiffAt_graph_hamiltonianM (B := fun w ↦ L.B (L.p₀, w))
    (L.smooth_drift.comp (contDiff_const.prodMk contDiff_id)).contDiffAt

/-- The test `k f` has class `C¹` at points of positive magnitude. -/
theorem contDiffAt_measureTransportLift (hf : ContDiff ℝ ∞ f) {q : TorusRayPhase Space} (h : 0 < L.k q) :
    ContDiffAt ℝ 1 (measureTransportLift L.k f) q := by
  have hk : ContDiffAt ℝ 1 L.k q := (contDiffAt_magnitude h).of_le (by norm_num)
  have hz : ContDiffAt ℝ 1 (fun q : TorusRayPhase Space ↦ q.2.2) q := contDiffAt_snd.snd
  have hr : ContDiffAt ℝ 1 (measureTransportRay L.k) q :=
    logFaceResolvedToRay.contDiff.contDiffAt.comp q (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
      (hk.prodMk (((hz.norm ℝ (magnitude_sq h).2.1).inv
        (norm_ne_zero_iff.mpr (magnitude_sq h).2.1)).smul hz))))
  exact hk.mul ((hf.of_le (by simp)).contDiffAt.comp q hr)

section Window

variable (ha : 0 < a) (hf₀ : ∀ x : Ray, x 10 ∉ Icc a d → f x = 0)

include hf₀

theorem measureTransportLift_eq_zero {q : TorusRayPhase Space} (h : L.k q < a) :
    measureTransportLift L.k f q = 0 := by
  unfold measureTransportLift
  rw [hf₀ _ fun h' ↦ h.not_ge h'.1, mul_zero]

/-- The support of the test: the magnitude lies in the window. -/
theorem tsupport_measureTransportTest : tsupport (measureTransportTest L χ f) ⊆
    {x | measureTransportBase x ∈ tsupport χ ∧ L.k (measureTransportChart x) ∈ Icc a d} := by
  refine closure_minimal (fun x hx ↦ ⟨subset_tsupport _ (left_ne_zero_of_mul hx), ?_⟩)
    (((isClosed_tsupport χ).preimage measureTransportBase.continuous).inter
      (isClosed_Icc.preimage ((continuous_magnitude L).comp measureTransportChart.continuous)))
  by_contra h
  exact right_ne_zero_of_mul (right_ne_zero_of_mul hx) (hf₀ _ h)

include ha

/-- The norm of the covector on the support of the test. -/
theorem measureTransportTest_covector (hκ : 0 < κ) (hM : 0 < M) (hell : measureTransportElliptic L κ M χ)
    {x : PS × Space} (hx : x ∈ tsupport (measureTransportTest L χ f)) :
    a / √M ≤ ‖x.1.2.2‖ ∧ ‖x.1.2.2‖ ≤ d / √κ := by
  obtain ⟨hz, hk⟩ := tsupport_measureTransportTest hf₀ hx
  have hd : 0 < d := ha.trans_le (hk.1.trans hk.2)
  obtain ⟨h₁, h₂⟩ := hell _ hz x.1.2.2
  have h₃ := (magnitude_sq (ha.trans_le hk.1)).2.2
  change L.k (measureTransportChart x) ^ 2 =
    ⟪L.b (L.p₀, (graphJoinChartPhase x.1.2.1, x.2)) x.1.2.2, x.1.2.2⟫_ℝ at h₃
  have hs : √M ^ 2 = M := Real.sq_sqrt hM.le
  have ht : √κ ^ 2 = κ := Real.sq_sqrt hκ.le
  constructor
  · rw [div_le_iff₀ (Real.sqrt_pos.mpr hM)]
    refine le_of_sq_le_sq (?_ : a ^ 2 ≤ (‖x.1.2.2‖ * √M) ^ 2) (by positivity)
    rw [mul_pow, hs, mul_comm]
    exact ((pow_le_pow_left₀ ha.le hk.1 2).trans_eq h₃).trans h₂
  · rw [le_div_iff₀ (Real.sqrt_pos.mpr hκ)]
    refine le_of_sq_le_sq (?_ : (‖x.1.2.2‖ * √κ) ^ 2 ≤ d ^ 2) hd.le
    rw [mul_pow, ht, mul_comm]
    exact h₁.trans (h₃.symm.le.trans (pow_le_pow_left₀ (ha.le.trans hk.1) hk.2 2))

theorem hasCompactSupport_measureTransportTest (hκ : 0 < κ) (hM : 0 < M) (hχc : HasCompactSupport χ)
    (hell : measureTransportElliptic L κ M χ) : HasCompactSupport (measureTransportTest L χ f) := by
  let e (z : (ℝ × WS) × Space) : PS × Space := ((z.1.1, z.1.2.1, z.2), z.1.2.2)
  have he : Continuous e := (continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk
    continuous_snd)).prodMk continuous_fst.snd.snd
  refine IsCompact.of_isClosed_subset
    ((hχc.isCompact.prod (isCompact_closedBall (0 : Space) (d / √κ))).image he)
    (isClosed_tsupport _) fun x hx ↦ ?_
  exact ⟨(measureTransportBase x, x.1.2.2), ⟨(tsupport_measureTransportTest hf₀ hx).1,
    mem_closedBall_zero_iff.mpr (measureTransportTest_covector ha hf₀ hκ hM hell hx).2⟩, rfl⟩

/-- The localized test has class `C¹`. -/
theorem contDiff_measureTransportTest (hχ : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ 1 (measureTransportTest L χ f) := by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  rcases lt_or_ge (L.k (measureTransportChart x)) a with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [((continuous_magnitude L).comp measureTransportChart.continuous).continuousAt.eventually_lt
      continuousAt_const h] with z hz
    unfold measureTransportTest
    rw [measureTransportLift_eq_zero hf₀ hz, mul_zero]
  · exact ((hχ.of_le (by simp)).comp measureTransportBase.contDiff).contDiffAt.mul
      ((contDiffAt_measureTransportLift hf (ha.trans_le h)).comp x measureTransportChart.contDiff.contDiffAt)

omit ha in
/-- Below the window the transport form of the test vanishes. -/
theorem vanishCloseTransport_eq_zero (A : Ray → ℝ →ᵃ[ℝ] (Ray × ℝ)) {r : Ray} (hr : r 10 < a) (v : ℝ) :
    vanishCloseTransport A f r v = 0 := by
  have h : f =ᶠ[𝓝 r] fun _ ↦ 0 := by
    filter_upwards [(continuous_apply (10 : Fin 11)).continuousAt.eventually_lt continuousAt_const hr] with z hz
    exact hf₀ z fun h ↦ hz.not_ge h.1
  unfold vanishCloseTransport
  rw [h.fderiv_eq, fderiv_const_apply, h.eq_of_nhds, zero_apply, mul_zero, add_zero]

end Window

/-- (8.13): at a point where the cutoff is one the two symbols of the test are the transport form of
`f`. -/
theorem measureTransportTest_symbols {r : ℝ} (hL : VanishCloseMeasureTransportSymbols L r)
    (hχ : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f) (δ c : ℝ) {x : PS × Space}
    (h₁ : χ (measureTransportBase x) = 1) (h₂ : fderiv ℝ χ (measureTransportBase x) = 0)
    (hk : 0 < L.k (measureTransportChart x)) :
    let q := measureTransportChart x
    let T := vanishCloseTransport (L.field δ c) f (measureTransportRay L.k q)
    measureTransportFirst L δ c (measureTransportTest L χ f) x = -(L.k q * (T 1 - T 0)) ∧
      measureTransportSecond L (measureTransportTest L χ f) x = L.k q ^ 2 * T 0 := by
  intro q T
  obtain ⟨hpos, hz, -⟩ := magnitude_sq hk
  have hkd : DifferentiableAt ℝ L.k q := (contDiffAt_magnitude hk).differentiableAt (by norm_num)
  have hmd : DifferentiableAt ℝ L.mom q := (contDiffAt_momentum q).differentiableAt (by norm_num)
  have hkh : torus_ray_pos_homogeneous L.k := graph_hamiltonianK_pos_homogeneous _
  have hmh : torus_ray_pos_homogeneous L.mom := graph_hamiltonianM_pos_homogeneous _
  have hl : HasFDerivAt (measureTransportLift L.k f) (fderiv ℝ (measureTransportLift L.k f) q) q :=
    ((contDiffAt_measureTransportLift hf hk).differentiableAt one_ne_zero).hasFDerivAt
  have hc : HasFDerivAt (fun x ↦ χ (measureTransportBase x))
      ((fderiv ℝ χ (measureTransportBase x)).comp measureTransportBase) x :=
    ((hχ.differentiable (by simp)) _).hasFDerivAt.comp x measureTransportBase.hasFDerivAt
  have hl' : HasFDerivAt (fun x ↦ measureTransportLift L.k f (measureTransportChart x))
      ((fderiv ℝ (measureTransportLift L.k f) q).comp measureTransportChart) x :=
    HasFDerivAt.comp (g := measureTransportLift L.k f) (f := fun x ↦ measureTransportChart x)
      (g' := fderiv ℝ (measureTransportLift L.k f) q) (f' := measureTransportChart) x hl
        measureTransportChart.hasFDerivAt
  have hG : HasFDerivAt (measureTransportTest L χ f) _ x := hc.fun_mul hl'
  have hD (w : PS × Space) : fderiv ℝ (measureTransportTest L χ f) x w =
      fderiv ℝ (measureTransportLift L.k f) q (measureTransportChart w) := by
    rw [hG.fderiv, h₁, h₂, ContinuousLinearMap.zero_comp, smul_zero, add_zero, one_smul]
    rfl
  have hv (v : ℝ) := fderiv_measureTransportLift L.Ω δ c v hkh hmh hkd hmd hz hk hf
  have hval : measureTransportTest L χ f x = measureTransportLift L.k f q := by
    change χ (measureTransportBase x) * _ = _
    rw [h₁, one_mul]
  constructor
  · unfold measureTransportFirst
    rw [hD, measureTransportChart_field hL x hpos, map_sub, hv 0, hv 1, hval]
    change L.k q * T 0 + _ - (L.k q * T 1 + _) + _ = _
    ring
  · unfold measureTransportSecond
    rw [hD, measureTransportChart_hamilton hL x hpos δ, map_smul, hv 0, smul_eq_mul]
    change L.k q * (L.k q * T 0 + _) = _
    ring

end NLW
