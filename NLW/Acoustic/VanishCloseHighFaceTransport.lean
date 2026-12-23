module

public import NLW.Acoustic.VanishCloseHighFaceLimitChart
public import NLW.Acoustic.VanishCloseHighFaceMeasure

import all NLW.Acoustic.VanishCloseHighFaceParameters
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The limiting symbols are the transport of (8.13)

(8.13) and (8.9): at a chart point of the carrier in the frozen coefficients with unit direction and
positive metric, the bracket of the root of the metric with the test is the derivative of the test
along the Hamilton field of the magnitude, and the slow symbol is minus the increment of the
transport between the controls zero and one.

* `highFrozen_gradients`: the gradients of the two frozen symbols at a direction of positive metric.
* `highChartRoot_eq_transport`, `highChartSlow_eq_transport`: the two identities.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayR" => ResolvedRayPhase Space
local notation "eb" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {R : ℝ} {L : GraphJoinPlateauLimitSymbols R} {δ : ℝ}

/-- The chart point in the frozen coefficients at the phases `θ`, the position `y`, the direction `d` and
the compactified ratio `s`. -/
@[expose] def highFrozenChart (L : GraphJoinPlateauLimitSymbols R) (δ : ℝ) (θ : TorusPhase) (y : Space)
    (s : ℝ) (d : Space) : HighChart :=
  (highSymbolJet L δ (0, (θ, y)), (θ, y, s, 0, 0), (d, 0))

/-- A vector is determined by its components. -/
private theorem ext_inner_basis {u v : Space} (h : ∀ i, ⟪u, eb i⟫_ℝ = ⟪v, eb i⟫_ℝ) : u = v := by
  have he (w : Space) (i : Fin 3) : ⟪w, eb i⟫_ℝ = w i := by
    rw [real_inner_comm, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
    simp
  ext i
  rw [← he u, ← he v, h i]

private theorem inner_sum_basis (a : Fin 3 → ℝ) (i : Fin 3) :
    ⟪(∑ k, a k • eb k : Space), eb i⟫_ℝ = a i := by
  rw [sum_inner]
  simp only [real_inner_smul_left]
  rw [Finset.sum_eq_single i (fun k _ hk ↦ by rw [(eb).inner_eq_zero hk, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ i) h), (eb).inner_eq_one, mul_one]

/-- The derivatives of the frozen magnitude and momentum at a direction of positive metric. -/
theorem highFrozen_gradients (hp₀ : L.p₀ = 0) {θ : TorusPhase} {y d : Space} (s : ℝ)
    (hpos : 0 < ⟪L.b (L.p₀, (θ, y)) d, d⟫_ℝ) :
    let g := highFrozenChart L δ θ y s d
    L.k (θ, y, d) = g.length ∧ torusRayFiberGrad L.k (θ, y, d) = g.fiber ∧
      torusRayBaseGrad L.k (θ, y, d) = g.base ∧
      torusRayTimeDeriv L.k L.Ω (θ, y, d) = HighChart.quad g.1.2.2.1 d / (2 * g.length) ∧
      torusRayFiberGrad L.mom (θ, y, d) = g.1.2.2.2.1 ∧
      torusRayBaseGrad L.mom (θ, y, d) = g.momentum := by
  intro g
  let q₀ : TorusRayPhase Space := (θ, y, d)
  let c (q : TorusRayPhase Space) : ℝ × (TorusPhase × Space) := (L.p₀, (q.1, q.2.1))
  let C : TorusRayPhase Space →L[ℝ] ℝ × (TorusPhase × Space) :=
    (0 : TorusRayPhase Space →L[ℝ] ℝ).prod
      ((fst ℝ TorusPhase (Space × Space)).prod
        ((fst ℝ Space Space).comp (snd ℝ TorusPhase (Space × Space))))
  have hc : HasFDerivAt c C q₀ := (hasFDerivAt_const L.p₀ q₀).prodMk
    (hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp q₀ hasFDerivAt_snd))
  let X : TorusRayPhase Space →L[ℝ] Space :=
    (snd ℝ Space Space).comp (snd ℝ TorusPhase (Space × Space))
  have hX : HasFDerivAt (fun q : TorusRayPhase Space ↦ q.2.2) X q₀ := X.hasFDerivAt
  let Db := fderiv ℝ L.b (c q₀)
  let DB := fderiv ℝ L.B (c q₀)
  have hb : HasFDerivAt (fun q ↦ L.b (c q)) (Db.comp C) q₀ :=
    (L.smooth_metric.differentiable (by simp) (c q₀)).hasFDerivAt.comp q₀ hc
  have hB : HasFDerivAt (fun q ↦ L.B (c q)) (DB.comp C) q₀ :=
    (L.smooth_drift.differentiable (by simp) (c q₀)).hasFDerivAt.comp q₀ hc
  let T := L.b (c q₀)
  have hl : g.length = √⟪T d, d⟫_ℝ := by
    change √((0 : ℝ) ^ 2 + HighChart.quad (fun i j ↦ highEntry i j (L.b (0, (θ, y)))) d) = _
    rw [quad_highEntry, zero_pow two_ne_zero, zero_add, real_inner_comm]
    change √⟪L.b (0, (θ, y)) d, d⟫_ℝ = √⟪L.b (L.p₀, (θ, y)) d, d⟫_ℝ
    rw [hp₀]
  have hlpos : 0 < g.length := by rw [hl]; exact Real.sqrt_pos.mpr hpos
  have hk (v : TorusRayPhase Space) : fderiv ℝ L.k q₀ v =
      (⟪T d, v.2.2⟫_ℝ + ⟪Db (0, (v.1, v.2.1)) d + T v.2.2, d⟫_ℝ) / (2 * g.length) := by
    have h := ((hb.clm_apply hX).inner ℝ hX).sqrt hpos.ne'
    have h' : fderiv ℝ L.k q₀ = _ := h.fderiv
    rw [h', hl]
    change 1 / (2 * √⟪T d, d⟫_ℝ) * (⟪T d, v.2.2⟫_ℝ + ⟪T v.2.2 + Db (0, (v.1, v.2.1)) d, d⟫_ℝ) =
      (⟪T d, v.2.2⟫_ℝ + ⟪Db (0, (v.1, v.2.1)) d + T v.2.2, d⟫_ℝ) / (2 * √⟪T d, d⟫_ℝ)
    rw [add_comm (T v.2.2), one_div_mul_eq_div]
  have hm (v : TorusRayPhase Space) : fderiv ℝ L.mom q₀ v =
      ⟪L.B (c q₀), v.2.2⟫_ℝ + ⟪DB (0, (v.1, v.2.1)), d⟫_ℝ := by
    have h := hB.inner ℝ hX
    have h' : fderiv ℝ L.mom q₀ = _ := h.fderiv
    rw [h']
    rfl
  have hc₀ : c q₀ = (0, (θ, y)) := by change (L.p₀, (θ, y)) = _; rw [hp₀]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hl.symm
  · refine ext_inner_basis fun i ↦ ?_
    rw [torus_ray_inner_fiberGrad]
    refine (hk (0, 0, eb i)).trans ?_
    have h₁ : ⟪g.fiber, eb i⟫_ℝ = (∑ j, (highEntry i j T + highEntry j i T) * d j) /
        (2 * g.length) := by
      have h := inner_sum_basis (fun i ↦ (∑ j, (g.1.1 i j + g.1.1 j i) * d j) / (2 * g.length)) i
      refine h.trans ?_
      change (∑ j, (highEntry i j (L.b (0, (θ, y))) + highEntry j i (L.b (0, (θ, y)))) * d j) / _ = _
      rw [← hc₀]
    rw [h₁]
    congr 1
    have hz : Db (0, ((0 : TorusPhase), (0 : Space))) = 0 := map_zero _
    have hd : d = ∑ j, d j • eb j := by
      refine (((eb).sum_repr' d).symm).trans (Finset.sum_congr rfl fun k _ ↦ ?_)
      congr 1
      rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
      simp
    change ⟪T d, eb i⟫_ℝ + ⟪Db (0, ((0 : TorusPhase), (0 : Space))) d + T (eb i), d⟫_ℝ = _
    rw [hz]
    change ⟪T d, eb i⟫_ℝ + ⟪(0 : Space) + T (eb i), d⟫_ℝ = _
    rw [zero_add]
    have e₁ : ⟪T d, eb i⟫_ℝ = ∑ j, highEntry i j T * d j := by
      conv_lhs => rw [hd, map_sum, sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, real_inner_smul_left, real_inner_comm, mul_comm]
      rfl
    have e₂ : ⟪T (eb i), d⟫_ℝ = ∑ j, highEntry j i T * d j := by
      conv_lhs => rw [hd, inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_right, real_inner_comm, mul_comm]
      rfl
    rw [e₁, e₂, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · refine ext_inner_basis fun k ↦ ?_
    rw [torus_ray_inner_baseGrad]
    refine (hk (0, eb k, 0)).trans ?_
    have h₁ : ⟪g.base, eb k⟫_ℝ = HighChart.quad (g.1.2.1 k) d / (2 * g.length) :=
      inner_sum_basis (fun k ↦ HighChart.quad (g.1.2.1 k) d / (2 * g.length)) k
    rw [h₁]
    congr 1
    change ⟪T d, (0 : Space)⟫_ℝ + ⟪Db (0, ((0 : TorusPhase), eb k)) d + T 0, d⟫_ℝ =
      HighChart.quad (fun i j ↦ highEntry i j (fderiv ℝ L.b (0, (θ, y)) (0, (0, eb k)))) d
    rw [quad_highEntry, inner_zero_right, zero_add, map_zero, add_zero, real_inner_comm, ← hc₀]
  · have h₁ : torusRayTimeDeriv L.k L.Ω (θ, y, d) =
        fderiv ℝ L.k q₀ (torusAngularVelocity L.Ω θ, 0, 0) := rfl
    rw [h₁, hk]
    congr 1
    change ⟪T d, (0 : Space)⟫_ℝ + ⟪Db (0, (torusAngularVelocity L.Ω θ, (0 : Space))) d + T 0, d⟫_ℝ =
      HighChart.quad (fun i j ↦ highEntry i j (fderiv ℝ L.b (0, (θ, y))
        (-(δ / 2) * (0 : ℝ), (torusAngularVelocity L.Ω θ, 0)))) d
    rw [quad_highEntry, inner_zero_right, zero_add, map_zero, add_zero, real_inner_comm, mul_zero,
      ← hc₀]
  · refine ext_inner_basis fun i ↦ ?_
    rw [torus_ray_inner_fiberGrad]
    refine (hm (0, 0, eb i)).trans ?_
    have hz : DB (0, ((0 : TorusPhase), (0 : Space))) = 0 := map_zero _
    change ⟪L.B (c q₀), eb i⟫_ℝ + ⟪DB (0, ((0 : TorusPhase), (0 : Space))), d⟫_ℝ =
      ⟪L.B (0, (θ, y)), eb i⟫_ℝ
    rw [hz, inner_zero_left, add_zero, hc₀]
  · refine ext_inner_basis fun k ↦ ?_
    rw [torus_ray_inner_baseGrad]
    refine (hm (0, eb k, 0)).trans ?_
    have h₁ : ⟪g.momentum, eb k⟫_ℝ = ⟪g.1.2.2.2.2 k, d⟫_ℝ :=
      inner_sum_basis (fun k ↦ ⟪g.1.2.2.2.2 k, d⟫_ℝ) k
    rw [h₁]
    change ⟪L.B (c q₀), (0 : Space)⟫_ℝ + ⟪DB (0, ((0 : TorusPhase), eb k)), d⟫_ℝ =
      ⟪fderiv ℝ L.B (0, (θ, y)) (0, (0, eb k)), d⟫_ℝ
    rw [inner_zero_right, zero_add, ← hc₀]

/-- The states of the frozen chart points. -/
private theorem frozen_common (hp₀ : L.p₀ = 0) {θ : TorusPhase} {y d : Space} (s : ℝ)
    (hd : ‖d‖ = 1) (hpos : 0 < ⟪L.b (L.p₀, (θ, y)) d, d⟫_ℝ) (c : ℝ) :
    let g := highFrozenChart L δ θ y s d
    let q : RayR := (θ, y, g.radius c, d)
    g.point c = q ∧ g.cutoff = 1 ∧ (∀ v, g.cutoffDeriv v = 0) ∧
      (∀ v, g.turn v = v - ⟪d, v⟫_ℝ • d) ∧ resolvedRayError L.k L.mom L.Ω q = -g.rate := by
  intro g q
  have hflat : 1 < 4 * ((1 - g.2.1.2.2.2.1) ^ 2 / g.cutoffDen) - 1 := by
    change 1 < 4 * ((1 - (0 : ℝ)) ^ 2 / ((1 - (0 : ℝ)) ^ 2 + (0 : ℝ) ^ 2 * ‖d‖ ^ 2)) - 1
    norm_num
  refine ⟨?_, (HighChart.cutoff_of_lt hflat).1, (HighChart.cutoff_of_lt hflat).2, fun v ↦ ?_, ?_⟩
  · change (θ, y, g.radius c, ‖d‖⁻¹ • d) = _
    rw [hd, inv_one, one_smul]
  · change ‖d‖⁻¹ • (v - ⟪‖d‖⁻¹ • d, v⟫_ℝ • (‖d‖⁻¹ • d)) = _
    rw [hd, inv_one, one_smul, one_smul]
  · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := highFrozen_gradients (δ := δ) hp₀ s hpos
    change (⟪torusRayBaseGrad L.mom (θ, y, d), torusRayFiberGrad L.k (θ, y, d)⟫_ℝ -
      ⟪torusRayFiberGrad L.mom (θ, y, d), torusRayBaseGrad L.k (θ, y, d)⟫_ℝ -
        torusRayTimeDeriv L.k L.Ω (θ, y, d)) / L.k (θ, y, d) = _
    rw [h₁, h₂, h₃, h₄, h₅, h₆]
    change _ = -((HighChart.quad g.1.2.2.1 d / (2 * g.length) + ⟪g.1.2.2.2.1, g.base⟫_ℝ -
      ⟪g.momentum, g.fiber⟫_ℝ) / g.length)
    rw [← neg_div]
    congr 1
    ring

/-- (8.13): at a frozen chart point the bracket with the root of the metric is the transport at
control zero. -/
theorem highChartRoot_eq_transport (hp₀ : L.p₀ = 0) {θ : TorusPhase} {y d : Space} (s : ℝ)
    (hd : ‖d‖ = 1) (hpos : 0 < ⟪L.b (L.p₀, (θ, y)) d, d⟫_ℝ) (c c' : ℝ) (f : RayR → ℝ) :
    let g := highFrozenChart L δ θ y s d
    highChartRoot c f g = vanishCloseHighTransport L δ c' f (θ, y, g.radius c, d) 0 := by
  intro g
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := frozen_common (δ := δ) hp₀ s hd hpos c
  obtain ⟨-, g₂, g₃, -, -, -⟩ := highFrozen_gradients (δ := δ) hp₀ s hpos
  unfold highChartRoot vanishCloseHighTransport
  rw [h₁, h₂, h₃, one_mul, mul_zero, sub_zero, mul_zero, zero_mul, add_zero]
  congr 1
  have hW : torusRayVelocity L.k L.mom L.Ω δ (θ, y, d) 0 =
      (0, torusRayFiberGrad L.k (θ, y, d), -torusRayBaseGrad L.k (θ, y, d)) := by
    change (0 : ℝ) • (_ : TorusRayPhase Space) + _ = _
    rw [zero_smul, zero_add]
    rfl
  change _ = ((torusRayVelocity L.k L.mom L.Ω δ (θ, y, d) 0).1,
    (torusRayVelocity L.k L.mom L.Ω δ (θ, y, d) 0).2.1,
    g.radius c * (1 - g.radius c) * (δ + resolvedRayError L.k L.mom L.Ω (θ, y, g.radius c, d)) * 0,
    (torusRayVelocity L.k L.mom L.Ω δ (θ, y, d) 0).2.2 -
      ⟪d, (torusRayVelocity L.k L.mom L.Ω δ (θ, y, d) 0).2.2⟫_ℝ • d)
  rw [hW, g₂, g₃, h₄, mul_zero, inner_neg_right, neg_smul]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  change -(g.base - ⟪d, g.base⟫_ℝ • d) = -g.base - -(⟪d, g.base⟫_ℝ • d)
  abel

/-- (8.13): at a frozen chart point the slow symbol is minus the increment of the transport from
control zero to control one. -/
theorem highChartSlow_eq_transport (hp₀ : L.p₀ = 0) {θ : TorusPhase} {y d : Space} (s : ℝ)
    (hd : ‖d‖ = 1) (hpos : 0 < ⟪L.b (L.p₀, (θ, y)) d, d⟫_ℝ) (c c' : ℝ) (f : RayR → ℝ) :
    let g := highFrozenChart L δ θ y s d
    let q : RayR := (θ, y, g.radius c, d)
    highChartSlow c L.Ω δ c' f g =
      -(vanishCloseHighTransport L δ c' f q 1 - vanishCloseHighTransport L δ c' f q 0) := by
  intro g q
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := frozen_common (δ := δ) hp₀ s hd hpos c
  obtain ⟨-, -, -, -, g₅, g₆⟩ := highFrozen_gradients (δ := δ) hp₀ s hpos
  let D := fderiv ℝ f q
  let v := highCompactRayVelocity L.k L.mom L.Ω δ q
  have hr : v 1 - v 0 = -(torusAngularVelocity L.Ω θ, g.1.2.2.2.1,
      g.radius c * (1 - g.radius c) * (-δ + g.rate), -g.turn g.momentum) := by
    have hW : torusRayVelocity L.k L.mom L.Ω δ (θ, y, d) 1 =
        torusRayVelocity L.k L.mom L.Ω δ (θ, y, d) 0 + (-torusAngularVelocity L.Ω θ,
          -torusRayFiberGrad L.mom (θ, y, d), torusRayBaseGrad L.mom (θ, y, d) + δ • d) := by
      let a : TorusRayPhase Space := (-torusAngularVelocity L.Ω θ,
        -torusRayFiberGrad L.mom (θ, y, d), torusRayBaseGrad L.mom (θ, y, d) + δ • d)
      let b : TorusRayPhase Space :=
        (0, torusRayFiberGrad L.k (θ, y, d), -torusRayBaseGrad L.k (θ, y, d))
      change (1 : ℝ) • a + b = ((0 : ℝ) • a + b) + a
      rw [one_smul, zero_smul, zero_add, add_comm]
    let w := torusRayVelocity L.k L.mom L.Ω δ (θ, y, d) 0
    change ((torusRayVelocity L.k L.mom L.Ω δ (θ, y, d) 1).1,
      (torusRayVelocity L.k L.mom L.Ω δ (θ, y, d) 1).2.1,
      g.radius c * (1 - g.radius c) * (δ + resolvedRayError L.k L.mom L.Ω q) * 1,
      (torusRayVelocity L.k L.mom L.Ω δ (θ, y, d) 1).2.2 -
        ⟪d, (torusRayVelocity L.k L.mom L.Ω δ (θ, y, d) 1).2.2⟫_ℝ • d) -
      (w.1, w.2.1, g.radius c * (1 - g.radius c) * (δ + resolvedRayError L.k L.mom L.Ω q) * 0,
        w.2.2 - ⟪d, w.2.2⟫_ℝ • d) = _
    rw [hW, g₅, g₆, h₅]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · change w.1 + -torusAngularVelocity L.Ω θ - w.1 = -torusAngularVelocity L.Ω θ
      abel
    · change w.2.1 + -g.1.2.2.2.1 - w.2.1 = -g.1.2.2.2.1
      abel
    · change g.radius c * (1 - g.radius c) * (δ + -g.rate) * 1 -
        g.radius c * (1 - g.radius c) * (δ + -g.rate) * 0 =
          -(g.radius c * (1 - g.radius c) * (-δ + g.rate))
      ring
    · change w.2.2 + (g.momentum + δ • d) - ⟪d, w.2.2 + (g.momentum + δ • d)⟫_ℝ • d -
        (w.2.2 - ⟪d, w.2.2⟫_ℝ • d) = - -g.turn g.momentum
      rw [h₄, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hd,
        one_pow, mul_one, neg_neg, add_smul, add_smul]
      abel
  have hD : D (v 1) - D (v 0) = -D (torusAngularVelocity L.Ω θ, g.1.2.2.2.1,
      g.radius c * (1 - g.radius c) * (-δ + g.rate), -g.turn g.momentum) := by
    rw [← map_sub, hr, map_neg]
  unfold highChartSlow
  rw [h₁, h₂, h₃]
  change 1 * D (torusAngularVelocity L.Ω θ, g.1.2.2.2.1,
      g.radius c * (1 - g.radius c) * (-δ - (0 : ℝ) + g.rate), -g.turn g.momentum) - f q * 0 +
        (g.rate - 2 * c') * (1 * f q) =
    -(D (v 1) + (2 * c' + resolvedRayError L.k L.mom L.Ω q) * 1 * f q -
      (D (v 0) + (2 * c' + resolvedRayError L.k L.mom L.Ω q) * 0 * f q))
  rw [h₅, sub_zero]
  linear_combination hD

end NLW
