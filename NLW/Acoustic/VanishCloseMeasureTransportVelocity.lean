module

public import NLW.Acoustic.VanishCloseMeasureTransportFields
public import NLW.Acoustic.VanishCloseHighFaceTransport

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The vector fields and the velocities of the rays

(7.1), and (8.13). On the phase space of the torus the vector field of `𝒯` is the velocity of the
rays at control zero minus the one at control one, and the Hamilton field of `|ζ|² / 2` is the
magnitude times the velocity at control zero.

* `measureTransportChart`: the phase, the position and the scaled covector.
* `measureTransportChart_field`, `measureTransportChart_hamilton`: the two identities.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "PS" => ℝ × WeylPhaseAmbient × Space
local notation "WS" => WeylPhaseAmbient × Space
local notation "eb" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {R : ℝ}

/-- The point of the ray phase space of a point of phase space: the scale is forgotten. -/
@[expose] def measureTransportChart : PS × Space →L[ℝ] TorusRayPhase Space :=
  (graphJoinChartPhaseCLM.comp ((ContinuousLinearMap.fst ℝ WeylPhaseAmbient Space).comp
    ((ContinuousLinearMap.snd ℝ ℝ (WeylPhaseAmbient × Space)).comp (ContinuousLinearMap.fst ℝ PS Space)))).prod
  ((ContinuousLinearMap.snd ℝ PS Space).prod ((ContinuousLinearMap.snd ℝ WeylPhaseAmbient Space).comp
    ((ContinuousLinearMap.snd ℝ ℝ (WeylPhaseAmbient × Space)).comp (ContinuousLinearMap.fst ℝ PS Space))))

theorem measureTransportChart_apply (x : PS × Space) :
    measureTransportChart x = (graphJoinChartPhase x.1.2.1, x.2, x.1.2.2) := rfl

/-- The rotation of the phases in the two coordinates. -/
theorem graphJoinChartPhase_slotCovPhaseField (Ω : ℝ × ℝ) (p : WeylPhaseAmbient) :
    graphJoinChartPhase (slotCovPhaseField Ω p) = torusAngularVelocity Ω (graphJoinChartPhase p) := by
  unfold graphJoinChartPhase slotCovPhaseField torusAngularVelocity
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp

private theorem single_eq (i : Fin 3) : (EuclideanSpace.single i (1 : ℝ) : Space) = eb i := by
  rw [EuclideanSpace.basisFun_apply]

/-- The components of the entries of the metric. -/
theorem measureTransportMetric_eq (L : GraphJoinPlateauLimitSymbols R) (i j : Fin 3) (x : WS) :
    measureTransportMetric L i j x =
      highEntry i j (L.b (L.p₀, graphJoinChartPhase x.1, x.2)) - if i = j then 1 else 0 := by
  unfold measureTransportMetric highEntry
  rw [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
    map_one, one_mul]

section Gradients

variable (L : GraphJoinPlateauLimitSymbols R) (p : WeylPhaseAmbient) (y : Space)

private theorem hasFDerivAt_slice : HasFDerivAt (fun x : WS ↦ (L.p₀, graphJoinChartPhase x.1, x.2))
    ((0 : WS →L[ℝ] ℝ).prod ((graphJoinChartPhaseCLM.comp (ContinuousLinearMap.fst ℝ WeylPhaseAmbient Space)).prod
      (ContinuousLinearMap.snd ℝ WeylPhaseAmbient Space))) (p, y) :=
  (hasFDerivAt_const _ _).prodMk ((graphJoinChartPhaseCLM.hasFDerivAt.comp (p, y) hasFDerivAt_fst).prodMk
    hasFDerivAt_snd)

theorem assembleGrad_drift (i k : Fin 3) : assembleGrad (measureTransportDrift L i) k (p, y) =
    fderiv ℝ L.B (L.p₀, (graphJoinChartPhase p, y)) (0, (0, eb k)) i := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).hasFDerivAt.comp (p, y)
    ((L.smooth_drift.differentiable (by simp) (L.p₀, (graphJoinChartPhase p, y))).hasFDerivAt.comp (p, y)
      (hasFDerivAt_slice L p y))
  have h' : fderiv ℝ (measureTransportDrift L i) (p, y) = _ := h.fderiv
  unfold assembleGrad
  rw [h', ← single_eq]
  change (fderiv ℝ L.B (L.p₀, (graphJoinChartPhase p, y))
    (0, (graphJoinChartPhaseCLM 0, EuclideanSpace.single k 1))) i = _
  rw [map_zero]

theorem assembleGrad_metric (i j k : Fin 3) : assembleGrad (measureTransportMetric L i j) k (p, y) =
    highEntry i j (fderiv ℝ L.b (L.p₀, (graphJoinChartPhase p, y)) (0, (0, eb k))) := by
  have h₁ := (L.smooth_metric.differentiable (by simp) (L.p₀, (graphJoinChartPhase p, y))).hasFDerivAt.comp
    (p, y) (hasFDerivAt_slice L p y)
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).hasFDerivAt.comp (p, y)
    (h₁.clm_apply (hasFDerivAt_const (EuclideanSpace.single j (1 : ℝ) : Space) (p, y)))).sub_const
      (if i = j then (1 : ℝ) else 0)
  have h' : fderiv ℝ (measureTransportMetric L i j) (p, y) = _ := h.fderiv
  unfold assembleGrad highEntry
  rw [h', ← single_eq, ← single_eq, ← single_eq, EuclideanSpace.inner_single_left, map_one, one_mul]
  change ((L.b (L.p₀, (graphJoinChartPhase p, y))) 0 + (fderiv ℝ L.b (L.p₀, (graphJoinChartPhase p, y))
    (0, (graphJoinChartPhaseCLM 0, EuclideanSpace.single k 1))) (EuclideanSpace.single j 1)) i = _
  rw [map_zero, map_zero, zero_add]

end Gradients

variable {L : GraphJoinPlateauLimitSymbols R} {r : ℝ} (hL : VanishCloseMeasureTransportSymbols L r)
  (x : PS × Space)
  (hpos : 0 < ⟪L.b (L.p₀, (graphJoinChartPhase x.1.2.1, x.2)) x.1.2.2, x.1.2.2⟫_ℝ)

include hL hpos

/-- The vector field of `𝒯` is the velocity of the rays at control zero minus the one at control one. -/
theorem measureTransportChart_field (δ : ℝ) : measureTransportChart (measureTransportField L δ x) =
    torusRayVelocity L.k L.mom L.Ω δ (measureTransportChart x) 0 -
      torusRayVelocity L.k L.mom L.Ω δ (measureTransportChart x) 1 := by
  obtain ⟨-, -, -, -, h₅, h₆⟩ := highFrozen_gradients (δ := δ) hL.frozen 0 hpos
  let θ := graphJoinChartPhase x.1.2.1
  let g := highFrozenChart L δ θ x.2 0 x.1.2.2
  have h₅' : torusRayFiberGrad L.mom (θ, x.2, x.1.2.2) = g.1.2.2.2.1 := h₅
  have h₆' : torusRayBaseGrad L.mom (θ, x.2, x.1.2.2) = g.momentum := h₆
  have hq : (L.p₀, (θ, x.2)) = (0, (θ, x.2)) := by rw [hL.frozen]
  have hB : ∑ i, measureTransportDrift L i (x.1.2.1, x.2) • (EuclideanSpace.single i (1 : ℝ) : Space) =
      g.1.2.2.2.1 := by
    have h := (eb).sum_repr (L.B (L.p₀, (θ, x.2)))
    have hg : g.1.2.2.2.1 = L.B (L.p₀, (θ, x.2)) := by rw [hq]; rfl
    rw [hg]
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h
    rw [single_eq]
    rfl
  have hm : ∑ k, (∑ i, x.1.2.2 i * assembleGrad (measureTransportDrift L i) k (x.1.2.1, x.2)) •
      (EuclideanSpace.single k (1 : ℝ) : Space) = g.momentum := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [single_eq]
    congr 1
    change _ = ⟪fderiv ℝ L.B (0, (θ, x.2)) (0, (0, eb k)), x.1.2.2⟫_ℝ
    rw [PiLp.inner_apply, ← hq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [assembleGrad_drift]
    rfl
  have e₁ : measureTransportChart (measureTransportField L δ x) =
      (torusAngularVelocity L.Ω θ, g.1.2.2.2.1, (-δ) • x.1.2.2 - g.momentum) := by
    rw [← hB, ← hm, ← graphJoinChartPhase_slotCovPhaseField]
    rfl
  have e₂ (v : ℝ) : torusRayVelocity L.k L.mom L.Ω δ (measureTransportChart x) v =
      (-v • torusAngularVelocity L.Ω θ, torusRayFiberGrad L.k (θ, x.2, x.1.2.2) - v • g.1.2.2.2.1,
        -torusRayBaseGrad L.k (θ, x.2, x.1.2.2) + v • g.momentum + (δ * v) • x.1.2.2) := by
    rw [← h₅', ← h₆']
    exact torusRayVelocity_apply _ _ _ _ _ _
  rw [e₁, e₂ 0, e₂ 1]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change torusAngularVelocity L.Ω θ = -(0 : ℝ) • torusAngularVelocity L.Ω θ -
      -(1 : ℝ) • torusAngularVelocity L.Ω θ
    module
  · change g.1.2.2.2.1 = (torusRayFiberGrad L.k (θ, x.2, x.1.2.2) - (0 : ℝ) • g.1.2.2.2.1) -
      (torusRayFiberGrad L.k (θ, x.2, x.1.2.2) - (1 : ℝ) • g.1.2.2.2.1)
    module
  · change (-δ) • x.1.2.2 - g.momentum = (-torusRayBaseGrad L.k (θ, x.2, x.1.2.2) + (0 : ℝ) • g.momentum +
      (δ * 0) • x.1.2.2) - (-torusRayBaseGrad L.k (θ, x.2, x.1.2.2) + (1 : ℝ) • g.momentum +
        (δ * 1) • x.1.2.2)
    module

/-- The Hamilton field of `|ζ|² / 2` is the magnitude times the velocity at control zero. -/
theorem measureTransportChart_hamilton (δ : ℝ) : measureTransportChart (measureTransportHamilton L x) =
    L.k (measureTransportChart x) • torusRayVelocity L.k L.mom L.Ω δ (measureTransportChart x) 0 := by
  obtain ⟨h₁, h₂, h₃, -, -, -⟩ := highFrozen_gradients (δ := δ) hL.frozen 0 hpos
  let θ := graphJoinChartPhase x.1.2.1
  let g := highFrozenChart L δ θ x.2 0 x.1.2.2
  have h₁' : L.k (θ, x.2, x.1.2.2) = g.length := h₁
  have h₂' : torusRayFiberGrad L.k (θ, x.2, x.1.2.2) = g.fiber := h₂
  have h₃' : torusRayBaseGrad L.k (θ, x.2, x.1.2.2) = g.base := h₃
  have hq : (L.p₀, (θ, x.2)) = (0, (θ, x.2)) := by rw [hL.frozen]
  have hl : 0 < g.length := by
    rw [← h₁']
    exact Real.sqrt_pos.mpr hpos
  have hb (i j : Fin 3) : g.1.1 i j = measureTransportMetric L i j (x.1.2.1, x.2) + if i = j then 1 else 0 := by
    rw [measureTransportMetric_eq, sub_add_cancel]
    change highEntry i j (L.b (0, (θ, x.2))) = _
    rw [← hq]
  have hf : ∑ i, (x.1.2.2 i + ∑ j, x.1.2.2 j * measureTransportMetric L i j (x.1.2.1, x.2)) •
      (EuclideanSpace.single i (1 : ℝ) : Space) = g.length • g.fiber := by
    unfold HighChart.fiber
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [single_eq, smul_smul]
    congr 1
    rw [mul_div_assoc', mul_comm (2 : ℝ), mul_div_mul_left _ _ hl.ne']
    have hs (j : Fin 3) : g.1.1 i j + g.1.1 j i =
        2 * (measureTransportMetric L i j (x.1.2.1, x.2) + if i = j then 1 else 0) := by
      rw [hb, hb, hL.metric_symm x.1.2.1 x.2 j i]
      simp only [eq_comm (a := j)]
      ring
    simp only [hs]
    change _ = (∑ j, 2 * (measureTransportMetric L i j (x.1.2.1, x.2) + if i = j then 1 else 0) *
      x.1.2.2 j) / 2
    have hd : ∑ j, (if i = j then (1 : ℝ) else 0) * x.1.2.2 j = x.1.2.2 i := by
      simp
    rw [Finset.sum_div, ← hd, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hg : ∑ k, (1 / 2 * ∑ i, ∑ j, x.1.2.2 j * (x.1.2.2 i *
      assembleGrad (measureTransportMetric L i j) k (x.1.2.1, x.2))) •
        (EuclideanSpace.single k (1 : ℝ) : Space) = g.length • g.base := by
    unfold HighChart.base
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [single_eq, smul_smul]
    congr 1
    rw [mul_div_assoc', mul_comm (2 : ℝ), mul_div_mul_left _ _ hl.ne', one_div_mul_eq_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [assembleGrad_metric, hq]
    change _ = highEntry i j (fderiv ℝ L.b (0, (θ, x.2)) (0, (0, eb k))) * (x.1.2.2 i * x.1.2.2 j)
    ring
  have e₁ : measureTransportChart (measureTransportHamilton L x) =
      (0, g.length • g.fiber, -(g.length • g.base)) := by
    rw [← hf, ← hg]
    exact Prod.ext (map_zero graphJoinChartPhaseCLM) rfl
  have e₂ : torusRayVelocity L.k L.mom L.Ω δ (measureTransportChart x) 0 = (0, g.fiber, -g.base) := by
    rw [← h₂', ← h₃']
    refine (torusRayVelocity_apply _ _ _ _ _ _).trans (Prod.ext ?_ (Prod.ext ?_ ?_))
    · change -(0 : ℝ) • _ = _
      rw [neg_zero, zero_smul]
    · change _ - (0 : ℝ) • _ = _
      rw [zero_smul, sub_zero]
      rfl
    · change _ + (0 : ℝ) • _ + (δ * 0) • _ = _
      rw [mul_zero, zero_smul, zero_smul, add_zero, add_zero]
      rfl
  have e₃ : L.k (measureTransportChart x) = g.length := h₁'
  rw [e₁, e₂, e₃]
  refine Prod.ext (smul_zero _).symm (Prod.ext rfl ?_)
  exact (smul_neg _ _).symm

end NLW
