module

public import NLW.Acoustic.VanishCloseRayGeomMotion
public import NLW.Acoustic.VanishCloseOrderedLow

import NLW.Scalar.OuterGraphRayEquations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The positive rays of a class (ii) path

Lemma 7.5 for class (ii). A class (ii) path of the resolved field either has positive magnitude at
all parameters, and then its covectors form a ray of (7.2), or it lies on a direction copy with the
constant control `±w`. In the second case the directions carry a positive auxiliary magnitude which
solves the same equation.

* `rayGeomMotion_of_classTwo_pos`: positive magnitude.
* `rayGeomMotion_of_classTwo_zero`: zero magnitude.
* `RayGeomMotion.dilate`: positive dilation of the covector.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space
local notation "RayR" => ResolvedRayPhase Space

variable {R : ℝ} (S : GraphJoinPlateauLimitSymbols R)

/-- The recombined covector is a positive multiple of the direction. -/
theorem resolvedRayBlowDown_eq_scale (q : RayR) :
    resolvedRayBlowDown q = torusRayFiberScale q.2.2.1 (resolvedRayUnit q) := rfl

private theorem homogeneous_magnitude : torus_ray_pos_homogeneous S.k :=
  graph_hamiltonianK_pos_homogeneous fun u ↦ S.b (S.p₀, u)

private theorem homogeneous_momentum : torus_ray_pos_homogeneous S.mom :=
  graph_hamiltonianM_pos_homogeneous fun u ↦ S.B (S.p₀, u)

private theorem contDiffAt_magnitude_of_mem {q : RayR} (hq : q.1 ∈ torusPhaseSet)
    (hy : q.2.1 ∈ closedBall (0 : Space) R) (hu : ‖q.2.2.2‖ = 1) :
    ContDiffAt ℝ 2 S.k (resolvedRayUnit q) ∧ 0 < S.k (resolvedRayUnit q) :=
  ⟨contDiffAt_graph_hamiltonianK
    (S.smooth_metric.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
    (S.metric_pos _ hq _ hy _ (mem_sphere_zero_iff_norm.mpr hu)),
   graph_hamiltonianK_pos (S.metric_pos _ hq _ hy _ (mem_sphere_zero_iff_norm.mpr hu))⟩

/-- A path of the resolved field with positive radius recombines to a ray of (7.2). -/
theorem rayGeomMotion_of_resolved {δ V : ℝ} {y : ℝ → RayR} {v : ℝ → ℝ}
    (hp : ∀ t, (y t).1 ∈ torusPhaseSet) (hb : ∀ t, (y t).2.1 ∈ closedBall (0 : Space) R)
    (hu : ∀ t, ‖(y t).2.2.2‖ = 1) (hr : ∀ t, 0 < (y t).2.2.1)
    (hac : ∀ a b, AbsolutelyContinuousOnInterval y a b)
    (hd : ∀ᵐ t ∂volume, HasDerivAt y (resolvedRayVelocity S.k S.mom S.Ω δ (y t) (v t)) t)
    (hv : ∀ᵐ t ∂volume, |v t| ≤ V) :
    RayGeomMotion S δ V (fun t ↦ resolvedRayBlowDown (y t)) v := by
  have hkh := homogeneous_magnitude S
  have hmh := homogeneous_momentum S
  refine ⟨hp, hb, fun t ↦ ?_, fun a b ↦ ?_, ?_, hv⟩
  · rw [← resolved_rayMagnitude_eq_blowDown hkh _ (hr t)]
    exact mul_pos (hr t) (contDiffAt_magnitude_of_mem S (hp t) (hb t) (hu t)).2
  · exact absolutelyContinuousOnInterval_comp_of_contDiffAt (hac a b) fun t _ ↦
      contDiff_resolved_rayBlowDown.contDiffAt
  · filter_upwards [hd] with t ht
    have hk := (contDiffAt_magnitude_of_mem S (hp t) (hb t) (hu t)).1
    have h := ((contDiff_resolved_rayBlowDown (E := Space) (n := 1)).contDiffAt.differentiableAt
      (x := y t) one_ne_zero).hasFDerivAt.comp_hasDerivAt t ht
    rw [fderiv_resolved_rayBlowDown_velocity S.Ω δ (v t) (y t) (hr t) hkh hmh
      (hk.differentiableAt two_ne_zero)
      (S.contDiff_momentum_two.contDiffAt.differentiableAt two_ne_zero)] at h
    exact h

/-- Positive dilation of the covector preserves (7.2). -/
theorem RayGeomMotion.dilate {δ V r : ℝ} {γ : ℝ → RayT} {v : ℝ → ℝ}
    (h : RayGeomMotion S δ V γ v) (hr : 0 < r) :
    RayGeomMotion S δ V (fun t ↦ torusRayFiberScale r (γ t)) v := by
  let D : RayT →L[ℝ] RayT := torusRayFiberScale r
  have hb₀ : ContDiff ℝ 2 fun u : TorusPhase × Space ↦ S.b (S.p₀, u) :=
    S.smooth_metric.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨h.phase, h.position, fun t ↦ ?_,
    fun a b ↦ D.lipschitzWith.comp_absolutelyContinuousOnInterval (h.ac a b), ?_, h.control⟩
  · rw [homogeneous_magnitude S r hr (γ t)]
    exact mul_pos hr (h.magnitude_pos t)
  · filter_upwards [h.motion] with t ht
    have hk : DifferentiableAt ℝ S.k (γ t) :=
      (contDiffAt_graph_hamiltonianK hb₀.contDiffAt
        (Real.sqrt_pos.mp (h.magnitude_pos t))).differentiableAt (by norm_num)
    have hm : DifferentiableAt ℝ S.mom (γ t) :=
      S.contDiff_momentum_two.contDiffAt.differentiableAt two_ne_zero
    have hconj := (torus_ray_velocity_error_fiberScale S.Ω δ (v t) (γ t) hr
      (homogeneous_magnitude S) (homogeneous_momentum S) hk hm).1
    simp only [torusRayFiberScaleEquiv_apply] at hconj
    exact (D.hasFDerivAt.comp_hasDerivAt t ht).congr_deriv hconj.symm

variable {M C₀ w b δ c : ℝ} {x : ℝ → RayR} {v : ℝ → ℝ}
  (hpath : is_classTwoPath (vanishCloseLowStates S M) (resolvedRayAmbientMagnitude S.k) M C₀ w b
    (resolvedRayActionField S.k S.mom S.Ω δ c) x v)
include hpath

private theorem classTwo_mem (t : ℝ) : x t ∈ vanishCloseLowStates S M := hpath.1 (mem_univ t)

private theorem classTwo_motion :
    ∀ᵐ t ∂volume, HasDerivAt x (resolvedRayVelocity S.k S.mom S.Ω δ (x t) (v t)) t :=
  hpath.2.2.2.2.2.1

/-- The magnitude of a class (ii) path is positive everywhere or zero everywhere. -/
theorem classTwo_magnitude_pos_or_zero :
    (∀ t, 0 < resolvedRayMagnitude S.k (x t)) ∨ ∀ t, resolvedRayMagnitude S.k (x t) = 0 :=
  (resolved_classTwo_magnitude_eq_mul_exp_and_pos_or_zero hpath (fun _ hq ↦ hq.1)
    (fun _ hq ↦ S.contDiffAt_magnitude_lowStates hq) (fun _ _ ↦ S.contDiff_momentum_two.contDiffAt)
    (homogeneous_magnitude S) (fun _ hq ↦ S.magnitude_lowStates_pos hq)).2

/-- A class (ii) path of positive magnitude is a controlled ray with magnitudes at most `M`. -/
theorem rayGeomMotion_of_classTwo_pos (hpos : ∀ t, 0 < resolvedRayMagnitude S.k (x t)) :
    RayGeomMotion S δ C₀ (fun t ↦ resolvedRayBlowDown (x t)) v ∧
      (∀ t, S.k (resolvedRayBlowDown (x t)) = resolvedRayMagnitude S.k (x t)) ∧
      ∀ t, 0 < (x t).2.2.1 := by
  have hmem := classTwo_mem S hpath
  have hr (t : ℝ) : 0 < (x t).2.2.1 :=
    (pos_iff_pos_of_mul_pos (hpos t)).2 (S.magnitude_lowStates_pos (hmem t))
  exact ⟨rayGeomMotion_of_resolved S (fun t ↦ (hmem t).1.1) (fun t ↦ (hmem t).2.1)
    (fun t ↦ (hmem t).1.2.2) hr hpath.2.2.2.1 (classTwo_motion S hpath) hpath.2.2.2.2.1,
    fun t ↦ (resolved_rayMagnitude_eq_blowDown (homogeneous_magnitude S) _
      (hr t)).symm, hr⟩

/-- A class (ii) path of zero magnitude has a constant control `±w`, and its directions carry a
controlled ray whose magnitude at the parameter `t₀` is prescribed. -/
theorem rayGeomMotion_of_classTwo_zero (hzero : ∀ t, resolvedRayMagnitude S.k (x t) = 0)
    {k₀ : ℝ} (hk₀ : 0 < k₀) (t₀ : ℝ) :
    ((∀ᵐ t ∂volume, v t = w) ∨ ∀ᵐ t ∂volume, v t = -w) ∧
      ∃ γ : ℝ → RayT, RayGeomMotion S δ C₀ γ v ∧ S.k (γ t₀) = k₀ ∧
        ∀ t, ∃ r : ℝ, 0 < r ∧ γ t = torusRayFiberScale r (resolvedRayUnit (x t)) := by
  have hmem := classTwo_mem S hpath
  have hcontrol := resolved_classTwo_control_eq_of_zero_magnitude hpath (fun _ hq ↦ hq.1) hzero
  have hconst : ∃ a : ℝ, ∀ᵐ t ∂volume, v t = a := hcontrol.elim (fun h ↦ ⟨w, h⟩) fun h ↦ ⟨-w, h⟩
  refine ⟨hcontrol, ?_⟩
  obtain ⟨a, ha⟩ := hconst
  have hx : Continuous x := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have h₁ := (hpath.2.2.2.1 (t - 1) (t + 1)).continuousOn
    rw [uIcc_of_le (by linarith only)] at h₁
    exact h₁.continuousAt (Icc_mem_nhds (by linarith only) (by linarith only))
  -- the radial rate is continuous for a constant control
  let z : ℝ → RayR := fun t ↦ ((x t).1, (x t).2.1, 1, (x t).2.2.2)
  have hz : Continuous z :=
    hx.fst.prodMk (hx.snd.fst.prodMk (continuous_const.prodMk hx.snd.snd.snd))
  have hF : Continuous fun t ↦ (resolvedRayVelocity S.k S.mom S.Ω δ (z t) a).2.2.1 := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have h := (contDiffAt_resolved_rayVelocity (n := 1) S.Ω δ (p := (z t, a))
      (contDiffAt_magnitude_of_mem S (q := z t) (hmem t).1.1 (hmem t).2.1 (hmem t).1.2.2).1
      S.contDiff_momentum_two.contDiffAt).continuousAt
    have h₁ : ContinuousAt (fun t ↦ resolvedRayVelocity S.k S.mom S.Ω δ (z t) a) t :=
      ContinuousAt.comp (g := fun p : RayR × ℝ ↦ resolvedRayVelocity S.k S.mom S.Ω δ p.1 p.2)
        (f := fun t ↦ (z t, a)) h (hz.continuousAt.prodMk continuousAt_const)
    exact h₁.snd.snd.fst
  have hint : LocallyIntegrable (fun t ↦ ⟪(x t).2.2.2,
      (torusRayVelocity S.k S.mom S.Ω δ (resolvedRayUnit (x t)) (v t)).2.2⟫_ℝ) volume := by
    refine (hF.locallyIntegrable (μ := volume)).congr ?_
    filter_upwards [ha] with t ht
    rw [resolved_rayVelocity_apply, resolved_raySplit_apply, ht]
    exact one_mul _
  obtain ⟨y, -, hy, hyac, hyd⟩ := outer_resolved_positive_radius_lift one_pos
    hpath.2.2.2.1 (classTwo_motion S hpath) hint
  have e₁ (t : ℝ) : (y t).1 = (x t).1 := congrArg (fun q : RayT ↦ q.1) (hy t).2
  have e₂ (t : ℝ) : (y t).2.1 = (x t).2.1 := congrArg (fun q : RayT ↦ q.2.1) (hy t).2
  have e₃ (t : ℝ) : (y t).2.2.2 = (x t).2.2.2 := congrArg (fun q : RayT ↦ q.2.2) (hy t).2
  have hγ : RayGeomMotion S δ C₀ (fun t ↦ resolvedRayBlowDown (y t)) v := by
    refine rayGeomMotion_of_resolved S (fun t ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_)
      (fun t ↦ (hy t).1) hyac hyd hpath.2.2.2.2.1
    · rw [e₁]; exact (hmem t).1.1
    · rw [e₂]; exact (hmem t).2.1
    · rw [e₃]; exact (hmem t).1.2.2
  have hk₁ : 0 < S.k (resolvedRayBlowDown (y t₀)) := hγ.magnitude_pos t₀
  have hr : 0 < k₀ / S.k (resolvedRayBlowDown (y t₀)) := div_pos hk₀ hk₁
  refine ⟨_, hγ.dilate S hr, ?_, fun t ↦ ⟨_, mul_pos hr (hy t).1, ?_⟩⟩
  · rw [homogeneous_magnitude S _ hr, div_mul_cancel₀ _ hk₁.ne']
  · have e : resolvedRayBlowDown (y t) =
        torusRayFiberScale (y t).2.2.1 (resolvedRayUnit (x t)) := by
      rw [resolvedRayBlowDown_eq_scale, (hy t).2]
    simp only [e, torusRayFiberScale_apply, smul_smul]

end NLW
