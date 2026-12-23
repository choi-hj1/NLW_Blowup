module

public import NLW.Acoustic.VanishCloseRayGeomPath
public import NLW.Acoustic.VanishCloseRayGeomFrame

import NLW.Acoustic.VanishClosePathEstRegular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Complete rays without an upper bound of the magnitude, and their reversal

Lemma 7.5 for class (ii). On a direction copy the magnitude is identically zero and is replaced by a
positive auxiliary solution of the same equation, which need not be bounded. The structure
`RayGeomMotion` is `RayGeomControlled` without that bound. The change `(t, ζ, v) ↦ (-t, -ζ, -v)`
preserves (7.2), since `k` is even and `𝐛 · ζ` is odd in the covector; it exchanges the two copies.

* `RayGeomMotion`, `RayGeomMotion.toControlled`.
* `RayGeomMotion.reverse`: the reversed ray.
* `RayGeomMotion.magnitude_ac`, `RayGeomMotion.cosine_ac`: absolute continuity of `k` and `n`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space
local notation "Base" => TorusPhase × Space

/-- Absolute continuity is preserved by reflection of the parameter. -/
theorem absolutelyContinuousOnInterval_comp_neg {X : Type*} [PseudoMetricSpace X]
    {f : ℝ → X} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f (-a) (-b)) :
    AbsolutelyContinuousOnInterval (fun t ↦ f (-t)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  refine ⟨δ, hδ, fun E hE hsum ↦ ?_⟩
  refine h (E.1, fun i ↦ (-(E.2 i).1, -(E.2 i).2)) ⟨fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩ ?_
  · obtain ⟨h₁, h₂⟩ := hE.1 i hi
    rw [← Set.image_neg_uIcc]
    exact ⟨⟨_, h₁, rfl⟩, ⟨_, h₂, rfl⟩⟩
  · have hd := hE.2 hi hj hij
    simp only [Function.onFun, uIoc, Ioc_disjoint_Ioc] at hd ⊢
    simp only [min_neg_neg, max_neg_neg] at hd ⊢
    exact neg_le_neg hd
  · simpa only [dist_neg_neg] using hsum

variable {R : ℝ}

/-- A complete controlled ray of (7.2) over the closed ball of radius `R`, with positive magnitude
and control bounded by `V`. -/
structure RayGeomMotion (S : GraphJoinPlateauLimitSymbols R) (δ V : ℝ) (γ : ℝ → RayT)
    (v : ℝ → ℝ) : Prop where
  phase : ∀ t, (γ t).1 ∈ torusPhaseSet
  position : ∀ t, (γ t).2.1 ∈ closedBall (0 : Space) R
  magnitude_pos : ∀ t, 0 < S.k (γ t)
  ac : ∀ a b, AbsolutelyContinuousOnInterval γ a b
  motion : ∀ᵐ t ∂volume, HasDerivAt γ (torusRayVelocity S.k S.mom S.Ω δ (γ t) (v t)) t
  control : ∀ᵐ t ∂volume, |v t| ≤ V

/-- The velocity of (7.2) under the change of sign of the covector and of the control. -/
theorem torusRayVelocity_fiber_neg {k m : RayT → ℝ}
    (hk : ∀ q, k (torusRayFiberScale (-1) q) = k q)
    (hm : ∀ q, m (torusRayFiberScale (-1) q) = -m q) (Ω : ℝ × ℝ) (δ v : ℝ) (q : RayT) :
    torusRayVelocity k m Ω δ (torusRayFiberScale (-1) q) (-v) =
      -torusRayFiberScale (-1) (torusRayVelocity k m Ω δ q v) := by
  let D : RayT ≃L[ℝ] RayT := torusRayFiberScaleEquiv (-1) (by norm_num)
  have hD (z : RayT) : D z = torusRayFiberScale (-1) z := torusRayFiberScaleEquiv_apply _ _ _
  have dk (z : RayT) : fderiv ℝ k (torusRayFiberScale (-1) q) (torusRayFiberScale (-1) z) =
      fderiv ℝ k q z := by
    have h := D.comp_right_fderiv (f := k) (x := q)
    have e : k ∘ D = k := funext fun z ↦ (congrArg k (hD z)).trans (hk z)
    rw [e] at h
    rw [h]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hD]
  have dm (z : RayT) : fderiv ℝ m (torusRayFiberScale (-1) q) (torusRayFiberScale (-1) z) =
      -fderiv ℝ m q z := by
    have h := D.comp_right_fderiv (f := m) (x := q)
    have e : m ∘ D = -m := funext fun z ↦ (congrArg m (hD z)).trans (hm z)
    rw [e, fderiv_neg] at h
    have h₁ := congrArg (fun T : RayT →L[ℝ] ℝ ↦ T z) h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hD] at h₁
    exact h₁.symm
  have e₀ (x : Space) : torusRayFiberScale (-1) ((0, x, 0) : RayT) = (0, x, 0) := by
    rw [torusRayFiberScale_apply, smul_zero]
  have b₁ : torusRayBaseGrad k (torusRayFiberScale (-1) q) = torusRayBaseGrad k q := by
    refine ext_inner_right ℝ fun x ↦ ?_
    have h := dk (0, x, 0)
    rw [e₀] at h
    rw [torus_ray_inner_baseGrad, torus_ray_inner_baseGrad, h]
  have b₂ : torusRayBaseGrad m (torusRayFiberScale (-1) q) = -torusRayBaseGrad m q := by
    refine ext_inner_right ℝ fun x ↦ ?_
    have h := dm (0, x, 0)
    rw [e₀] at h
    rw [inner_neg_left, torus_ray_inner_baseGrad, torus_ray_inner_baseGrad, h]
  have b₃ : torusRayFiberGrad k (torusRayFiberScale (-1) q) = -torusRayFiberGrad k q := by
    refine ext_inner_right ℝ fun x ↦ ?_
    have h := dk (0, 0, -x)
    simp only [torusRayFiberScale_apply, smul_neg, neg_smul, one_smul, neg_neg] at h
    rw [inner_neg_left, ← inner_neg_right, torus_ray_inner_fiberGrad, torus_ray_inner_fiberGrad]
    simpa only [torusRayFiberScale_apply, neg_smul, one_smul] using h
  have b₄ : torusRayFiberGrad m (torusRayFiberScale (-1) q) = torusRayFiberGrad m q := by
    refine ext_inner_right ℝ fun x ↦ ?_
    have h := dm (0, 0, -x)
    simp only [torusRayFiberScale_apply, smul_neg, neg_smul, one_smul, neg_neg] at h
    have h₁ : fderiv ℝ m q (0, 0, -x) = -fderiv ℝ m q (0, 0, x) := by
      rw [← map_neg]
      simp
    rw [h₁, neg_neg] at h
    rw [torus_ray_inner_fiberGrad, torus_ray_inner_fiberGrad]
    simpa only [torusRayFiberScale_apply, neg_smul, one_smul] using h
  rw [torusRayVelocity_apply, torusRayVelocity_apply, b₁, b₂, b₃, b₄]
  simp only [torusRayFiberScale_apply, Prod.neg_mk, neg_smul, one_smul, neg_neg, smul_neg,
    sub_neg_eq_add, neg_add_rev, mul_neg, neg_sub]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · abel_nf
  · abel_nf

variable {S : GraphJoinPlateauLimitSymbols R} {δ V : ℝ} {γ : ℝ → RayT} {v : ℝ → ℝ}

namespace RayGeomMotion

theorem continuous (h : RayGeomMotion S δ V γ v) : Continuous γ := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have h₁ := (h.ac (t - 1) (t + 1)).continuousOn
  rw [uIcc_of_le (by linarith only)] at h₁
  exact h₁.continuousAt (Icc_mem_nhds (by linarith only) (by linarith only))

/-- A bound of the magnitude gives a controlled ray. -/
theorem toControlled (h : RayGeomMotion S δ V γ v) {kMax : ℝ} (hk : ∀ t, S.k (γ t) ≤ kMax) :
    RayGeomControlled S δ V kMax γ v :=
  ⟨h.phase, h.position, h.magnitude_pos, hk, h.ac, h.motion, h.control⟩

/-- Translation of the parameter. -/
theorem shift (h : RayGeomMotion S δ V γ v) (t₀ : ℝ) :
    RayGeomMotion S δ V (fun t ↦ γ (t + t₀)) fun t ↦ v (t + t₀) := by
  have hqmp := (measurePreserving_add_right (volume : Measure ℝ) t₀).quasiMeasurePreserving
  refine ⟨fun t ↦ h.phase _, fun t ↦ h.position _, fun t ↦ h.magnitude_pos _, fun a b ↦ ?_, ?_,
    hqmp.ae h.control⟩
  · exact absolutelyContinuousOnInterval_comp_monotone (g := fun t ↦ t + t₀)
      (fun _ _ hst ↦ add_le_add_left hst t₀) (fun s t ↦ (dist_add_right s t t₀).le)
      (h.ac (a + t₀) (b + t₀))
  · filter_upwards [hqmp.ae h.motion] with t ht
    exact ht.comp_add_const t t₀

/-- The magnitude is even in the covector. -/
theorem magnitude_fiber_neg (S : GraphJoinPlateauLimitSymbols R) (q : RayT) :
    S.k (torusRayFiberScale (-1) q) = S.k q := by
  change √(⟪S.b (S.p₀, q.1, q.2.1) ((-1 : ℝ) • q.2.2), (-1 : ℝ) • q.2.2⟫_ℝ) =
    √(⟪S.b (S.p₀, q.1, q.2.1) q.2.2, q.2.2⟫_ℝ)
  rw [neg_one_smul, map_neg, inner_neg_neg]

/-- The drift symbol is odd in the covector. -/
theorem momentum_fiber_neg (S : GraphJoinPlateauLimitSymbols R) (q : RayT) :
    S.mom (torusRayFiberScale (-1) q) = -S.mom q := by
  change ⟪S.B (S.p₀, q.1, q.2.1), (-1 : ℝ) • q.2.2⟫_ℝ = -⟪S.B (S.p₀, q.1, q.2.1), q.2.2⟫_ℝ
  rw [neg_one_smul, inner_neg_right]

/-- The direction cosine is odd in the covector. -/
theorem cosine_fiber_neg (S : GraphJoinPlateauLimitSymbols R) (H : Base → ℝ) (q : RayT) :
    S.pathCosine H (torusRayFiberScale (-1) q) = -S.pathCosine H q := by
  rw [GraphJoinPlateauLimitSymbols.pathCosine, GraphJoinPlateauLimitSymbols.pathCosine,
    magnitude_fiber_neg, torusRayFiberScale_apply]
  simp only [neg_one_smul, map_neg, inner_neg_left, neg_div]

/-- The reversed ray, with the opposite covector and the opposite control. -/
theorem reverse (h : RayGeomMotion S δ V γ v) :
    RayGeomMotion S δ V (fun t ↦ torusRayFiberScale (-1) (γ (-t))) fun t ↦ -v (-t) := by
  have hqmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  let D : RayT →L[ℝ] RayT := torusRayFiberScale (-1)
  refine ⟨fun t ↦ h.phase _, fun t ↦ h.position _, fun t ↦ ?_, fun a b ↦ ?_, ?_, ?_⟩
  · rw [magnitude_fiber_neg]
    exact h.magnitude_pos _
  · exact D.lipschitzWith.comp_absolutelyContinuousOnInterval
      (absolutelyContinuousOnInterval_comp_neg (h.ac (-a) (-b)))
  · filter_upwards [hqmp.ae h.motion] with t ht
    have h₁ : HasDerivAt (fun s ↦ γ (-s))
        ((-1 : ℝ) • torusRayVelocity S.k S.mom S.Ω δ (γ (-t)) (v (-t))) t :=
      HasDerivAt.scomp t ht (hasDerivAt_neg t)
    refine (D.hasFDerivAt.comp_hasDerivAt t h₁).congr_deriv ?_
    rw [torusRayVelocity_fiber_neg (magnitude_fiber_neg S) (momentum_fiber_neg S), neg_one_smul,
      map_neg]
  · filter_upwards [hqmp.ae h.control] with t ht
    rwa [abs_neg]

/-- The covector does not vanish. -/
theorem covector_ne_zero (h : RayGeomMotion S δ V γ v) (t : ℝ) : (γ t).2.2 ≠ 0 := by
  intro h₀
  have h₁ := h.magnitude_pos t
  have e : S.k (γ t) = √(⟪S.b (S.p₀, (γ t).1, (γ t).2.1) (γ t).2.2, (γ t).2.2⟫_ℝ) := rfl
  rw [e, h₀, inner_zero_right, Real.sqrt_zero] at h₁
  exact lt_irrefl _ h₁

/-- The magnitude is absolutely continuous along the ray. -/
theorem magnitude_ac (h : RayGeomMotion S δ V γ v) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun t ↦ S.k (γ t)) a b := by
  have hb₀ : ContDiff ℝ 2 fun u : TorusPhase × Space ↦ S.b (S.p₀, u) :=
    S.smooth_metric.comp (contDiff_const.prodMk contDiff_id)
  exact absolutelyContinuousOnInterval_comp_of_contDiffAt (h.ac a b) fun t _ ↦
    (contDiffAt_graph_hamiltonianK hb₀.contDiffAt
      (Real.sqrt_pos.mp (h.magnitude_pos t))).of_le (by norm_num)

/-- The outer cosine is absolutely continuous on the intervals where the ray is off the
center. -/
theorem cosine_ac (h : RayGeomMotion S δ V γ v) {f : Base → ℝ} {q : ℝ}
    (hS : RayGeomSymbols S f q) (hRq : R ≤ q) {a b : ℝ}
    (h₀ : ∀ t ∈ uIcc a b, (γ t).2.1 ≠ 0) :
    AbsolutelyContinuousOnInterval (fun t ↦ S.pathCosine (pathOuterCoordinate f) (γ t)) a b := by
  refine absolutelyContinuousOnInterval_comp_of_contDiffAt (h.ac a b) fun t ht ↦ ?_
  refine S.contDiffAt_pathCosine (h.phase t) (h.position t) (h.covector_ne_zero t)
    (contDiffAt_pathOuterCoordinate (h₀ t ht)
      ((hS.smooth.of_le (by norm_num)).contDiffAt)) ?_
  rw [hS.pathGradient_outer (h₀ t ht)]
  intro hz
  have := hS.outer_pos (h.phase t) (closedBall_subset_closedBall hRq (h.position t)) (h₀ t ht)
  rw [hz, inner_zero_right] at this
  exact lt_irrefl _ this

end RayGeomMotion

end NLW
