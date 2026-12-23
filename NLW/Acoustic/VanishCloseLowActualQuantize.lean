module

public import NLW.Acoustic.VanishCloseLowActualCoordinate
public import NLW.Acoustic.VanishCloseLowActualEntries

import all NLW.Acoustic.VanishCloseLowActualCoordinate
import all NLW.Acoustic.VanishCloseLowActualDilated
import all NLW.Scalar.AdjointPair
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The physical operators as Weyl operators

Lemma 8.7. The skew transport of the drift is the Weyl operator of the linear symbol of the drift.
The divergence operator of the metric is the Weyl operator of the square of the metric root, up to a
multiplication by second derivatives of the metric. Both identities are exact.

* `vanishCloseLowActualSymbolOp_drift`: the drift.
* `vanishCloseLowActualHessian`: the second derivatives of the metric in the second identity.
* `vanishCloseLowActualSymbolOp_square`: the metric.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "𝓟" => physicalCarrierAngularProfile

variable {K : Set Space} {y₀ : Space} {D M : ℝ}

section Direction

private theorem isTest_direction {u : CT → ℂ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (i : Fin 3) : ContDiff ℝ ∞ (scalarSpatialDeriv i u) ∧ HasCompactSupport (scalarSpatialDeriv i u) :=
  ⟨(hu.fderiv_right (by simp)).clm_apply contDiff_const, hc.fderiv_apply ℝ _⟩

private theorem isTest_skew {a : CT → ℝ} (ha : ContDiff ℝ ∞ a) {u : CT → ℂ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (i : Fin 3) :
    ContDiff ℝ ∞ (scalarSkewDirection (scalarSpatialDirection i) a u) ∧
      HasCompactSupport (scalarSkewDirection (scalarSpatialDirection i) a u) := by
  have h₁ := isTest_direction hu hc i
  have h₂ := isTest_direction (ha.smul hu) (hc.smul_left (f := a)) i
  exact ⟨((ha.smul h₁.1).add h₂.1).const_smul (1 / 2 : ℝ),
    ((h₁.2.smul_left (f := a)).add h₂.2).smul_left (f := fun _ ↦ (1 / 2 : ℝ))⟩

private theorem coordinate_mul_profile {u : CT → ℂ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (i : Fin 3) (x : FT) : (x.2 i : ℂ) * 𝓟 u x = -Complex.I * 𝓟 (scalarSpatialDeriv i u) x := by
  rw [physicalCarrierAngularProfile_deriv hu hc]
  linear_combination ((x.2 i : ℂ) * 𝓟 u x) * Complex.I_mul_I

private theorem profile_congr {u v : CT → ℂ} (h : ∀ y, u y = v y) (x : FT) : 𝓟 u x = 𝓟 v x := by
  rw [funext h]

/-- The operator of a coefficient times one coordinate of the frequency. -/
private theorem op_direction (hK : IsCompact K) (hy₀ : y₀ ∉ K) {a : ℝ → Space → ℝ} {g : CT → ℝ}
    (ha : VanishCloseLowActualField K y₀ D a) (hg : ContDiff ℝ ∞ g)
    (hga : ∀ y : CT, g y = a y.1 (WithLp.toLp 2 y.2)) {u : CT → ℂ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (i : Fin 3) (x : FT) :
    Op y₀ (fun t y ξ ↦ (ξ i : ℂ) * (a t y : ℂ)) (𝓟 u) x =
      -Complex.I * 𝓟 (scalarSkewDirection (scalarSpatialDirection i) g u) x := by
  have hs := vanishCloseLowActualSymbol_coefficient ha
  have hmul {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (x : FT) :
      Op y₀ (fun t y _ ↦ (a t y : ℂ)) (𝓟 w) x = 𝓟 (g • w) x := by
    rw [vanishCloseLowActualSymbolOp_coefficient hK hy₀ hs hw.continuous hwc]
    exact profile_congr (fun y ↦ by rw [Pi.smul_apply', Complex.real_smul, hga]) x
  have hd := isTest_direction hu hc i
  have hgu : ContDiff ℝ ∞ (g • u) := hg.smul hu
  have hguc : HasCompactSupport (g • u) := hc.smul_left
  have hgd : ContDiff ℝ ∞ (g • scalarSpatialDeriv i u) := hg.smul hd.1
  have hgdc : HasCompactSupport (g • scalarSpatialDeriv i u) := hd.2.smul_left
  have hD := isTest_direction hgu hguc i
  rw [vanishCloseLowActualSymbolOp_coordinate hK hy₀ hs (by norm_num)
    (physicalCarrierAngularProfile_decay hu hc), hmul hu hc, coordinate_mul_profile hgu hguc,
    funext (coordinate_mul_profile hu hc i)]
  have h₁ : Op y₀ (fun t y _ ↦ (a t y : ℂ))
      (fun x ↦ -Complex.I * 𝓟 (scalarSpatialDeriv i u) x) x =
        -Complex.I * 𝓟 (g • scalarSpatialDeriv i u) x := by
    rw [← hmul hd.1 hd.2]
    exact vanishCloseLowActualOp_smul _ (fun _ ↦ -Complex.I) _ x
  have h₂ : 𝓟 (scalarSkewDirection (scalarSpatialDirection i) g u) x =
      (1 / 2) * (𝓟 (g • scalarSpatialDeriv i u) x + 𝓟 (scalarSpatialDeriv i (g • u)) x) := by
    rw [← physicalCarrierAngularProfile_add hgd.continuous hgdc hD.1.continuous hD.2,
      ← physicalCarrierAngularProfile_smul (fun _ ↦ 1 / 2)]
    refine profile_congr (fun y ↦ ?_) x
    rw [scalarSkewDirection, Pi.smul_apply, Complex.real_smul]
    push_cast
    rfl
  rw [h₁, h₂]
  ring

end Direction

section Drift

private theorem field_component {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {b : ℝ → Space → E} (hb : VanishCloseLowActualField K y₀ D b)
    (L : E →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) : VanishCloseLowActualField K y₀ D fun t y ↦ L (b t y) := by
  refine ⟨fun t ↦ L.contDiff.comp (hb.smooth t), L.measurable.comp hb.measurable, fun t y hy ↦ by
    rw [hb.exterior t y hy], fun t n hn y ↦ ?_⟩
  have h := L.norm_iteratedFDeriv_comp_left (f := b t) (x := y) (N := ∞) (n := n)
    (hb.smooth t).contDiffAt (by exact_mod_cast le_top)
  refine h.trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans ?_)
  rw [one_mul]
  exact hb.jets t n hn y

/-- Lemma 8.7: the skew transport of the drift is the operator of the linear symbol of the drift. -/
theorem vanishCloseLowActualSymbolOp_drift (hK : IsCompact K) (hy₀ : y₀ ∉ K)
    {b : ℝ → Space → Space} (hb : VanishCloseLowActualField K y₀ D b) {B : Fin 3 → CT → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hBb : ∀ i (y : CT), B i y = b y.1 (WithLp.toLp 2 y.2) i)
    {u : CT → ℂ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (x : FT) :
    Op y₀ (vanishCloseLowActualDrift b) (𝓟 u) x = -Complex.I * 𝓟 (rowsDrift B u) x := by
  have hbi (i : Fin 3) : VanishCloseLowActualField K y₀ D fun t y ↦ b t y i :=
    field_component hb (EuclideanSpace.proj i) (by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
      rw [one_mul]
      exact PiLp.norm_apply_le y i)
  have hs (i : Fin 3) : ∃ M, VanishCloseLowActualSymbol K y₀ 1 M
      fun t y ξ ↦ (ξ i : ℂ) * (b t y i : ℂ) := by
    obtain ⟨C, _, hC⟩ := exists_vanishCloseLowActualSymbol_coordinate K y₀ i
    have h := hC.mul (vanishCloseLowActualSymbol_coefficient (hbi i))
    exact ⟨_, by simpa only [add_zero] using h⟩
  have he : vanishCloseLowActualDrift b = fun t y ξ ↦ ∑ i, (ξ i : ℂ) * (b t y i : ℂ) := by
    funext t y ξ
    rw [vanishCloseLowActualDrift, PiLp.inner_apply, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_mul _ _
  have hr : rowsDrift B u = fun y ↦ (scalarSkewDirection (scalarSpatialDirection 0) (B 0) u y +
      scalarSkewDirection (scalarSpatialDirection 1) (B 1) u y) +
        scalarSkewDirection (scalarSpatialDirection 2) (B 2) u y := by
    funext y
    rw [rowsDrift, Finset.sum_apply, Fin.sum_univ_three]
  have hT (i : Fin 3) := isTest_skew (hB i) hu hc i
  rw [he, (vanishCloseLowActualSymbolOp_sum hK hy₀ Finset.univ hs (by norm_num)
    (physicalCarrierAngularProfile_decay hu hc).bounded x).2, hr,
    physicalCarrierAngularProfile_add ((hT 0).1.add (hT 1).1).continuous ((hT 0).2.add (hT 1).2)
      (hT 2).1.continuous (hT 2).2, physicalCarrierAngularProfile_add (hT 0).1.continuous (hT 0).2
        (hT 1).1.continuous (hT 1).2, Fin.sum_univ_three,
    op_direction hK hy₀ (hbi 0) (hB 0) (hBb 0) hu hc 0,
    op_direction hK hy₀ (hbi 1) (hB 1) (hBb 1) hu hc 1,
    op_direction hK hy₀ (hbi 2) (hB 2) (hBb 2) hu hc 2]
  ring

end Drift

section Metric

variable {G : Fin 3 → Fin 3 → CT → ℝ} {u : CT → ℂ}

/-- The sum of the second derivatives `∂ᵢ∂ⱼ gⁱʲ` of the metric. -/
@[expose] def vanishCloseLowActualHessian (G : Fin 3 → Fin 3 → CT → ℝ) (x : CT) : ℝ :=
  ∑ i, ∑ j, fderiv ℝ (fun y ↦ fderiv ℝ (G i j) y (scalarSpatialDirection j)) x
    (scalarSpatialDirection i)

private theorem fderiv_smul_apply {a : CT → ℝ} {w : CT → ℂ} (ha : ContDiff ℝ ∞ a)
    (hw : ContDiff ℝ ∞ w) (x e : CT) :
    fderiv ℝ (fun y ↦ a y • w y) x e = a x • fderiv ℝ w x e + fderiv ℝ a x e • w x := by
  have h := ((ha.differentiable (by simp) x).hasFDerivAt.smul
    (hw.differentiable (by simp) x).hasFDerivAt).fderiv
  change fderiv ℝ (a • w) x e = _
  rw [h]
  simp

/-- The two actions of a direction on the skew derivative in another direction. -/
private theorem skew_direction_sum {a : CT → ℝ} (ha : ContDiff ℝ ∞ a) (hu : ContDiff ℝ ∞ u)
    (i j : Fin 3) (x : CT) :
    scalarSpatialDeriv i (scalarSkewDirection (scalarSpatialDirection j) a u) x +
      scalarSkewDirection (scalarSpatialDirection j) a (scalarSpatialDeriv i u) x =
      (2 : ℝ) • fderiv ℝ (fun y ↦ a y • fderiv ℝ u y (scalarSpatialDirection j)) x
          (scalarSpatialDirection i) +
        fderiv ℝ a x (scalarSpatialDirection j) • fderiv ℝ u x (scalarSpatialDirection i) -
        fderiv ℝ a x (scalarSpatialDirection i) • fderiv ℝ u x (scalarSpatialDirection j) +
        (fderiv ℝ (fun y ↦ fderiv ℝ a y (scalarSpatialDirection j)) x (scalarSpatialDirection i) / 2) •
          u x := by
  have hda : ContDiff ℝ ∞ fun y ↦ fderiv ℝ a y (scalarSpatialDirection j) :=
    (ha.fderiv_right (by simp)).clm_apply contDiff_const
  have hdu (k : Fin 3) : ContDiff ℝ ∞ fun y ↦ fderiv ℝ u y (scalarSpatialDirection k) :=
    (hu.fderiv_right (by simp)).clm_apply contDiff_const
  have hs (w : CT → ℂ) (hw : ContDiff ℝ ∞ w) :
      scalarSkewDirection (scalarSpatialDirection j) a w = fun y ↦
        a y • fderiv ℝ w y (scalarSpatialDirection j) +
          (1 / 2 : ℝ) • (fderiv ℝ a y (scalarSpatialDirection j) • w y) := by
    funext y
    rw [scalarSkewDirection_apply (ha.differentiable (by simp) y) (hw.differentiable (by simp) y),
      smul_smul]
    congr 2
    ring
  have hsym : fderiv ℝ (fun y ↦ fderiv ℝ u y (scalarSpatialDirection i)) x (scalarSpatialDirection j) =
      fderiv ℝ (fun y ↦ fderiv ℝ u y (scalarSpatialDirection j)) x (scalarSpatialDirection i) := by
    have h := hu.contDiffAt.isSymmSndFDerivAt (x := x) (by simp)
    have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
      (hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
    rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_clm_apply hd (differentiableAt_const _)]
    simpa using h (scalarSpatialDirection j) (scalarSpatialDirection i)
  rw [hs (scalarSpatialDeriv i u) (hdu i), hs u hu]
  have h₁ : DifferentiableAt ℝ (fun y ↦ a y • fderiv ℝ u y (scalarSpatialDirection j)) x :=
    (ha.smul (hdu j)).differentiable (by simp) x
  have h₂ : DifferentiableAt ℝ (fun y ↦ fderiv ℝ a y (scalarSpatialDirection j) • u y) x :=
    (hda.smul hu).differentiable (by simp) x
  have h₃ : scalarSpatialDeriv i (fun y ↦ a y • fderiv ℝ u y (scalarSpatialDirection j) +
      (1 / 2 : ℝ) • (fderiv ℝ a y (scalarSpatialDirection j) • u y)) x =
      fderiv ℝ (fun y ↦ a y • fderiv ℝ u y (scalarSpatialDirection j)) x (scalarSpatialDirection i) +
        (1 / 2 : ℝ) • fderiv ℝ (fun y ↦ fderiv ℝ a y (scalarSpatialDirection j) • u y) x
          (scalarSpatialDirection i) := by
    have h := (h₁.hasFDerivAt.add (h₂.hasFDerivAt.const_smul (1 / 2 : ℝ))).fderiv
    exact congrArg (fun L : CT →L[ℝ] ℂ ↦ L (scalarSpatialDirection i)) h
  rw [h₃, fderiv_smul_apply hda hu]
  have hsym' : fderiv ℝ (scalarSpatialDeriv i u) x (scalarSpatialDirection j) = _ := hsym
  beta_reduce
  rw [hsym', fderiv_smul_apply ha (hdu j)]
  simp only [scalarSpatialDeriv]
  module

private theorem isTest_pair (hG : ∀ i j, ContDiff ℝ ∞ (G i j)) (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (i j : Fin 3) :
    let W : CT → ℂ := fun y ↦
      scalarSpatialDeriv i (scalarSkewDirection (scalarSpatialDirection j) (G i j) u) y +
        scalarSkewDirection (scalarSpatialDirection j) (G i j) (scalarSpatialDeriv i u) y
    ContDiff ℝ ∞ W ∧ HasCompactSupport W := by
  have h₁ := isTest_skew (hG i j) hu hc j
  have h₂ := isTest_direction h₁.1 h₁.2 i
  have h₃ := isTest_direction hu hc i
  have h₄ := isTest_skew (hG i j) h₃.1 h₃.2 j
  exact ⟨h₂.1.add h₄.1, h₂.2.add h₄.2⟩

private theorem profile_sum {I : Type*} (S : Finset I) {w : I → CT → ℂ}
    (hw : ∀ i, ContDiff ℝ ∞ (w i) ∧ HasCompactSupport (w i)) (x : FT) :
    (ContDiff ℝ ∞ (fun y ↦ ∑ i ∈ S, w i y) ∧ HasCompactSupport fun y ↦ ∑ i ∈ S, w i y) ∧
      𝓟 (fun y ↦ ∑ i ∈ S, w i y) x = ∑ i ∈ S, 𝓟 (w i) x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨⟨contDiff_const, .zero⟩, physicalCarrierAngularProfile_eq_zero (fun _ ↦ rfl) x.2⟩
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    refine ⟨⟨(hw i).1.add ih.1.1, (hw i).2.add ih.1.2⟩, ?_⟩
    rw [physicalCarrierAngularProfile_add (hw i).1.continuous (hw i).2 ih.1.1.continuous ih.1.2, ih.2]

/-- The half sums of the two actions of the directions give the divergence operator. -/
private theorem sum_pair_eq (hG : ∀ i j, ContDiff ℝ ∞ (G i j)) (hsym : ∀ i j, G i j = G j i)
    (hu : ContDiff ℝ ∞ u) (y : CT) :
    ∑ i, ∑ j, (scalarSpatialDeriv i (scalarSkewDirection (scalarSpatialDirection j) (G i j) u) y +
        scalarSkewDirection (scalarSpatialDirection j) (G i j) (scalarSpatialDeriv i u) y) =
      (-2 : ℝ) • scalarDivergenceOperator G u y +
        (1 / 2 : ℝ) • (vanishCloseLowActualHessian G y • u y) := by
  have hdu (k : Fin 3) : ContDiff ℝ ∞ fun y ↦ fderiv ℝ u y (scalarSpatialDirection k) :=
    (hu.fderiv_right (by simp)).clm_apply contDiff_const
  have hdiv : scalarDivergenceOperator G u y = -∑ i, ∑ j,
      fderiv ℝ (fun z ↦ G i j z • fderiv ℝ u z (scalarSpatialDirection j)) y
        (scalarSpatialDirection i) := by
    rw [scalarDivergenceOperator, Pi.neg_apply, Finset.sum_apply]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [fderiv_sum fun j _ ↦ ((hG i j).smul (hdu j)).differentiable (by simp) y,
      _root_.sum_apply]
    rfl
  have hswap : ∑ i, ∑ j, fderiv ℝ (G i j) y (scalarSpatialDirection j) •
        fderiv ℝ u y (scalarSpatialDirection i) =
      ∑ i, ∑ j, fderiv ℝ (G i j) y (scalarSpatialDirection i) •
        fderiv ℝ u y (scalarSpatialDirection j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsym j i]
  have hhes : ∑ i, ∑ j, (fderiv ℝ (fun z ↦ fderiv ℝ (G i j) z (scalarSpatialDirection j)) y
      (scalarSpatialDirection i) / 2) • u y = (1 / 2 : ℝ) • (vanishCloseLowActualHessian G y • u y) := by
    simp only [← Finset.sum_smul, ← Finset.sum_div]
    rw [vanishCloseLowActualHessian, smul_smul]
    congr 1
    ring
  simp only [skew_direction_sum (hG _ _) hu, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hhes, hswap, add_sub_cancel_right, hdiv]
  simp only [← Finset.smul_sum]
  module

/-- The operator of a coefficient times two coordinates of the frequency. -/
private theorem op_direction_two (hK : IsCompact K) (hy₀ : y₀ ∉ K) {a : ℝ → Space → ℝ} {g : CT → ℝ}
    (ha : VanishCloseLowActualField K y₀ D a) (hg : ContDiff ℝ ∞ g)
    (hga : ∀ y : CT, g y = a y.1 (WithLp.toLp 2 y.2)) (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (i j : Fin 3) :
    (∃ M, VanishCloseLowActualSymbol K y₀ 2 M fun t y ξ ↦ (ξ i : ℂ) * ((ξ j : ℂ) * (a t y : ℂ))) ∧
    ∀ x, Op y₀ (fun t y ξ ↦ (ξ i : ℂ) * ((ξ j : ℂ) * (a t y : ℂ))) (𝓟 u) x =
      -(1 / 2) * 𝓟 (fun y ↦
        scalarSpatialDeriv i (scalarSkewDirection (scalarSpatialDirection j) g u) y +
          scalarSkewDirection (scalarSpatialDirection j) g (scalarSpatialDeriv i u) y) x := by
  obtain ⟨C, _, hC⟩ := exists_vanishCloseLowActualSymbol_coordinate K y₀ j
  obtain ⟨C', _, hC'⟩ := exists_vanishCloseLowActualSymbol_coordinate K y₀ i
  have hs := hC.mul (vanishCloseLowActualSymbol_coefficient ha)
  rw [add_zero] at hs
  have hs' := hC'.mul hs
  rw [show (1 : ℝ) + 1 = 2 by norm_num] at hs'
  refine ⟨⟨_, hs'⟩, fun x ↦ ?_⟩
  have h₁ := isTest_skew hg hu hc j
  have h₂ := isTest_direction h₁.1 h₁.2 i
  have h₃ := isTest_direction hu hc i
  have h₄ := isTest_skew hg h₃.1 h₃.2 j
  have h₅ : Op y₀ (fun t y ξ ↦ (ξ j : ℂ) * (a t y : ℂ))
      (fun x ↦ -Complex.I * 𝓟 (scalarSpatialDeriv i u) x) x =
        -Complex.I * Op y₀ (fun t y ξ ↦ (ξ j : ℂ) * (a t y : ℂ)) (𝓟 (scalarSpatialDeriv i u)) x :=
    vanishCloseLowActualOp_smul _ (fun _ ↦ -Complex.I) _ x
  rw [vanishCloseLowActualSymbolOp_coordinate hK hy₀ hs (by norm_num)
    (physicalCarrierAngularProfile_decay hu hc), op_direction hK hy₀ ha hg hga hu hc j,
    funext (coordinate_mul_profile hu hc i), h₅, op_direction hK hy₀ ha hg hga h₃.1 h₃.2 j,
    physicalCarrierAngularProfile_add h₂.1.continuous h₂.2 h₄.1.continuous h₄.2,
    mul_left_comm, coordinate_mul_profile h₁.1 h₁.2]
  linear_combination ((1 / 2) * (𝓟 (scalarSpatialDeriv i
    (scalarSkewDirection (scalarSpatialDirection j) g u)) x +
      𝓟 (scalarSkewDirection (scalarSpatialDirection j) g (scalarSpatialDeriv i u)) x)) *
        Complex.I_mul_I

private theorem field_entry {A : ℝ → Space → Mat} (hA : VanishCloseLowActualField K y₀ D A)
    (i j : Fin 3) : VanishCloseLowActualField K y₀ D fun t y ↦ A t y (EuclideanSpace.single j 1) i := by
  let L : Mat →L[ℝ] ℝ := (EuclideanSpace.proj i).comp
    (ContinuousLinearMap.apply ℝ Space (EuclideanSpace.single j (1 : ℝ)))
  refine field_component hA L (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M ↦ ?_)
  refine (PiLp.norm_apply_le (M (EuclideanSpace.single j 1)) i).trans ((M.le_opNorm _).trans ?_)
  rw [show ‖(EuclideanSpace.single j 1 : Space)‖ = 1 by simp, mul_one, one_mul]

private theorem square_eq_sum (A : ℝ → Space → Mat) : vanishCloseLowActualSquare A = fun t y ξ ↦
    (1 : ℂ) + ∑ i, ∑ j, (ξ i : ℂ) * ((ξ j : ℂ) * (A t y (EuclideanSpace.single j 1) i : ℂ)) := by
  funext t y ξ
  have hξ : ξ = ∑ j, ξ j • (EuclideanSpace.single j (1 : ℝ) : Space) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have h (i : Fin 3) : A t y ξ i = ∑ j, ξ j * A t y (EuclideanSpace.single j 1) i := by
    conv_lhs => rw [hξ, map_sum]
    change (EuclideanSpace.proj i : Space →L[ℝ] ℝ) (∑ j, A t y (ξ j • EuclideanSpace.single j 1)) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_smul]; rfl
  rw [vanishCloseLowActualSquare, PiLp.inner_apply, Complex.ofReal_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  change (((A t y ξ i) * ξ i : ℝ) : ℂ) = _
  rw [h, mul_comm, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Complex.ofReal_mul]

/-- Lemma 8.7: the operator of the square of the metric root is the divergence operator with a
multiplication. -/
theorem vanishCloseLowActualSymbolOp_square (hK : IsCompact K) (hy₀ : y₀ ∉ K) {A : ℝ → Space → Mat}
    (hA : VanishCloseLowActualField K y₀ D A) (hG : ∀ i j, ContDiff ℝ ∞ (G i j))
    (hGA : ∀ i j (y : CT), G i j y = A y.1 (WithLp.toLp 2 y.2) (EuclideanSpace.single j 1) i)
    (hsym : ∀ i j, G i j = G j i) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (x : FT) :
    Op y₀ (vanishCloseLowActualSquare A) (𝓟 u) x = 𝓟 u x + 𝓟 (fun y ↦
      scalarDivergenceOperator G u y - (1 / 4 : ℝ) • (vanishCloseLowActualHessian G y • u y)) x := by
  have hd := (physicalCarrierAngularProfile_decay hu hc).bounded
  have h₂ (i j : Fin 3) := op_direction_two hK hy₀ (field_entry hA i j) (hG i j) (hGA i j) hu hc i j
  have h₁ (i : Fin 3) := vanishCloseLowActualSymbolOp_sum hK hy₀ Finset.univ (fun j ↦ (h₂ i j).1)
    (by norm_num) hd
  have h₀ := vanishCloseLowActualSymbolOp_sum hK hy₀ Finset.univ (fun i ↦ (h₁ i x).1) (by norm_num) hd x
  obtain ⟨M, hM⟩ := h₀.1
  have h₃ : Op y₀ (vanishCloseLowActualSquare A) (𝓟 u) x = Op y₀ (fun _ _ _ ↦ (1 : ℂ)) (𝓟 u) x +
      Op y₀ (fun t y ξ ↦ ∑ i, ∑ j, (ξ i : ℂ) * ((ξ j : ℂ) *
        (A t y (EuclideanSpace.single j 1) i : ℂ))) (𝓟 u) x := by
    rw [square_eq_sum]
    exact vanishCloseLowActualOp_amp_add (vanishCloseLowActualSymbol_const K y₀ 1) hM hK hy₀
      (by norm_num) (by norm_num) hd x
  have hw (i : Fin 3) := profile_sum Finset.univ (fun j ↦ isTest_pair hG hu hc i j) x
  have hs := profile_sum Finset.univ (fun i ↦ (hw i).1) x
  have h₄ (i : Fin 3) : Op y₀ (fun t y ξ ↦ ∑ j, (ξ i : ℂ) * ((ξ j : ℂ) *
      (A t y (EuclideanSpace.single j 1) i : ℂ))) (𝓟 u) x = -(1 / 2) * 𝓟 (fun y ↦ ∑ j,
        (scalarSpatialDeriv i (scalarSkewDirection (scalarSpatialDirection j) (G i j) u) y +
          scalarSkewDirection (scalarSpatialDirection j) (G i j) (scalarSpatialDeriv i u) y)) x := by
    rw [(h₁ i x).2, (hw i).2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (h₂ i j).2 x
  rw [h₃, vanishCloseLowActualSymbolOp_multiplier y₀ (fun _ _ ↦ 1), one_mul, h₀.2,
    Finset.sum_congr rfl fun i _ ↦ h₄ i, ← Finset.mul_sum, ← hs.2,
    ← physicalCarrierAngularProfile_smul (fun _ ↦ -(1 / 2))]
  refine congrArg _ (profile_congr (fun y ↦ ?_) x)
  rw [sum_pair_eq hG hsym hu]
  simp only [Complex.real_smul]
  push_cast
  ring

end Metric

end NLW
