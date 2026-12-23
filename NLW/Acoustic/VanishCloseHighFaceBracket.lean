module

public import NLW.Acoustic.VanishCloseTransportCommutator
public import NLW.Scalar.ResolvedRay

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The bracket of a symbol with a test of the relative magnitude

Section 8.7, for (8.13) on the face `k = ∞`. At a fixed time the test is `κ(ξ) f(θ, y, a λ_b / (1 +
a λ_b), ξ / |ξ|)`, where `λ_b` is the root of the metric, `a` is the ratio of the scales and `κ`
cuts off at a very large frequency.

* `vanishCloseHighProduct`: the test at a fixed time.
* `highPoisson_highProduct`: the bracket of any symbol with the test, in terms of the first derivatives of
  the symbol and of the root of the metric. The dependence on the relative magnitude enters only by the
  bracket with the root.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayR" => ResolvedRayPhase Space
local notation "eb" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The test `κ(ξ) f(θ, y, a Λ / (1 + a Λ), ξ / |ξ|)` at a fixed time. -/
@[expose] def vanishCloseHighProduct (κ : Space → ℝ) (f : RayR → ℝ) (θ : TorusPhase) (a : ℝ)
    (Λ : Space × Space → ℝ) (w : Space × Space) : ℝ :=
  κ w.2 * f (θ, w.1, a * Λ w / (1 + a * Λ w), ‖w.2‖⁻¹ • w.2)

/-- The derivative of the direction `n` of a covector: `v ↦ (v - ⟨n, v⟩ n) / |ξ|`. -/
@[expose] def vanishCloseDirectionDeriv (ξ : Space) : Space →L[ℝ] Space :=
  ‖ξ‖⁻¹ • (ContinuousLinearMap.id ℝ Space -
    (innerSL ℝ (‖ξ‖⁻¹ • ξ)).smulRight (‖ξ‖⁻¹ • ξ))

theorem vanishCloseDirectionDeriv_apply (ξ v : Space) : vanishCloseDirectionDeriv ξ v =
    ‖ξ‖⁻¹ • (v - ⟪‖ξ‖⁻¹ • ξ, v⟫_ℝ • (‖ξ‖⁻¹ • ξ)) := rfl

/-- The direction of a nonzero covector has the derivative `vanishCloseDirectionDeriv`. -/
theorem hasFDerivAt_vanishClose_direction {ξ : Space} (hξ : ξ ≠ 0) :
    HasFDerivAt (fun x : Space ↦ ‖x‖⁻¹ • x) (vanishCloseDirectionDeriv ξ) ξ := by
  have hp : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hs := (hasStrictFDerivAt_norm_sq ξ).hasFDerivAt
  have h₁ : HasFDerivAt (fun x : Space ↦ ‖x‖) (‖ξ‖⁻¹ • innerSL ℝ ξ) ξ := by
    have h := hs.sqrt (pow_pos hp 2).ne'
    have he : (fun x : Space ↦ √(‖x‖ ^ 2)) = fun x ↦ ‖x‖ :=
      funext fun x ↦ Real.sqrt_sq (norm_nonneg x)
    rw [he, Real.sqrt_sq hp.le] at h
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    change 1 / (2 * ‖ξ‖) * (2 • ⟪ξ, v⟫_ℝ) = ‖ξ‖⁻¹ * ⟪ξ, v⟫_ℝ
    rw [nsmul_eq_mul]
    push_cast
    field_simp
  have h₂ := ((hasDerivAt_inv hp.ne').comp_hasFDerivAt ξ h₁).smul (hasFDerivAt_id ξ)
  refine h₂.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [vanishCloseDirectionDeriv_apply]
  change ‖ξ‖⁻¹ • v + (-(‖ξ‖ ^ 2)⁻¹ * (‖ξ‖⁻¹ * ⟪ξ, v⟫_ℝ)) • ξ = _
  rw [real_inner_smul_left, smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp

/-- The Hamilton bracket of two real symbols at a fixed time, in coordinates. -/
@[expose] def vanishCloseHighPoisson (H F : Space × Space → ℝ) (w : Space × Space) : ℝ :=
  ∑ i : Fin 3, (fderiv ℝ H w (0, eb i) * fderiv ℝ F w (eb i, 0) -
    fderiv ℝ H w (eb i, 0) * fderiv ℝ F w (0, eb i))

/-- The bracket used in the finite-scale balances is the real one. -/
theorem vanishCloseTransportBracket_eq {H f : ℝ × Space × Space → ℝ} {p : ℝ × Space × Space}
    (hH : DifferentiableAt ℝ (fun w ↦ H (p.1, w)) p.2)
    (hf : DifferentiableAt ℝ (fun w ↦ f (p.1, w)) p.2) :
    vanishCloseTransportBracket H f p =
      ((vanishCloseHighPoisson (fun w ↦ H (p.1, w)) (fun w ↦ f (p.1, w)) p.2 : ℝ) : ℂ) := by
  have h {g : Space × Space → ℝ} (hg : DifferentiableAt ℝ g p.2) (v : Space × Space) :
      fderiv ℝ (fun w ↦ (g w : ℂ)) p.2 v = ((fderiv ℝ g p.2 v : ℝ) : ℂ) := by
    have h := (Complex.ofRealCLM.hasFDerivAt.comp p.2 hg.hasFDerivAt).fderiv
    have h' : fderiv ℝ (fun w ↦ (g w : ℂ)) p.2 = Complex.ofRealCLM.comp (fderiv ℝ g p.2) := h
    rw [h']
    rfl
  unfold vanishCloseTransportBracket highSignedHamilton vanishCloseHighPoisson
  simp only [h hH, h hf]
  push_cast
  rfl

/-- The gradient of a symbol in the covector, in coordinates. -/
@[expose] def vanishCloseFiberVector (D : Space × Space →L[ℝ] ℝ) : Space :=
  ∑ i : Fin 3, D (0, eb i) • eb i

/-- The gradient of a symbol in the position, in coordinates. -/
@[expose] def vanishCloseBaseVector (D : Space × Space →L[ℝ] ℝ) : Space :=
  ∑ i : Fin 3, D (eb i, 0) • eb i

/-- Section 8.7, for (8.13) on the face `k = ∞`: the bracket of a symbol with the test. The first
term is the derivative of `f` along the Hamilton field of the symbol, in which the relative
magnitude moves only by the bracket with the root `Λ` of the metric; the second one is the cutoff in
the frequency. -/
theorem highPoisson_highProduct {κ : Space → ℝ} {f : RayR → ℝ} {θ : TorusPhase} {a : ℝ}
    {Λ H : Space × Space → ℝ} {w : Space × Space} (hκ : DifferentiableAt ℝ κ w.2)
    (hf : Differentiable ℝ f) (hΛ : DifferentiableAt ℝ Λ w) (hw : w.2 ≠ 0)
    (ha : 0 ≤ a) (hΛ₀ : 0 < Λ w) :
    let q : RayR := (θ, w.1, a * Λ w / (1 + a * Λ w), ‖w.2‖⁻¹ • w.2)
    DifferentiableAt ℝ (vanishCloseHighProduct κ f θ a Λ) w ∧
    vanishCloseHighPoisson H (vanishCloseHighProduct κ f θ a Λ) w =
      κ w.2 * fderiv ℝ f q (0, vanishCloseFiberVector (fderiv ℝ H w),
        a / (1 + a * Λ w) ^ 2 * vanishCloseHighPoisson H Λ w,
        -vanishCloseDirectionDeriv w.2 (vanishCloseBaseVector (fderiv ℝ H w))) -
      f q * fderiv ℝ κ w.2 (vanishCloseBaseVector (fderiv ℝ H w)) := by
  intro q
  have hd : 0 < 1 + a * Λ w := by positivity
  let E := Space × Space
  have hR : HasFDerivAt (fun w : E ↦ a * Λ w / (1 + a * Λ w))
      ((a / (1 + a * Λ w) ^ 2) • fderiv ℝ Λ w) w := by
    have h₁ := hΛ.hasFDerivAt.const_mul a
    have h₂ : HasDerivAt (fun s : ℝ ↦ s / (1 + s)) (1 / (1 + a * Λ w) ^ 2) (a * Λ w) := by
      have h := (hasDerivAt_id (a * Λ w)).div ((hasDerivAt_id (a * Λ w)).const_add 1) hd.ne'
      refine h.congr_deriv ?_
      simp only [id_eq]
      congr 1
      ring
    refine (h₂.comp_hasFDerivAt w h₁).congr_fderiv ?_
    rw [smul_smul]
    congr 1
    ring
  have hq : HasFDerivAt (fun w : E ↦ (θ, w.1, a * Λ w / (1 + a * Λ w), ‖w.2‖⁻¹ • w.2))
      ((0 : E →L[ℝ] TorusPhase).prod ((ContinuousLinearMap.fst ℝ Space Space).prod
        (((a / (1 + a * Λ w) ^ 2) • fderiv ℝ Λ w).prod
          ((vanishCloseDirectionDeriv w.2).comp (ContinuousLinearMap.snd ℝ Space Space))))) w :=
    (hasFDerivAt_const θ w).prodMk (hasFDerivAt_fst.prodMk
      (hR.prodMk ((hasFDerivAt_vanishClose_direction hw).comp w hasFDerivAt_snd)))
  have hκ' : HasFDerivAt (fun w : E ↦ κ w.2)
      ((fderiv ℝ κ w.2).comp (ContinuousLinearMap.snd ℝ Space Space)) w :=
    hκ.hasFDerivAt.comp w hasFDerivAt_snd
  have hF := hκ'.mul ((hf q).hasFDerivAt.comp w hq)
  refine ⟨hF.differentiableAt, ?_⟩
  let r := a / (1 + a * Λ w) ^ 2
  have hv (v : E) : fderiv ℝ (vanishCloseHighProduct κ f θ a Λ) w v =
      κ w.2 * fderiv ℝ f q (0, v.1, r * fderiv ℝ Λ w v, vanishCloseDirectionDeriv w.2 v.2) +
        f q * fderiv ℝ κ w.2 v.2 := by
    rw [show fderiv ℝ (vanishCloseHighProduct κ f θ a Λ) w = _ from hF.fderiv]
    rfl
  let D := fderiv ℝ f q
  let hx (i : Fin 3) := fderiv ℝ H w (0, eb i)
  let hy (i : Fin 3) := fderiv ℝ H w (eb i, 0)
  let N := vanishCloseDirectionDeriv w.2
  have hsum : (∑ i : Fin 3, (hx i • ((0 : TorusPhase), eb i, r * fderiv ℝ Λ w (eb i, 0), (0 : Space)) -
      hy i • ((0 : TorusPhase), (0 : Space), r * fderiv ℝ Λ w (0, eb i), N (eb i)))) =
      ((0 : TorusPhase), vanishCloseFiberVector (fderiv ℝ H w),
        r * vanishCloseHighPoisson H Λ w, -N (vanishCloseBaseVector (fderiv ℝ H w))) := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp only [Prod.fst_sum, Prod.fst_sub, Prod.smul_fst, smul_zero, sub_zero,
        Finset.sum_const_zero]
    · simp only [Prod.fst_sum, Prod.snd_sum, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
        Prod.smul_snd, smul_zero, sub_zero]
      rfl
    · simp only [Prod.fst_sum, Prod.snd_sum, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
      rw [vanishCloseHighPoisson, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    · simp only [Prod.snd_sum, Prod.snd_sub, Prod.smul_snd, smul_zero, zero_sub]
      rw [vanishCloseBaseVector, map_sum, Finset.sum_neg_distrib]
      simp only [map_smul]
      rfl
  have hsumD := congrArg D hsum
  rw [map_sum] at hsumD
  simp only [map_sub, map_smul, smul_eq_mul] at hsumD
  have hκs : fderiv ℝ κ w.2 (vanishCloseBaseVector (fderiv ℝ H w)) =
      ∑ i : Fin 3, hy i * fderiv ℝ κ w.2 (eb i) := by
    rw [vanishCloseBaseVector, map_sum]
    simp only [map_smul, smul_eq_mul]
    rfl
  change (∑ i : Fin 3, (hx i * fderiv ℝ (vanishCloseHighProduct κ f θ a Λ) w (eb i, 0) -
    hy i * fderiv ℝ (vanishCloseHighProduct κ f θ a Λ) w (0, eb i))) = κ w.2 * D _ - f q * _
  rw [← hsumD, hκs, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hv, hv]
  simp only [map_zero]
  ring

end NLW
