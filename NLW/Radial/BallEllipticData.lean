module

public import NLW.Radial.BallEllipticOperator
public import NLW.Radial.BallEllipticFamily

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficients of the operator on the ball in a boosted chart

Section 5.1, (5.1), and Section 5.5 (the elliptic part of (5.44)). The operator `L_b` is written in
the constant frame of a boosted chart. The second-order spatial coefficients are `δ_ij + x_i x_j - q
V_i V_j`, the mixed coefficients are multiples of the velocity field and the pure time coefficient
is a multiple of `1 - v²`. The theorem `ballOperatorData_principal_sub_lower` is the identity
between these data and `ballChartOperator` for arbitrary smooth fields.
-/

public section

open Filter Set
open scoped ContDiff RealInnerProductSpace

namespace NLW

/-- The coefficients of `L_b` in the constant frame of the chart with center `y`. The
sign of the drift, the mixed and the time coefficients is that of the right side
of the elliptic equation. -/
@[expose] noncomputable def ballOperatorData (α : ℝ) (v : ℝ → ℝ) (y : Space) : BallChartData where
  second i x := (if i.1 = i.2 then 1 else 0) + ⟪x, ballFrame i.1⟫ * ⟪x, ballFrame i.2⟫ -
    ballRatio α v (acousticChartRadius y x) *
      (⟪acousticChartVelocity v y x, ballFrame i.1⟫ * ⟪acousticChartVelocity v y x, ballFrame i.2⟫)
  first k x := -(3 * ⟪x, ballFrame k⟫) +
    (ballRatio α v (acousticChartRadius y x) *
      ⟪fderiv ℝ (acousticChartVelocity v y) x (acousticChartVelocity v y x), ballFrame k⟫ +
    ballRatioSlope α v (acousticChartRadius y x) * ⟪acousticChartVelocity v y x, ballFrame k⟫)
  mixed k x := 2 * (1 + 2 * α) * ⟪acousticChartVelocity v y x, ballFrame k⟫
  time x := (1 + 2 * α) * (1 - v (acousticChartRadius y x) ^ 2)

/-- The operator `L_b` in the chart with center `y`, applied to a field `G₀` with
time derivatives `G₁` and `G₂` of order one and two. -/
@[expose] noncomputable def ballChartOperator (α : ℝ) (v : ℝ → ℝ) (y : Space)
    (G₀ G₁ G₂ : Space → ℝ) (x : Space) : ℝ :=
  ballSpatialOperator α v y G₀ x - 2 * (1 + 2 * α) * ballVelocityDerivative v y G₁ x -
    (1 + 2 * α) * (1 - v (acousticChartRadius y x) ^ 2) * G₂ x

theorem ballFrame_expansion (u : Space) : u = ∑ k, ⟪u, ballFrame k⟫ • ballFrame k := by
  have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr u
  simpa [ballFrame, PiLp.inner_apply] using this.symm

private theorem linear_expansion (L : Space →L[ℝ] ℝ) (u : Space) :
    L u = ∑ k, ⟪u, ballFrame k⟫ * L (ballFrame k) := by
  conv_lhs => rw [ballFrame_expansion u, map_sum]
  simp only [map_smul, smul_eq_mul]

private theorem bilinear_expansion (b : Space →L[ℝ] Space →L[ℝ] ℝ) (u : Space) :
    b u u = ∑ i : Fin 3 × Fin 3, ⟪u, ballFrame i.1⟫ * ⟪u, ballFrame i.2⟫ *
      b (ballFrame i.1) (ballFrame i.2) := by
  rw [Fintype.sum_prod_type]
  conv_lhs => rw [ballFrame_expansion u]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- The square of the velocity derivative. -/
theorem ballVelocityDerivative_twice {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (y : Space) {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) (x : Space) :
    ballVelocityDerivative v y (ballVelocityDerivative v y g) x =
      fderiv ℝ (fderiv ℝ g) x (acousticChartVelocity v y x) (acousticChartVelocity v y x) +
        fderiv ℝ g x (fderiv ℝ (acousticChartVelocity v y) x (acousticChartVelocity v y x)) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have hV := (contDiff_acousticChartVelocity hv ho y).differentiable (by simp) x
  change fderiv ℝ (fun z => fderiv ℝ g z (acousticChartVelocity v y z)) x _ = _
  rw [fderiv_clm_apply hd hV]
  simp [add_comm]

/-- The spatial part of `L_b` in the constant frame. -/
theorem ballSpatialOperator_eq_data {α : ℝ} {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v)
    (ho : Function.Odd v) (y : Space) {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) (x : Space) :
    ballSpatialOperator α v y g x =
      ∑ i, (ballOperatorData α v y).second i x *
        fderiv ℝ (fderiv ℝ g) x (ballFrame i.1) (ballFrame i.2) -
      ∑ k, (ballOperatorData α v y).first k x * fderiv ℝ g x (ballFrame k) := by
  rw [ballSpatialOperator, ballVelocityDerivative_twice hv ho y hg, ballLaplacian,
    ballVelocityDerivative, bilinear_expansion _ x, bilinear_expansion _ (acousticChartVelocity v y x),
    linear_expansion _ x, linear_expansion _ (acousticChartVelocity v y x),
    linear_expansion _ (fderiv ℝ (acousticChartVelocity v y) x (acousticChartVelocity v y x))]
  have hdiag : ∑ i, fderiv ℝ (fderiv ℝ g) x (ballFrame i) (ballFrame i) =
      ∑ i : Fin 3 × Fin 3, (if i.1 = i.2 then 1 else 0) *
        fderiv ℝ (fderiv ℝ g) x (ballFrame i.1) (ballFrame i.2) := by
    simp [Fintype.sum_prod_type]
  rw [hdiag]
  simp only [ballOperatorData, add_mul, sub_mul, neg_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
  ring

private theorem fderiv_coe {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) (p : Space) :
    ballChartDerivative p (fun x => (g x : ℂ)) = fun x => ((fderiv ℝ g x p : ℝ) : ℂ) := by
  funext x
  change fderiv ℝ (Complex.ofRealCLM ∘ g) x p = _
  rw [fderiv_comp x Complex.ofRealCLM.differentiableAt (hg.differentiable (by simp) x)]
  simp

private theorem fderiv_fderiv_coe {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) (p q : Space) :
    ballChartDerivative p (ballChartDerivative q (fun x => (g x : ℂ))) =
      fun x => ((fderiv ℝ (fderiv ℝ g) x p q : ℝ) : ℂ) := by
  have hq : ContDiff ℝ ∞ fun x => fderiv ℝ g x q :=
    (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  rw [fderiv_coe hg, fderiv_coe hq]
  funext x
  rw [fderiv_clm_apply ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
    (differentiableAt_const q)]
  simp

/-- For arbitrary smooth fields, the principal part minus the lower terms of the data
is the complexification of `ballChartOperator`. No equation is assumed. -/
theorem ballOperatorData_principal_sub_lower {α : ℝ} {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v)
    (ho : Function.Odd v) (y : Space) {G : ℕ → Space → ℝ} (hG : ∀ n, ContDiff ℝ ∞ (G n)) (n : ℕ) :
    (ballOperatorData α v y).principal (fun x => (G n x : ℂ)) -
        (ballOperatorData α v y).lower (fun n x => (G n x : ℂ)) n =
      fun x => (ballChartOperator α v y (G n) (G (n + 1)) (G (n + 2)) x : ℂ) := by
  rw [sub_eq_iff_eq_add]
  funext x
  have h₂ : ∑ i, (ballOperatorData α v y).second i x *
        fderiv ℝ (fderiv ℝ (G n)) x (ballFrame i.1) (ballFrame i.2) =
      ballChartOperator α v y (G n) (G (n + 1)) (G (n + 2)) x +
        (∑ k, (ballOperatorData α v y).first k x * fderiv ℝ (G n) x (ballFrame k) +
        ∑ k, (ballOperatorData α v y).mixed k x * fderiv ℝ (G (n + 1)) x (ballFrame k) +
        (ballOperatorData α v y).time x * G (n + 2) x) := by
    rw [ballChartOperator, ballSpatialOperator_eq_data hv ho y (hG n), ballVelocityDerivative,
      linear_expansion _ (acousticChartVelocity v y x)]
    simp only [ballOperatorData, mul_assoc, ← Finset.mul_sum]
    ring
  simp only [BallChartData.principal, BallChartData.lower, ballChartPrincipal, Pi.add_apply,
    Finset.sum_apply, Pi.mul_apply, fderiv_fderiv_coe (hG n)]
  simp only [fderiv_coe (hG n), fderiv_coe (hG (n + 1))]
  exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) h₂

/-- Corollary of `ballOperatorData_principal_sub_lower`, kept for the call site: if the
equations `L_b G n = H n` hold, substitute them and move the lower terms to the right. -/
theorem ballOperatorData_equation {α : ℝ} {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v)
    (ho : Function.Odd v) (y : Space) {G H : ℕ → Space → ℝ} (hG : ∀ n, ContDiff ℝ ∞ (G n))
    (heq : ∀ n x, ballChartOperator α v y (G n) (G (n + 1)) (G (n + 2)) x = H n x) (n : ℕ) :
    (ballOperatorData α v y).principal (fun x => (G n x : ℂ)) =
      (fun x => (H n x : ℂ)) + (ballOperatorData α v y).lower (fun n x => (G n x : ℂ)) n := by
  rw [← sub_eq_iff_eq_add, ballOperatorData_principal_sub_lower hv ho y hG n]
  funext x
  rw [heq n x]

end NLW
