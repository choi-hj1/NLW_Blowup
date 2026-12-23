module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-! # A smooth weight on a shrinking cone -/

public section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E]

/-- A nonnegative space-time weight obtained by composing the smooth exponential
transition with the difference of the squared cone radius and the squared spatial norm. -/
@[expose] noncomputable def coneWeight (T t : ℝ) (x : E) : ℝ :=
  expNegInvGlue ((T - t) ^ 2 - ‖x‖ ^ 2)

/-- The cone weight is nonnegative at every point. -/
theorem coneWeight_nonneg (T t : ℝ) (x : E) : 0 ≤ coneWeight T t x :=
  expNegInvGlue.nonneg _

/-- Up to the cone vertex, the weight vanishes exactly on and outside the lateral boundary. -/
theorem coneWeight_eq_zero_iff {T t : ℝ} (ht : t ≤ T) (x : E) :
    coneWeight T t x = 0 ↔ T - t ≤ ‖x‖ := by
  rw [coneWeight, expNegInvGlue.zero_iff_nonpos, sub_nonpos]
  exact sq_le_sq₀ (sub_nonneg.mpr ht) (norm_nonneg x)

/-- Up to the cone vertex, the weight is strictly positive exactly in the open spatial ball. -/
theorem coneWeight_pos_iff {T t : ℝ} (ht : t ≤ T) (x : E) :
    0 < coneWeight T t x ↔ ‖x‖ < T - t := by
  rw [lt_iff_le_and_ne, and_iff_right (coneWeight_nonneg T t x), ne_comm, Ne,
    coneWeight_eq_zero_iff ht, not_le]

/-- The spatial topological support is contained in the closed cone slice. -/
theorem tsupport_coneWeight_subset {T t : ℝ} (ht : t ≤ T) :
    tsupport (coneWeight T t : E → ℝ) ⊆ closedBall (0 : E) (T - t) := by
  refine isClosed_closedBall.closure_subset_iff.mpr fun x hx => ?_
  rw [mem_closedBall_zero_iff]
  exact ((coneWeight_pos_iff ht x).mp
    (lt_of_le_of_ne (coneWeight_nonneg T t x) (Ne.symm hx))).le

private theorem hasDerivAt_expNegInvGlue (a : ℝ) :
    HasDerivAt expNegInvGlue (deriv expNegInvGlue a) a :=
  ((expNegInvGlue.contDiff (n := 1)).differentiable one_ne_zero a).hasDerivAt

private theorem deriv_expNegInvGlue_nonneg (a : ℝ) : 0 ≤ deriv expNegInvGlue a :=
  (hasDerivAt_expNegInvGlue a).nonneg_of_monotone expNegInvGlue.monotone

private theorem deriv_expNegInvGlue_eq_zero {a : ℝ} (ha : a ≤ 0) :
    deriv expNegInvGlue a = 0 := by
  have hmin : IsLocalMin expNegInvGlue a :=
    Eventually.of_forall fun b => expNegInvGlue.zero_of_nonpos ha ▸ expNegInvGlue.nonneg b
  exact hmin.deriv_eq_zero

/-- The time derivative of the cone weight with the spatial point fixed. -/
theorem hasDerivAt_coneWeight_time (T t : ℝ) (x : E) :
    HasDerivAt (fun s => coneWeight T s x)
      (deriv expNegInvGlue ((T - t) ^ 2 - ‖x‖ ^ 2) * (-2 * (T - t))) t := by
  have harg : HasDerivAt (fun s => (T - s) ^ 2 - ‖x‖ ^ 2) (-2 * (T - t)) t := by
    convert (((hasDerivAt_const t T).sub (hasDerivAt_id' t)).pow 2).sub_const
      (‖x‖ ^ 2) using 1
    simp only [Pi.sub_apply]
    ring
  exact (hasDerivAt_expNegInvGlue _).comp t harg

variable [InnerProductSpace ℝ E]

/-- The cone weight is jointly smooth in time and space, including at the cone boundary. -/
theorem contDiff_coneWeight (T : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × E => coneWeight T p.1 p.2) :=
  expNegInvGlue.contDiff.comp
    (((contDiff_const.sub contDiff_fst).pow 2).sub (contDiff_snd.norm_sq ℝ))

/-- The spatial derivative of the cone weight, represented by the inner product
with a vector proportional to the spatial point. -/
theorem hasFDerivAt_coneWeight_space (T t : ℝ) (x : E) :
    HasFDerivAt (coneWeight T t)
      (innerSL ℝ ((-2 * deriv expNegInvGlue ((T - t) ^ 2 - ‖x‖ ^ 2)) • x)) x := by
  have harg : HasFDerivAt (fun y : E => (T - t) ^ 2 - ‖y‖ ^ 2)
      (-((2 : ℝ) • innerSL ℝ x)) x := by
    have h := (hasFDerivAt_const ((T - t) ^ 2) x).sub
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    rw [zero_sub] at h
    convert h using 1
    rw [two_smul ℝ, two_nsmul]
  convert (hasDerivAt_expNegInvGlue _).comp_hasFDerivAt x harg using 1
  · rfl
  · rw [map_smul, neg_mul, neg_smul, smul_neg, smul_smul, mul_comm (2 : ℝ)]

/-- The cone weight decreases in time at least as fast as the magnitude of its
spatial gradient. The spatial derivative is written in operator norm, which equals
the norm of its representing gradient vector by `innerSL_apply_norm`. -/
theorem deriv_coneWeight_le_neg_norm_fderiv {T t : ℝ} (ht : t ≤ T) (x : E) :
    deriv (fun s => coneWeight T s x) t ≤ -‖fderiv ℝ (coneWeight T t) x‖ := by
  rw [(hasDerivAt_coneWeight_time T t x).deriv, (hasFDerivAt_coneWeight_space T t x).fderiv,
    innerSL_apply_norm, norm_smul, Real.norm_eq_abs]
  have ha := deriv_expNegInvGlue_nonneg ((T - t) ^ 2 - ‖x‖ ^ 2)
  rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by norm_num) ha)]
  by_cases hx : ‖x‖ ≤ T - t
  · calc
      _ = -(2 * deriv expNegInvGlue ((T - t) ^ 2 - ‖x‖ ^ 2) * (T - t)) := by ring
      _ ≤ -(2 * deriv expNegInvGlue ((T - t) ^ 2 - ‖x‖ ^ 2) * ‖x‖) :=
        neg_le_neg (mul_le_mul_of_nonneg_left hx (mul_nonneg (by norm_num) ha))
      _ = _ := by ring
  · have harg : (T - t) ^ 2 - ‖x‖ ^ 2 ≤ 0 :=
      sub_nonpos.mpr ((sq_le_sq₀ (sub_nonneg.mpr ht) (norm_nonneg x)).mpr (le_of_not_ge hx))
    rw [deriv_expNegInvGlue_eq_zero harg]
    simp only [mul_zero, zero_mul, neg_zero, le_refl]

variable [CompleteSpace E]

/-- The spatial gradient of the cone weight is a scalar multiple of the spatial point. -/
theorem hasGradientAt_coneWeight_space (T t : ℝ) (x : E) :
    HasGradientAt (coneWeight T t)
      ((-2 * deriv expNegInvGlue ((T - t) ^ 2 - ‖x‖ ^ 2)) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hasFDerivAt_coneWeight_space T t x

/-- Up to the cone vertex, the time derivative is bounded by the negative spatial gradient norm. -/
theorem deriv_coneWeight_le_neg_norm_gradient {T t : ℝ} (ht : t ≤ T) (x : E) :
    deriv (fun s => coneWeight T s x) t ≤ -‖gradient (coneWeight T t) x‖ := by
  rw [(hasGradientAt_coneWeight_space T t x).gradient,
    ← innerSL_apply_norm (𝕜 := ℝ), ← (hasFDerivAt_coneWeight_space T t x).fderiv]
  exact deriv_coneWeight_le_neg_norm_fderiv ht x

end NLW
