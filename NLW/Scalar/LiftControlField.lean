module

public import NLW.Scalar.LiftedStationary
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Analysis.Normed.Group.Continuity

/-! # Ambient affine fields on the sign lift

The two graphs have height `±g (k x)`. Clamping the normalized height gives
a bounded factor that recovers the sign on the separated graphs. On the joined
side the first derivative of the height profile makes the new component vanish.
-/

public section

open scoped ContDiff Topology

namespace NLW

/-- A smooth height for separating the two copies, given by `exp (-1 / t)` at positive `t`. -/
@[expose] noncomputable def signLiftHeight : ℝ → ℝ := expNegInvGlue

/-- The canonical lift height is smooth on the whole real line. -/
theorem contDiff_signLiftHeight : ContDiff ℝ ∞ signLiftHeight :=
  expNegInvGlue.contDiff

/-- The canonical height is positive on the separated side. -/
theorem signLiftHeight_pos {t : ℝ} (ht : 0 < t) : 0 < signLiftHeight t :=
  expNegInvGlue.pos_of_pos ht

/-- The canonical height is zero on the joined side. -/
theorem signLiftHeight_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : signLiftHeight t = 0 :=
  expNegInvGlue.zero_of_nonpos ht

/-- Every derivative of the canonical height vanishes on the joined half-line,
including at the threshold. -/
theorem iteratedDeriv_signLiftHeight_eq_zero_of_nonpos (m : ℕ) {t : ℝ} (ht : t ≤ 0) :
    iteratedDeriv m signLiftHeight t = 0 := by
  induction m generalizing t with
  | zero =>
      rw [iteratedDeriv_zero]
      exact signLiftHeight_eq_zero_of_nonpos ht
  | succ m ih =>
      rw [iteratedDeriv_succ]
      exact deriv_eq_zero_of_nonpos ht
        (contDiff_signLiftHeight.differentiable_iteratedDeriv m (by simp) t)
        (fun u hu ↦ ih hu)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Append a velocity in the height coordinate by multiplying the magnitude
velocity by `g'` and by the normalized height clamped to `[-1, 1]`.
The original velocity and rate are retained. -/
noncomputable def liftControlField (k : E → ℝ) (g : ℝ → ℝ)
    (A : E → ℝ →ᵃ[ℝ] (E × ℝ)) (y : E × ℝ) : ℝ →ᵃ[ℝ] ((E × ℝ) × ℝ) :=
  let c := min 1 (max (-1) (y.2 / g (k y.1))) * deriv g (k y.1)
  let fst := LinearMap.fst ℝ E ℝ
  let vertical := c • ((fderiv ℝ k y.1).toLinearMap.comp fst)
  (((fst.prod vertical).prod (LinearMap.snd ℝ E ℝ)).toAffineMap).comp (A y.1)

/-- The ambient affine map evaluated at a control has the clamped height velocity. -/
theorem liftControlField_apply (k : E → ℝ) (g : ℝ → ℝ)
    (A : E → ℝ →ᵃ[ℝ] (E × ℝ)) (y : E × ℝ) (v : ℝ) :
    liftControlField k g A y v =
      (((A y.1 v).1, min 1 (max (-1) (y.2 / g (k y.1))) * deriv g (k y.1) *
        fderiv ℝ k y.1 (A y.1 v).1), (A y.1 v).2) := by
  unfold liftControlField
  rfl

private theorem abs_clamped_le_one (r : ℝ) : |min 1 (max (-1) r)| ≤ 1 :=
  abs_le.2 ⟨le_min (neg_le_self zero_le_one) (le_max_left _ _), min_le_left _ _⟩

omit [NormedSpace ℝ E] in
private theorem continuous_clamped_height_derivative {k : E → ℝ} {g : ℝ → ℝ}
    (hk : Continuous k) (hg : ContDiff ℝ 1 g)
    (hzero : ∀ t ≤ 0, g t = 0) (hpos : ∀ t > 0, 0 < g t) :
    Continuous (fun y : E × ℝ ↦ min 1 (max (-1) (y.2 / g (k y.1))) * deriv g (k y.1)) := by
  let H (y : E × ℝ) := deriv g (k y.1)
  have hH : Continuous H := hg.continuous_deriv_one.comp (hk.comp continuous_fst)
  apply continuous_iff_continuousAt.2
  intro y
  by_cases hy : 0 < k y.1
  · have hdiv : ContinuousAt (fun p : E × ℝ ↦ p.2 / g (k p.1)) y :=
      continuous_snd.continuousAt.div
        (hg.continuous.comp (hk.comp continuous_fst)).continuousAt (hpos _ hy).ne'
    exact (continuousAt_const.min (continuousAt_const.max hdiv)).mul hH.continuousAt
  · have hHy : H y = 0 :=
      deriv_eq_zero_of_nonpos (le_of_not_gt hy) (hg.differentiable one_ne_zero _) hzero
    change Filter.Tendsto (fun p : E × ℝ ↦ min 1 (max (-1) (p.2 / g (k p.1))) * H p)
      (𝓝 y) (𝓝 (min 1 (max (-1) (y.2 / g (k y.1))) * H y))
    rw [hHy, mul_zero]
    have hlim : Filter.Tendsto (fun p ↦ ‖H p‖) (𝓝 y) (𝓝 0) := by
      have ht : ContinuousAt (fun p ↦ ‖H p‖) y := hH.norm.continuousAt
      simpa only [hHy, norm_zero] using ht.tendsto
    refine squeeze_zero_norm (fun p ↦ ?_) hlim
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (H p)]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_clamped_le_one _)

/-- The ambient velocity–rate pair is jointly continuous in state and control.
At a joined point, the norm of the clamped height factor times `g'` is
squeezed by the norm of `g'` alone. -/
theorem continuous_liftControlField {k : E → ℝ} {g : ℝ → ℝ}
    {A : E → ℝ →ᵃ[ℝ] (E × ℝ)} (hk : ContDiff ℝ 1 k) (hg : ContDiff ℝ 1 g)
    (hzero : ∀ t ≤ 0, g t = 0) (hpos : ∀ t > 0, 0 < g t)
    (hA : Continuous (fun p : E × ℝ ↦ A p.1 p.2)) :
    Continuous (fun p : (E × ℝ) × ℝ ↦ liftControlField k g A p.1 p.2) := by
  have hbase : Continuous (fun p : (E × ℝ) × ℝ ↦ A p.1.1 p.2) :=
    hA.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hD : Continuous (fun p : (E × ℝ) × ℝ ↦ fderiv ℝ k p.1.1 (A p.1.1 p.2).1) :=
    ((hk.continuous_fderiv one_ne_zero).comp (continuous_fst.comp continuous_fst)).clm_apply
      hbase.fst
  have hc := (continuous_clamped_height_derivative hk.continuous hg hzero hpos).comp
    (continuous_fst : Continuous (Prod.fst : (E × ℝ) × ℝ → E × ℝ))
  simpa only [liftControlField_apply, Pi.mul_apply, Function.comp_apply] using
    (hbase.fst.prodMk (hc.mul hD)).prodMk hbase.snd

/-- On either graph, the lifted velocity is exactly the pushforward by the
graph differential, and the rate is exactly the original rate. -/
theorem liftControlField_signLift_apply {k : E → ℝ} {g : ℝ → ℝ}
    (A : E → ℝ →ᵃ[ℝ] (E × ℝ)) (s : Bool) (x : E) (v : ℝ)
    (hk : DifferentiableAt ℝ k x) (hg : DifferentiableAt ℝ g (k x))
    (hzero : ∀ t ≤ 0, g t = 0) (hpos : ∀ t > 0, 0 < g t) :
    liftControlField k g A (signLift id k g (if s then 1 else -1) x) v =
      (fderiv ℝ (signLift id k g (if s then 1 else -1)) x (A x v).1, (A x v).2) := by
  let σ : ℝ := if s then 1 else -1
  rw [liftControlField_apply, fderiv_signLift_apply σ differentiableAt_id hk hg, fderiv_id]
  change (((A x v).1, min 1 (max (-1) (σ * g (k x) / g (k x))) * deriv g (k x) *
    fderiv ℝ k x (A x v).1), (A x v).2) =
      (((A x v).1, σ * (deriv g (k x) * fderiv ℝ k x (A x v).1)), (A x v).2)
  by_cases hx : 0 < k x
  · have hσ : min 1 (max (-1) σ) = σ := by
      cases s
      · exact (congrArg (min 1) (max_self (-1 : ℝ))).trans
          (min_eq_right (neg_le_self zero_le_one))
      · exact (congrArg (min 1) (max_eq_right (neg_le_self (zero_le_one : (0 : ℝ) ≤ 1)))).trans
          (min_self 1)
    rw [mul_div_cancel_right₀ _ (hpos _ hx).ne', hσ, mul_assoc]
  · rw [deriv_eq_zero_of_nonpos (le_of_not_gt hx) hg hzero, mul_zero, zero_mul, mul_zero]

open MeasureTheory in
/-- An almost-everywhere identification of the original velocity–rate pair
gives the graph compatibility required by the lifted stationary pairing. -/
theorem ae_liftControlField_signLift_apply [MeasurableSpace E]
    {μ : Bool → Measure E} {k : E → ℝ} {g : ℝ → ℝ}
    {A : E → ℝ →ᵃ[ℝ] (E × ℝ)} {Z : Bool → E → E} {q v : Bool → E → ℝ}
    (hk : ContDiff ℝ 1 k) (hg : ContDiff ℝ 1 g)
    (hzero : ∀ t ≤ 0, g t = 0) (hpos : ∀ t > 0, 0 < g t)
    (hA : ∀ s : Bool, ∀ᵐ x ∂μ s, A x (v s x) = (Z s x, q s x)) :
    ∀ s : Bool, ∀ᵐ x ∂μ s,
      liftControlField k g A (signLift id k g (if s then 1 else -1) x) (v s x) =
        (fderiv ℝ (signLift id k g (if s then 1 else -1)) x (Z s x), q s x) := by
  intro s
  refine (hA s).mono fun x hx ↦ ?_
  rw [liftControlField_signLift_apply A s x (v s x) (hk.differentiable one_ne_zero x)
    (hg.differentiable one_ne_zero (k x)) hzero hpos, hx]

end NLW
