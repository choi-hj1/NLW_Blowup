module

public import NLW.Radial.JoinedHighOrderCloseModel
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted `L²` seminorms on the outer calculus

Section 5.5. The seminorms in the commuted estimates are the `L²` norms for a measure with weight on
a compact set. The coefficient bounds for these seminorms follow from pointwise bounds on the
support of the measure. In particular the bound of `(θ')²` by `θ` used after (5.46) follows from
nonnegativity of the cutoff and a bound of its second derivative.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

section Seminorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] {μ : Measure E}

/-- The class in `L²` of a smooth function. -/
@[expose] noncomputable def joinedSmoothToLp
    (hμ : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 μ) :
    joinedSmoothAlgebra E →ₗ[ℝ] Lp ℝ 2 μ where
  toFun f := (hμ f).toLp (f : E → ℝ)
  map_add' f g := MemLp.toLp_add (hμ f) (hμ g)
  map_smul' c f := MemLp.toLp_const_smul c (hμ f)

/-- The `L²` seminorm of a measure for which smooth functions are square
integrable. The weight is part of the measure. -/
@[expose] noncomputable def joinedWeightedSeminorm
    (hμ : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 μ) :
    Seminorm ℝ (joinedSmoothAlgebra E) :=
  (normSeminorm ℝ (Lp ℝ 2 μ)).comp (joinedSmoothToLp hμ)

variable (hμ : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 μ)

theorem joinedWeightedSeminorm_apply (f : joinedSmoothAlgebra E) :
    joinedWeightedSeminorm hμ f = ‖(hμ f).toLp (f : E → ℝ)‖ := by
  rfl

/-- A pointwise comparison on the support gives a comparison of seminorms. -/
theorem joinedWeightedSeminorm_le {c : ℝ} (f g : joinedSmoothAlgebra E)
    (h : ∀ᵐ z ∂μ, |(f : E → ℝ) z| ≤ c * |(g : E → ℝ) z|) :
    joinedWeightedSeminorm hμ f ≤ c * joinedWeightedSeminorm hμ g := by
  rw [joinedWeightedSeminorm_apply, joinedWeightedSeminorm_apply]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [h, (hμ f).coeFn_toLp, (hμ g).coeFn_toLp] with z hz hf hg
  rwa [hf, hg, Real.norm_eq_abs, Real.norm_eq_abs]

/-- The coefficient bounds of `JoinedOuterCalculus.Bounds` from pointwise
bounds on the support of the measure. -/
theorem joinedWeightedSeminorm_mul_le {c : ℝ} (g v : joinedSmoothAlgebra E)
    (h : ∀ᵐ z ∂μ, |(g : E → ℝ) z| ≤ c) :
    joinedWeightedSeminorm hμ (g * v) ≤ c * joinedWeightedSeminorm hμ v := by
  refine joinedWeightedSeminorm_le hμ _ _ (h.mono fun z hz => ?_)
  change |(g : E → ℝ) z * (v : E → ℝ) z| ≤ _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)

/-- The division by the principal coefficient in `RegionBounds.inv`. -/
theorem joinedWeightedSeminorm_le_mul {c : ℝ} (hc : 0 < c) (g v : joinedSmoothAlgebra E)
    (h : ∀ᵐ z ∂μ, c ≤ |(g : E → ℝ) z|) :
    joinedWeightedSeminorm hμ v ≤ c⁻¹ * joinedWeightedSeminorm hμ (g * v) := by
  refine joinedWeightedSeminorm_le hμ _ _ (h.mono fun z hz => ?_)
  change _ ≤ c⁻¹ * |(g : E → ℝ) z * (v : E → ℝ) z|
  rw [abs_mul, ← mul_assoc]
  refine le_mul_of_one_le_left (abs_nonneg _) ?_
  calc
    (1 : ℝ) = c⁻¹ * c := (inv_mul_cancel₀ hc.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hz (inv_nonneg.2 hc.le)

/-- Smooth functions are square integrable for a finite measure carried by a
compact set, such as the weighted measure on the outer interval, a period cell
and the sphere. -/
theorem joinedSmoothAlgebra_memLp [BorelSpace E] [SecondCountableTopology E] [IsFiniteMeasure μ]
    {K : Set E} (hK : IsCompact K) (hμK : ∀ᵐ z ∂μ, z ∈ K) (f : joinedSmoothAlgebra E) :
    MemLp (f : E → ℝ) 2 μ := by
  have hf := (joinedSmoothAlgebra_contDiff f).continuous
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C (hμK.mono fun z hz => hC z hz)

end Seminorm

/-- Section 5.5, after (5.46): for a nonnegative function with second derivative bounded by `M`, the
square of the first derivative is bounded by the function. -/
theorem sq_deriv_le_of_nonneg {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg₀ : ∀ x, 0 ≤ g x) {M : ℝ}
    (hM : 0 < M) (hb : ∀ x, |deriv (deriv g) x| ≤ M) (x : ℝ) :
    deriv g x ^ 2 ≤ 4 * M * g x := by
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  have hd₂ : Differentiable ℝ (deriv g) :=
    ((contDiff_infty_iff_deriv.1 hg).2).differentiable (by simp)
  set c := deriv g x with hc
  set y := x - c / (2 * M) with hy
  have h₁ (t : ℝ) (ht : t ∈ uIcc x y) : |deriv g t - c| ≤ M * |y - x| := by
    have h₂ := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := deriv g) (s := univ)
      (x := x) (y := t) (C := M) (fun z _ => hd₂ z) (fun z _ => hb z) convex_univ
      (mem_univ _) (mem_univ _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h₂
    refine h₂.trans (mul_le_mul_of_nonneg_left ?_ hM.le)
    simpa only [abs_sub_comm] using abs_sub_left_of_mem_uIcc ht
  have h₂ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun t => g t - c * t) (f' := fun t => deriv g t - c) (s := uIcc x y)
    (x := x) (y := y) (C := M * |y - x|)
    (fun t _ => by
      have h₃ : HasDerivAt (fun t => g t - c * t) (deriv g t - c * 1) t :=
        (hd t).hasDerivAt.sub ((hasDerivAt_id t).const_mul c)
      rw [mul_one] at h₃
      exact h₃.hasDerivWithinAt)
    h₁ (convex_uIcc x y) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul_abs_self] at h₂
  have h₄ := (abs_le.1 h₂).2
  have h₅ := hg₀ y
  have hyx : y - x = -(c / (2 * M)) := by rw [hy]; ring
  have h₆ : c * (y - x) + M * ((y - x) * (y - x)) = -(c ^ 2 / (4 * M)) := by
    rw [hyx]
    field_simp
    ring
  have h₇ : c ^ 2 / (4 * M) ≤ g x := by linarith
  rw [div_le_iff₀ (by positivity)] at h₇
  linarith

section Radial

local notation "Outer" => ℝ × (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3)

/-- The radial derivatives of a radial function. -/
theorem joinedSmoothRadial_radialFunction (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) :
    joinedSmoothRadial (joinedSmoothRadialFunction g hg) =
      joinedSmoothRadialFunction (deriv g) (contDiff_infty_iff_deriv.1 hg).2 := by
  refine Subtype.ext <| funext fun z => ?_
  have h₁ : HasFDerivAt (fun y : Outer => g y.1)
      ((fderiv ℝ g z.1).comp (ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 3))))
      z := ((hg.differentiable (by simp)) z.1).hasFDerivAt.comp z hasFDerivAt_fst
  change fderiv ℝ (fun y : Outer => g y.1) z ((1, 0, 0) + 0) = deriv g z.1
  rw [add_zero, h₁.fderiv]
  change fderiv ℝ g z.1 1 = deriv g z.1
  rw [fderiv_apply_one_eq_deriv]

/-- The powers of the radial derivative on a radial function, so that the
bounds of `D^i P, D^i b, D^i q` are bounds of the ordinary derivatives. -/
theorem derivationPower_radialFunction_apply (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (n : ℕ)
    (z : Outer) :
    (derivationPower joinedSmoothRadial n (joinedSmoothRadialFunction g hg) : Outer → ℝ) z =
      iteratedDeriv n g z.1 := by
  induction n generalizing g with
  | zero =>
    rw [iteratedDeriv_zero]
    rfl
  | succ n ih =>
    rw [derivationPower_succ', joinedSmoothRadial_radialFunction, ih, iteratedDeriv_succ']

variable {μ : Measure Outer}

/-- Section 5.5, after (5.46): the bound `dθ_sq` of `JoinedOuterCalculus.Bounds` for the weighted
seminorm. -/
theorem joinedWeightedSeminorm_dθ_sq_le
    (hμ : ∀ f : joinedSmoothAlgebra Outer, MemLp (f : Outer → ℝ) 2 μ) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hθ₀ : ∀ x, 0 ≤ θ x) {M : ℝ} (hM : 0 < M)
    (hb : ∀ x, |deriv (deriv θ) x| ≤ M) (v : joinedSmoothAlgebra Outer) :
    joinedWeightedSeminorm hμ (joinedSmoothRadial (joinedSmoothRadialFunction θ hθ) ^ 2 * v) ≤
      4 * M * joinedWeightedSeminorm hμ (joinedSmoothRadialFunction θ hθ * v) := by
  refine joinedWeightedSeminorm_le hμ _ _ (Filter.Eventually.of_forall fun z => ?_)
  rw [joinedSmoothRadial_radialFunction]
  change |deriv θ z.1 ^ 2 * (v : Outer → ℝ) z| ≤ 4 * M * |θ z.1 * (v : Outer → ℝ) z|
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (hθ₀ _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (sq_deriv_le_of_nonneg hθ hθ₀ hM hb _) (abs_nonneg _)

end Radial

end NLW
