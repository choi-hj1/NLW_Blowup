module

public import NLW.Acoustic.GraphFullConeMargin
public import NLW.Radial.Asymptotic
public import NLW.Radial.Center
import NLW.Radial.EvenAxis
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The normalized radial reference in the hyperboloid chart -/

public section

open InnerProductSpace Metric Set
open scoped ContDiff RealInnerProductSpace

namespace NLW

/-- The regular slope bounds give the spacelike factor `W_b ≥ α` on the
entire nonnegative radial half-line, including zero. -/
theorem radial_slope_gap {α : ℝ} {v : ℝ → ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (hzero : v 0 = 0) (hbounds : ∀ t, 0 < t → 0 < v t ∧ v t < 1 - α)
    {t : ℝ} (ht : 0 ≤ t) : α ≤ 1 - v t ^ 2 := by
  rcases ht.eq_or_lt with h | h
  · subst t
    simpa [hzero] using hα₁.le
  · obtain ⟨hvpos, hvlt⟩ := hbounds t h
    have hvle : v t ≤ 1 := by linarith only [hvlt, hα]
    have hsq := mul_le_of_le_one_right hvpos.le hvle
    nlinarith only [hsq, hvlt]

/-- The regular radial slope has an even primitive with the normalization
`g (radialXi α L 1) = radialXi α L 1` and a spacelike gap on the half-line. -/
theorem exists_normalized_radial_reference_profile {α : ℝ} (L : ℝ)
    (hα : 0 < α) (hα₁ : α < 1) :
    ∃ v g : ℝ → ℝ, ContDiff ℝ ∞ v ∧ Function.Odd v ∧ v 0 = 0 ∧
      deriv v 0 = 2 * (1 - α) / 3 ∧
      (∀ t, t ≠ 0 → HasDerivAt v (radialField α t (v t)) t) ∧
      (∀ t, 0 < t → 0 < v t ∧ v t < 1 - α) ∧
      ContDiff ℝ ∞ g ∧ Function.Even g ∧ deriv g = v ∧
      g (radialXi α L 1) = radialXi α L 1 ∧
      ∀ t, 0 ≤ t → α ≤ 1 - v t ^ 2 := by
  obtain ⟨v, hv, hodd, hzero, hv₀, hfield, hbounds⟩ := exists_regular_radial_slope hα hα₁
  obtain ⟨g, hg, he, hderiv, hnorm, _⟩ :=
    exists_normalized_even_primitive hv hodd (radialXi α L 1)
  have hrange (t : ℝ) (ht : 0 < t) : 0 < v t ∧ v t < 1 - α :=
    ⟨(hbounds t ht).1, (hbounds t ht).2.1⟩
  exact ⟨v, g, hv, hodd, hzero, hv₀, hfield, hrange, hg, he, hderiv, hnorm,
    fun _ ht => radial_slope_gap hα hα₁ hzero hrange ht⟩

/-- For an even norm profile, the hyperbolic dual square is the squared profile
derivative times the radial inverse metric coefficient. This holds at the axis. -/
theorem norm_hyperboloidDualVector_gradient_even_comp_norm_sq {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (he : Function.Even f) (x : Space) :
    ‖hyperboloidDualVector x (gradient (fun y : Space => f ‖y‖) x)‖ ^ 2 =
      deriv f ‖x‖ ^ 2 * (1 + ‖x‖ ^ 2) := by
  have hd := hasFDerivAt_even_comp_norm hf he x
  have hgrad : gradient (fun y : Space => f ‖y‖) x = evenRadialFactor f ‖x‖ • x := by
    apply ext_inner_right ℝ
    intro y
    rw [inner_gradient_left, hd.fderiv, real_inner_smul_left]
    rfl
  have hzero : deriv f 0 = 0 := by
    have h := deriv_comp_neg f 0
    rw [show (fun t => f (-t)) = f from funext he, neg_zero] at h
    linarith only [h]
  rw [hgrad, norm_hyperboloidDualVector_sq, norm_smul, real_inner_smul_left,
    real_inner_self_eq_norm_sq, mul_pow, Real.norm_eq_abs, sq_abs]
  calc
    _ = evenRadialFactor f ‖x‖ ^ 2 * ‖x‖ ^ 2 * (1 + ‖x‖ ^ 2) := by ring
    _ = _ := by
      by_cases hx : x = 0
      · subst x
        simp only [norm_zero, hzero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero, zero_mul]
      · have hr := norm_ne_zero_iff.mpr hx
        rw [evenRadialFactor_eq_div hf hzero hr, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hr)]

/-- A continuous time-independent hyperboloid height contributes a bounded displacement
in the similarity chart on every closed spatial ball of radius less than one. -/
theorem exists_abs_interiorSimilarityGraph_stationary_le {gb : Space → ℝ} {r : ℝ}
    (hgb : Continuous gb) (hr : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, ∀ y : Space, ‖y‖ ≤ r →
      |interiorSimilarityGraph (fun z => gb z.2) (a, y)| ≤ C := by
  let D := closedBall (0 : Space) r
  have hpos (y : Space) (hy : y ∈ D) : 0 < 1 - ‖y‖ ^ 2 := by
    have hy' : ‖y‖ < 1 := (mem_closedBall_zero_iff.mp hy).trans_lt hr
    exact sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg y) zero_le_one).mpr hy' |>.trans_le (by norm_num))
  have hs : ContinuousOn (fun y : Space => 1 - ‖y‖ ^ 2) D :=
    continuousOn_const.sub (continuous_norm.continuousOn.pow 2)
  have hx : ContinuousOn similarityToHyperboloid D :=
    (hs.sqrt.inv₀ fun y hy => (Real.sqrt_pos.mpr (hpos y hy)).ne').smul continuousOn_id
  have hheight : ContinuousOn (fun y => interiorSimilarityGraph (fun z => gb z.2) (0, y)) D :=
    (hgb.comp_continuousOn hx).add ((hs.log fun y hy => (hpos y hy).ne').div_const 2)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space) r).bddAbove_image hheight.abs
  refine ⟨max 0 C, le_max_left _ _, fun a y hy => ?_⟩
  change |interiorSimilarityGraph (fun z => gb z.2) (0, y)| ≤ max 0 C
  exact (hC (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hy))).trans (le_max_right _ _)

/-- The stationary reference displacement is uniformly bounded, including at the
axis and at the closed interior interface used by the full-cone margin theorem. -/
theorem exists_abs_interiorSimilarityGraph_reference_le {gb : Space → ℝ} {α L K : ℝ}
    (hgb : Continuous gb) (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, ∀ y : Space, ‖y‖ ≤ interiorSimilarityRadius α L K →
      |interiorSimilarityGraph (fun z => gb z.2) (a, y)| ≤ C := by
  apply exists_abs_interiorSimilarityGraph_stationary_le hgb
  unfold interiorSimilarityRadius
  rw [div_lt_iff₀ (by positivity : 0 < 1 + α * L * K)]
  linarith only [mul_pos (mul_pos hα hL) hK]

end NLW

end
