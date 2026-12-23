module

public import NLW.Acoustic.GraphTrialSeedBackground
public import NLW.Acoustic.GraphFullConeMargin
public import NLW.Acoustic.VanishCloseReadoutPaths
public import NLW.Radial.Field
public import NLW.Radial.Coordinates

import NLW.Acoustic.BaseFamilyInteriorEquation
import NLW.Radial.Bounds
import NLW.Radial.Asymptotic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The radial speed on the core and on the overlap

Section 7.6 and Lemma 3.3. The speed `v_b` of the radial background increases from zero, hence there
is a threshold below which it is at most `c` and above which it is at least `c`; on the overlap of
the core and the outer chart it is within a numerical multiple of `α` of one.

The hypotheses are those of `eventually_exists_graphTrialSeedBackground`.

* `radial_speed_monotoneOn`: monotonicity from the radial equation alone.
* `exists_radial_speed_threshold`: the fields `threshold`, `speed_low` and `speed_high`.
* `radial_speed_overlap`: the first two parts of the field `overlap_speed`.
-/

public section

open Filter Function Set
open scoped ContDiff Topology

namespace NLW

private theorem radialField_sign {α x u : ℝ} (hα : 0 < α) (hα₁ : α < 1) (hu : 0 < u)
    (hu₁ : u < 1 - α) :
    0 < (1 - u ^ 2) / (1 - (1 + 2 * α) * u ^ 2) ∧ radialField α x u =
      (2 * (1 - α) - 2 * u * (Real.cosh x / Real.sinh x)) *
        ((1 - u ^ 2) / (1 - (1 + 2 * α) * u ^ 2)) := by
  obtain ⟨h1, h2⟩ := radial_coefficient_numerator_bounds hα hα₁ hu.le hu₁.le
  have h3 : 0 < 1 - u ^ 2 :=
    sub_pos.mpr (pow_lt_one₀ hu.le (hu₁.trans (sub_lt_self _ hα)) two_ne_zero)
  exact ⟨div_pos h3 (h1.trans_le h2), by rw [radialField, mul_div_assoc]⟩

/-- A solution of the radial equation which vanishes at the center and stays between zero and
`1 - α` is nondecreasing. If its derivative were negative at `x₁`, its maximum on `[0, x₁]` would
be attained at an interior point, where `v coth = 1 - α`; this contradicts the inequality
`v coth > 1 - α` at `x₁`, since `coth` decreases. -/
theorem radial_speed_monotoneOn {α : ℝ} {v : ℝ → ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (hv : Continuous v) (hv₀ : v 0 = 0)
    (hode : ∀ x ≠ 0, HasDerivAt v (radialField α x (v x)) x)
    (hrange : ∀ x > 0, 0 < v x ∧ v x < 1 - α) : MonotoneOn v (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hv.continuousOn (fun x hx ↦ ?_) fun x₁ hx₁ ↦ ?_
  · rw [interior_Ici] at hx
    exact (hode x (ne_of_gt hx)).differentiableAt.differentiableWithinAt
  rw [interior_Ici] at hx₁
  have hx₁' : 0 < x₁ := hx₁
  rw [(hode x₁ hx₁'.ne').deriv]
  by_contra! hneg
  obtain ⟨hr₀, hr₁⟩ := hrange x₁ hx₁'
  obtain ⟨hp, he⟩ := radialField_sign (x := x₁) hα hα₁ hr₀ hr₁
  have hcoth : 1 - α < v x₁ * (Real.cosh x₁ / Real.sinh x₁) := by
    by_contra! h
    rw [he] at hneg
    exact hneg.not_ge (mul_nonneg (by linarith only [h]) hp.le)
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hx₁'.le) hv.continuousOn
  have hvm : v x₁ ≤ v m := hmax (right_mem_Icc.mpr hx₁'.le)
  have hm₀ : 0 < m := by
    refine lt_of_le_of_ne hm.1 fun h ↦ ?_
    rw [← h, hv₀] at hvm
    exact hr₀.not_ge hvm
  have hm₁ : m < x₁ := by
    refine lt_of_le_of_ne hm.2 fun h ↦ ?_
    have hs := (hasDerivAt_iff_tendsto_slope.mp (hode x₁ hx₁'.ne')).eventually_lt_const hneg
    have hl : ∀ᶠ x in 𝓝[<] x₁, slope v x₁ x < 0 :=
      hs.filter_mono (nhdsWithin_mono _ fun x hx ↦ ne_of_lt hx)
    have hI : ∀ᶠ x in 𝓝[<] x₁, x ∈ Ioo 0 x₁ := Ioo_mem_nhdsLT hx₁'
    obtain ⟨x, hx, hxs⟩ := (hl.and hI).exists
    have hle : v x ≤ v x₁ := by
      rw [← h]
      exact hmax ⟨hxs.1.le, hxs.2.le⟩
    rw [slope_def_field] at hx
    exact hx.not_ge (div_nonneg_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr hxs.2.le))
  have hd : radialField α m (v m) = 0 :=
    (hmax.isLocalMax (Icc_mem_nhds hm₀ hm₁)).hasDerivAt_eq_zero (hode m hm₀.ne')
  obtain ⟨hr₀', hr₁'⟩ := hrange m hm₀
  obtain ⟨hp', he'⟩ := radialField_sign (x := m) hα hα₁ hr₀' hr₁'
  rw [he'] at hd
  have hzero := (mul_eq_zero.mp hd).resolve_right hp'.ne'
  have hc := (radial_cosh_div_sinh_mem_Icc hm₀ hm₁.le).2
  have hc₀ : 0 ≤ Real.cosh x₁ / Real.sinh x₁ :=
    zero_le_one.trans (radial_cosh_div_sinh_mem_Icc hx₁' le_rfl).1
  have h := mul_le_mul hvm hc hc₀ hr₀'.le
  linarith only [h, hzero, hcoth]

/-- The threshold of the radial speed: the fields `threshold`, `speed_low` and `speed_high` of
`VanishClosePathEstimates`, for any `c` below the speed at `ξ₁`. -/
theorem exists_radial_speed_threshold {α c ξ₁ : ℝ} {v : ℝ → ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (hv : Continuous v) (hv₀ : v 0 = 0)
    (hode : ∀ x ≠ 0, HasDerivAt v (radialField α x (v x)) x)
    (hrange : ∀ x > 0, 0 < v x ∧ v x < 1 - α) (hc : 0 < c) (hξ₁ : 0 ≤ ξ₁) (hc₁ : c < v ξ₁) :
    ∃ ξ₀, 0 < ξ₀ ∧ ξ₀ < ξ₁ ∧ (∀ ξ, 0 ≤ ξ → ξ ≤ ξ₀ → v ξ ∈ Icc 0 c) ∧
      ∀ ξ, ξ₀ < ξ → v ξ ∈ Icc c 1 := by
  have hmono := radial_speed_monotoneOn hα hα₁ hv hv₀ hode hrange
  obtain ⟨ξ₀, hξ₀, he⟩ := intermediate_value_Icc hξ₁ hv.continuousOn
    (show c ∈ Icc (v 0) (v ξ₁) from ⟨by rw [hv₀]; exact hc.le, hc₁.le⟩)
  have h₀ : 0 < ξ₀ := by
    refine lt_of_le_of_ne hξ₀.1 fun h ↦ ?_
    rw [← h, hv₀] at he
    exact hc.ne he
  refine ⟨ξ₀, h₀, lt_of_le_of_ne hξ₀.2 fun h ↦ ?_, fun ξ h1 h2 ↦ ⟨?_, ?_⟩, fun ξ h1 ↦ ⟨?_, ?_⟩⟩
  · rw [h] at he
    exact hc₁.ne' he
  · rw [← hv₀]
    exact hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr h1) h1
  · rw [← he]
    exact hmono (mem_Ici.mpr h1) (mem_Ici.mpr h₀.le) h2
  · rw [← he]
    exact hmono (mem_Ici.mpr h₀.le) (mem_Ici.mpr (h₀.trans h1).le) h1.le
  · linarith only [(hrange ξ (h₀.trans h1)).2, hα]

/-- The hyperbolic radius of the interface with null coordinate `κ`. -/
theorem vanishCloseHyperbolic_interiorSimilarityRadius {α L κ : ℝ} (hα : 0 < α) (hL : 0 < L)
    (hκ : 0 < κ) :
    vanishCloseHyperbolic (interiorSimilarityRadius α L κ) = radialXi α L κ := by
  have hs : 0 < α * L * κ := by positivity
  have h1 : 1 + α * L * κ ≠ 0 := by positivity
  have e : (1 + interiorSimilarityRadius α L κ) / (1 - interiorSimilarityRadius α L κ) =
      1 / (α * L * κ) := by
    have h2 : 1 - interiorSimilarityRadius α L κ = 2 * (α * L * κ) / (1 + α * L * κ) := by
      rw [interiorSimilarityRadius]
      field_simp
      ring
    have h3 : 1 + interiorSimilarityRadius α L κ = 2 / (1 + α * L * κ) := by
      rw [interiorSimilarityRadius]
      field_simp
      ring
    rw [h2, h3]
    field_simp
  rw [vanishCloseHyperbolic, e, radialXi_eq_neg_log_div_two hα hL hκ, one_div, Real.log_inv]

/-- On the core side of the overlap the radial speed is within `514 α` of one. The hypothesis on
the derivative of the scaled background is the one proved in
`eventually_exists_graphTrialSeedBackground`. -/
theorem radial_speed_overlap {α L K : ℝ} {v g : ℝ → ℝ} (hα : 0 < α) (hα₁ : α ≤ 1 / 1028)
    (hL : 0 < L) (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2) (hv : Continuous v) (hv₀ : v 0 = 0)
    (hode : ∀ x ≠ 0, HasDerivAt v (radialField α x (v x)) x)
    (hrange : ∀ x > 0, 0 < v x ∧ v x < 1 - α) (hg : Differentiable ℝ g) (hgv : deriv g = v)
    (hderiv : deriv (seedRadialPotential α L g) K ≤ 257 / K) :
    ∀ ξ, vanishCloseHyperbolic (interiorSimilarityRadius α L K) ≤ ξ →
      1 / 2 ≤ v ξ ∧ |1 - v ξ| ≤ 514 * α := by
  have hmono := radial_speed_monotoneOn hα (by linarith only [hα₁]) hv hv₀ hode hrange
  rw [vanishCloseHyperbolic_interiorSimilarityRadius hα hL hK]
  have hξK : 0 < radialXi α L K := by
    rw [radialXi_eq_neg_log_div_two hα hL hK]
    exact half_pos (neg_pos.mpr (Real.log_neg (by positivity) (by linarith only [hscale])))
  have hd := hasDerivAt_seedRadialPotential (v := v) hα hL hK (hgv ▸ (hg _).hasDerivAt)
  rw [hd.deriv, radialRatio, radialKappa_radialXi hα hL hK] at hderiv
  have h1 : 1 - v (radialXi α L K) ≤ 514 * α := by
    have h := mul_le_mul_of_nonneg_right hderiv (show 0 ≤ 2 * (α * K) by positivity)
    have e1 : (1 - v (radialXi α L K)) / (α * K) / 2 * (2 * (α * K)) =
        1 - v (radialXi α L K) := by field_simp
    have e2 : 257 / K * (2 * (α * K)) = 514 * α := by
      field_simp
      ring
    rwa [e1, e2] at h
  intro ξ hξ
  have h2 := hmono (mem_Ici.mpr hξK.le) (mem_Ici.mpr (hξK.le.trans hξ)) hξ
  have h3 := (hrange ξ (hξK.trans_le hξ)).2
  exact ⟨by linarith only [h1, h2, hα₁],
    abs_le.mpr ⟨by linarith only [h3, hα], by linarith only [h1, h2]⟩⟩

end NLW
