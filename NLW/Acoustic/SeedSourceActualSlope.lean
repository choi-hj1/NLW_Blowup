module

public import NLW.Radial.BasicBCloseConnectActualClock
public import NLW.Acoustic.GraphTrialSeedBackground
public import NLW.Angular.InwardRadialReplacement
import NLW.Radial.AxisUnique
import NLW.Radial.Field
import NLW.Angular.InwardSelectedCollarTrace
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Uniqueness of the regular radial slope

Section 3.2, (3.7): the solution of the radial equation which is smooth and odd at the axis is
unique. So the histories of Section 3.5, the joined problem of Section 5 and the seed of Section 6.1
use the same radial background.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- For `0 < α < 1` a regular radial slope solves the radial equation `v' = radialField α t v` at all `t ≠ 0`. -/
theorem IsActualRadialSlope.seedSource_hasDerivAt {α : ℝ} {v : ℝ → ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (hv : IsActualRadialSlope α v) : ∀ t ≠ 0, HasDerivAt v (radialField α t (v t)) t := by
  have hpos (t : ℝ) (ht : 0 < t) : HasDerivAt v (radialField α t (v t)) t := by
    obtain ⟨hd, h₁, h₂, -, h₃⟩ := hv.equation t ht
    refine hd.hasDerivAt.congr_deriv ?_
    obtain ⟨h₄, h₅⟩ := radial_coefficient_numerator_bounds hα hα₁ h₁.le h₂.le
    have h₆ : 1 - (1 + 2 * α) * v t ^ 2 ≠ 0 := (h₄.trans_le h₅).ne'
    have h₇ : 1 - v t ^ 2 ≠ 0 := by
      have h₈ : v t ^ 2 < 1 := pow_lt_one₀ h₁.le (by linarith only [h₂, hα]) two_ne_zero
      linarith only [h₈]
    rw [radialField, ← h₃]
    field_simp
  intro t ht
  rcases lt_or_gt_of_ne ht with h | h
  · have h₁ := ((hpos (-t) (neg_pos.2 h)).scomp t (hasDerivAt_neg t)).neg
    have h₃ : radialField α (-t) (v (-t)) = radialField α t (v t) := by
      simp only [radialField, Real.cosh_neg, Real.sinh_neg, hv.odd t, div_neg, neg_sq, mul_neg, neg_mul,
        neg_neg]
    rw [h₃, neg_smul, one_smul, neg_neg] at h₁
    refine h₁.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    change v s = -v (-s)
    rw [hv.odd, neg_neg]
  · exact hpos t h

/-- For `0 < α < 1` two regular radial slopes with the properties of `IsActualRadialSlope` agree. -/
theorem IsActualRadialSlope.seedSource_unique {α : ℝ} {v w : ℝ → ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (hv : IsActualRadialSlope α v) (hw : IsActualRadialSlope α w) : v = w := by
  have zero {v : ℝ → ℝ} (hv : IsActualRadialSlope α v) : v 0 = 0 := by
    have h := hv.odd 0
    rw [neg_zero] at h
    linarith only [h]
  -- near the axis
  have hnear : ∀ᶠ x in 𝓝 (0 : ℝ), |v x| ≤ 1 / 2 ∧ |w x| ≤ 1 / 2 := by
    have h {v : ℝ → ℝ} (hv : IsActualRadialSlope α v) : ∀ᶠ x in 𝓝 (0 : ℝ), |v x| ≤ 1 / 2 :=
      (hv.smooth.continuous.continuousAt.abs.eventually_lt continuousAt_const (by
        rw [zero hv, abs_zero]
        norm_num)).mono fun x hx => le_of_lt hx
    exact (h hv).and (h hw)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let s := δ / 2
  have hs : 0 < s := half_pos hδ
  have hsmall (x : ℝ) (hx : x ∈ Icc 0 s) : |v x| ≤ 1 / 2 ∧ |w x| ≤ 1 / 2 := by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    exact hx.2.trans_lt (half_lt_self hδ)
  have h₀ : EqOn v w (Icc 0 s) := eqOn_of_regular_radial_ode ⟨hα, hα₁⟩ hs.le
    hv.smooth.continuous.continuousOn hw.smooth.continuous.continuousOn (zero hv) (zero hw)
    (fun x hx => (hsmall x hx).1) (fun x hx => (hsmall x hx).2)
    (fun x hx => (hv.equation x hx.1).1) (fun x hx => (hw.equation x hx.1).1)
    (fun x hx => (hv.equation x hx.1).2.2.2.2) fun x hx => (hw.equation x hx.1).2.2.2.2
  -- away from the axis
  obtain ⟨K, -, hK, -, -⟩ := exists_radialField_clamped_bounds hα hα₁ hs
  have hfield {v : ℝ → ℝ} (hv : IsActualRadialSlope α v) (t : ℝ) (ht : s ≤ t) :
      HasDerivWithinAt v (radialField α (max s t) (max 0 (min (1 - α) (v t)))) (Ici t) t := by
    obtain ⟨-, h₁, h₂, -, -⟩ := hv.equation t (hs.trans_le ht)
    rw [max_eq_right ht, min_eq_right h₂.le, max_eq_right h₁.le]
    exact (hv.seedSource_hasDerivAt hα hα₁ t (hs.trans_le ht).ne').hasDerivWithinAt
  have hpos (t : ℝ) (ht : 0 ≤ t) : v t = w t := by
    rcases le_total t s with h | h
    · exact h₀ ⟨ht, h⟩
    · exact ODE_solution_unique hK (a := s) (b := t) hv.smooth.continuous.continuousOn
        (fun x hx => hfield hv x hx.1) hw.smooth.continuous.continuousOn
        (fun x hx => hfield hw x hx.1) (h₀ ⟨hs.le, le_rfl⟩) ⟨h, le_rfl⟩
  funext t
  rcases le_total 0 t with h | h
  · exact hpos t h
  · have h₁ := hpos (-t) (neg_nonneg.2 h)
    rw [hv.odd, hw.odd] at h₁
    exact neg_injective h₁

/-- For `0 < α < 1` the derivative of an even smooth function `g` is a regular radial slope, if it solves the
radial equation at all `x ≠ 0`. -/
theorem isActualRadialSlope_deriv {α : ℝ} {g : ℝ → ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (hg : ContDiff ℝ ∞ g) (hge : Function.Even g)
    (hode : ∀ x ≠ 0, HasDerivAt (deriv g) (radialField α x (deriv g x)) x) :
    IsActualRadialSlope α (deriv g) := by
  have hodd : Function.Odd (deriv g) := by
    intro x
    have h₁ := deriv_comp_neg g x
    have h₂ : (fun x => g (-x)) = g := funext hge
    rw [h₂] at h₁
    linarith only [h₁]
  have h₀ : deriv g 0 = 0 := by
    have h := hodd 0
    rw [neg_zero] at h
    linarith only [h]
  have hv := (contDiff_infty_iff_deriv.1 hg).2
  have h := radial_comparison_of_smooth_axis_solution hα hα₁ hv h₀ hode
  exact ⟨hv, hodd, fun t ht => (h t ht).1, fun t ht => (h t ht).2⟩

/-- A regular radial slope has an even smooth primitive. -/
theorem IsActualRadialSlope.exists_seedSource_primitive {α : ℝ} {v : ℝ → ℝ}
    (hv : IsActualRadialSlope α v) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Function.Even g ∧ deriv g = v := by
  let g : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, v s
  have hd (t : ℝ) : HasDerivAt g (v t) t :=
    (hv.smooth.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hg : deriv g = v := funext fun t => (hd t).deriv
  refine ⟨g, contDiff_infty_iff_deriv.2 ⟨fun t => (hd t).differentiableAt, ?_⟩, fun t => ?_, hg⟩
  · rw [hg]
    exact hv.smooth
  · have h : ∫ s in (0 : ℝ)..t, v (-s) = ∫ s in -t..0, v s := by
      simpa only [neg_zero] using intervalIntegral.integral_comp_neg (a := 0) (b := t) v
    have h' : ∫ s in (0 : ℝ)..t, v (-s) = -∫ s in (0 : ℝ)..t, v s := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun s _ => hv.odd s
    change ∫ s in (0 : ℝ)..-t, v s = ∫ s in (0 : ℝ)..t, v s
    rw [intervalIntegral.integral_symm (-t) 0, ← h, h', neg_neg]

/-- For `α, L > 0` and smooth `g` the potential of the radial background in Section 6.1 and the one
in Section 3.5, which vanishes at `κ = 1`, differ by a constant on `κ > 0`. -/
theorem exists_seedSource_radial_const {α L : ℝ} {g : ℝ → ℝ} (hα : 0 < α) (hL : 0 < L)
    (hg : ContDiff ℝ ∞ g) : ∃ c : ℝ, ∀ κ > 0,
      seedRadialPotential α L g κ = inwardRadialPotential α L (deriv g) κ + c := by
  have hv := (contDiff_infty_iff_deriv.1 hg).2
  let f : ℝ → ℝ := fun κ => seedRadialPotential α L g κ - inwardRadialPotential α L (deriv g) κ
  have hf (κ : ℝ) (hκ : κ ∈ Ioi (0 : ℝ)) : HasDerivAt f 0 κ := by
    have h := (hasDerivAt_seedRadialPotential (v := deriv g) hα hL hκ
      ((hg.differentiable (by simp)) _).hasDerivAt).sub
        (hasDerivAt_inwardRadialPotential hα hL hv hκ)
    rwa [sub_self] at h
  refine ⟨f 1, fun κ hκ => ?_⟩
  have h := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun x hx => (hf x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hf x hx).deriv)
    hκ (mem_Ioi.2 zero_lt_one)
  rw [← h]
  exact (add_sub_cancel _ _).symm

end NLW
