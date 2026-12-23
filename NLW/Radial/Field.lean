module

public import NLW.Radial.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Radial ODE field

The field of the radial equation is smooth at positive times on the closed
slope interval. Clamping time away from zero and clamping the slope to this
interval gives uniform Lipschitz and norm bounds.
-/

public section

open Set
open scoped ContDiff NNReal

namespace NLW

/-- The right-hand side of the radial ODE for the slope at time `t`. -/
@[expose] noncomputable def radialField (α t v : ℝ) : ℝ :=
  (2 * (1 - α) - 2 * v * (Real.cosh t / Real.sinh t)) * (1 - v ^ 2) /
    (1 - (1 + 2 * α) * v ^ 2)

private theorem strictAntiOn_cosh_div_sinh :
    StrictAntiOn (fun t : ℝ => Real.cosh t / Real.sinh t) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
  · exact Real.continuous_cosh.continuousOn.div Real.continuous_sinh.continuousOn
      (fun _ ht => (Real.sinh_pos_iff.mpr ht).ne')
  · rw [interior_Ioi]
    intro t ht
    have hsinh := Real.sinh_pos_iff.mpr ht
    have hderiv := (Real.hasDerivAt_cosh t).fun_div (Real.hasDerivAt_sinh t) hsinh.ne'
    have hnum : Real.sinh t * Real.sinh t - Real.cosh t * Real.cosh t = -1 := by
      calc
        _ = -(Real.cosh t ^ 2 - Real.sinh t ^ 2) := by rw [neg_sub, pow_two, pow_two]
        _ = _ := by rw [Real.cosh_sq_sub_sinh_sq]
    rw [hderiv.deriv, hnum]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr zero_lt_one) (pow_pos hsinh 2)

/-- On times `t ≥ s > 0`, the hyperbolic cotangent lies between one and its value at `s`. -/
theorem radial_cosh_div_sinh_mem_Icc {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    Real.cosh t / Real.sinh t ∈ Icc 1 (Real.cosh s / Real.sinh s) := by
  have ht := hs.trans_le hst
  refine ⟨?_, strictAntiOn_cosh_div_sinh.antitoneOn (mem_Ioi.mpr hs) (mem_Ioi.mpr ht) hst⟩
  rw [← Real.coth_eq_cosh_div_sinh]
  exact (Real.coth_gt_one ht).le

private noncomputable def radialFieldWithParameter (α : ℝ) (p : ℝ × ℝ) : ℝ :=
  (2 * (1 - α) - 2 * p.2 * p.1) * (1 - p.2 ^ 2) / (1 - (1 + 2 * α) * p.2 ^ 2)

private theorem contDiffAt_radialFieldWithParameter {α : ℝ} {p : ℝ × ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hv : p.2 ∈ Icc 0 (1 - α)) :
    ContDiffAt ℝ ∞ (radialFieldWithParameter α) p := by
  obtain ⟨hpos, hbound⟩ := radial_coefficient_numerator_bounds hα hα₁ hv.1 hv.2
  unfold radialFieldWithParameter
  exact ContDiffAt.div (by fun_prop) (by fun_prop) (hpos.trans_le hbound).ne'

/-- The unclamped radial field is jointly smooth at positive times on the closed slope interval. -/
theorem contDiffAt_uncurry_radialField {α t v : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (ht : 0 < t) (hv : v ∈ Icc 0 (1 - α)) :
    ContDiffAt ℝ ∞ (Function.uncurry (radialField α)) (t, v) := by
  have hc : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => Real.cosh p.1 / Real.sinh p.1) (t, v) :=
    ContDiffAt.div (Real.contDiff_cosh.comp contDiff_fst).contDiffAt
      (Real.contDiff_sinh.comp contDiff_fst).contDiffAt (Real.sinh_pos_iff.mpr ht).ne'
  have hf := contDiffAt_radialFieldWithParameter
    (p := (Real.cosh t / Real.sinh t, v)) hα hα₁ hv
  change ContDiffAt ℝ ∞
    (fun p : ℝ × ℝ => radialFieldWithParameter α (Real.cosh p.1 / Real.sinh p.1, p.2)) (t, v)
  exact hf.comp₂ hc contDiff_snd.contDiffAt

/-- Clamping the time and slope gives a field with a uniform Lipschitz constant in the
slope, continuous time sections, and a uniform bound on its norm. -/
theorem exists_radialField_clamped_bounds {α s : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hs : 0 < s) :
    ∃ K L : ℝ≥0,
      (∀ t, LipschitzWith K (fun y => radialField α (max s t) (max 0 (min (1 - α) y)))) ∧
      (∀ y, Continuous (fun t => radialField α (max s t) (max 0 (min (1 - α) y)))) ∧
      ∀ t y, ‖radialField α (max s t) (max 0 (min (1 - α) y))‖ ≤ L := by
  let R := Icc 1 (Real.cosh s / Real.sinh s) ×ˢ Icc 0 (1 - α)
  have hconvex : Convex ℝ R := (convex_Icc ..).prod (convex_Icc ..)
  have hcompact : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hf : ContDiffOn ℝ ∞ (radialFieldWithParameter α) R :=
    fun _ hp => (contDiffAt_radialFieldWithParameter hα hα₁ hp.2).contDiffWithinAt
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOnWith (by simp) hconvex hcompact
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hf.continuousOn
  have hmem (t y : ℝ) :
      (Real.cosh (max s t) / Real.sinh (max s t), max 0 (min (1 - α) y)) ∈ R :=
    ⟨radial_cosh_div_sinh_mem_Icc hs (le_max_left _ _),
      le_max_left _ _, max_le (sub_nonneg.mpr hα₁.le) (min_le_left _ _)⟩
  refine ⟨K, ⟨max M 0, le_max_right _ _⟩, ?_, ?_, ?_⟩
  · intro t
    have hclamp : LipschitzWith 1 (fun y : ℝ => max 0 (min (1 - α) y)) :=
      (LipschitzWith.id.const_min (1 - α)).const_max 0
    have hpair := (LipschitzWith.prodMk_left (Real.cosh (max s t) / Real.sinh (max s t))).comp hclamp
    have hmaps : MapsTo
        (fun y => (Real.cosh (max s t) / Real.sinh (max s t), max 0 (min (1 - α) y))) univ R :=
      fun y _ => hmem t y
    simpa only [one_mul, mul_one, lipschitzOnWith_univ, Function.comp_def, radialField,
      radialFieldWithParameter] using hK.comp hpair.lipschitzOnWith hmaps
  · intro y
    have htime : Continuous (fun t : ℝ => max s t) := continuous_const.max continuous_id
    have hc : Continuous (fun t : ℝ => Real.cosh (max s t) / Real.sinh (max s t)) :=
      (Real.continuous_cosh.comp htime).div (Real.continuous_sinh.comp htime)
        (fun t => (Real.sinh_pos_iff.mpr (hs.trans_le (le_max_left s t))).ne')
    exact hf.continuousOn.comp_continuous (hc.prodMk continuous_const) (fun t => hmem t y)
  · intro t y
    exact (hM _ (hmem t y)).trans (le_max_left M 0)

end NLW
