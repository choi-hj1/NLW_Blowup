module

public import NLW.Radial.Field
public import Mathlib.Analysis.Calculus.Deriv.Basic
import NLW.Radial.Bounds
import NLW.Radial.Inward
import NLW.Radial.Nonautonomous
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith

/-! # Global radial trajectories trapped between strict scalar barriers -/

public section

open Set

namespace NLW

private noncomputable def radialClamped (α s x y : ℝ) : ℝ :=
  radialField α (max s x) (max 0 (min (1 - α) y))

private theorem radialClamped_eq {α s x y : ℝ} (hx : s ≤ x) (hy : y ∈ Icc 0 (1 - α)) :
    radialClamped α s x y = radialField α x y := by
  simp only [radialClamped, max_eq_right hx, min_eq_right hy.2, max_eq_right hy.1]

private theorem radialField_zero_pos {α x : ℝ} (hα₁ : α < 1) :
    0 < radialField α x 0 := by
  simpa only [radialField, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul,
    sub_zero, mul_one, div_one] using mul_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr hα₁)

private theorem radialField_upper_neg {α x : ℝ} (hα : 0 < α) (hα₁ : α < 1) (hx : 0 < x) :
    radialField α x (1 - α) < 0 := by
  have hb : 0 < 1 - α := sub_pos.mpr hα₁
  have hden : 0 < 1 - (1 + 2 * α) * (1 - α) ^ 2 := by
    obtain ⟨hpos, hle⟩ := radial_coefficient_numerator_bounds hα hα₁ hb.le le_rfl
    exact hpos.trans_le hle
  have hsquare : 0 < 1 - (1 - α) ^ 2 := by
    have habs : |1 - α| < 1 := by
      rw [abs_of_pos hb]
      exact sub_lt_self 1 hα
    exact sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr habs)
  have hcoth : 1 < Real.cosh x / Real.sinh x :=
    (one_lt_div (Real.sinh_pos_iff.mpr hx)).mpr (Real.sinh_lt_cosh x)
  have hfirst : 2 * (1 - α) - 2 * (1 - α) * (Real.cosh x / Real.sinh x) < 0 := by
    have hmul := mul_lt_mul_of_pos_left hcoth (mul_pos (by norm_num : (0 : ℝ) < 2) hb)
    exact sub_neg.mpr (by simpa only [mul_one] using hmul)
  rw [radialField]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hfirst hsquare) hden

/-- A radial slope starting strictly between zero and the upper slope barrier
continues for every later time and stays strictly between the barriers. -/
theorem exists_radial_trajectory {α s v₀ : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (hs : 0 < s) (hv₀ : 0 < v₀) (hv₁ : v₀ < 1 - α) :
    ∃ v : ℝ → ℝ, v s = v₀ ∧ ∀ x ≥ s,
      0 < v x ∧ v x < 1 - α ∧ HasDerivAt v (radialField α x (v x)) x := by
  obtain ⟨K, L, hLip, hcont, hbound⟩ := exists_radialField_clamped_bounds hα hα₁ hs
  obtain ⟨v, hv₀eq, hvDeriv⟩ := exists_global_time_dependent_ode
    (f := radialClamped α s) (K := K) (L := L) hLip hcont hbound s v₀
  have hinterval : ∀ x ≥ s, v x ∈ Ioo 0 (1 - α) := by
    apply mem_Ioo_of_hasDerivAt_inward (f := v) (a := s)
    · exact fun t _ ↦ (hvDeriv t).continuousAt.continuousWithinAt
    · rw [hv₀eq]
      exact ⟨hv₀, hv₁⟩
    · intro t hst ht
      refine ⟨radialField α t 0, radialField_zero_pos hα₁, ?_⟩
      have hv := hvDeriv t
      rw [ht, radialClamped_eq hst.le ⟨le_rfl, sub_nonneg.mpr hα₁.le⟩] at hv
      exact hv
    · intro t hst ht
      refine ⟨radialField α t (1 - α), radialField_upper_neg hα hα₁ (hs.trans hst), ?_⟩
      have hv := hvDeriv t
      rw [ht, radialClamped_eq hst.le ⟨sub_nonneg.mpr hα₁.le, le_rfl⟩] at hv
      exact hv
  refine ⟨v, hv₀eq, fun x hx ↦ ⟨(hinterval x hx).1, (hinterval x hx).2, ?_⟩⟩
  have hv := hvDeriv x
  rwa [radialClamped_eq hx (Ioo_subset_Icc_self (hinterval x hx))] at hv

/-- Two radial trajectories with the same initial value agree on a closed
forward interval, provided their right derivatives take the radial field
and their values stay in the range of the two barriers. -/
theorem radial_trajectory_eqOn {α s r : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (hs : 0 < s) {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Icc s r))
    (hu' : ∀ x ∈ Ico s r, u x ∈ Ioo 0 (1 - α) ∧
      HasDerivWithinAt u (radialField α x (u x)) (Ici x) x)
    (hv : ContinuousOn v (Icc s r))
    (hv' : ∀ x ∈ Ico s r, v x ∈ Ioo 0 (1 - α) ∧
      HasDerivWithinAt v (radialField α x (v x)) (Ici x) x)
    (hinit : u s = v s) : EqOn u v (Icc s r) := by
  obtain ⟨K, _, hLip, _, _⟩ := exists_radialField_clamped_bounds hα hα₁ hs
  apply ODE_solution_unique (v := radialClamped α s) (K := K) hLip hu _ hv _ hinit
  · intro x hx
    rw [radialClamped_eq hx.1 (Ioo_subset_Icc_self (hu' x hx).1)]
    exact (hu' x hx).2
  · intro x hx
    rw [radialClamped_eq hx.1 (Ioo_subset_Icc_self (hv' x hx).1)]
    exact (hv' x hx).2

end NLW
