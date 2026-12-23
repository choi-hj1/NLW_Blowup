module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Global solutions of bounded Lipschitz ODEs

Picard–Lindelöf gives solutions on arbitrarily large symmetric time intervals.
Uniqueness on their overlaps gives a single trajectory on the whole real line.
-/

public section

namespace NLW

open Set
open scoped NNReal Topology

/-- A bounded globally Lipschitz vector field on a real Banach space has an integral curve
through every initial point, defined for all real times. -/
theorem exists_global_bounded_lipschitz_ode {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} {K L : ℝ≥0}
    (hf : LipschitzWith K f) (hb : ∀ x, ‖f x‖ ≤ (L : ℝ)) (x₀ : E) :
    ∃ u : ℝ → E, u 0 = x₀ ∧ ∀ t, HasDerivAt u (f (u t)) t := by
  classical
  have hzero (R : Ioi (0 : ℝ)) : 0 ∈ Ioo (-(R : ℝ)) (R : ℝ) :=
    ⟨neg_lt_zero.mpr R.property, R.property⟩
  have hlocal (R : Ioi (0 : ℝ)) :
      ∃ u : ℝ → E, u 0 = x₀ ∧
        ∀ t ∈ Ioo (-(R : ℝ)) (R : ℝ), HasDerivAt u (f (u t)) t := by
    let t₀ : Icc (-(R : ℝ)) (R : ℝ) := ⟨0, Ioo_subset_Icc_self (hzero R)⟩
    let radius : ℝ≥0 := ⟨R, R.property.le⟩
    have hpicard : IsPicardLindelof (fun _ => f) t₀ x₀ (L * radius) 0 L K := by
      refine ⟨fun _ _ => hf.lipschitzOnWith, fun _ _ => continuousOn_const,
        fun _ _ x _ => hb x, ?_⟩
      change (L : ℝ) * max ((R : ℝ) - 0) (0 - -(R : ℝ)) ≤
        (↑(L * radius) : ℝ) - 0
      simp only [sub_zero, zero_sub, neg_neg, max_self]
      exact le_rfl
    obtain ⟨u, hu₀, hu⟩ := hpicard.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨u, hu₀, fun t ht =>
      (hu t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose u hu₀ hu using hlocal
  -- Both solutions solve the same equation on the intersection of their intervals.
  have hagree (R S : Ioi (0 : ℝ)) :
      EqOn (u R) (u S) (Ioo (-(R : ℝ)) (R : ℝ) ∩ Ioo (-(S : ℝ)) (S : ℝ)) := by
    rw [Ioo_inter_Ioo]
    refine ODE_solution_unique_of_mem_Ioo (v := fun _ => f) (s := fun _ => univ)
      (fun _ _ => hf.lipschitzOnWith) (t₀ := 0) ?_ ?_ ?_ ((hu₀ R).trans (hu₀ S).symm)
    · rw [← Ioo_inter_Ioo]
      exact ⟨hzero R, hzero S⟩
    · intro t ht
      rw [← Ioo_inter_Ioo] at ht
      exact ⟨hu R t ht.1, mem_univ _⟩
    · intro t ht
      rw [← Ioo_inter_Ioo] at ht
      exact ⟨hu S t ht.2, mem_univ _⟩
  let R (t : ℝ) : Ioi (0 : ℝ) := ⟨|t| + 1, add_pos_of_nonneg_of_pos (abs_nonneg t) zero_lt_one⟩
  have hmem (t : ℝ) : t ∈ Ioo (-(R t : ℝ)) (R t : ℝ) :=
    abs_lt.mp ((lt_add_iff_pos_right |t|).mpr zero_lt_one)
  refine ⟨fun t => u (R t) t, hu₀ (R 0), fun t => ?_⟩
  have heq : (fun s => u (R s) s) =ᶠ[𝓝 t] u (R t) := by
    filter_upwards [Ioo_mem_nhds (hmem t).1 (hmem t).2] with s hs
    exact hagree (R s) (R t) ⟨hmem s, hs⟩
  exact ((hu (R t) t (hmem t)).congr_of_eventuallyEq heq).congr_deriv
    (congrArg f (heq.eq_of_nhds).symm)

/-- A compactly supported continuously differentiable vector field on a real Banach space
has an integral curve through every initial point, defined for all real times. -/
theorem exists_global_ode_of_contDiff_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E → E}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (x₀ : E) :
    ∃ u : ℝ → E, u 0 = x₀ ∧ ∀ t, HasDerivAt u (f (u t)) t := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hf one_ne_zero
  obtain ⟨L, hL⟩ := hs.exists_bound_of_continuous hf.continuous
  exact exists_global_bounded_lipschitz_ode (K := K) (L := ⟨max L 0, le_max_right _ _⟩)
    hK (fun x => (hL x).trans (le_max_left _ _)) x₀

end NLW
