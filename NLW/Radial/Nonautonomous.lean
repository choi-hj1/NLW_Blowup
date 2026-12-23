module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.ODE.ExistUnique

/-!
# Global solutions of time-dependent ODEs

Picard–Lindelöf gives solutions on arbitrarily large intervals centered at the initial time.
Uniqueness on their overlaps gives a solution on the whole real line.
-/

public section

namespace NLW

open Set
open scoped NNReal Topology

/-- A uniformly bounded vector field on a real Banach space with a uniform spatial Lipschitz
constant and continuous time dependence has a global integral curve through any initial datum. -/
theorem exists_global_time_dependent_ode {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E → E} {K L : ℝ≥0}
    (hf : ∀ t, LipschitzWith K (f t)) (hc : ∀ y, Continuous (fun t => f t y))
    (hb : ∀ t y, ‖f t y‖ ≤ (L : ℝ)) (a : ℝ) (y₀ : E) :
    ∃ u : ℝ → E, u a = y₀ ∧ ∀ t, HasDerivAt u (f t (u t)) t := by
  classical
  have hcenter (R : Ioi (0 : ℝ)) : a ∈ Ioo (a - (R : ℝ)) (a + (R : ℝ)) :=
    ⟨sub_lt_self _ R.property, lt_add_of_pos_right _ R.property⟩
  have hlocal (R : Ioi (0 : ℝ)) :
      ∃ u : ℝ → E, u a = y₀ ∧
        ∀ t ∈ Ioo (a - (R : ℝ)) (a + (R : ℝ)), HasDerivAt u (f t (u t)) t := by
    let t₀ : Icc (a - (R : ℝ)) (a + (R : ℝ)) := ⟨a, Ioo_subset_Icc_self (hcenter R)⟩
    let radius : ℝ≥0 := ⟨R, R.property.le⟩
    have hpicard : IsPicardLindelof f t₀ y₀ (L * radius) 0 L K := by
      refine ⟨fun t _ => (hf t).lipschitzOnWith, fun y _ => (hc y).continuousOn,
        fun t _ y _ => hb t y, ?_⟩
      change (L : ℝ) * max (a + (R : ℝ) - a) (a - (a - (R : ℝ))) ≤
        (↑(L * radius) : ℝ) - 0
      simp only [add_sub_cancel_left, sub_sub_cancel, max_self, sub_zero]
      exact le_rfl
    obtain ⟨u, hu₀, hu⟩ := hpicard.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨u, hu₀, fun t ht =>
      (hu t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose u hu₀ hu using hlocal
  have hagree (R S : Ioi (0 : ℝ)) :
      EqOn (u R) (u S) (Ioo (a - (R : ℝ)) (a + (R : ℝ)) ∩
        Ioo (a - (S : ℝ)) (a + (S : ℝ))) := by
    rw [Ioo_inter_Ioo]
    refine ODE_solution_unique_of_mem_Ioo (v := f) (s := fun _ => univ)
      (fun t _ => (hf t).lipschitzOnWith) (t₀ := a) ?_ ?_ ?_ ((hu₀ R).trans (hu₀ S).symm)
    · rw [← Ioo_inter_Ioo]
      exact ⟨hcenter R, hcenter S⟩
    · intro t ht
      rw [← Ioo_inter_Ioo] at ht
      exact ⟨hu R t ht.1, mem_univ _⟩
    · intro t ht
      rw [← Ioo_inter_Ioo] at ht
      exact ⟨hu S t ht.2, mem_univ _⟩
  let R (t : ℝ) : Ioi (0 : ℝ) :=
    ⟨|t - a| + 1, add_pos_of_nonneg_of_pos (abs_nonneg (t - a)) zero_lt_one⟩
  have hmem (t : ℝ) : t ∈ Ioo (a - (R t : ℝ)) (a + (R t : ℝ)) := by
    have ht : t - a ∈ Ioo (-(R t : ℝ)) (R t : ℝ) :=
      abs_lt.mp ((lt_add_iff_pos_right |t - a|).mpr zero_lt_one)
    refine ⟨?_, sub_lt_iff_lt_add'.mp ht.2⟩
    simpa only [sub_eq_add_neg] using lt_sub_iff_add_lt'.mp ht.1
  refine ⟨fun t => u (R t) t, hu₀ (R a), fun t => ?_⟩
  have heq : (fun s => u (R s) s) =ᶠ[𝓝 t] u (R t) := by
    filter_upwards [Ioo_mem_nhds (hmem t).1 (hmem t).2] with s hs
    exact hagree (R s) (R t) ⟨hmem s, hs⟩
  exact ((hu (R t) t (hmem t)).congr_of_eventuallyEq heq).congr_deriv
    (congrArg (f t) (heq.eq_of_nhds).symm)

end NLW
