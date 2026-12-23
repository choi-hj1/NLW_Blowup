module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Smooth series on closed intervals

Summable uniform bounds at every derivative order give smoothness and termwise
differentiation up to the endpoints, as needed for the angular heat kernel.
-/

public section

open Set Filter
open scoped ContDiff Topology

namespace NLW

/-- A series of smooth functions with a summable uniform majorant for each derivative
order, including order zero, is smooth on a nondegenerate closed interval. The iterated
derivatives within the interval are given by the corresponding series, including at both
endpoints. -/
theorem contDiffOn_tsum_and_iteratedDerivWithin_eq {ι : Type*} {a b : ℝ} (hab : a < b)
    {f : ι → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hbound : ∀ k : ℕ, ∃ g : ι → ℝ, Summable g ∧
      ∀ i x, x ∈ Icc a b → |iteratedDeriv k (f i) x| ≤ g i) :
    ContDiffOn ℝ ∞ (fun x => ∑' i, f i x) (Icc a b) ∧
      ∀ k : ℕ, EqOn (iteratedDerivWithin k (fun x => ∑' i, f i x) (Icc a b))
        (fun x => ∑' i, iteratedDeriv k (f i) x) (Icc a b) := by
  let S (k : ℕ) (x : ℝ) := ∑' i, iteratedDeriv k (f i) x
  have hterm (k : ℕ) (i : ι) (x : ℝ) :
      HasDerivAt (iteratedDeriv k (f i)) (iteratedDeriv (k + 1) (f i) x) x := by
    rw [iteratedDeriv_succ]
    exact ((hf i).differentiable_iteratedDeriv k
      (by exact_mod_cast ENat.natCast_lt_top k) x).hasDerivAt
  have hcont (k : ℕ) : ContinuousOn (S k) (Icc a b) := by
    obtain ⟨g, hg, hle⟩ := hbound k
    refine continuousOn_tsum (fun i => ?_) hg (fun i x hx => ?_)
    · exact (continuous_iff_continuousAt.mpr fun x => (hterm k i x).continuousAt).continuousOn
    · simpa only [Real.norm_eq_abs] using hle i x hx
  have hder (k : ℕ) (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivWithinAt (S k) (S (k + 1) x) (Icc a b) x := by
    obtain ⟨g, hg, hle⟩ := hbound k
    obtain ⟨g', hg', hle'⟩ := hbound (k + 1)
    have hopen (y : ℝ) (hy : y ∈ Ioo a b) : HasDerivAt (S k) (S (k + 1) y) y :=
      hasDerivAt_tsum_of_isPreconnected hg' isOpen_Ioo (convex_Ioo a b).isPreconnected
        (fun i z _ => hterm k i z)
        (fun i z hz => by simpa only [Real.norm_eq_abs] using hle' i z (Ioo_subset_Icc_self hz)) hy
        (Summable.of_norm_bounded hg
          (fun i => by simpa only [Real.norm_eq_abs] using hle i y (Ioo_subset_Icc_self hy))) hy
    have hclosure : closure (Ioo a b) = Icc a b := closure_Ioo hab.ne
    have hlim : Tendsto (S (k + 1)) (𝓝[Ioo a b] x) (𝓝 (S (k + 1) x)) :=
      (hcont (k + 1) x hx).mono Ioo_subset_Icc_self
    have hflim : Tendsto (fun y => fderiv ℝ (S k) y) (𝓝[Ioo a b] x)
        (𝓝 (ContinuousLinearMap.toSpanSingleton ℝ (S (k + 1) x))) := by
      have hmap := (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous
      refine (hmap.continuousAt.tendsto.comp hlim).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hopen y hy).hasFDerivAt.fderiv.symm
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt, ← hclosure]
    exact hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy => (hopen y hy).differentiableAt.differentiableWithinAt)
      (convex_Ioo a b) isOpen_Ioo
      (fun y hy => (hcont k y (hclosure ▸ hy)).mono Ioo_subset_Icc_self) hflim
  have hSzero : S 0 = fun x => ∑' i, f i x := by simp only [S, iteratedDeriv_zero]
  have hunique := uniqueDiffOn_Icc hab
  have heq (k : ℕ) : EqOn (iteratedDerivWithin k (S 0) (Icc a b)) (S k) (Icc a b) := by
    induction k with
    | zero => rw [iteratedDerivWithin_zero]; exact fun _ _ => rfl
    | succ k ih =>
      intro x hx
      rw [iteratedDerivWithin_succ]
      exact ((hder k x hx).congr_of_mem ih hx).derivWithin (hunique x hx)
  rw [← hSzero]
  refine ⟨contDiffOn_infty.mpr fun n => ?_, fun k => heq k⟩
  exact (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hunique).mpr
    ⟨fun k _ => (hcont k).congr (heq k),
      fun k _ x hx => ((hder k x hx).congr_of_mem (heq k) hx).differentiableWithinAt⟩

end NLW
