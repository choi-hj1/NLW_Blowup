module

public import NLW.Oscillator.RectanglePaths

import NLW.Oscillator.CutoffSolution
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! # Matching the rescaled upper edge to the cutoff oscillator -/

public section

open Set

namespace NLW

/-- A complex oscillator solution restricted to the rescaled upper edge agrees with the
cutoff trajectory on the entire closed edge when their phase data agree at the left corner.
The cutoff equations are required only in the open interval, with continuity at both ends. -/
theorem eqOn_rectangle_rescaled_top_of_eq_left {u T h : ℝ} (hu : 0 < u) (hT : 0 ≤ T)
    {V : ℂ → ℂ} {Y : ℂ → ℂ × ℂ} {g v : ℝ → ℂ}
    (hV : ContinuousOn (fun x : ℝ => V ((x : ℂ) / (u : ℂ) + (h : ℂ) * Complex.I))
      (Icc (-(u * T)) (u * T)))
    (hY : ∀ x ∈ Icc (-(u * T)) (u * T),
      HasDerivAt Y
        (rectangleGenerator u (V ((x : ℂ) / (u : ℂ) + (h : ℂ) * Complex.I))
          (Y ((x : ℂ) / (u : ℂ) + (h : ℂ) * Complex.I)))
        ((x : ℂ) / (u : ℂ) + (h : ℂ) * Complex.I))
    (hg : ContinuousOn g (Icc (-(u * T)) (u * T)))
    (hv : ContinuousOn v (Icc (-(u * T)) (u * T)))
    (hcut : ∀ x ∈ Ioo (-(u * T)) (u * T), HasDerivAt g (v x) x ∧
      HasDerivAt v
        (-((1 + V ((x : ℂ) / (u : ℂ) + (h : ℂ) * Complex.I) / (u : ℂ) ^ 2) * g x)) x)
    (hleft : Y (-(T : ℂ) + (h : ℂ) * Complex.I) = (g (-(u * T)), v (-(u * T)))) :
    EqOn (fun x : ℝ => Y ((x : ℂ) / (u : ℂ) + (h : ℂ) * Complex.I))
      (fun x => (g x, v x)) (Icc (-(u * T)) (u * T)) := by
  let F (x : ℝ) := Y ((x : ℂ) / (u : ℂ) + (h : ℂ) * Complex.I)
  let W (x : ℝ) := V ((x : ℂ) / (u : ℂ) + (h : ℂ) * Complex.I) / (u : ℂ) ^ 2
  have hF (x : ℝ) (hx : x ∈ Icc (-(u * T)) (u * T)) :
      HasDerivAt F (rectangleGenerator 1 (W x) (F x)) x :=
    hasDerivAt_rectangle_rescaled_top hu.ne' (hY x hx)
  have hFc : ContinuousOn F (Icc (-(u * T)) (u * T)) :=
    fun x hx => (hF x hx).continuousAt.continuousWithinAt
  have hFu (x : ℝ) (hx : x ∈ Ioo (-(u * T)) (u * T)) :
      HasDerivAt (fun t => (F t).1) (F x).2 x ∧
        HasDerivAt (fun t => (F t).2) (-((1 + W x) * (F x).1)) x := by
    have hd := hF x (Ioo_subset_Icc_self hx)
    simp only [rectangleGenerator_apply, Complex.ofReal_one, one_mul, div_one, neg_mul] at hd
    exact ⟨(ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x hd,
      (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x hd⟩
  have hphase : F (-(u * T)) = (g (-(u * T)), v (-(u * T))) := by
    simpa only [F, Complex.ofReal_neg, Complex.ofReal_mul, neg_div,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hu.ne')] using hleft
  have hpos : 0 ≤ u * T := mul_nonneg hu.le hT
  refine eqOn_cutoff_oscillator_of_eq_incoming (V := W)
    ((neg_nonpos.mpr hpos).trans hpos) (hV.div_const _) hFc.fst hFc.snd hg hv hFu hcut ?_
  exact congrArg (fun p : ℂ × ℂ =>
    (freeCoeffA 1 (fun _ => p.1) (fun _ => p.2) (-(u * T)),
      freeCoeffB 1 (fun _ => p.1) (fun _ => p.2) (-(u * T)))) hphase

end NLW
