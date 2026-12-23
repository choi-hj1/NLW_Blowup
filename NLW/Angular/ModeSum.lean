module

public import NLW.Angular.HeatDuhamel

import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Differentiation of summable heat modes

Summable uniform bounds allow termwise time differentiation on the closed
half-line, including the right derivative at the initial time.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace NLW

/-- On a closed half-line, a series with summable uniform bounds on its terms
and their continuous derivatives has within derivative given by the derivative series. -/
theorem hasDerivWithinAt_tsum_Ici {ι : Type*} {a x : ℝ}
    {f f' : ι → ℝ → ℝ} {u v : ι → ℝ}
    (hu : Summable u) (hv : Summable v)
    (hf : ∀ n t, a ≤ t → HasDerivAt (f n) (f' n t) t)
    (hcont : ∀ n, ContinuousOn (f' n) (Ici a))
    (hbound : ∀ n t, a ≤ t → ‖f n t‖ ≤ u n)
    (hbound' : ∀ n t, a ≤ t → ‖f' n t‖ ≤ v n) (hx : a ≤ x) :
    HasDerivWithinAt (fun t => ∑' n, f n t) (∑' n, f' n x) (Ici a) x := by
  have hinterior (t : ℝ) (ht : t ∈ Ioi a) :
      HasDerivAt (fun y => ∑' n, f n y) (∑' n, f' n t) t :=
    hasDerivAt_tsum_of_isPreconnected hv isOpen_Ioi (convex_Ioi a).isPreconnected
      (fun n y hy => hf n y (le_of_lt hy)) (fun n y hy => hbound' n y (le_of_lt hy))
      ht (Summable.of_norm_bounded hu fun n => hbound n t (le_of_lt ht)) ht
  rcases eq_or_lt_of_le hx with rfl | hx
  · have hsum : ContinuousOn (fun t => ∑' n, f n t) (Ici a) :=
      continuousOn_tsum (fun n t ht => (hf n t ht).continuousAt.continuousWithinAt) hu hbound
    have hsum' : ContinuousOn (fun t => ∑' n, f' n t) (Ici a) :=
      continuousOn_tsum hcont hv hbound'
    have hlim : ContinuousWithinAt (fun t => ∑' n, f' n t) (Ioi a) a :=
      (hsum' a self_mem_Ici).mono Ioi_subset_Ici_self
    apply hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun t ht => (hinterior t ht).differentiableAt.differentiableWithinAt)
      ((hsum a self_mem_Ici).mono Ioi_subset_Ici_self) self_mem_nhdsWithin
    exact hlim.tendsto.congr' (eventually_mem_nhdsWithin.mono fun t ht =>
      (hinterior t ht).deriv.symm)
  · exact (hinterior x hx).hasDerivWithinAt

/-- A uniformly dominated sum of scalar heat inverses solves the summed forced
heat equation on the closed time half-line. The signature retains source
integrability, nonnegativity of the base time, and the lower bound on the
cutoff parameter from the heat-mode setting. The source bound already implies
nonnegativity of the majorant. -/
theorem hasDerivWithinAt_tsum_heat_mode_inverse {μ : ℕ → ℝ} {g : ℕ → ℝ → ℝ}
    {c : ℕ → ℝ} {b a x : ℝ}
    (hμ : ∀ n, 0 ≤ μ n) (hg : ∀ n, Continuous (g n))
    (_hgi : ∀ n, IntegrableOn (g n) (Ioi a)) (_ha : 0 ≤ a) (hx : a ≤ x) (_hb : 1 ≤ b)
    (_hc : ∀ n, 0 ≤ c n) (hcs : Summable c)
    (hg_bound : ∀ n t, a ≤ t → |g n t| ≤ c n)
    (hmode_bound : ∀ n t, a ≤ t → (1 + μ n) * |heatModeInverse (μ n) b a (g n) t| ≤ c n) :
    HasDerivWithinAt (fun t => ∑' n, heatModeInverse (μ n) b a (g n) t)
      ((∑' n, g n x) - (∑' n, μ n * heatModeInverse (μ n) b a (g n) x)) (Ici a) x := by
  let f (n : ℕ) := heatModeInverse (μ n) b a (g n)
  have hderiv (n : ℕ) (t : ℝ) : HasDerivAt (f n) (g n t - μ n * f n t) t :=
    hasDerivAt_heat_mode_inverse (hg n)
  have hf_bound (n : ℕ) (t : ℝ) (ht : a ≤ t) : ‖f n t‖ ≤ c n := by
    rw [Real.norm_eq_abs, ← one_mul |f n t|]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hμ n)) (abs_nonneg _)).trans
      (hmode_bound n t ht)
  have hmul_bound (n : ℕ) (t : ℝ) (ht : a ≤ t) : ‖μ n * f n t‖ ≤ c n := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hμ n)]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)).trans
      (hmode_bound n t ht)
  have hsum := hasDerivWithinAt_tsum_Ici hcs (hcs.add hcs) (fun n t _ => hderiv n t)
    (fun n => ((hg n).sub
      (continuous_const.mul (continuous_iff_continuousAt.mpr fun t =>
        (hderiv n t).continuousAt))).continuousOn)
    hf_bound (fun n t ht => (norm_sub_le _ _).trans
      (add_le_add (by simpa only [Real.norm_eq_abs] using hg_bound n t ht) (hmul_bound n t ht))) hx
  have hg_sum : Summable (fun n => g n x) :=
    Summable.of_norm_bounded hcs fun n => by simpa only [Real.norm_eq_abs] using hg_bound n x hx
  have hmul_sum : Summable (fun n => μ n * f n x) :=
    Summable.of_norm_bounded hcs fun n => hmul_bound n x hx
  rwa [Summable.tsum_sub hg_sum hmul_sum] at hsum

end NLW
