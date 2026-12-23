module

public import NLW.Radial.Comparison
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import NLW.Radial.Reference
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Accumulated radial deficit and primitive variation -/

public section

open Set

namespace NLW

private theorem radial_deficit_le_exponential {α t : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (ht : 0 < t) (hlower : (1 - α) * radialReference t ≤ v t) :
    1 - v t ≤ α + 16 * Real.exp (-t) := by
  have href := (one_sub_radialReference_bounds ht.le).2
  have htail : (1 + t) * Real.exp (-2 * t) ≤ Real.exp (-t) := by
    calc
      _ ≤ Real.exp t * Real.exp (-2 * t) := mul_le_mul_of_nonneg_right
        (by simpa only [add_comm] using Real.add_one_le_exp t) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have htail' : 16 * (1 + t) * Real.exp (-2 * t) ≤ 16 * Real.exp (-t) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left htail (by norm_num)
  calc
    _ ≤ 1 - (1 - α) * radialReference t := sub_le_sub_left hlower 1
    _ = α + (1 - α) * (1 - radialReference t) := by ring
    _ ≤ α + (1 - radialReference t) := add_le_add_right
      (mul_le_of_le_one_left (sub_nonneg.mpr (radialReference_lt_one ht).le)
        (sub_le_self 1 hα.le)) α
    _ ≤ _ := add_le_add_right (href.trans htail') α

private theorem integral_exp_neg_le_one (x : ℝ) : (∫ t in (0 : ℝ)..x, Real.exp (-t)) ≤ 1 := by
  have hD (t : ℝ) : HasDerivAt (fun y => -Real.exp (-y)) (Real.exp (-t)) t := by
    simpa only [mul_neg, mul_one, neg_neg] using ((hasDerivAt_neg t).exp).fun_neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t)
    ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 x), neg_zero, Real.exp_zero]
  linarith only [Real.exp_nonneg (-x)]

/-- The integral of the radial deficit is bounded by `α * x + 16` on the
nonnegative half-line. -/
theorem integral_radial_deficit_le {α x : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hx : 0 ≤ x) (hv : ContinuousOn v (Ici 0))
    (hlower : ∀ t > 0, (1 - α) * radialReference t ≤ v t) :
    (∫ t in (0 : ℝ)..x, 1 - v t) ≤ α * x + 16 := by
  have hdef : ContinuousOn (fun t => 1 - v t) (Icc 0 x) :=
    (continuousOn_const.sub hv).mono Icc_subset_Ici_self
  have he : Continuous (fun t : ℝ => 16 * Real.exp (-t)) :=
    continuous_const.mul (Real.continuous_exp.comp continuous_neg)
  have hg : Continuous (fun t : ℝ => α + 16 * Real.exp (-t)) := continuous_const.add he
  calc
    _ ≤ ∫ t in (0 : ℝ)..x, α + 16 * Real.exp (-t) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hx (hdef.intervalIntegrable_of_Icc hx)
        (hg.intervalIntegrable 0 x) fun t ht => radial_deficit_le_exponential hα ht.1 (hlower t ht.1)
    _ = α * x + 16 * (∫ t in (0 : ℝ)..x, Real.exp (-t)) := by
      rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 x)
        (he.intervalIntegrable 0 x), intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
      rw [sub_zero, smul_eq_mul, mul_comm x α]
    _ ≤ _ := by linarith only [integral_exp_neg_le_one x]

/-- The variation of the primitive after subtracting the linear function is
at most `α * x + 16` between any two points of `[0, x]`. -/
theorem radial_primitive_variation_le {α x y z : ℝ} {v g : ℝ → ℝ}
    (hα : 0 < α) (hx : 0 ≤ x) (hv : ContinuousOn v (Ici 0))
    (hlower : ∀ t > 0, (1 - α) * radialReference t ≤ v t)
    (hupper : ∀ t > 0, v t ≤ 1) (hg : ∀ t ≥ 0, HasDerivAt g (v t) t)
    (hy : y ∈ Icc 0 x) (hz : z ∈ Icc 0 x) :
    |(g y - y) - (g z - z)| ≤ α * x + 16 := by
  let G := fun t => t - g t
  have hD (t : ℝ) (ht : 0 ≤ t) : HasDerivAt G (1 - v t) t :=
    (hasDerivAt_id' t).fun_sub (hg t ht)
  have hG : ContinuousOn G (Ici 0) := fun t ht => (hD t ht).continuousAt.continuousWithinAt
  have hmono : MonotoneOn G (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => 1 - v t) (convex_Ici 0) hG ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht
      exact (hD t ht.le).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact sub_nonneg.mpr (hupper t ht)
  have hdef : ContinuousOn (fun t => 1 - v t) (Icc 0 x) :=
    (continuousOn_const.sub hv).mono Icc_subset_Ici_self
  have hFTC : (∫ t in (0 : ℝ)..x, 1 - v t) = G x - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx (hG.mono Icc_subset_Ici_self)
      (fun t ht => hD t ht.1.le) (hdef.intervalIntegrable_of_Icc hx)
  have hbound := integral_radial_deficit_le hα hx hv hlower
  rw [hFTC] at hbound
  have h0y := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy.1) hy.1
  have hyx := hmono (mem_Ici.mpr hy.1) (mem_Ici.mpr hx) hy.2
  have h0z := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hz.1) hz.1
  have hzx := hmono (mem_Ici.mpr hz.1) (mem_Ici.mpr hx) hz.2
  rw [show (g y - y) - (g z - z) = G z - G y by dsimp only [G]; ring]
  exact abs_le.mpr ⟨by linarith only [hbound, h0z, hyx], by linarith only [hbound, h0y, hzx]⟩

end NLW

end
