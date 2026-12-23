module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-!
# Integral growth estimates

The integral Grönwall inequality with a continuous variable coefficient gives an
operator-norm estimate for solutions of inhomogeneous linear equations in Banach spaces.
-/

public section

open Set MeasureTheory

namespace NLW

private theorem hasDerivAt_integral_of_continuousOn {q : ℝ → ℝ} {a b x : ℝ}
    (hq : ContinuousOn q (Icc a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt (fun t => ∫ s in a..t, q s) (q x) x := by
  have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx.2.le
  exact intervalIntegral.integral_hasDerivAt_right
    ((hq.mono hsub).intervalIntegrable_of_Icc hx.1.le)
    ⟨Icc a b, Icc_mem_nhds hx.1 hx.2, hq.aestronglyMeasurable measurableSet_Icc⟩
    ((hq x (Ioo_subset_Icc_self hx)).continuousAt (Icc_mem_nhds hx.1 hx.2))

/-- Integral Grönwall inequality on a closed interval with a continuous nonnegative
coefficient. The function being bounded may take either sign. -/
theorem le_mul_exp_integral_of_le_add_integral {f k : ℝ → ℝ} {a b A : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hk : ContinuousOn k (Icc a b))
    (hk_nonneg : ∀ s ∈ Icc a b, 0 ≤ k s)
    (h : ∀ t ∈ Icc a b, f t ≤ A + ∫ s in a..t, k s * f s) :
    ∀ t ∈ Icc a b, f t ≤ A * Real.exp (∫ s in a..t, k s) := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  let K (x : ℝ) := ∫ s in a..x, k s
  let F (x : ℝ) := A + ∫ s in a..x, k s * f s
  have primitive_cont {q : ℝ → ℝ} (hq : ContinuousOn q (Icc a b)) :
      ContinuousOn (fun x => ∫ s in a..x, q s) (Icc a b) := by
    simpa only [uIcc_of_le hab] using
      (intervalIntegral.continuousOn_primitive_interval'
        (hq.intervalIntegrable_of_Icc hab) (a := a) left_mem_uIcc)
  have hK : ContinuousOn K (Icc a b) := primitive_cont hk
  have hF : ContinuousOn F (Icc a b) := continuousOn_const.add (primitive_cont (hk.mul hf))
  have hanti : AntitoneOn (fun x => Real.exp (-K x) * F x) (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      ((Real.continuous_exp.comp_continuousOn hK.neg).mul hF)
      (f' := fun x => Real.exp (-K x) * (k x * (f x - F x))) ?_ ?_
    · rw [interior_Icc]
      intro x hx
      have hK' : HasDerivAt K (k x) x := hasDerivAt_integral_of_continuousOn hk hx
      have hF' : HasDerivAt F (k x * f x) x :=
        (hasDerivAt_integral_of_continuousOn (hk.mul hf) hx).const_add A
      have hprod := (hK'.neg.exp.mul hF').hasDerivWithinAt (s := Ioo a b)
      convert hprod using 1
      change Real.exp (-K x) * (k x * (f x - F x)) =
        Real.exp (-K x) * -k x * F x + Real.exp (-K x) * (k x * f x)
      ring
    · rw [interior_Icc]
      intro x hx
      have hx' : x ∈ Icc a b := Ioo_subset_Icc_self hx
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (mul_nonpos_of_nonneg_of_nonpos (hk_nonneg x hx') (sub_nonpos.mpr (h x hx')))
  have hweighted : Real.exp (-K t) * F t ≤ A := by
    simpa only [K, F, intervalIntegral.integral_same, neg_zero, Real.exp_zero, add_zero,
      one_mul] using hanti ha ht ht.1
  have hcancel : Real.exp (-K t) * Real.exp (K t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    f t ≤ F t := h t ht
    _ = (Real.exp (-K t) * F t) * Real.exp (K t) := by
      rw [mul_comm (Real.exp (-K t)) (F t), mul_assoc, hcancel, mul_one]
    _ ≤ A * Real.exp (K t) :=
      mul_le_mul_of_nonneg_right hweighted (Real.exp_pos _).le

/-- A solution of `Y' = L(t)Y + g(t)` on a closed interval grows by at most the
exponential of the integrated operator norm, with the integrated forcing norm
added to the initial norm. The equation is required only on the open interval. -/
theorem norm_le_mul_exp_integral_of_hasDerivAt_linear
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Y g : ℝ → E} {L : ℝ → E →L[ℝ] E} {a b : ℝ}
    (hY : ContinuousOn Y (Icc a b)) (hL : ContinuousOn L (Icc a b))
    (hg : ContinuousOn g (Icc a b))
    (hderiv : ∀ s ∈ Ioo a b, HasDerivAt Y (L s (Y s) + g s) s) :
    ∀ t ∈ Icc a b,
      ‖Y t‖ ≤ (‖Y a‖ + ∫ s in a..t, ‖g s‖) * Real.exp (∫ s in a..t, ‖L s‖) := by
  intro t ht
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hfield : ContinuousOn (fun s => L s (Y s) + g s) (Icc a b) :=
    (hL.clm_apply hY).add hg
  apply le_mul_exp_integral_of_le_add_integral (hY.mono hsub).norm (hL.mono hsub).norm
    (fun s _ => norm_nonneg (L s)) _ t ⟨ht.1, le_rfl⟩
  intro x hx
  have hxt : Icc a x ⊆ Icc a t := Icc_subset_Icc_right hx.2
  have hxb : Icc a x ⊆ Icc a b := hxt.trans hsub
  have hfield_x := hfield.mono hxb
  have hL_Y_x : ContinuousOn (fun s => ‖L s‖ * ‖Y s‖) (Icc a x) :=
    (hL.norm.mul hY.norm).mono hxb
  have hg_x := hg.norm.mono hxb
  have hFTC : (∫ s in a..x, L s (Y s) + g s) = Y x - Y a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 (hY.mono hxb)
      (fun s hs => hderiv s ⟨hs.1, hs.2.trans_le (hx.2.trans ht.2)⟩)
      (hfield_x.intervalIntegrable_of_Icc hx.1)
  have hforcing : (∫ s in a..x, ‖g s‖) ≤ ∫ s in a..t, ‖g s‖ := by
    have hsub_xt : Icc x t ⊆ Icc a b := (Icc_subset_Icc_left hx.1).trans hsub
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_x.intervalIntegrable_of_Icc hx.1)
      ((hg.norm.mono hsub_xt).intervalIntegrable_of_Icc hx.2)]
    exact le_add_of_nonneg_right
      (intervalIntegral.integral_nonneg_of_forall hx.2 (fun s => norm_nonneg (g s)))
  calc
    ‖Y x‖ = ‖(∫ s in a..x, L s (Y s) + g s) + Y a‖ := by rw [hFTC, sub_add_cancel]
    _ ≤ ‖Y a‖ + ‖∫ s in a..x, L s (Y s) + g s‖ := by
      rw [add_comm ‖Y a‖]
      exact norm_add_le _ _
    _ ≤ ‖Y a‖ + ∫ s in a..x, ‖L s (Y s) + g s‖ :=
      add_le_add_right (intervalIntegral.norm_integral_le_integral_norm hx.1) _
    _ ≤ ‖Y a‖ + ∫ s in a..x, (‖L s‖ * ‖Y s‖ + ‖g s‖) := by
      apply add_le_add_right
      apply intervalIntegral.integral_mono_on hx.1
        (hfield_x.norm.intervalIntegrable_of_Icc hx.1)
        ((hL_Y_x.add hg_x).intervalIntegrable_of_Icc hx.1)
      intro s _
      exact (norm_add_le _ _).trans
        (add_le_add_left ((L s).le_opNorm (Y s)) _)
    _ = (‖Y a‖ + ∫ s in a..x, ‖g s‖) + ∫ s in a..x, ‖L s‖ * ‖Y s‖ := by
      rw [intervalIntegral.integral_add
        (hL_Y_x.intervalIntegrable_of_Icc hx.1) (hg_x.intervalIntegrable_of_Icc hx.1),
        add_comm (∫ s in a..x, ‖L s‖ * ‖Y s‖), ← add_assoc]
    _ ≤ (‖Y a‖ + ∫ s in a..t, ‖g s‖) + ∫ s in a..x, ‖L s‖ * ‖Y s‖ :=
      add_le_add_left (add_le_add_right hforcing _) _

end NLW
