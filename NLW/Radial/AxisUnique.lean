module

public import NLW.Radial.IntegralODE
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Uniqueness from the radial origin -/

public section

open Set
open scoped Interval

namespace NLW

private noncomputable def radialCoefficient (α u : ℝ) : ℝ :=
  (1 - (1 + 2 * α) * u ^ 2) / (1 - u ^ 2)

private theorem continuousOn_radialCoefficient (α : ℝ) :
    ContinuousOn (radialCoefficient α) (Ioo (-1) 1) := by
  apply ((continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 2)))).div
    (continuousOn_const.sub (continuousOn_id.pow 2))
  intro u hu
  exact (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one u).mpr (abs_lt.mpr hu))).ne'

private theorem radialCoefficient_pos {α u : ℝ} (hα : α ∈ Ioo 0 1)
    (hu : u ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) : 0 < radialCoefficient α u := by
  have hu2 : u ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq' hu.1 hu.2
  have hα0 : 0 < α := hα.1
  have hα1 : α < 1 := hα.2
  unfold radialCoefficient
  apply div_pos
  · have h := mul_le_mul_of_nonneg_left hu2 (show 0 ≤ 1 + 2 * α by linarith)
    nlinarith
  · nlinarith

/-- For `0 < α < 1`, two continuous solutions of the radial equation on `[0, d]`
that vanish at the origin agree if both slopes take values in `[-1/2, 1/2]`. -/
theorem eqOn_of_regular_radial_ode {α d : ℝ} {v w : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hd : 0 ≤ d)
    (hvc : ContinuousOn v (Icc 0 d)) (hwc : ContinuousOn w (Icc 0 d))
    (hv0 : v 0 = 0) (hw0 : w 0 = 0)
    (hvb : ∀ x ∈ Icc 0 d, |v x| ≤ 1 / 2) (hwb : ∀ x ∈ Icc 0 d, |w x| ≤ 1 / 2)
    (hvd : ∀ x ∈ Ioo 0 d, DifferentiableAt ℝ v x)
    (hwd : ∀ x ∈ Ioo 0 d, DifferentiableAt ℝ w x)
    (hvode : ∀ x ∈ Ioo 0 d,
      (1 - (1 + 2 * α) * (v x) ^ 2) / (1 - (v x) ^ 2) * deriv v x =
        2 * (1 - α) - 2 * v x * (Real.cosh x / Real.sinh x))
    (hwode : ∀ x ∈ Ioo 0 d,
      (1 - (1 + 2 * α) * (w x) ^ 2) / (1 - (w x) ^ 2) * deriv w x =
        2 * (1 - α) - 2 * w x * (Real.cosh x / Real.sinh x)) :
    EqOn v w (Icc 0 d) := by
  let F := fun u : ℝ => ∫ z in (0 : ℝ)..u, radialCoefficient α z
  let J := Icc (-(1 / 2 : ℝ)) (1 / 2)
  have hJ : J ⊆ Ioo (-1 : ℝ) 1 := by
    intro u hu
    have hl : -(1 / 2 : ℝ) ≤ u := hu.1
    have hr : u ≤ 1 / 2 := hu.2
    exact ⟨by linarith, by linarith⟩
  have hF {u : ℝ} (hu : u ∈ J) : HasDerivAt F (radialCoefficient α u) u :=
    hasDerivAt_intervalIntegral_of_continuousOn_Ioo (continuousOn_radialCoefficient α)
      (by norm_num) (hJ hu)
  have hFc : ContinuousOn F J := fun _ hu => (hF hu).continuousAt.continuousWithinAt
  have hFm : StrictMonoOn F J := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hFc ?_
    intro u hu
    have huJ := interior_subset hu
    rw [(hF huJ).deriv]
    exact radialCoefficient_pos hα huJ
  have hvJ : MapsTo v (Icc 0 d) J := fun x hx => abs_le.mp (hvb x hx)
  have hwJ : MapsTo w (Icc 0 d) J := fun x hx => abs_le.mp (hwb x hx)
  let e := fun x : ℝ => (F (v x) - F (w x)) ^ 2
  have hec : ContinuousOn e (Icc 0 d) :=
    ((hFc.comp hvc hvJ).sub (hFc.comp hwc hwJ)).pow 2
  have hemi : AntitoneOn e (Icc 0 d) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hec ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      have hxc : x ∈ Icc 0 d := Ioo_subset_Icc_self hx
      exact (((hF (hvJ hxc)).differentiableAt.comp x (hvd x hx)).sub
        ((hF (hwJ hxc)).differentiableAt.comp x (hwd x hx))).pow 2 |>.differentiableWithinAt
    intro x hx
    rw [interior_Icc] at hx
    have hxc : x ∈ Icc 0 d := Ioo_subset_Icc_self hx
    have hv' := HasDerivAt.comp x (hF (hvJ hxc)) (hvd x hx).hasDerivAt
    have hw' := HasDerivAt.comp x (hF (hwJ hxc)) (hwd x hx).hasDerivAt
    have hvEq : radialCoefficient α (v x) * deriv v x = _ := hvode x hx
    have hwEq : radialCoefficient α (w x) * deriv w x = _ := hwode x hx
    have he' := (hv'.fun_sub hw').fun_pow 2
    rw [hvEq, hwEq] at he'
    change deriv (fun t => ((F ∘ v) t - (F ∘ w) t) ^ 2) x ≤ 0
    rw [he'.deriv]
    simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    have hs : 0 ≤ (F (v x) - F (w x)) * (v x - w x) := by
      rcases le_total (v x) (w x) with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (hFm.monotoneOn (hvJ hxc) (hwJ hxc) h)) (sub_nonpos.mpr h)
      · exact mul_nonneg
          (sub_nonneg.mpr (hFm.monotoneOn (hwJ hxc) (hvJ hxc) h)) (sub_nonneg.mpr h)
    have hcoth : 0 ≤ Real.cosh x / Real.sinh x :=
      div_nonneg (Real.cosh_pos x).le (Real.sinh_pos_iff.mpr hx.1).le
    convert neg_nonpos.mpr (mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) hs) hcoth) using 1
    ring
  intro x hx
  have hex : e x ≤ e 0 := hemi ⟨le_rfl, hd⟩ hx hx.1
  have he0 : e 0 = 0 := by simp [e, hv0, hw0]
  have hsq : (F (v x) - F (w x)) ^ 2 ≤ 0 := hex.trans_eq he0
  have hdiff : F (v x) - F (w x) = 0 := by nlinarith
  exact hFm.injOn (hvJ hx) (hwJ hx) (sub_eq_zero.mp hdiff)

end NLW
