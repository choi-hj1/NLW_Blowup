module

public import NLW.Angular.HeatTrace
public import NLW.Angular.InhomogeneousHeat

import NLW.Angular.ModeSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The homogeneous spherical heat trace adjustment -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- The homogeneous adjustment with high-pass initial trace, summed over all
Legendre degrees of the time-independent spherical datum. -/
@[expose] noncomputable def angularHeatTraceAdjustment (r b a : ℝ) (F : Space → ℝ)
    (x : ℝ) (y : UnitSphere) : ℝ :=
  ∑' l, heatTraceMode (zonalEigen r l) b a (heatSourceMode (fun _ => F) y l a) x

private theorem heatTraceMode_uniform_bound {μ b a c x : ℝ}
    (hμ : 0 ≤ μ) (hb : 0 < b) (hx : a ≤ x) :
    |heatTraceMode μ b a c x| ≤ (b / 4) * |c| ∧
      |μ * heatTraceMode μ b a c x| ≤ (1 / 4) * |c| := by
  have hcut := spectralCutoff_mem_Icc (b * μ)
  have hcut₀ : 0 ≤ 1 - spectralCutoff (b * μ) := sub_nonneg.mpr hcut.2
  have hcut₁ : 1 - spectralCutoff (b * μ) ≤ 1 := sub_le_self _ hcut.1
  have he : Real.exp (-μ * (x - a)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ) (sub_nonneg.mpr hx))
  have heq := congrArg abs (neg_four_mul_heatTraceMode μ b a c x)
  rw [mul_assoc, abs_mul (-4 : ℝ), abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
    abs_mul (_ * _) c, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hcut₀)] at heq
  have hweighted : |μ * heatTraceMode μ b a c x| ≤ (1 / 4) * |c| := by
    apply (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 4)).mp
    rw [heq]
    calc
      _ ≤ 1 * |c| := mul_le_mul_of_nonneg_right
        (by simpa only [one_mul] using mul_le_mul he hcut₁ hcut₀ zero_le_one) (abs_nonneg _)
      _ = _ := by ring
  refine ⟨?_, hweighted⟩
  by_cases hgap : b * μ ≤ 1
  · have hone := spectralCutoff_eq_one (x := b * μ) (by rwa [abs_of_nonneg (mul_nonneg hb.le hμ)])
    simp only [heatTraceMode, hone, sub_self, mul_zero, zero_div, zero_mul, abs_zero]
    exact mul_nonneg (div_nonneg hb.le (by norm_num)) (abs_nonneg _)
  · calc
      |heatTraceMode μ b a c x| ≤ (b * μ) * |heatTraceMode μ b a c x| := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_of_not_ge hgap) (abs_nonneg _)
      _ = b * |μ * heatTraceMode μ b a c x| := by rw [abs_mul, abs_of_nonneg hμ, mul_assoc]
      _ ≤ b * ((1 / 4) * |c|) := mul_le_mul_of_nonneg_left hweighted hb.le
      _ = _ := by ring

private theorem summable_abs_trace_datum {F : Space → ℝ} (hf : ContDiff ℝ ∞ F)
    (y : UnitSphere) (a : ℝ) :
    Summable (fun l => |heatSourceMode (fun _ => F) y l a|) := by
  simpa only [heatSourceMode, Real.norm_eq_abs] using summable_norm_legendre_reconstruction hf y

/-- Both the trace adjustment and its eigenvalue-weighted mode series are
summable at every time on the forward half-line. -/
theorem angularHeatTraceAdjustment_summable {r b a x : ℝ} {F : Space → ℝ}
    (hf : ContDiff ℝ ∞ F) (hb : 0 < b) (hx : a ≤ x) (y : UnitSphere) :
    Summable (fun l => heatTraceMode (zonalEigen r l) b a (heatSourceMode (fun _ => F) y l a) x) ∧
      Summable (fun l => zonalEigen r l *
        heatTraceMode (zonalEigen r l) b a (heatSourceMode (fun _ => F) y l a) x) := by
  have hs := summable_abs_trace_datum hf y a
  have heig (l : ℕ) : 0 ≤ zonalEigen r l := by unfold zonalEigen; positivity
  constructor
  · exact (hs.mul_left (b / 4)).of_norm_bounded fun l => by
      rw [Real.norm_eq_abs]
      exact (heatTraceMode_uniform_bound (heig l) hb hx).1
  · exact (hs.mul_left (1 / 4 : ℝ)).of_norm_bounded fun l => by
      rw [Real.norm_eq_abs]
      exact (heatTraceMode_uniform_bound (heig l) hb hx).2

/-- The time derivative on the closed half-line is one quarter of the
high-pass heat multiplier applied to the trace datum. -/
theorem hasDerivWithinAt_angularHeatTraceAdjustment {r b a x : ℝ} {F : Space → ℝ}
    (hf : ContDiff ℝ ∞ F) (hb : 0 < b) (hx : a ≤ x) (y : UnitSphere) :
    HasDerivWithinAt (fun t => angularHeatTraceAdjustment r b a F t y)
      ((1 / 4) * ∑' l : ℕ, Real.exp (-(zonalEigen r l) * (x - a)) *
        (1 - spectralCutoff (b * zonalEigen r l)) * heatSourceMode (fun _ => F) y l a) (Ici a) x := by
  let c (l : ℕ) := heatSourceMode (fun _ => F) y l a
  let U (l : ℕ) := heatTraceMode (zonalEigen r l) b a (c l)
  let V (l : ℕ) (t : ℝ) := -(zonalEigen r l) * U l t
  have hc : Summable (fun l => |c l|) := summable_abs_trace_datum hf y a
  have heig (l : ℕ) : 0 ≤ zonalEigen r l := by unfold zonalEigen; positivity
  have hD (l : ℕ) (t : ℝ) : HasDerivAt (U l) (V l t) t :=
    hasDerivAt_heatTraceMode _ _ _ _ _
  have hcont (l : ℕ) : ContinuousOn (V l) (Ici a) :=
    (continuous_const.mul (continuous_iff_continuousAt.mpr fun t => (hD l t).continuousAt)).continuousOn
  have hU (l : ℕ) (t : ℝ) (ht : a ≤ t) : ‖U l t‖ ≤ (b / 4) * |c l| := by
    rw [Real.norm_eq_abs]
    exact (heatTraceMode_uniform_bound (heig l) hb ht).1
  have hV (l : ℕ) (t : ℝ) (ht : a ≤ t) : ‖V l t‖ ≤ (1 / 4) * |c l| := by
    change ‖-(zonalEigen r l) * U l t‖ ≤ _
    rw [Real.norm_eq_abs, neg_mul, abs_neg]
    exact (heatTraceMode_uniform_bound (heig l) hb ht).2
  have hderiv := hasDerivWithinAt_tsum_Ici (hc.mul_left (b / 4)) (hc.mul_left (1 / 4))
    (fun l t _ => hD l t) hcont hU hV hx
  refine hderiv.congr_deriv ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [← neg_four_mul_heatTraceMode (zonalEigen r l) b a (c l) x]
  dsimp only [V, U]
  ring

theorem hasDerivAt_angularHeatTraceAdjustment {r b a x : ℝ} {F : Space → ℝ}
    (hf : ContDiff ℝ ∞ F) (hb : 0 < b) (hx : a < x) (y : UnitSphere) :
    HasDerivAt (fun t => angularHeatTraceAdjustment r b a F t y)
      ((1 / 4) * ∑' l : ℕ, Real.exp (-(zonalEigen r l) * (x - a)) *
        (1 - spectralCutoff (b * zonalEigen r l)) * heatSourceMode (fun _ => F) y l a) x :=
  (hasDerivWithinAt_angularHeatTraceAdjustment hf hb hx.le y).hasDerivAt (Ici_mem_nhds hx)

/-- At the initial time the scaled derivative of the trace adjustment is the
original datum with its low-pass part removed. -/
theorem four_mul_derivWithin_angularHeatTraceAdjustment_initial {r b a : ℝ} {F : Space → ℝ}
    (hf : ContDiff ℝ ∞ F) (hb : 0 < b) (y : UnitSphere) :
    4 * derivWithin (fun t => angularHeatTraceAdjustment r b a F t y) (Ici a) a =
      F (y : Space) - ∑' l : ℕ, spectralCutoff (b * zonalEigen r l) *
        heatSourceMode (fun _ => F) y l a := by
  let c (l : ℕ) := heatSourceMode (fun _ => F) y l a
  have hrec : HasSum c (F (y : Space)) := hasSum_heatSourceMode (t := a) hf y
  have hlow : Summable (fun l => spectralCutoff (b * zonalEigen r l) * c l) := by
    apply (summable_abs_trace_datum hf y a).of_norm_bounded
    intro l
    have hc := spectralCutoff_mem_Icc (b * zonalEigen r l)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hc.2
  rw [(hasDerivWithinAt_angularHeatTraceAdjustment hf hb (a := a) (r := r) le_rfl y).derivWithin
    (uniqueDiffOn_Ici a a self_mem_Ici)]
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul, ← mul_assoc,
    show (4 : ℝ) * (1 / 4) = 1 by norm_num]
  change (∑' l, (1 - spectralCutoff (b * zonalEigen r l)) * c l) = _
  simp only [sub_mul, one_mul]
  rw [hrec.summable.tsum_sub hlow, hrec.tsum_eq]

/-- The trace adjustment tends to zero at late times, by a common summable
majorant and decay in each individual degree. -/
theorem tendsto_angularHeatTraceAdjustment_atTop {r b a : ℝ} {F : Space → ℝ}
    (hf : ContDiff ℝ ∞ F) (hb : 0 < b) (y : UnitSphere) :
    Tendsto (fun x => angularHeatTraceAdjustment r b a F x y) atTop (𝓝 0) := by
  let c (l : ℕ) := heatSourceMode (fun _ => F) y l a
  let U (x : ℝ) (l : ℕ) := heatTraceMode (zonalEigen r l) b a (c l) x
  have heig (l : ℕ) : 0 ≤ zonalEigen r l := by unfold zonalEigen; positivity
  have hlim (l : ℕ) : Tendsto (fun x => U x l) atTop (𝓝 0) := by
    by_cases hz : zonalEigen r l = 0
    · simp only [U, hz, heatTraceMode_zero]
      exact tendsto_const_nhds
    · have hpos : 0 < zonalEigen r l := lt_of_le_of_ne (heig l) (Ne.symm hz)
      have hrad : Tendsto (fun x : ℝ => zonalEigen r l * (x - a)) atTop atTop := by
        have hshift := tendsto_atTop_add_const_right atTop (-a) (tendsto_id (α := ℝ))
        simpa only [sub_eq_add_neg, id_eq] using hshift.const_mul_atTop hpos
      have hexp : Tendsto (fun x => Real.exp (-(zonalEigen r l) * (x - a))) atTop (𝓝 0) := by
        simpa only [neg_mul] using
          (show Tendsto (fun x : ℝ => Real.exp (-(zonalEigen r l * (x - a)))) atTop (𝓝 0) from
            Real.tendsto_exp_neg_atTop_nhds_zero.comp hrad)
      have hfactor : (fun x => U x l) =
          fun x => Real.exp (-(zonalEigen r l) * (x - a)) *
            (-(1 / 4) * (1 - spectralCutoff (b * zonalEigen r l)) / zonalEigen r l * c l) := by
        funext x
        unfold U heatTraceMode
        ring
      rw [hfactor]
      simpa only [zero_mul] using hexp.mul_const _
  have hdom : ∀ᶠ x in atTop, ∀ l, ‖U x l‖ ≤ (b / 4) * |c l| :=
    (eventually_ge_atTop a).mono fun x hx l => by
      rw [Real.norm_eq_abs]
      exact (heatTraceMode_uniform_bound (heig l) hb hx).1
  simpa only [angularHeatTraceAdjustment, U, c, tsum_zero] using
    tendsto_tsum_of_dominated_convergence ((summable_abs_trace_datum hf y a).mul_left (b / 4)) hlim hdom

end NLW
