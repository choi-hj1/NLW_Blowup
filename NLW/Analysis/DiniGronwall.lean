module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.ProjIcc

/-! # Grönwall's inequality for upper right Dini bounds

Subtracting the variation-of-constants solution reduces a continuously forced
inequality to Mathlib's homogeneous Grönwall comparison.
-/

public section

namespace NLW

open Filter Set
open scoped Interval Topology

private theorem le_of_upper_right_slope_le_of_hasDerivAt
    {f B g : ℝ → ℝ} {a b K : ℝ} (hf : ContinuousOn f (Icc a b))
    (hD : ∀ s ∈ Ico a b, ∀ r, K * f s + g s < r →
      ∀ᶠ z in 𝓝[>] s, slope f s z < r)
    (hB : ∀ s, HasDerivAt B (K * B s + g s) s) (ha : f a ≤ B a) :
    ∀ t ∈ Icc a b, f t ≤ B t := by
  let F (s : ℝ) := f s - B s
  have hBc : ContinuousOn B (Icc a b) :=
    fun s _ => (hB s).continuousAt.continuousWithinAt
  have hbound : ∀ t ∈ Icc a b, F t ≤ gronwallBound 0 K 0 (t - a) := by
    refine le_gronwallBound_of_liminf_deriv_right_le (f' := fun s => K * F s)
      (hf.sub hBc) ?_ (sub_nonpos.mpr ha) (fun _ _ => (add_zero _).ge)
    intro s hs r hr
    let ε := (r - K * F s) / 2
    have hε : 0 < ε := div_pos (sub_pos.mpr hr) zero_lt_two
    have hlim : Tendsto (slope B s) (𝓝[>] s) (𝓝 (K * B s + g s)) :=
      (hasDerivAt_iff_tendsto_slope_left_right.mp (hB s)).2
    have hnear : ∀ᶠ z in 𝓝[>] s, K * B s + g s - ε < slope B s z :=
      hlim (Ioi_mem_nhds (sub_lt_self _ hε))
    apply Eventually.frequently
    filter_upwards [hD s hs _ (lt_add_of_pos_right _ hε), hnear] with z hz₁ hz₂
    calc
      (z - s)⁻¹ * (F z - F s) = slope f s z + (-slope B s z) := by
        simp only [F, slope_def_module, smul_eq_mul]
        ring
      _ < K * f s + g s + ε + (-(K * B s + g s - ε)) :=
        add_lt_add hz₁ (neg_lt_neg hz₂)
      _ = r := by
        dsimp only [ε, F]
        ring
  intro t ht
  have h := hbound t ht
  rw [gronwallBound_ε0_δ0] at h
  exact sub_nonpos.mp h

/-- The forced Grönwall estimate used in the energy argument of the proof of Proposition 4.6. The
upper right Dini bound is expressed by requiring every strict upper bound on `K * f s + g s` to
eventually bound the right slopes at `s`. -/
theorem le_exp_mul_add_integral_of_upper_right_dini_le
    {f g : ℝ → ℝ} {a b K : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hD : ∀ s ∈ Ico a b, ∀ r, K * f s + g s < r →
      ∀ᶠ z in 𝓝[>] s, slope f s z < r) :
    ∀ t ∈ Icc a b, f t ≤ Real.exp (K * (t - a)) * f a +
      ∫ s in a..t, Real.exp (K * (t - s)) * g s := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  let G : ℝ → ℝ := IccExtend hab (fun s : Icc a b => g s)
  have hGc : Continuous G := hg.domRestrict.Icc_extend'
  have hG (s : ℝ) (hs : s ∈ Icc a b) : G s = g s :=
    IccExtend_of_mem hab (fun x : Icc a b => g x) hs
  let E (s : ℝ) := Real.exp (K * (s - a))
  let w (s : ℝ) := Real.exp (-(K * (s - a))) * G s
  let B (s : ℝ) := E s * (f a + ∫ x in a..s, w x)
  have hw : Continuous w :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)).neg).mul hGc
  have hE (s : ℝ) : HasDerivAt E (K * E s) s := by
    simpa only [E, id_eq, mul_one, mul_comm] using
      (((hasDerivAt_id s).sub_const a).const_mul K).exp
  have hEw (s : ℝ) : E s * w s = G s := by
    dsimp only [E, w]
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hB (s : ℝ) : HasDerivAt B (K * B s + G s) s := by
    have hcoeff :
        (K * E s) * (f a + ∫ x in a..s, w x) + E s * w s = K * B s + G s := by
      rw [hEw s, mul_assoc]
    rw [← hcoeff]
    exact (hE s).mul ((hw.integral_hasStrictDerivAt a s).hasDerivAt.const_add (f a))
  have ha : f a ≤ B a := by
    simp only [B, E, sub_self, mul_zero, Real.exp_zero, intervalIntegral.integral_same,
      add_zero, one_mul, le_refl]
  have hDG (s : ℝ) (hs : s ∈ Ico a b) (r : ℝ) (hr : K * f s + G s < r) :
      ∀ᶠ z in 𝓝[>] s, slope f s z < r := by
    rw [hG s (Ico_subset_Icc_self hs)] at hr
    exact hD s hs r hr
  calc
    f t ≤ B t := le_of_upper_right_slope_le_of_hasDerivAt hf hDG hB ha t ht
    _ = Real.exp (K * (t - a)) * f a +
        ∫ s in a..t, Real.exp (K * (t - s)) * g s := by
      change E t * (f a + ∫ s in a..t, w s) = _
      rw [mul_add, ← intervalIntegral.integral_const_mul]
      refine congrArg (fun x : ℝ => E t * f a + x) ?_
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      dsimp only [E, w]
      rw [hG s ⟨hs.1, hs.2.trans ht.2⟩, ← mul_assoc, ← Real.exp_add]
      rw [show K * (t - a) + -(K * (s - a)) = K * (t - s) by ring]

end NLW
