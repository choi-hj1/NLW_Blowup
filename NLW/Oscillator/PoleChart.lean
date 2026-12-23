module

public import NLW.Oscillator.PoleIntegral
public import NLW.Oscillator.PulseVertical

import NLW.Oscillator.StripInverse
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Local coordinates at the upper pole -/

public section

open Filter Set MeasureTheory
open scoped Interval Topology

namespace NLW

/-- The vertical pulse displacement from the upper endpoint equals the sine-power tail. -/
theorem complexPulseMap_vertical_sub_stripWidth_eq_integral {s h : ℝ}
    (hs : 0 ≤ s) (hs' : s < 1 / 2) (hh : 0 < h) (hh' : h ≤ Real.pi / 2) :
    Complex.I * (complexPulseMap s (Complex.I * ((Real.pi / 2 - h : ℝ) : ℂ)) -
      Complex.I * (stripWidth s : ℂ)) =
      (↑(∫ t in (0 : ℝ)..h, Real.sin t ^ (-2 * s)) : ℂ) := by
  let b := Real.pi / 2 - h
  have hb : b ∈ Ico 0 (Real.pi / 2) := ⟨sub_nonneg.mpr hh', sub_lt_self _ hh⟩
  have hint := intervalIntegrable_stripWidth_integrand hs hs'
  have hleft := hint.mono_set (by
    rw [uIcc_of_le hb.1, uIcc_of_le Real.pi_div_two_pos.le]
    exact Icc_subset_Icc_right hb.2.le)
  have hright := hint.mono_set (by
    rw [uIcc_of_le hb.2.le, uIcc_of_le Real.pi_div_two_pos.le]
    exact Icc_subset_Icc_left hb.1)
  have hadd := intervalIntegral.integral_add_adjacent_intervals hleft hright
  have hreflect : (∫ t in (0 : ℝ)..h, Real.sin t ^ (-2 * s)) =
      ∫ v in b..(Real.pi / 2), Real.cos v ^ (-2 * s) := by
    simpa only [Real.cos_pi_div_two_sub, sub_zero, b] using
      (intervalIntegral.integral_comp_sub_left (a := 0) (b := h)
        (fun v => Real.cos v ^ (-2 * s)) (Real.pi / 2))
  change Complex.I * (complexPulseMap s (Complex.I * (b : ℂ)) -
    Complex.I * (stripWidth s : ℂ)) = _
  rw [mul_comm Complex.I (b : ℂ), complexPulseMap_ofReal_mul_I s hb, stripWidth,
    ← hadd, Complex.ofReal_add, hreflect, mul_add, sub_add_eq_sub_sub, sub_self, zero_sub, mul_neg,
    ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]

private theorem poleG_ofReal {u : ℝ} (hu : 0 ≤ 1 - u ^ 2) :
    poleG (u : ℂ) = (((1 - u ^ 2) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) := by
  rw [Complex.ofReal_cpow hu, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, poleG]

/-- The monotone sine substitution is valid on the full interval with lower endpoint zero. -/
theorem integral_sin_rpow_eq_integral {s h : ℝ} (hh : 0 ≤ h) (hh' : h < Real.pi / 2) :
    (∫ t in (0 : ℝ)..h, Real.sin t ^ (-2 * s)) =
      ∫ u in (0 : ℝ)..Real.sin h, u ^ (-2 * s) * (1 - u ^ 2) ^ (-(1 / 2) : ℝ) := by
  let g (u : ℝ) := u ^ (-2 * s) * (1 - u ^ 2) ^ (-(1 / 2) : ℝ)
  have hcos (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) h) : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr Real.pi_div_two_pos).trans ht.1, ht.2.trans hh'⟩
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := h) (g := g) Real.continuous_sin.continuousOn
    (fun t _ => Real.hasDerivAt_sin t)
    (fun t ht => (hcos t (by simpa only [min_eq_left hh, max_eq_right hh] using ht)).le)
  rw [Real.sin_zero] at hsub
  rw [← hsub]
  apply intervalIntegral.integral_congr_Ioo_of_le hh
  intro t ht
  have hc := hcos t ht
  have he : 1 - Real.sin t ^ 2 = Real.cos t ^ 2 := by
    linarith only [Real.sin_sq_add_cos_sq t]
  change Real.sin t ^ (-2 * s) = g (Real.sin t) * Real.cos t
  dsimp only [g]
  rw [he, ← Real.rpow_two, ← Real.rpow_mul hc.le,
    show (2 * -(1 / 2) : ℝ) = -1 by norm_num, Real.rpow_neg_one,
    mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- The upper vertical trace has the exact normalized pole factor at `q = sin h`. -/
theorem complexPulseMap_poleChart_ofReal {s h : ℝ} (hs : 0 ≤ s) (hs' : s < 1 / 2)
    (hh : 0 < h) (hh' : h < Real.pi / 2) (hq : Real.sin h ≤ 1 / 4) :
    let q := Real.sin h
    Complex.I * (complexPulseMap s (Complex.I * ((Real.pi / 2 - h : ℝ) : ℂ)) -
      Complex.I * (stripWidth s : ℂ)) =
      (↑(q ^ (1 - 2 * s)) : ℂ) * poleA s (q : ℂ) / ((1 - 2 * s : ℝ) : ℂ) := by
  dsimp only
  let q := Real.sin h
  have hqpos : 0 < q := Real.sin_pos_of_pos_of_lt_pi hh
    (hh'.trans (by linarith only [Real.pi_pos]))
  have ha : ((1 - 2 * s : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show (1 - 2 * s : ℝ) ≠ 0 by linarith only [hs'])
  have hnorm : ‖(q : ℂ)‖ ≤ 1 / 4 := by
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hqpos]
  rw [complexPulseMap_vertical_sub_stripWidth_eq_integral hs hs' hh hh'.le,
    integral_sin_rpow_eq_integral hh.le hh', poleA_eq_integral hs' hnorm]
  let g (u : ℝ) := u ^ (-2 * s) * (1 - u ^ 2) ^ (-(1 / 2) : ℝ)
  have hscale : (∫ u in (0 : ℝ)..q, g u) =
      q * ∫ t in (0 : ℝ)..1, g (q * t) := by
    simpa only [mul_zero, mul_one, smul_eq_mul] using
      (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) g q).symm
  change (↑(∫ u in (0 : ℝ)..q, g u) : ℂ) = _
  rw [hscale, Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
  have hint : (∫ t in (0 : ℝ)..1, (↑(g (q * t)) : ℂ)) =
      (↑(q ^ (-2 * s)) : ℂ) *
        ∫ t in (0 : ℝ)..1, (↑(t ^ (-2 * s)) : ℂ) * poleG ((t : ℂ) * q) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro t ht
    have hqt : 0 ≤ q * t := mul_nonneg hqpos.le ht.1.le
    have hqt' : q * t ≤ 1 := (mul_le_of_le_one_right hqpos.le ht.2.le).trans
      (hq.trans (by norm_num))
    have hbase : 0 ≤ 1 - (q * t) ^ 2 := by
      nlinarith only [hqt, hqt', mul_nonneg hqt (sub_nonneg.mpr hqt')]
    dsimp only [g]
    rw [Real.mul_rpow hqpos.le ht.1.le, Complex.ofReal_mul, Complex.ofReal_mul,
      mul_comm (t : ℂ) (q : ℂ), ← Complex.ofReal_mul q t, poleG_ofReal hbase, mul_assoc]
  have hpow : q * q ^ (-2 * s) = q ^ (1 - 2 * s) := by
    calc
      q * q ^ (-2 * s) = q ^ (1 : ℝ) * q ^ (-2 * s) := by rw [Real.rpow_one]
      _ = q ^ (1 + -2 * s) := (Real.rpow_add hqpos _ _).symm
      _ = _ := by congr 1; ring
  rw [hint, ← mul_assoc, ← Complex.ofReal_mul, hpow]
  apply (eq_div_iff ha).2
  ring

/-- Complex sine has a holomorphic local inverse fixing zero, with both inverse identities
on the indicated neighborhoods. -/
theorem exists_analyticOnNhd_inverse_sin_ball :
    ∃ r : ℝ, 0 < r ∧ ∃ g : ℂ → ℂ,
      AnalyticOnNhd ℂ g (Metric.ball 0 r) ∧ g 0 = 0 ∧
      (∀ q ∈ Metric.ball 0 r, Complex.sin (g q) = q) ∧
      ∀ z, ‖z‖ < r → Complex.sin z ∈ Metric.ball 0 r → g (Complex.sin z) = z := by
  have hnear : ∀ᶠ z : ℂ in nhds 0, ‖Complex.cos z - 1‖ < 1 / 2 := by
    have hc : Continuous fun z : ℂ => ‖Complex.cos z - 1‖ :=
      (Complex.continuous_cos.sub continuous_const).norm
    apply hc.continuousAt.eventually_lt continuousAt_const
    simp
  obtain ⟨R, hR, hcos⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  have hhalf : 0 < R / 2 := half_pos hR
  have hd (z : ℂ) (_ : z ∈ Metric.closedBall (0 : ℂ) (R / 2)) :
      DifferentiableAt ℂ Complex.sin z := Complex.differentiable_sin z
  have hb (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) (R / 2)) :
      ‖deriv Complex.sin z - 1‖ ≤ 1 / 2 := by
    rw [(Complex.hasDerivAt_sin z).deriv]
    exact (hcos z (Metric.closedBall_subset_ball (half_lt_self hR) hz)).le
  obtain ⟨g, hg, hginv⟩ := exists_analyticOnNhd_inverse_ball_of_norm_deriv_sub_one_le
    hhalf (show (1 / 2 : ℝ) < 1 by norm_num) hd hb
  rw [Complex.sin_zero] at hg hginv
  have hr : 0 < (1 - 1 / 2 : ℝ) * (R / 2) := mul_pos (by norm_num) hhalf
  have hsmall : (1 - 1 / 2 : ℝ) * (R / 2) ≤ R / 2 := by linarith only [hR]
  have hleft (z : ℂ) (hz : ‖z‖ < (1 - 1 / 2) * (R / 2))
      (hw : Complex.sin z ∈ Metric.ball 0 ((1 - 1 / 2) * (R / 2))) :
      g (Complex.sin z) = z := by
    have hgz := hginv _ hw
    have hz' : z ∈ Metric.closedBall (0 : ℂ) (R / 2) := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hz.le.trans hsmall
    have hlow := one_sub_mul_norm_sub_le_of_norm_deriv_sub_one_le
      (convex_closedBall (0 : ℂ) (R / 2)) hd hb (Metric.ball_subset_closedBall hgz.1) hz'
    rw [hgz.2.1, sub_self, norm_zero] at hlow
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_right hlow (by norm_num)) (norm_nonneg _)))
  refine ⟨_, hr, g, hg, ?_, fun q hq => (hginv q hq).2.1, hleft⟩
  simpa only [Complex.sin_zero] using hleft 0 (by simpa only [norm_zero] using hr)
    (by simpa only [Complex.sin_zero] using Metric.mem_ball_self hr)

private theorem isPreconnected_slit_disk {r c : ℝ} (hc : 0 < c) (hcr : c < r) :
    IsPreconnected (Metric.ball (0 : ℂ) r ∩ Complex.slitPlane) := by
  have hcb : (c : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hc] using hcr
  have hcs : (c : ℂ) ∈ Metric.ball (0 : ℂ) r ∩ Complex.slitPlane :=
    ⟨hcb, Complex.ofReal_mem_slitPlane.mpr hc⟩
  have hstar : StarConvex ℝ (c : ℂ) (Metric.ball (0 : ℂ) r ∩ Complex.slitPlane) := by
    apply (starConvex_iff_forall_pos hcs).mpr
    intro z hz a b ha hb hab
    refine ⟨convex_ball (0 : ℂ) r hcb hz.1 ha.le hb.le hab, ?_⟩
    rw [Complex.mem_slitPlane_iff]
    by_cases hi : z.im = 0
    · have hzre := (Complex.mem_slitPlane_iff.mp hz.2).resolve_right (fun h => h hi)
      left
      simpa only [Complex.add_re, Complex.smul_re, Complex.ofReal_re, smul_eq_mul] using
        add_pos (mul_pos ha hc) (mul_pos hb hzre)
    · right
      simpa only [Complex.add_im, Complex.smul_im, Complex.ofReal_im, smul_eq_mul,
        mul_zero, zero_add] using mul_ne_zero hb.ne' hi
  exact (hstar.isPathConnected hcs).isConnected.isPreconnected

/-- The upper pole has a holomorphic coordinate chart on a disk, and the normalized
pulse displacement has the principal-power formula throughout the slit disk. -/
theorem exists_analyticOnNhd_poleChart :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ ∃ x : ℂ → ℂ,
      AnalyticOnNhd ℂ x (Metric.ball 0 r) ∧ x 0 = (Real.pi / 2 : ℂ) * Complex.I ∧
      (∀ q ∈ Metric.ball 0 r,
        Complex.cosh (x q) = q ∧
          Complex.I * Complex.sinh (x q - (Real.pi / 2 : ℂ) * Complex.I) = q) ∧
      (∀ h : ℝ, 0 < h → h < r →
        x (Real.sin h : ℂ) = Complex.I * ((Real.pi / 2 - h : ℝ) : ℂ)) ∧
      MapsTo x (Metric.ball 0 r ∩ Complex.slitPlane) slitPulseStrip ∧
      ∀ s : ℝ, 0 ≤ s → s < 1 / 2 → ∀ q ∈ Metric.ball 0 r ∩ Complex.slitPlane,
        Complex.I * (complexPulseMap s (x q) - Complex.I * (stripWidth s : ℂ)) =
          q ^ ((1 - 2 * s : ℝ) : ℂ) * poleA s q / ((1 - 2 * s : ℝ) : ℂ) := by
  obtain ⟨R, hR, g, hg, hg0, hright, hleft⟩ := exists_analyticOnNhd_inverse_sin_ball
  have hgc : ContinuousAt g 0 := (hg _ (Metric.mem_ball_self hR)).continuousAt
  have hnear : ∀ᶠ q in 𝓝 (0 : ℂ), ‖g q‖ < Real.pi / 2 := by
    apply hgc.norm.eventually_lt continuousAt_const
    simpa only [hg0, norm_zero] using Real.pi_div_two_pos
  obtain ⟨ε, hε, hbound⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  let r := min (min R ε) (min (Real.pi / 2) (1 / 4))
  have hr : 0 < r := lt_min (lt_min hR hε) (lt_min Real.pi_div_two_pos (by norm_num))
  have hrR : r ≤ R := (min_le_left _ _).trans (min_le_left _ _)
  have hrε : r ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  have hrπ : r ≤ Real.pi / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr₄ : r ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let x (q : ℂ) := ((Real.pi / 2 : ℂ) - g q) * Complex.I
  have hx : AnalyticOnNhd ℂ x (Metric.ball 0 r) := fun q hq =>
    (analyticAt_const.sub (hg _ (Metric.ball_subset_ball hrR hq))).mul analyticAt_const
  have hxcosh (q : ℂ) (hq : q ∈ Metric.ball 0 r) : Complex.cosh (x q) = q := by
    dsimp only [x]
    rw [Complex.cosh_mul_I, Complex.cos_pi_div_two_sub, hright _ (Metric.ball_subset_ball hrR hq)]
  have hxim (q : ℂ) (hq : q ∈ Metric.ball 0 r) : |(x q).im| < Real.pi := by
    have hgn := hbound q (Metric.ball_subset_ball hrε hq)
    have hre := abs_lt.mp ((Complex.abs_re_le_norm (g q)).trans_lt hgn)
    have he : (x q).im = Real.pi / 2 - (g q).re := by
      simp [x]
    rw [he, abs_lt]
    constructor <;> linarith only [hre.1, hre.2, Real.pi_pos]
  have hxreal (h : ℝ) (hh : 0 < h) (hhr : h < r) :
      x (Real.sin h : ℂ) = Complex.I * ((Real.pi / 2 - h : ℝ) : ℂ) := by
    have hsin : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi hh
      ((hhr.trans_le hrπ).trans (by linarith only [Real.pi_pos]))
    have hsinr := (Real.sin_le hh.le).trans_lt hhr
    have hin : g (Real.sin h : ℂ) = (h : ℂ) := by
      rw [Complex.ofReal_sin]
      apply hleft
      · simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh] using hhr.trans_le hrR
      · rw [← Complex.ofReal_sin]
        simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hsin] using hsinr.trans_le hrR
    simp only [x, hin, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat]
    exact mul_comm _ _
  have hxslit : MapsTo x (Metric.ball 0 r ∩ Complex.slitPlane) slitPulseStrip := by
    intro q hq
    apply (cosh_mem_slitPlane_iff_of_abs_im_lt_pi (hxim q hq.1)).mp
    rw [hxcosh q hq.1]
    exact hq.2
  refine ⟨r, hr, hr₄, x, hx, by simp [x, hg0], ?_, hxreal, hxslit, ?_⟩
  · intro q hq
    refine ⟨hxcosh q hq, ?_⟩
    rw [show x q - (Real.pi / 2 : ℂ) * Complex.I = -(g q * Complex.I) by
        dsimp only [x]; ring,
      Complex.sinh_neg, Complex.sinh_mul_I, hright _ (Metric.ball_subset_ball hrR hq),
      mul_neg, mul_comm q Complex.I, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
  intro s hs hs'
  let U := Metric.ball (0 : ℂ) r ∩ Complex.slitPlane
  let f (q : ℂ) := Complex.I * (complexPulseMap s (x q) - Complex.I * (stripWidth s : ℂ))
  let p (q : ℂ) := q ^ ((1 - 2 * s : ℝ) : ℂ) * poleA s q / ((1 - 2 * s : ℝ) : ℂ)
  have hU : IsOpen U := Metric.isOpen_ball.inter Complex.isOpen_slitPlane
  have hf : AnalyticOnNhd ℂ f U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro q hq
    exact (((hasDerivAt_complexPulseMap_of_mem_slitPulseStrip s (hxslit hq)).differentiableAt.comp q
      (hx q hq.1).differentiableAt).sub_const _ |>.const_mul _).differentiableWithinAt
  have hp : AnalyticOnNhd ℂ p U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro q hq
    have hq' : q ∈ Metric.ball (0 : ℂ) r ∩ Complex.slitPlane := hq
    have hball := Metric.ball_subset_ball (hr₄.trans (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)) hq'.1
    exact (((differentiableAt_id.cpow_const hq'.2).mul
      (analyticOnNhd_poleA (hs'.trans (by norm_num)) q hball).differentiableAt).div_const
        _).differentiableWithinAt
  have hreal {h : ℝ} (hh : 0 < h) (hhr : h < r) :
      f (Real.sin h : ℂ) = p (Real.sin h : ℂ) := by
    have hhπ := hhr.trans_le hrπ
    have hsin : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi hh
      (hhπ.trans (by linarith only [Real.pi_pos]))
    have hsinr := (Real.sin_le hh.le).trans_lt hhr
    dsimp only [f, p]
    rw [hxreal h hh hhr, ← Complex.ofReal_cpow hsin.le]
    exact complexPulseMap_poleChart_ofReal hs hs' hh hhπ (hsinr.le.trans hr₄)
  let h₀ := r / 2
  have hh₀ : 0 < h₀ := half_pos hr
  have hh₀r : h₀ < r := half_lt_self hr
  have hc : 0 < Real.sin h₀ := Real.sin_pos_of_pos_of_lt_pi hh₀
    ((hh₀r.trans_le hrπ).trans (by linarith only [Real.pi_pos]))
  have hcr : Real.sin h₀ < r := (Real.sin_le hh₀.le).trans_lt hh₀r
  have hcenter : (Real.sin h₀ : ℂ) ∈ U := by
    refine ⟨?_, Complex.ofReal_mem_slitPlane.mpr hc⟩
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hc] using hcr
  have ht : Tendsto (fun h : ℝ => (Real.sin h : ℂ)) (𝓝[>] h₀) (𝓝[≠] (Real.sin h₀ : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(Complex.continuous_ofReal.comp Real.continuous_sin).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hh₀r] with h hh
    have hslt := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      ((neg_lt_zero.mpr Real.pi_div_two_pos).le.trans hh₀.le) (hh.2.le.trans hrπ) hh.1
    exact fun he => hslt.ne (Complex.ofReal_inj.mp he).symm
  have heq : ∃ᶠ z in 𝓝[≠] (Real.sin h₀ : ℂ), f z = p z := by
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [Ioo_mem_nhdsGT hh₀r] with h hh
    exact hreal (hh₀.trans hh.1) hh.2
  exact hf.eqOn_of_preconnected_of_frequently_eq hp (isPreconnected_slit_disk hc hcr) hcenter heq

end NLW
