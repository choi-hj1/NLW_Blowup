module

public import NLW.Oscillator.PoleContinuation

import NLW.Oscillator.PoleInverseVariation
import NLW.Oscillator.StripInverse
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Uniform parameter estimates for the pulse preimage near the upper pole -/

public section

open Filter Metric Set
open scoped Topology

namespace NLW

private theorem norm_sub_le_of_tendsto_halfDisk {r C : ℝ} {f : ℂ → ℂ} {a : ℂ}
    (hf : Tendsto f (𝓝[{w : ℂ | 0 < w.re ∧ ‖w‖ < r}] 0) (𝓝 a))
    (hd : ∀ w : ℂ, 0 < w.re → ‖w‖ < r →
      DifferentiableAt ℂ f w ∧ ‖deriv f w‖ ≤ C)
    {w : ℂ} (hw : 0 < w.re) (hwr : ‖w‖ < r) :
    ‖f w - a‖ ≤ C * ‖w‖ := by
  let U := {z : ℂ | 0 < z.re ∧ ‖z‖ < r}
  have hr : 0 < r := (norm_nonneg w).trans_lt hwr
  have hU : Convex ℝ U := by
    have he : U = {z : ℂ | 0 < z.re} ∩ ball 0 r := by
      ext z
      simp only [U, mem_inter_iff, mem_ofPred_eq, mem_ball, dist_zero_right]
    rw [he]
    exact (convex_halfSpace_re_gt 0).inter (convex_ball (0 : ℂ) r)
  have hcl : (0 : ℂ) ∈ closure U := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let d := min (r / 2) (ε / 2)
    have hd₀ : 0 < d := lt_min (half_pos hr) (half_pos hε)
    have hdr : d < r := (min_le_left _ _).trans_lt (half_lt_self hr)
    have hdε : d < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
    refine ⟨(d : ℂ), ⟨by simpa only [Complex.ofReal_re] using hd₀, ?_⟩, ?_⟩
    · simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd₀] using hdr
    · simpa only [dist_zero_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd₀] using hdε
  have : NeBot (𝓝[U] (0 : ℂ)) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hleft : Tendsto (fun z => ‖f w - f z‖) (𝓝[U] (0 : ℂ)) (𝓝 ‖f w - a‖) :=
    (tendsto_const_nhds.sub hf).norm
  have hid : Tendsto (fun z : ℂ => z) (𝓝[U] (0 : ℂ)) (𝓝 0) := nhdsWithin_le_nhds
  have hright : Tendsto (fun z => C * ‖w - z‖) (𝓝[U] (0 : ℂ)) (𝓝 (C * ‖w‖)) := by
    simpa only [sub_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.sub hid).norm
  refine le_of_tendsto_of_tendsto hleft hright (eventually_mem_nhdsWithin.mono ?_)
  intro z hz
  exact Convex.norm_image_sub_le_of_norm_deriv_le (s := U)
    (fun v hv => (hd v hv.1 hv.2).1) (fun v hv => (hd v hv.1 hv.2).2) hU hz ⟨hw, hwr⟩

private theorem exists_cosh_upper_pole_lower_bound :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {x y : ℂ},
      ‖x - (Real.pi / 2 : ℂ) * Complex.I‖ ≤ ρ →
      ‖y - (Real.pi / 2 : ℂ) * Complex.I‖ ≤ ρ →
      (1 / 2 : ℝ) * ‖x - y‖ ≤ ‖Complex.cosh x - Complex.cosh y‖ := by
  let a := (Real.pi / 2 : ℂ) * Complex.I
  let f := fun z : ℂ => -Complex.I * Complex.cosh z
  have hsinh : Complex.sinh a = Complex.I := by
    simp only [a, Complex.sinh_mul_I, Complex.sin_pi_div_two, one_mul]
  have hd (z : ℂ) : HasDerivAt f (-Complex.I * Complex.sinh z) z :=
    (Complex.hasDerivAt_cosh z).const_mul _
  have hcont : Continuous (fun z : ℂ => ‖-Complex.I * Complex.sinh z - 1‖) :=
    ((Complex.continuous_sinh.const_mul _).sub continuous_const).norm
  have hz : ‖-Complex.I * Complex.sinh a - 1‖ = 0 := by
    rw [hsinh, neg_mul, Complex.I_mul_I, neg_neg, sub_self, norm_zero]
  have hn : {z : ℂ | ‖-Complex.I * Complex.sinh z - 1‖ < 1 / 2} ∈ 𝓝 a :=
    (isOpen_lt hcont continuous_const).mem_nhds (by
      change ‖-Complex.I * Complex.sinh a - 1‖ < _
      rw [hz]
      norm_num)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨ε / 2, half_pos hε, fun {x y} hx hy => ?_⟩
  have h := one_sub_mul_norm_sub_le_of_norm_deriv_sub_one_le
    (δ := (1 : ℝ) / 2) (convex_closedBall a (ε / 2))
    (fun z _ => (hd z).differentiableAt)
    (fun z hz => by
      rw [(hd z).deriv]
      exact le_of_lt (hball (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (half_lt_self hε)))))
    (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hx))
    (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hy))
  have hnorm : ‖f x - f y‖ = ‖Complex.cosh x - Complex.cosh y‖ := by
    simp only [f, ← mul_sub, norm_mul, norm_neg, Complex.norm_I, one_mul]
  rw [hnorm, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h
  exact h

private theorem norm_mul_one_add_abs_log_le_one {u : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1) :
    u * (1 + |Real.log u|) ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [Real.log_inv] at h
  have hm := mul_le_mul_of_nonneg_left h hu.le
  rw [mul_sub, mul_inv_cancel₀ hu.ne', mul_one] at hm
  rw [abs_of_nonpos (Real.log_nonpos hu.le hu₁)]
  linarith only [hm]

/-- Two pole branches on a common right half-disk obey a logarithmically weighted
parameter estimate and a uniform Lipschitz estimate. Both branches tend to the
same upper pole. -/
theorem exists_pole_preimage_variation_bounds :
    ∃ r C : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ 0 < C ∧
      ∀ {δ : ℝ}, δ ≤ r →
      ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) (1 / 16) → t ∈ Icc (0 : ℝ) (1 / 16) →
        ∀ {q p x y : ℂ → ℂ},
        Tendsto x (𝓝[{w : ℂ | 0 < w.re ∧ ‖w‖ < δ / 2}] 0)
          (𝓝 ((Real.pi / 2 : ℂ) * Complex.I)) →
        Tendsto y (𝓝[{w : ℂ | 0 < w.re ∧ ‖w‖ < δ / 2}] 0)
          (𝓝 ((Real.pi / 2 : ℂ) * Complex.I)) →
        (∀ w : ℂ, 0 < w.re → ‖w‖ < δ / 2 →
          Complex.cosh (x w) = q w ∧ HasDerivAt x (-Complex.I * (q w) ^ (2 * (s : ℂ))) w ∧
          ‖q w‖ ≤ 2 * ‖w‖ ∧ poleH s (q w) = polePower s w) →
        (∀ w : ℂ, 0 < w.re → ‖w‖ < δ / 2 →
          Complex.cosh (y w) = p w ∧ HasDerivAt y (-Complex.I * (p w) ^ (2 * (t : ℂ))) w ∧
          ‖p w‖ ≤ 2 * ‖w‖ ∧ poleH t (p w) = polePower t w) →
        ∀ w : ℂ, 0 < w.re → ‖w‖ < δ / 2 →
          ‖x w - y w‖ ≤ C * |s - t| * ‖w‖ * (1 + |Real.log ‖w‖|) ∧
          ‖x w - y w‖ ≤ C * |s - t| := by
  obtain ⟨R, B, hR, hR₄, hB, hvar⟩ := exists_pole_inverse_variation_bounds
  obtain ⟨ρ, hρ, hcosh⟩ := exists_cosh_upper_pole_lower_bound
  let r := min R ρ
  have hrR : r ≤ R := min_le_left _ _
  have hrρ : r ≤ ρ := min_le_right _ _
  refine ⟨r, 2 * B, lt_min hR hρ, hrR.trans hR₄, by positivity, ?_⟩
  intro δ hδ s t hs ht q p x y hx hy hqx hpy w hw hwr
  have hδR := hδ.trans hrR
  have hδρ := hδ.trans hrρ
  have hanchor {u : ℝ} (hu : 0 ≤ u) {f g : ℂ → ℂ}
      (hf : Tendsto f (𝓝[{z : ℂ | 0 < z.re ∧ ‖z‖ < δ / 2}] 0)
        (𝓝 ((Real.pi / 2 : ℂ) * Complex.I)))
      (hd : ∀ z : ℂ, 0 < z.re → ‖z‖ < δ / 2 →
        HasDerivAt f (-Complex.I * (g z) ^ (2 * (u : ℂ))) z ∧ ‖g z‖ ≤ 2 * ‖z‖) :
      ‖f w - (Real.pi / 2 : ℂ) * Complex.I‖ ≤ ρ := by
    have h := norm_sub_le_of_tendsto_halfDisk (C := 1) hf (fun z hz hzr => by
      obtain ⟨hdz, hg⟩ := hd z hz hzr
      refine ⟨hdz.differentiableAt, ?_⟩
      rw [hdz.deriv, norm_mul, norm_neg, Complex.norm_I, one_mul,
        ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_cpow_real]
      exact Real.rpow_le_one (norm_nonneg _) (by linarith only [hg, hzr, hδR, hR₄])
        (by positivity)) hw hwr
    rw [one_mul] at h
    exact h.trans (by linarith only [hwr, hδρ, hρ])
  obtain ⟨hcx, _, hq, heq⟩ := hqx w hw hwr
  obtain ⟨hcy, _, hp, hep⟩ := hpy w hw hwr
  have hlower := hcosh (hanchor hs.1 hx (fun z hz hzr => ⟨(hqx z hz hzr).2.1,
    (hqx z hz hzr).2.2.1⟩)) (hanchor ht.1 hy (fun z hz hzr => ⟨(hpy z hz hzr).2.1,
    (hpy z hz hzr).2.2.1⟩))
  rw [hcx, hcy] at hlower
  have hupper := (hvar hs ht hw (by linarith only [hwr, hδR]) hq hp heq hep).1
  have hweighted : ‖x w - y w‖ ≤ (2 * B) * |s - t| * ‖w‖ * (1 + |Real.log ‖w‖|) := by
    calc
      _ ≤ 2 * ‖q w - p w‖ := by linarith only [hlower]
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_left hupper (by norm_num : (0 : ℝ) ≤ 2) using 1
        ring
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr (by
    rintro rfl
    exact lt_irrefl 0 hw)
  refine ⟨hweighted, hweighted.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_of_le_one_right (by positivity)
    (norm_mul_one_add_abs_log_le_one hwpos (by linarith only [hwr, hδR, hR₄]))

/-- The pole preimage is uniformly within order s of the affine preimage at s = 0.
The weighted bound also records its approach to the pole as the input tends to zero. -/
theorem exists_pole_preimage_overlap_bound :
    ∃ r C : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ 0 < C ∧
      ∀ {δ : ℝ}, δ ≤ r →
      ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) (1 / 16) →
        ∀ {q x : ℂ → ℂ},
        Tendsto x (𝓝[{w : ℂ | 0 < w.re ∧ ‖w‖ < δ / 2}] 0)
          (𝓝 ((Real.pi / 2 : ℂ) * Complex.I)) →
        (∀ w : ℂ, 0 < w.re → ‖w‖ < δ / 2 →
          Complex.cosh (x w) = q w ∧ HasDerivAt x (-Complex.I * (q w) ^ (2 * (s : ℂ))) w ∧
          ‖q w‖ ≤ 2 * ‖w‖ ∧ poleH s (q w) = polePower s w) →
        ∀ w : ℂ, 0 < w.re → ‖w‖ < δ / 2 →
          ‖x w - ((Real.pi / 2 : ℂ) * Complex.I - Complex.I * w)‖ ≤
            C * s * ‖w‖ * (1 + |Real.log ‖w‖|) ∧
          ‖x w - ((Real.pi / 2 : ℂ) * Complex.I - Complex.I * w)‖ ≤ C * s := by
  obtain ⟨R, C, hR, hR₄, hC, hvar⟩ := exists_pole_preimage_variation_bounds
  obtain ⟨ρ, _, hρ, _, _, hpole⟩ := exists_analyticOnNhd_complexPulseMap_pole_inverse
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 16) := ⟨le_rfl, by norm_num⟩
  obtain ⟨p, y, _, _, _, hy, hpy⟩ := hpole 0 hzero
  let r := min R ρ
  refine ⟨r, C, lt_min hR hρ, (min_le_left R ρ).trans hR₄, hC, ?_⟩
  intro δ hδ s hs q x hx hqx w hw hwr
  let U := {w : ℂ | 0 < w.re ∧ ‖w‖ < δ / 2}
  have hsmall : U ⊆ {w : ℂ | 0 < w.re ∧ ‖w‖ < ρ / 2} :=
    fun _ hw => ⟨hw.1, hw.2.trans_le
      (div_le_div_of_nonneg_right (hδ.trans (min_le_right R ρ)) (by norm_num))⟩
  have hyU := hy.mono_left (nhdsWithin_mono 0 hsmall)
  have hdata (w : ℂ) (hw : w ∈ U) :
      Complex.cosh (y w) = p w ∧ HasDerivAt y (-Complex.I * (p w) ^ (2 * ((0 : ℝ) : ℂ))) w ∧
        ‖p w‖ ≤ 2 * ‖w‖ ∧ poleH 0 (p w) = polePower 0 w := by
    have hw' := hsmall hw
    obtain ⟨_, hc, _, _, hd, _, _, hsize, _, he, _, _⟩ := hpy w hw'.1 hw'.2
    exact ⟨hc, hd, hsize, he⟩
  have hay (w : ℂ) (hw : w ∈ U) : y w = (Real.pi / 2 : ℂ) * Complex.I - Complex.I * w := by
    have hid : Tendsto (fun z : ℂ => z) (𝓝[U] (0 : ℂ)) (𝓝 0) := nhdsWithin_le_nhds
    have hlim : Tendsto (fun z : ℂ => y z + Complex.I * z) (𝓝[U] (0 : ℂ))
        (𝓝 ((Real.pi / 2 : ℂ) * Complex.I)) := by
      simpa only [mul_zero, add_zero] using hyU.add (tendsto_const_nhds.mul hid)
    have hd (z : ℂ) (hz : z ∈ U) :
        HasDerivAt (fun v : ℂ => y v + Complex.I * v) 0 z := by
      have hy' : HasDerivAt y (-Complex.I) z := by
        simpa only [Complex.ofReal_zero, mul_zero, Complex.cpow_zero, mul_one] using (hdata z hz).2.1
      have hi : HasDerivAt (fun v : ℂ => Complex.I * v) Complex.I z := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul Complex.I
      simpa only [neg_add_cancel] using hy'.fun_add hi
    have h := norm_sub_le_of_tendsto_halfDisk (C := 0) hlim
      (fun z hz hzr => ⟨(hd z ⟨hz, hzr⟩).differentiableAt, by
        rw [(hd z ⟨hz, hzr⟩).deriv, norm_zero]⟩) hw.1 hw.2
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
    exact eq_sub_of_add_eq h
  have h := hvar (hδ.trans (min_le_left R ρ)) hs hzero hx hyU hqx
    (fun z hz hzr => hdata z ⟨hz, hzr⟩) w hw hwr
  simpa only [hay w ⟨hw, hwr⟩, sub_zero, abs_of_nonneg hs.1] using h

end NLW
