module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The oscillator strip-width integral

The cosine has a linear lower bound at the right endpoint. Negative powers
of that linear function control the integral and its variation in the exponent.
-/

public section

open MeasureTheory Set

namespace NLW

/-- The strip-width integral `K_s` from the oscillator construction. -/
@[expose] noncomputable def stripWidth (s : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..(Real.pi / 2), Real.cos v ^ (-2 * s)

private theorem endpoint_le_cos {v : ℝ} (hv : v ∈ Ioo 0 (Real.pi / 2)) :
    (Real.pi / 2)⁻¹ * (Real.pi / 2 - v) ≤ Real.cos v := by
  rw [inv_div, ← Real.sin_pi_div_two_sub]
  exact Real.mul_le_sin (sub_nonneg.mpr hv.2.le) (sub_le_self _ hv.1.le)

private theorem intervalIntegrable_endpoint_rpow {r : ℝ} (hr : -1 < r) :
    IntervalIntegrable (fun v => ((Real.pi / 2)⁻¹ * (Real.pi / 2 - v)) ^ r)
      volume 0 (Real.pi / 2) := by
  have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hr
  have hscaled := h.comp_mul_left (c := (Real.pi / 2)⁻¹)
  have hreflected := hscaled.symm.comp_sub_left (Real.pi / 2)
  simpa only [zero_div, one_div, inv_inv, sub_self, sub_zero] using hreflected

/-- The strip-width integrand is interval integrable for every `0 ≤ s < 1/2`. -/
theorem intervalIntegrable_stripWidth_integrand {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1 / 2) :
    IntervalIntegrable (fun v => Real.cos v ^ (-2 * s)) volume 0 (Real.pi / 2) := by
  have hmajor := intervalIntegrable_endpoint_rpow (r := -2 * s) (by linarith)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_div_two_pos.le] at hmajor ⊢
  have hpos v (hv : v ∈ Ioo 0 (Real.pi / 2)) :
      0 < (Real.pi / 2)⁻¹ * (Real.pi / 2 - v) :=
    mul_pos (inv_pos.mpr Real.pi_div_two_pos) (sub_pos.mpr hv.2)
  have hcont : ContinuousOn (fun v => Real.cos v ^ (-2 * s)) (Ioo 0 (Real.pi / 2)) :=
    Real.continuous_cos.continuousOn.rpow_const
      (fun v hv => Or.inl ((hpos v hv).trans_le (endpoint_le_cos hv)).ne')
  refine Integrable.mono' hmajor (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  apply ae_restrict_of_forall_mem measurableSet_Ioo
  intro v hv
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg
    ((hpos v hv).trans_le (endpoint_le_cos hv)).le _)]
  exact Real.rpow_le_rpow_of_nonpos (hpos v hv) (endpoint_le_cos hv) (by linarith)

/-- At zero parameter the integrand is identically one. -/
@[simp] theorem stripWidth_zero : stripWidth 0 = Real.pi / 2 := by
  simp [stripWidth]

/-- The width is nondecreasing throughout the nonnegative integrability range. -/
theorem monotoneOn_stripWidth : MonotoneOn stripWidth (Ico 0 (1 / 2)) := by
  intro t ht s hs hts
  apply intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_div_two_pos.le
    (intervalIntegrable_stripWidth_integrand ht.1 ht.2)
    (intervalIntegrable_stripWidth_integrand hs.1 hs.2)
  intro v hv
  have hcos := Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr Real.pi_div_two_pos).trans hv.1, hv.2⟩
  exact Real.rpow_le_rpow_of_exponent_ge hcos (Real.cos_le_one _) (by linarith)

/-- The strip width is bounded below by its value at zero. -/
theorem pi_div_two_le_stripWidth {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1 / 2) :
    Real.pi / 2 ≤ stripWidth s := by
  rw [← stripWidth_zero]
  exact monotoneOn_stripWidth ⟨le_rfl, by norm_num⟩ ⟨hs, hs'⟩ hs

private theorem rpow_parameter_sub_le {x s t : ℝ} (hx : 0 < x) (hx' : x ≤ 1)
    (hts : t ≤ s) (hs : s ≤ 1 / 4) :
    x ^ (-2 * s) - x ^ (-2 * t) ≤ 8 * (s - t) * x ^ (-3 / 4 : ℝ) := by
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (-1 / 4))
  rw [Real.log_rpow hx] at hlog
  have hlog' : -Real.log x ≤ 4 * x ^ (-1 / 4 : ℝ) := by linarith only [hlog]
  have hexp := Real.add_one_le_exp (Real.log x * (2 * (s - t)))
  rw [← Real.rpow_def_of_pos hx] at hexp
  have hdiff : 1 - x ^ (2 * (s - t)) ≤ 2 * (s - t) * (-Real.log x) := by
    linarith only [hexp]
  have hfactor : x ^ (-2 * t) = x ^ (-2 * s) * x ^ (2 * (s - t)) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  calc
    x ^ (-2 * s) - x ^ (-2 * t) =
        x ^ (-2 * s) * (1 - x ^ (2 * (s - t))) := by
      rw [hfactor, mul_sub (x ^ (-2 * s)), mul_one]
    _ ≤ x ^ (-2 * s) * (2 * (s - t) * (-Real.log x)) :=
      mul_le_mul_of_nonneg_left hdiff (Real.rpow_nonneg hx.le _)
    _ ≤ x ^ (-2 * s) * (2 * (s - t) * (4 * x ^ (-1 / 4 : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlog' (by linarith)) (Real.rpow_nonneg hx.le _)
    _ = 8 * (s - t) * x ^ ((-2 * s) + (-1 / 4)) := by
      rw [Real.rpow_add hx]
      ring
    _ ≤ 8 * (s - t) * x ^ (-3 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hx hx' (by linarith)) (by linarith)

private theorem integral_endpoint_rpow : (∫ v in (0 : ℝ)..(Real.pi / 2),
    ((Real.pi / 2)⁻¹ * (Real.pi / 2 - v)) ^ (-3 / 4 : ℝ)) = 2 * Real.pi := by
  rw [intervalIntegral.integral_comp_sub_left
    (f := fun x : ℝ => ((Real.pi / 2)⁻¹ * x) ^ (-3 / 4 : ℝ)) (Real.pi / 2),
    sub_self, sub_zero]
  rw [intervalIntegral.integral_comp_mul_left (f := fun x : ℝ => x ^ (-3 / 4 : ℝ))
    (inv_ne_zero Real.pi_div_two_pos.ne'), mul_zero, inv_mul_cancel₀ Real.pi_div_two_pos.ne',
    inv_inv, smul_eq_mul]
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -3 / 4))]
  norm_num [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)]
  ring

private theorem stripWidth_sub_le_of_le {s t : ℝ} (ht : 0 ≤ t) (hts : t ≤ s)
    (hs : s ≤ 1 / 4) : stripWidth s - stripWidth t ≤ 16 * Real.pi * (s - t) := by
  have hsint := intervalIntegrable_stripWidth_integrand (ht.trans hts) (by linarith : s < 1 / 2)
  have htint := intervalIntegrable_stripWidth_integrand ht (by linarith : t < 1 / 2)
  have hmajor := (intervalIntegrable_endpoint_rpow (r := -3 / 4) (by norm_num)).const_mul
    (8 * (s - t))
  unfold stripWidth
  rw [← intervalIntegral.integral_sub hsint htint]
  calc
    (∫ v in (0 : ℝ)..(Real.pi / 2), Real.cos v ^ (-2 * s) - Real.cos v ^ (-2 * t))
        ≤ ∫ v in (0 : ℝ)..(Real.pi / 2),
          (8 * (s - t)) * ((Real.pi / 2)⁻¹ * (Real.pi / 2 - v)) ^ (-3 / 4 : ℝ) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_div_two_pos.le
        (hsint.sub htint) hmajor
      intro v hv
      have hpos := mul_pos (inv_pos.mpr Real.pi_div_two_pos) (sub_pos.mpr hv.2)
      exact (rpow_parameter_sub_le (hpos.trans_le (endpoint_le_cos hv))
        (Real.cos_le_one _) hts hs).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hpos (endpoint_le_cos hv) (by norm_num)) (by linarith))
    _ = 16 * Real.pi * (s - t) := by
      rw [intervalIntegral.integral_const_mul, integral_endpoint_rpow]
      ring

/-- The change in strip width is bounded by `16π |s - t|` on `[0, 1/4]`. -/
theorem abs_stripWidth_sub_le {s t : ℝ} (hs : s ∈ Icc 0 (1 / 4)) (ht : t ∈ Icc 0 (1 / 4)) :
    |stripWidth s - stripWidth t| ≤ 16 * Real.pi * |s - t| := by
  have ordered {a b : ℝ} (ha : a ∈ Icc 0 (1 / 4)) (hb : b ∈ Icc 0 (1 / 4)) (hab : a ≤ b) :
      |stripWidth b - stripWidth a| ≤ 16 * Real.pi * |b - a| := by
    have hmono := monotoneOn_stripWidth
      (show a ∈ Ico 0 (1 / 2) from ⟨ha.1, ha.2.trans_lt (by norm_num)⟩)
      (show b ∈ Ico 0 (1 / 2) from ⟨hb.1, hb.2.trans_lt (by norm_num)⟩) hab
    rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hab)]
    exact stripWidth_sub_le_of_le ha.1 hab hb.2
  rcases le_total t s with h | h
  · exact ordered ht hs h
  · simpa only [abs_sub_comm] using ordered hs ht h

/-- The width is Lipschitz on the closed parameter interval `[0, 1/4]`. -/
theorem lipschitzOnWith_stripWidth :
    LipschitzOnWith (Real.toNNReal (16 * Real.pi))
      stripWidth (Icc 0 (1 / 4)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (mul_nonneg (by norm_num) Real.pi_pos.le)]
  exact abs_stripWidth_sub_le hs ht

/-- The excess over `π/2` is at most `16π s` for `0 ≤ s ≤ 1/4`. -/
theorem stripWidth_sub_pi_div_two_le {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 4) :
    stripWidth s - Real.pi / 2 ≤ 16 * Real.pi * s := by
  simpa only [stripWidth_zero, sub_zero] using stripWidth_sub_le_of_le le_rfl hs hs'

end NLW
