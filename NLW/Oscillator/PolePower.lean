module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The principal power used in the pole inverse -/

public section

open scoped Topology
open Set

namespace NLW

/-- The principal power of the scaled pole coordinate with reciprocal exponent. -/
@[expose] noncomputable def polePower (s : ℝ) (w : ℂ) : ℂ :=
  (((1 - 2 * s : ℝ) : ℂ) * w) ^ (((1 - 2 * s : ℝ) : ℂ)⁻¹)

private theorem pole_scale_bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 16)) :
    7 / 8 ≤ 1 - 2 * s ∧ 1 - 2 * s ≤ 1 :=
  ⟨by linarith only [hs.2], by linarith only [hs.1]⟩

private theorem pole_scale_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 16)) :
    0 < 1 - 2 * s :=
  lt_of_lt_of_le (by norm_num) (pole_scale_bounds hs).1

private theorem pole_scaled_mem_slitPlane {a : ℝ} {w : ℂ} (ha : 0 < a) (hw : 0 < w.re) :
    (a : ℂ) * w ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    using mul_pos ha hw

private theorem pole_input_ne_zero {w : ℂ} (hw : 0 < w.re) : w ≠ 0 :=
  Complex.slitPlane_ne_zero (Complex.mem_slitPlane_iff.mpr (Or.inl hw))

/-- Exponential formula for the power at a nonzero scaled coordinate. -/
theorem pole_power_eq_exp {s : ℝ} {w : ℂ} (h : ((1 - 2 * s : ℝ) : ℂ) * w ≠ 0) :
    polePower s w = Complex.exp (Complex.log (((1 - 2 * s : ℝ) : ℂ) * w) /
      ((1 - 2 * s : ℝ) : ℂ)) := by
  rw [polePower, Complex.cpow_def_of_ne_zero h, div_eq_mul_inv]

/-- At parameter zero, the pole power is the original coordinate. -/
@[simp] theorem pole_power_zero (w : ℂ) : polePower 0 w = w := by
  simp [polePower]

/-- The exact modulus of the complex power is the corresponding positive real power. -/
theorem norm_pole_power (s : ℝ) (w : ℂ) :
    ‖polePower s w‖ = (|1 - 2 * s| * ‖w‖) ^ (1 - 2 * s)⁻¹ := by
  rw [polePower, ← Complex.ofReal_inv, Complex.norm_cpow_real, norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-- On the unit disk the power is bounded by the modulus of its scaled input. -/
theorem norm_pole_power_le_scaled {s : ℝ} {w : ℂ}
    (hs : s ∈ Icc (0 : ℝ) (1 / 16)) (hw : ‖w‖ ≤ 1) :
    ‖polePower s w‖ ≤ (1 - 2 * s) * ‖w‖ := by
  have ha := pole_scale_pos hs
  have ha₁ := (pole_scale_bounds hs).2
  have hscaled := mul_le_mul_of_nonneg_right ha₁ (norm_nonneg w)
  rw [one_mul] at hscaled
  rw [norm_pole_power, abs_of_pos ha]
  exact Real.rpow_le_self_of_le_one (mul_nonneg ha.le (norm_nonneg w)) (hscaled.trans hw)
    ((one_le_inv₀ ha).2 ha₁)

/-- The pole power is bounded in modulus by the original coordinate on the unit disk. -/
theorem norm_pole_power_le {s : ℝ} {w : ℂ}
    (hs : s ∈ Icc (0 : ℝ) (1 / 16)) (hw : ‖w‖ ≤ 1) :
    ‖polePower s w‖ ≤ ‖w‖ := by
  calc
    ‖polePower s w‖ ≤ (1 - 2 * s) * ‖w‖ := norm_pole_power_le_scaled hs hw
    _ ≤ ‖w‖ := mul_le_of_le_one_left (norm_nonneg w) (pole_scale_bounds hs).2

/-- Complex derivative of the pole power in the right half-plane. -/
theorem hasDerivAt_pole_power {s : ℝ} {w : ℂ} (hs : 0 < 1 - 2 * s) (hw : 0 < w.re) :
    HasDerivAt (polePower s) (polePower s w / (((1 - 2 * s : ℝ) : ℂ) * w)) w := by
  let a : ℂ := ((1 - 2 * s : ℝ) : ℂ)
  have hslit := pole_scaled_mem_slitPlane hs hw
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hbase : a * w ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hlog := ((hasDerivAt_id w).const_mul a).clog hslit
  have h := (hlog.mul_const a⁻¹).cexp
  have hcoeff : a / (a * w) * a⁻¹ = (a * w)⁻¹ := by
    field_simp
  simp only [id, mul_one, hcoeff, ← div_eq_mul_inv] at h
  rw [← pole_power_eq_exp hbase] at h
  rw [div_eq_mul_inv]
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_const.mul continuous_id).continuousAt.eventually_ne hbase] with z hz
  exact pole_power_eq_exp hz

/-- The pole power is holomorphic throughout the open right half-plane. -/
theorem analyticOnNhd_pole_power {s : ℝ} (hs : 0 < 1 - 2 * s) :
    AnalyticOnNhd ℂ (polePower s) {w : ℂ | 0 < w.re} := by
  intro w hw
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have hw' : 0 < w.re := hw
  filter_upwards [Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds hw')] with z hz
  exact (hasDerivAt_pole_power hs hz).differentiableAt

/-- The complex derivative has modulus at most one on the right half of the unit disk. -/
theorem norm_deriv_pole_power_le {s : ℝ} {w : ℂ} (hs : s ∈ Icc (0 : ℝ) (1 / 16))
    (hw : 0 < w.re) (hr : ‖w‖ ≤ 1) :
    ‖deriv (polePower s) w‖ ≤ 1 := by
  have ha := pole_scale_pos hs
  have hslit := pole_scaled_mem_slitPlane ha hw
  rw [(hasDerivAt_pole_power ha hw).deriv, norm_div, div_le_one (norm_pos_iff.mpr
    (Complex.slitPlane_ne_zero hslit)), norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  exact norm_pole_power_le_scaled hs hr

private theorem abs_log_scaled_div_im_lt {s : ℝ} {w : ℂ}
    (hs : s ∈ Icc (0 : ℝ) (1 / 16)) (hw : 0 < w.re) :
    |(Complex.log (((1 - 2 * s : ℝ) : ℂ) * w) / ((1 - 2 * s : ℝ) : ℂ)).im| <
      4 * Real.pi / 7 := by
  have ha := pole_scale_pos hs
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_im, mul_zero,
    zero_add, Complex.ofReal_re, Complex.log_im, Complex.arg_ofReal_mul ha, abs_mul,
    abs_of_pos (inv_pos.mpr ha), ← div_eq_mul_inv]
  have harg := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  apply (div_lt_iff₀ ha).2
  have h := mul_le_mul_of_nonneg_left (pole_scale_bounds hs).1
    (show 0 ≤ 4 * Real.pi / 7 by positivity)
  linarith only [h, harg]

/-- The principal logarithm of the pole power retains the full scaled logarithm. -/
theorem log_pole_power {s : ℝ} {w : ℂ} (hs : s ∈ Icc (0 : ℝ) (1 / 16))
    (hw : 0 < w.re) :
    Complex.log (polePower s w) = Complex.log (((1 - 2 * s : ℝ) : ℂ) * w) /
      ((1 - 2 * s : ℝ) : ℂ) := by
  have h := (abs_log_scaled_div_im_lt hs hw).trans
    (show 4 * Real.pi / 7 < Real.pi by linarith only [Real.pi_pos])
  rw [pole_power_eq_exp (Complex.slitPlane_ne_zero
    (pole_scaled_mem_slitPlane (pole_scale_pos hs) hw))]
  exact Complex.log_exp (abs_lt.mp h).1 (abs_lt.mp h).2.le

/-- The pole power has the original argument divided by the real exponent. -/
theorem arg_pole_power {s : ℝ} {w : ℂ} (hs : s ∈ Icc (0 : ℝ) (1 / 16))
    (hw : 0 < w.re) :
    (polePower s w).arg = w.arg / (1 - 2 * s) := by
  have h := congrArg Complex.im (log_pole_power hs hw)
  simpa only [Complex.log_im, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im,
    Complex.ofReal_im, mul_zero, zero_add, Complex.ofReal_re,
    Complex.arg_ofReal_mul (pole_scale_pos hs)] using h

/-- The image lies strictly inside the sector of half-angle four sevenths of pi. -/
theorem abs_arg_pole_power_lt {s : ℝ} {w : ℂ} (hs : s ∈ Icc (0 : ℝ) (1 / 16))
    (hw : 0 < w.re) :
    |(polePower s w).arg| < 4 * Real.pi / 7 := by
  rw [← Complex.log_im, log_pole_power hs hw]
  exact abs_log_scaled_div_im_lt hs hw

/-- Raising the pole power to the real exponent recovers the scaled input exactly. -/
theorem pole_power_cpow {s : ℝ} {w : ℂ} (hs : s ∈ Icc (0 : ℝ) (1 / 16))
    (hw : 0 < w.re) :
    polePower s w ^ ((1 - 2 * s : ℝ) : ℂ) = ((1 - 2 * s : ℝ) : ℂ) * w := by
  have ha := Complex.ofReal_ne_zero.mpr (pole_scale_pos hs).ne'
  have hbase := Complex.slitPlane_ne_zero (pole_scaled_mem_slitPlane (pole_scale_pos hs) hw)
  have hp : polePower s w ≠ 0 :=
    (pole_power_eq_exp hbase).symm ▸ Complex.exp_ne_zero _
  rw [Complex.cpow_def_of_ne_zero hp, log_pole_power hs hw, div_mul_cancel₀ _ ha,
    Complex.exp_log hbase]

/-- The image of the right half-plane stays in the principal logarithm domain. -/
theorem pole_power_mem_slitPlane {s : ℝ} {w : ℂ} (hs : s ∈ Icc (0 : ℝ) (1 / 16))
    (hw : 0 < w.re) :
    polePower s w ∈ Complex.slitPlane := by
  have hbase := Complex.slitPlane_ne_zero (pole_scaled_mem_slitPlane (pole_scale_pos hs) hw)
  have hp : polePower s w ≠ 0 :=
    (pole_power_eq_exp hbase).symm ▸ Complex.exp_ne_zero _
  have harg : |(polePower s w).arg| < Real.pi :=
    (abs_arg_pole_power_lt hs hw).trans (by linarith only [Real.pi_pos])
  exact Complex.mem_slitPlane_iff_arg.mpr ⟨(abs_lt.mp harg).2.ne, hp⟩

/-- A multiplicative correction of argument at most one eighth of pi keeps the
power inside the sector of half-angle three quarters of pi. -/
theorem abs_arg_pole_power_mul_lt {s : ℝ} {w b : ℂ}
    (hs : s ∈ Icc (0 : ℝ) (1 / 16)) (hw : 0 < w.re) (hb : |b.arg| ≤ Real.pi / 8) :
    |(polePower s w * b).arg| < 3 * Real.pi / 4 := by
  by_cases hb₀ : b = 0
  · rw [hb₀, mul_zero, Complex.arg_zero, abs_zero]
    positivity
  have hp := Complex.slitPlane_ne_zero (pole_power_mem_slitPlane hs hw)
  have hsum : |(polePower s w).arg + b.arg| < 3 * Real.pi / 4 := by
    have htriangle := abs_add_le (polePower s w).arg b.arg
    have harg := abs_arg_pole_power_lt hs hw
    linarith only [htriangle, harg, hb, Real.pi_pos]
  have h := abs_lt.mp (hsum.trans (show 3 * Real.pi / 4 < Real.pi by linarith only [Real.pi_pos]))
  rw [(Complex.arg_mul_eq_add_arg_iff hp hb₀).2 ⟨h.1, h.2.le⟩]
  exact hsum

/-- In the pole chart, a factor with argument at most one eighth of pi can be
moved outside the reciprocal power when returning to the original equation. -/
theorem cpow_mul_eq_scaled_of_mul_cpow_eq_pole_power {s : ℝ} {w q b : ℂ}
    (hs : s ∈ Icc (0 : ℝ) (1 / 16)) (hw : 0 < w.re)
    (hq : |q.arg| < 3 * Real.pi / 4) (hb : |b.arg| ≤ Real.pi / 8)
    (h : q * b ^ (((1 - 2 * s : ℝ) : ℂ)⁻¹) = polePower s w) :
    q ^ ((1 - 2 * s : ℝ) : ℂ) * b = ((1 - 2 * s : ℝ) : ℂ) * w := by
  let a : ℝ := 1 - 2 * s
  have ha : 0 < a := pole_scale_pos hs
  have ha₀ : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  let E := Complex.log b * (a : ℂ)⁻¹
  have him : |E.im| ≤ Real.pi / 7 := by
    dsimp only [E]
    rw [← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_im, mul_zero, zero_add,
      Complex.ofReal_re, Complex.log_im, abs_mul, abs_of_pos (inv_pos.mpr ha), ← div_eq_mul_inv]
    apply (div_le_iff₀ ha).2
    have hmin := mul_le_mul_of_nonneg_left (pole_scale_bounds hs).1
      (show 0 ≤ Real.pi / 7 by positivity)
    linarith only [hb, hmin]
  have him' : |E.im| < Real.pi := him.trans_lt (by linarith only [Real.pi_pos])
  have hpow : (b ^ ((a : ℂ)⁻¹)) ^ (a : ℂ) = b := by
    rw [← Complex.cpow_mul (a : ℂ) (abs_lt.mp him').1 (abs_lt.mp him').2.le,
      inv_mul_cancel₀ ha₀, Complex.cpow_one]
  have hargb : |(b ^ ((a : ℂ)⁻¹)).arg| ≤ Real.pi / 7 := by
    by_cases hb₀ : b = 0
    · rw [hb₀, Complex.zero_cpow (inv_ne_zero ha₀), Complex.arg_zero, abs_zero]
      positivity
    · rw [Complex.cpow_def_of_ne_zero hb₀, ← Complex.log_im,
        Complex.log_exp (abs_lt.mp him').1 (abs_lt.mp him').2.le]
      exact him
  have hsum : |q.arg + (b ^ ((a : ℂ)⁻¹)).arg| < Real.pi := by
    have htriangle := abs_add_le q.arg (b ^ ((a : ℂ)⁻¹)).arg
    linarith only [htriangle, hq, hargb, Real.pi_pos]
  have hbranch : q.arg + (b ^ ((a : ℂ)⁻¹)).arg ∈ Ioc (-Real.pi) Real.pi :=
    ⟨(abs_lt.mp hsum).1, (abs_lt.mp hsum).2.le⟩
  calc
    q ^ (a : ℂ) * b = q ^ (a : ℂ) * (b ^ ((a : ℂ)⁻¹)) ^ (a : ℂ) := by rw [hpow]
    _ = (q * b ^ ((a : ℂ)⁻¹)) ^ (a : ℂ) := (Complex.mul_cpow hbranch _).symm
    _ = (a : ℂ) * w := by rw [h, pole_power_cpow hs hw]

/-- Real-parameter derivative at fixed input in the right half-plane. -/
theorem hasDerivAt_pole_power_param {s : ℝ} {w : ℂ}
    (hs : 0 < 1 - 2 * s) (hw : 0 < w.re) :
    HasDerivAt (fun t : ℝ => polePower t w)
      (polePower s w * (2 / ((1 - 2 * s : ℝ) : ℂ) ^ 2 *
        (Complex.log (((1 - 2 * s : ℝ) : ℂ) * w) - 1))) s := by
  let a : ℂ := ((1 - 2 * s : ℝ) : ℂ)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have haD : HasDerivAt (fun t : ℝ => ((1 - 2 * t : ℝ) : ℂ)) (-2) s := by
    simpa using ((hasDerivAt_id s).const_mul 2 |>.const_sub 1).ofReal_comp
  have hslit := pole_scaled_mem_slitPlane hs hw
  have hbase : a * w ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hlog := (haD.mul_const w).clog_real hslit
  have h := (hlog.div haD ha).cexp
  have hcoeff :
      ((-2 * w / (a * w)) * a - Complex.log (a * w) * (-2)) / a ^ 2 =
        2 / a ^ 2 * (Complex.log (a * w) - 1) := by
    have hw₀ : w ≠ 0 := right_ne_zero_of_mul hbase
    field_simp
    ring
  change HasDerivAt (fun t : ℝ => polePower t w)
    (polePower s w * (2 / a ^ 2 * (Complex.log (a * w) - 1))) s
  change HasDerivAt _ (Complex.exp (Complex.log (a * w) / a) *
    (((-2 * w / (a * w)) * a - Complex.log (a * w) * (-2)) / a ^ 2)) s at h
  rw [hcoeff, ← pole_power_eq_exp hbase] at h
  refine h.congr_of_eventuallyEq ?_
  have hcont : Continuous (fun t : ℝ => (((1 - 2 * t : ℝ) : ℂ) * w)) := by fun_prop
  filter_upwards [hcont.continuousAt.eventually_ne hbase] with t ht
  exact pole_power_eq_exp ht

/-- At parameter zero the pole power has this right derivative. -/
theorem hasDerivWithinAt_pole_power_param_zero {w : ℂ} (hw : 0 < w.re) :
    HasDerivWithinAt (fun t : ℝ => polePower t w)
      (w * (2 * (Complex.log w - 1))) (Ici 0) 0 := by
  simpa using (hasDerivAt_pole_power_param (s := 0) (by norm_num) hw).hasDerivWithinAt (s := Ici 0)

private theorem norm_log_pole_scaled_sub_one_le {s : ℝ} {w : ℂ}
    (hs : s ∈ Icc (0 : ℝ) (1 / 16)) (hw : 0 < w.re) :
    ‖Complex.log (((1 - 2 * s : ℝ) : ℂ) * w) - 1‖ ≤ 4 + |Real.log ‖w‖| := by
  let a : ℝ := 1 - 2 * s
  have ha : 0 < a := pole_scale_pos hs
  have hw₀ := pole_input_ne_zero hw
  have harg : |w.arg| ≤ 2 := by
    have h := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
    linarith only [h, Real.pi_le_four]
  have hloga : |Real.log a| ≤ 1 := by
    rw [abs_of_nonpos (Real.log_nonpos ha.le (pole_scale_bounds hs).2)]
    have h := Real.one_sub_inv_le_log_of_pos ha
    have hinv : a⁻¹ ≤ 2 := by
      apply (inv_le_iff_one_le_mul₀ ha).2
      have hmin : 7 / 8 ≤ a := (pole_scale_bounds hs).1
      linarith only [hmin]
    linarith only [h, hinv]
  have hlogw : ‖Complex.log w‖ ≤ |Real.log ‖w‖| + |w.arg| := by
    rw [Complex.log]
    refine (norm_add_le _ _).trans ?_
    simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one]
    exact le_rfl
  change ‖Complex.log ((a : ℂ) * w) - 1‖ ≤ _
  rw [Complex.log_ofReal_mul ha hw₀]
  calc
    _ ≤ ‖(Real.log a : ℂ) + Complex.log w‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ (‖(Real.log a : ℂ)‖ + ‖Complex.log w‖) + ‖(1 : ℂ)‖ :=
      add_le_add_left (norm_add_le _ _) _
    _ ≤ _ := by
      simp only [Complex.norm_real, Real.norm_eq_abs, norm_one]
      linarith only [hloga, hlogw, harg]

/-- The real-parameter derivative costs at most one logarithm, uniformly on the pole domain. -/
theorem norm_deriv_pole_power_param_le {s : ℝ} {w : ℂ}
    (hs : s ∈ Icc (0 : ℝ) (1 / 16)) (hw : 0 < w.re) (hr : ‖w‖ ≤ 1) :
    ‖deriv (fun t : ℝ => polePower t w) s‖ ≤ 16 * ‖w‖ * (1 + |Real.log ‖w‖|) := by
  let a : ℝ := 1 - 2 * s
  have ha : 0 < a := pole_scale_pos hs
  have hamin : 7 / 8 ≤ a := (pole_scale_bounds hs).1
  have hcoeff : 2 / a ^ 2 ≤ 4 := by
    apply (div_le_iff₀ (pow_pos ha 2)).2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hamin) (show 0 ≤ a + 7 / 8 by positivity)]
  rw [(hasDerivAt_pole_power_param ha hw).deriv]
  change ‖polePower s w * (2 / (a : ℂ) ^ 2 * (Complex.log ((a : ℂ) * w) - 1))‖ ≤ _
  simp only [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ha, show ‖(2 : ℂ)‖ = 2 by norm_num]
  calc
    ‖polePower s w‖ * (2 / a ^ 2 * ‖Complex.log ((a : ℂ) * w) - 1‖) ≤
        ‖w‖ * (4 * (4 + |Real.log ‖w‖|)) := by
      exact mul_le_mul (norm_pole_power_le hs hr)
        (mul_le_mul hcoeff (norm_log_pole_scaled_sub_one_le hs hw) (norm_nonneg _)
          (by norm_num))
        (mul_nonneg (by positivity) (norm_nonneg _)) (norm_nonneg _)
    _ ≤ 16 * ‖w‖ * (1 + |Real.log ‖w‖|) := by
      rw [mul_comm (16 : ℝ) ‖w‖, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith only [abs_nonneg (Real.log ‖w‖)])
        (norm_nonneg _)

/-- The pole power varies Lipschitz-continuously in the real parameter with a logarithmic weight. -/
theorem norm_pole_power_sub_le {s t : ℝ} {w : ℂ}
    (hs : s ∈ Icc (0 : ℝ) (1 / 16)) (ht : t ∈ Icc (0 : ℝ) (1 / 16))
    (hw : 0 < w.re) (hr : ‖w‖ ≤ 1) :
    ‖polePower s w - polePower t w‖ ≤ 16 * |s - t| * ‖w‖ * (1 + |Real.log ‖w‖|) := by
  have h := (convex_Icc (0 : ℝ) (1 / 16)).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hasDerivAt_pole_power_param (pole_scale_pos hx) hw).differentiableAt)
    (fun _ hx => norm_deriv_pole_power_param_le hx hw hr) ht hs
  rw [Real.norm_eq_abs] at h
  convert h using 1
  ring

/-- Variation from the zero-parameter coordinate on the pole domain. -/
theorem norm_pole_power_sub_self_le {s : ℝ} {w : ℂ}
    (hs : s ∈ Icc (0 : ℝ) (1 / 16)) (hw : 0 < w.re) (hr : ‖w‖ ≤ 1) :
    ‖polePower s w - w‖ ≤ 16 * s * ‖w‖ * (1 + |Real.log ‖w‖|) := by
  have h := norm_pole_power_sub_le hs (left_mem_Icc.mpr (by norm_num)) hw hr
  simpa only [pole_power_zero, sub_zero, abs_of_nonneg hs.1] using h

/-- The normalized power has modulus at most one. -/
theorem norm_pole_power_div_le {s : ℝ} {w : ℂ}
    (hs : s ∈ Icc (0 : ℝ) (1 / 16)) (hw : 0 < w.re) (hr : ‖w‖ ≤ 1) :
    ‖polePower s w / w‖ ≤ 1 := by
  have hw₀ := pole_input_ne_zero hw
  rw [norm_div, div_le_one (norm_pos_iff.mpr hw₀)]
  exact norm_pole_power_le hs hr

/-- The normalized power has the parameter derivative of the power divided by the input. -/
theorem deriv_pole_power_div_param {s : ℝ} {w : ℂ} (hs : 0 < 1 - 2 * s) (hw : 0 < w.re) :
    deriv (fun t : ℝ => polePower t w / w) s =
      deriv (fun t : ℝ => polePower t w) s / w := by
  have h := hasDerivAt_pole_power_param hs hw
  rw [h.deriv]
  exact (h.div_const w).deriv

/-- The parameter derivative of the normalized power is bounded by the logarithmic weight. -/
theorem norm_deriv_pole_power_div_param_le {s : ℝ} {w : ℂ}
    (hs : s ∈ Icc (0 : ℝ) (1 / 16)) (hw : 0 < w.re) (hr : ‖w‖ ≤ 1) :
    ‖deriv (fun t : ℝ => polePower t w / w) s‖ ≤ 16 * (1 + |Real.log ‖w‖|) := by
  rw [deriv_pole_power_div_param (pole_scale_pos hs) hw, norm_div,
    div_le_iff₀ (norm_pos_iff.mpr (pole_input_ne_zero hw))]
  calc
    _ ≤ 16 * ‖w‖ * (1 + |Real.log ‖w‖|) := norm_deriv_pole_power_param_le hs hw hr
    _ = _ := by ring

/-- After dividing by the fixed input, only the logarithmic weight remains
in the parameter variation bound. -/
theorem norm_pole_power_div_sub_le {s t : ℝ} {w : ℂ}
    (hs : s ∈ Icc (0 : ℝ) (1 / 16)) (ht : t ∈ Icc (0 : ℝ) (1 / 16))
    (hw : 0 < w.re) (hr : ‖w‖ ≤ 1) :
    ‖polePower s w / w - polePower t w / w‖ ≤ 16 * |s - t| * (1 + |Real.log ‖w‖|) := by
  have hw₀ := pole_input_ne_zero hw
  rw [← sub_div, norm_div, div_le_iff₀ (norm_pos_iff.mpr hw₀)]
  calc
    _ ≤ 16 * |s - t| * ‖w‖ * (1 + |Real.log ‖w‖|) := norm_pole_power_sub_le hs ht hw hr
    _ = _ := by ring

end NLW
