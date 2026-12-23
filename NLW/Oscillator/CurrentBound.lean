module

public import NLW.Oscillator.Virial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local control of the Hill current

A polynomial cutoff and the real part of the Hill cross product give a
Caccioppoli estimate on any interval with bounded potential. Integrating the
conserved current against the same cutoff bounds it solely by position mass.
-/

public section

open scoped ComplexConjugate
open Set intervalIntegral
open MeasureTheory (volume)

namespace NLW

variable {X Y : ℝ → ℂ} {V : ℝ → ℝ} {a b k k₀ C : ℝ}

/-- The quadratic cutoff used on the interval `[a,b]`, where it vanishes at both endpoints. -/
@[expose] def hillCurrentCutoff (a b x : ℝ) : ℝ := (x - a) * (b - x)

private theorem hasDerivAt_hillCurrentCutoff (a b x : ℝ) :
    HasDerivAt (hillCurrentCutoff a b) ((b - x) - (x - a)) x := by
  unfold hillCurrentCutoff
  convert ((hasDerivAt_id x).sub_const a).mul ((hasDerivAt_id x).const_sub b) using 1
  · rfl
  · dsimp
    ring

private theorem continuous_hillCurrentCutoff (a b : ℝ) :
    Continuous (hillCurrentCutoff a b) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_hillCurrentCutoff a b x).continuousAt

private theorem hillCurrentCutoff_nonneg (hx : x ∈ Icc a b) :
    0 ≤ hillCurrentCutoff a b x :=
  mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)

private theorem integral_hillCurrentCutoff (a b : ℝ) :
    (∫ x in a..b, hillCurrentCutoff a b x) = (b - a) ^ 3 / 6 := by
  let P (x : ℝ) : ℝ := (b - a) / 2 * (x - a) ^ 2 - (x - a) ^ 3 / 3
  have hP x : HasDerivAt P (hillCurrentCutoff a b x) x := by
    have h := (hasDerivAt_id x).sub_const a
    convert (((h.pow 2).const_mul ((b - a) / 2)).sub ((h.pow 3).div_const 3)) using 1
    · rfl
    · unfold hillCurrentCutoff
      dsimp
      ring
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => hP x)
    ((continuous_hillCurrentCutoff a b).intervalIntegrable a b)]
  dsimp [P]
  ring

/-- Local Caccioppoli estimate for the scaled Hill velocity. The coefficient
uses only the interval length, the local potential bound, and the frequency
lower bound `k₀`. -/
theorem hill_caccioppoli_integral (hab : a ≤ b) (hk₀ : 0 < k₀) (hk : k₀ ≤ k)
    (hC : 0 ≤ C) (hV : ContinuousOn V (Icc a b))
    (hBound : ∀ x ∈ Icc a b, |V x| ≤ C)
    (hX : ∀ x ∈ Icc a b, HasDerivAt X ((k : ℂ) * Y x) x)
    (hY : ∀ x ∈ Icc a b, HasDerivAt Y (-(↑(k + V x / k) : ℂ) * X x) x) :
    (∫ x in a..b, hillCurrentCutoff a b x ^ 2 * ‖Y x‖ ^ 2) ≤
      2 * ((1 + C / k₀ ^ 2) * (b - a) ^ 4 + 2 * ((b - a) / k₀) ^ 2) *
        (∫ x in a..b, ‖X x‖ ^ 2) := by
  let χ := hillCurrentCutoff a b
  let d (x : ℝ) := (b - x) - (x - a)
  let R (x : ℝ) := (conj (X x) * Y x).re / k
  let K := (1 + C / k₀ ^ 2) * (b - a) ^ 4 + 2 * ((b - a) / k₀) ^ 2
  let D (x : ℝ) := χ x ^ 2 * (‖Y x‖ ^ 2 - (1 + V x / k ^ 2) * ‖X x‖ ^ 2) +
    2 * χ x * d x * R x
  have hkPos := hk₀.trans_le hk
  have hχ := continuous_hillCurrentCutoff a b
  have hcX := HasDerivAt.continuousOn hX
  have hcY := HasDerivAt.continuousOn hY
  have hcR : ContinuousOn R (Icc a b) :=
    (Complex.continuous_re.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn hcX).mul hcY)).div_const k
  have hcD : ContinuousOn D (Icc a b) := by
    have hd : Continuous d := (continuous_const.sub continuous_id).sub
      (continuous_id.sub continuous_const)
    exact ((hχ.pow 2).continuousOn.mul ((hcY.norm.pow 2).sub
      ((continuousOn_const.add (hV.div_const _)).mul (hcX.norm.pow 2)))).add
      (((continuous_const.mul hχ).mul hd).continuousOn.mul hcR)
  have hD x (hx : x ∈ Icc a b) : HasDerivAt (fun x => χ x ^ 2 * R x) (D x) x := by
    have hCross : HasDerivAt (fun x => (conj (X x) * Y x).re)
        (k * ‖Y x‖ ^ 2 - (k + V x / k) * ‖X x‖ ^ 2) x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
        (hasDerivAt_hill_cross_product (hX x hx) (hY x hx))
    have hR : HasDerivAt R (‖Y x‖ ^ 2 - (1 + V x / k ^ 2) * ‖X x‖ ^ 2) x := by
      convert hCross.div_const k using 1
      field_simp [hkPos.ne']
    convert ((hasDerivAt_hillCurrentCutoff a b x).pow 2).mul hR using 1
    dsimp [D, χ, d]
    ring
  have hZero : (∫ x in a..b, D x) = 0 := by
    rw [integral_eq_sub_of_hasDerivAt
      (by simpa only [uIcc_of_le hab] using hD)
      (hcD.intervalIntegrable_of_Icc (μ := volume) hab)]
    simp [χ, hillCurrentCutoff]
  have hPoint x (hx : x ∈ Icc a b) :
      (1 / 2 : ℝ) * (χ x ^ 2 * ‖Y x‖ ^ 2) ≤ K * ‖X x‖ ^ 2 + D x := by
    have hLen : 0 ≤ b - a := sub_nonneg.mpr hab
    have hχ0 : 0 ≤ χ x := hillCurrentCutoff_nonneg hx
    have hχL : χ x ≤ (b - a) ^ 2 := by
      rw [show χ x = (x - a) * (b - x) by rfl, pow_two]
      exact mul_le_mul (sub_le_sub_right hx.2 _) (sub_le_sub_left hx.1 _)
        (sub_nonneg.mpr hx.2) hLen
    have hdL : |d x| ≤ b - a := by
      rw [abs_le]
      dsimp [d]
      constructor <;> linarith only [hx.1, hx.2]
    have hw : 1 + V x / k ^ 2 ≤ 1 + C / k₀ ^ 2 := by
      apply add_le_add_right
      calc
        V x / k ^ 2 ≤ C / k ^ 2 :=
          div_le_div_of_nonneg_right ((le_abs_self _).trans (hBound x hx)) (sq_nonneg _)
        _ ≤ C / k₀ ^ 2 :=
          div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_left₀ hk₀.le hk 2)
    have hweighted :
        χ x ^ 2 * ((1 + V x / k ^ 2) * ‖X x‖ ^ 2) ≤
          ((1 + C / k₀ ^ 2) * (b - a) ^ 4) * ‖X x‖ ^ 2 := by
      rw [← mul_assoc, mul_comm (χ x ^ 2), show (b - a) ^ 4 = ((b - a) ^ 2) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hw (pow_le_pow_left₀ hχ0 hχL 2) (sq_nonneg _) (by positivity))
        (sq_nonneg _)
    have hRabs : |R x| ≤ ‖X x‖ * ‖Y x‖ / k := by
      rw [show R x = (conj (X x) * Y x).re / k by rfl, abs_div, abs_of_pos hkPos]
      apply div_le_div_of_nonneg_right _ hkPos.le
      simpa only [norm_mul, Complex.norm_conj] using Complex.abs_re_le_norm (conj (X x) * Y x)
    have hCross : -(2 * χ x * d x * R x) ≤
        2 * (χ x * ‖Y x‖) * ((b - a) / k₀ * ‖X x‖) := calc
      _ ≤ |2 * χ x * d x * R x| := neg_le_abs _
      _ = 2 * χ x * |d x| * |R x| := by
        simp only [abs_mul, abs_of_nonneg hχ0, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * χ x * (b - a) * (‖X x‖ * ‖Y x‖ / k₀) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hdL (by positivity))
          (hRabs.trans (div_le_div_of_nonneg_left (by positivity) hk₀ hk))
          (abs_nonneg _) (by positivity)
      _ = _ := by ring
    have hYoung :
        2 * (χ x * ‖Y x‖) * ((b - a) / k₀ * ‖X x‖) ≤
          (1 / 2 : ℝ) * (χ x ^ 2 * ‖Y x‖ ^ 2) +
            (2 * ((b - a) / k₀) ^ 2) * ‖X x‖ ^ 2 := by
      nlinarith only [sq_nonneg (χ x * ‖Y x‖ - 2 * ((b - a) / k₀ * ‖X x‖))]
    dsimp only [K, D]
    nlinarith only [hweighted, hCross, hYoung]
  have hIX := (hcX.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) hab
  have hIY := ((hχ.pow 2).continuousOn.mul (hcY.norm.pow 2)).intervalIntegrable_of_Icc (μ := volume) hab
  have hID := hcD.intervalIntegrable_of_Icc (μ := volume) hab
  have h := integral_mono_on hab (hIY.const_mul (1 / 2 : ℝ)) ((hIX.const_mul K).add hID) hPoint
  rw [integral_const_mul, integral_add (hIX.const_mul K) hID, integral_const_mul, hZero,
    add_zero] at h
  change (1 / 2 : ℝ) * (∫ x in a..b, χ x ^ 2 * ‖Y x‖ ^ 2) ≤
    K * (∫ x in a..b, ‖X x‖ ^ 2) at h
  change (∫ x in a..b, χ x ^ 2 * ‖Y x‖ ^ 2) ≤ 2 * K * (∫ x in a..b, ‖X x‖ ^ 2)
  nlinarith only [h]

/-- The conserved current is bounded by the position mass on any larger ordered
interval containing a nondegenerate interval with bounded potential. The
coefficient depends only on the length and potential bound on `[a,b]` and
the frequency lower bound. -/
theorem hill_current_bound {A B : ℝ} (hAa : A ≤ a) (hab : a < b) (hbB : b ≤ B)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k) (hC : 0 ≤ C)
    (hV : ContinuousOn V (Icc a b)) (hBound : ∀ x ∈ Icc a b, |V x| ≤ C)
    (hX : ∀ x, HasDerivAt X ((k : ℂ) * Y x) x)
    (hY : ∀ x, HasDerivAt Y (-(↑(k + V x / k) : ℂ) * X x) x) (t : ℝ) :
    |(conj (X t) * Y t).im| ≤
      ((1 + 2 * ((1 + C / k₀ ^ 2) * (b - a) ^ 4 + 2 * ((b - a) / k₀) ^ 2)) /
          (2 * ((b - a) ^ 3 / 6))) * (∫ x in A..B, ‖X x‖ ^ 2) := by
  let χ := hillCurrentCutoff a b
  let J := |(conj (X t) * Y t).im|
  let K := (1 + C / k₀ ^ 2) * (b - a) ^ 4 + 2 * ((b - a) / k₀) ^ 2
  let L := (b - a) ^ 3 / 6
  have hLen : 0 < b - a := sub_pos.mpr hab
  have hL : 0 < L := by dsimp [L]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hContX : Continuous X := continuous_iff_continuousAt.mpr fun x => (hX x).continuousAt
  have hContY : Continuous Y := continuous_iff_continuousAt.mpr fun x => (hY x).continuousAt
  have hcX := hContX.norm.pow 2
  have hcY : Continuous (fun x => χ x ^ 2 * ‖Y x‖ ^ 2) :=
    ((continuous_hillCurrentCutoff a b).pow 2).mul
      (hContY.norm.pow 2)
  have hpoint x (hx : x ∈ Icc a b) :
      χ x * J ≤ (1 / 2 : ℝ) * (‖X x‖ ^ 2 + χ x ^ 2 * ‖Y x‖ ^ 2) := by
    have hIm : J ≤ ‖X x‖ * ‖Y x‖ := by
      dsimp only [J]
      rw [hill_current_eq hX hY t x]
      simpa only [norm_mul, Complex.norm_conj] using Complex.abs_im_le_norm (conj (X x) * Y x)
    calc
      _ ≤ χ x * (‖X x‖ * ‖Y x‖) := mul_le_mul_of_nonneg_left hIm (hillCurrentCutoff_nonneg hx)
      _ ≤ _ := by nlinarith only [sq_nonneg (‖X x‖ - χ x * ‖Y x‖)]
  have hIX := hcX.intervalIntegrable (μ := volume) a b
  have hIY := hcY.intervalIntegrable (μ := volume) a b
  have h := integral_mono_on hab.le
    ((continuous_hillCurrentCutoff a b).intervalIntegrable a b |>.mul_const J)
    ((hIX.add hIY).const_mul (1 / 2 : ℝ)) hpoint
  rw [integral_mul_const, integral_hillCurrentCutoff a b, integral_const_mul,
    integral_add hIX hIY] at h
  have hCacc := hill_caccioppoli_integral hab.le hk₀ hk hC hV hBound
    (fun x _ => hX x) (fun x _ => hY x)
  have hMass : (∫ x in a..b, ‖X x‖ ^ 2) ≤ (∫ x in A..B, ‖X x‖ ^ 2) :=
    integral_mono_interval hAa hab.le hbB
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hcX.intervalIntegrable A B)
  change J ≤ ((1 + 2 * K) / (2 * L)) * _
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos (by norm_num) hL)]
  calc
    J * (2 * L) ≤ (1 + 2 * K) * (∫ x in a..b, ‖X x‖ ^ 2) := by
      change L * J ≤ (1 / 2 : ℝ) *
        ((∫ x in a..b, ‖X x‖ ^ 2) + (∫ x in a..b, χ x ^ 2 * ‖Y x‖ ^ 2)) at h
      change (∫ x in a..b, χ x ^ 2 * ‖Y x‖ ^ 2) ≤ 2 * K * (∫ x in a..b, ‖X x‖ ^ 2) at hCacc
      nlinarith only [h, hCacc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hMass (by positivity)

/-- The period current estimate (A.27). For a fixed interior interval and potential bound, one
positive constant works for every potential and every frequency at least `1/8`. -/
theorem exists_hill_current_bound_period (ha : 0 < a) (hab : a < b)
    (hb : b < 2 * Real.pi) (hC : 0 ≤ C) :
    ∃ M : ℝ, 0 < M ∧ ∀ {V : ℝ → ℝ} {k : ℝ} {X Y : ℝ → ℂ},
      (1 / 8 : ℝ) ≤ k →
      ContinuousOn V (Icc a b) →
      (∀ x ∈ Icc a b, |V x| ≤ C) →
      (∀ x, HasDerivAt X ((k : ℂ) * Y x) x) →
      (∀ x, HasDerivAt Y (-(↑(k + V x / k) : ℂ) * X x) x) →
      ∀ t, |(conj (X t) * Y t).im| ≤ M * (∫ x in 0..(2 * Real.pi), ‖X x‖ ^ 2) := by
  refine ⟨(1 + 2 * ((1 + C / (1 / 8 : ℝ) ^ 2) * (b - a) ^ 4 +
    2 * ((b - a) / (1 / 8 : ℝ)) ^ 2)) / (2 * ((b - a) ^ 3 / 6)), ?_, ?_⟩
  · have : 0 < b - a := sub_pos.mpr hab
    positivity
  · intro V k X Y hk hV hBound hX hY t
    exact hill_current_bound ha.le hab hb.le (by norm_num : (0 : ℝ) < 1 / 8)
      hk hC hV hBound hX hY t

end NLW
