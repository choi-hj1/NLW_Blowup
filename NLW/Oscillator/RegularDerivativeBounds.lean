module

public import NLW.Oscillator.TransferBasis
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import NLW.Oscillator.EvenRemainder
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Low-frequency derivatives of the transfer coefficients

Evenness and the vanishing lower-left entry remove the apparent singularity in
the change of basis. Cauchy's mean value theorem gives quantitative cancellation
using only the second derivative.
-/

public section

open Set
open scoped ContDiff Interval

namespace NLW

private theorem abs_le_quadratic_of_hasDerivAt {f f' : ℝ → ℝ} {u K : ℝ}
    (hu : 0 < u) (hf₀ : f 0 = 0) (hc : Continuous f)
    (hd : ∀ x, HasDerivAt f (f' x) x)
    (hb : ∀ x ∈ Ioo 0 u, |f' x| ≤ K * x) :
    |f u| ≤ (K / 2) * u ^ 2 := by
  have hsq (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    rw [show (fun y : ℝ => y ^ 2) = id * id from funext (fun y => pow_two y)]
    refine ((hasDerivAt_id x).mul (hasDerivAt_id x)).congr_deriv ?_
    simp only [id_eq, one_mul, mul_one, two_mul]
  obtain ⟨c, hc', heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hu
    hc.continuousOn (fun x _ => hd x) (fun y => y ^ 2) (fun y => 2 * y)
    (continuous_id.pow 2).continuousOn (fun x _ => hsq x)
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), hf₀, sub_zero] at heq
  have hv : |f u| * (2 * c) = u ^ 2 * |f' c| := by
    have habs := congrArg abs heq.symm
    simpa only [abs_mul, abs_of_nonneg (sq_nonneg u),
      abs_of_pos (mul_pos zero_lt_two hc'.1)] using habs
  apply (mul_le_mul_iff_of_pos_right (mul_pos zero_lt_two hc'.1)).mp
  calc
    |f u| * (2 * c) = u ^ 2 * |f' c| := hv
    _ ≤ u ^ 2 * (K * c) := mul_le_mul_of_nonneg_left (hb c hc') (sq_nonneg u)
    _ = (K / 2 * u ^ 2) * (2 * c) := by ring

/-- An even function vanishing at zero has quadratic cancellation. The quotient
by frequency and its actual derivative satisfy bounds from the second derivative alone. -/
theorem abs_div_and_deriv_le_of_even {f : ℝ → ℝ} {K u : ℝ}
    (he : Function.Even f) (h₀ : f 0 = 0) (hs : ContDiff ℝ 2 f)
    (hK : ∀ x : ℝ, |x| ≤ 1 → |iteratedDeriv 2 f x| ≤ K)
    (hu : 0 < u) (hu₁ : u ≤ 1) :
    |f u / u| ≤ (K / 2) * u ∧ |deriv (fun x => f x / x) u| ≤ K / 2 := by
  have hd := hs.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have hd' := hs.differentiable_deriv_two
  have he₀ : deriv f 0 = 0 := by
    simpa only [iteratedDeriv_one] using iteratedDeriv_eq_zero_of_even_of_odd he
      (n := 1) (by decide)
  have hbound (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : ‖deriv (deriv f) x‖ ≤ K := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero, Real.norm_eq_abs] using
      hK x (by simpa only [abs_of_nonneg hx.1] using hx.2)
  have hfirst (x : ℝ) (hx : x ∈ Ioo 0 u) : |deriv f x| ≤ K * x := by
    have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => hd' z) hbound ⟨le_rfl, zero_le_one⟩ ⟨hx.1.le, hx.2.le.trans hu₁⟩
    simpa only [he₀, sub_zero, Real.norm_eq_abs, abs_of_pos hx.1] using h
  have hf := abs_le_quadratic_of_hasDerivAt hu h₀ hd.continuous
    (fun x => (hd x).hasDerivAt) hfirst
  have hnum (x : ℝ) :
      HasDerivAt (fun y => y * deriv f y - f y) (x * deriv (deriv f) x) x := by
    refine (((hasDerivAt_id x).mul (hd' x).hasDerivAt).sub (hd x).hasDerivAt).congr_deriv ?_
    simp only [id_eq, one_mul, add_sub_cancel_left]
  have hquad :=
    abs_le_quadratic_of_hasDerivAt (f := fun y => y * deriv f y - f y) (K := K) hu (by simp only [zero_mul, h₀, sub_zero])
      ((continuous_id.mul hd'.continuous).sub hd.continuous) hnum (by
        intro x hx
        rw [abs_mul, abs_of_pos hx.1, mul_comm x]
        exact mul_le_mul_of_nonneg_right
          (by simpa only [Real.norm_eq_abs] using hbound x ⟨hx.1.le, hx.2.le.trans hu₁⟩)
          hx.1.le)
  constructor
  · rw [abs_div, abs_of_pos hu, div_le_iff₀ hu]
    simpa only [pow_two, mul_assoc] using hf
  · have hquot : HasDerivAt (fun x => f x / x)
        ((deriv f u * u - f u) / u ^ 2) u := by
      simpa only [id_eq, mul_one] using (hd u).hasDerivAt.fun_div (hasDerivAt_id u) hu.ne'
    rw [hquot.deriv]
    rw [abs_div, abs_of_pos (sq_pos_of_pos hu), div_le_iff₀ (sq_pos_of_pos hu)]
    simpa only [mul_comm (deriv f u) u] using hquad

private theorem transferA_eq_real_imag (M : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) :
    transferA u M =
      (((M 0 0 + M 1 1 : ℝ) : ℂ) + Complex.I * ((u * M 0 1 - M 1 0 / u : ℝ) : ℂ)) / 2 := by
  simp only [transferA, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_div, div_mul_eq_div_div, Complex.div_I]
  ring

private theorem transferB_eq_real_imag (M : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) :
    transferB u M =
      (((M 0 0 - M 1 1 : ℝ) : ℂ) + Complex.I * ((u * M 0 1 + M 1 0 / u : ℝ) : ℂ)) / 2 := by
  simp only [transferB, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_div, div_mul_eq_div_div, Complex.div_I]
  ring

private theorem norm_complex_real_imag (a b : ℝ) :
    ‖((a : ℂ) + Complex.I * (b : ℂ)) / 2‖ ≤ (|a| + |b|) / 2 := by
  rw [norm_div, ← Complex.ofReal_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  apply div_le_div_of_nonneg_right _ zero_le_two
  simpa only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul] using
    norm_add_le (a : ℂ) (Complex.I * (b : ℂ))

/-- For an even real matrix family with vanishing lower-left entry at zero, an
entrywise bound through order two gives a uniform bound on both complex transfer
derivatives for positive frequencies at most one. -/
theorem norm_deriv_transferA_and_transferB_le {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {K u : ℝ} (he : Function.Even M) (h₀ : M 0 1 0 = 0)
    (hs : ∀ i j, ContDiff ℝ 2 (fun x => M x i j))
    (hK : ∀ k : ℕ, k ≤ 2 → ∀ (x : ℝ), |x| ≤ 1 → ∀ i j,
      |iteratedDeriv k (fun y => M y i j) x| ≤ K)
    (hu : 0 < u) (hu₁ : u ≤ 1) :
    ‖deriv (fun x => transferA x (M x)) u‖ ≤ (9 / 4) * K ∧
      ‖deriv (fun x => transferB x (M x)) u‖ ≤ (9 / 4) * K := by
  have hd (i j : Fin 2) :=
    ((hs i j).differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0) u).hasDerivAt
  have hu' : |u| ≤ 1 := by rwa [abs_of_pos hu]
  have hentry (i j : Fin 2) : |M u i j| ≤ K := by
    simpa only [iteratedDeriv_zero] using hK 0 (by decide) u hu' i j
  have hderiv (i j : Fin 2) : |deriv (fun x => M x i j) u| ≤ K := by
    simpa only [iteratedDeriv_one] using hK 1 (by decide) u hu' i j
  have hp : HasDerivAt (fun x => x * M x 0 1)
      (M u 0 1 + u * deriv (fun x => M x 0 1) u) u := by
    refine ((hasDerivAt_id u).mul (hd 0 1)).congr_deriv ?_
    simp only [id_eq, one_mul]
  have hpbound : |M u 0 1 + u * deriv (fun x => M x 0 1) u| ≤ 2 * K := by
    have hb : |u * deriv (fun x => M x 0 1) u| ≤ K := by
      rw [abs_mul, abs_of_pos hu]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu₁).trans (hderiv 0 1)
    linarith only [abs_add_le (M u 0 1) (u * deriv (fun x => M x 0 1) u), hentry 0 1, hb]
  have hq : HasDerivAt (fun x => M x 1 0 / x) (deriv (fun x => M x 1 0 / x) u) u :=
    ((hd 1 0).fun_div (hasDerivAt_id u) hu.ne').differentiableAt.hasDerivAt
  have hqbound := (abs_div_and_deriv_le_of_even
    (fun x => congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ => N 1 0) (he x))
    h₀ (hs 1 0) (fun x hx => hK 2 le_rfl x hx 1 0) hu hu₁).2
  constructor
  · simp_rw [transferA_eq_real_imag]
    have hA := (((hd 0 0).add (hd 1 1)).ofReal_comp.add
      ((hp.sub hq).ofReal_comp.const_mul Complex.I) |>.div_const 2).deriv
    simp only [Pi.add_apply, Pi.sub_apply] at hA
    rw [hA]
    apply (norm_complex_real_imag _ _).trans
    have himag := abs_sub_le (M u 0 1 + u * deriv (fun x => M x 0 1) u) 0
      (deriv (fun x => M x 1 0 / x) u)
    simp only [sub_zero, zero_sub, abs_neg] at himag
    linarith only [abs_add_le (deriv (fun x => M x 0 0) u) (deriv (fun x => M x 1 1) u),
      himag,
      hderiv 0 0, hderiv 1 1, hpbound, hqbound]
  · simp_rw [transferB_eq_real_imag]
    have hB := (((hd 0 0).sub (hd 1 1)).ofReal_comp.add
      ((hp.add hq).ofReal_comp.const_mul Complex.I) |>.div_const 2).deriv
    simp only [Pi.add_apply, Pi.sub_apply] at hB
    rw [hB]
    apply (norm_complex_real_imag _ _).trans
    have hdiag := abs_sub_le (deriv (fun x => M x 0 0) u) 0 (deriv (fun x => M x 1 1) u)
    simp only [sub_zero, zero_sub, abs_neg] at hdiag
    linarith only [hdiag, abs_add_le (M u 0 1 + u * deriv (fun x => M x 0 1) u)
      (deriv (fun x => M x 1 0 / x) u), hderiv 0 0, hderiv 1 1, hpbound, hqbound]

/-- Division by the frequency preserves smoothness for an even smooth real
function vanishing at zero, with the quotient assigned its usual value zero there. -/
theorem contDiff_div_of_even {f : ℝ → ℝ} (he : Function.Even f)
    (h₀ : f 0 = 0) (hs : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => f x / x) := by
  have hd := hs.differentiable (by simp)
  have hsd := hs.deriv' (n := ∞)
  have he₀ : deriv f 0 = 0 := by
    simpa only [iteratedDeriv_one] using iteratedDeriv_eq_zero_of_even_of_odd he
      (n := 1) (by decide)
  have hrepr (x : ℝ) : f x / x = ∫ t in (0 : ℝ)..1, deriv f (x * t) := by
    by_cases hx : x = 0
    · simp [hx, he₀]
    · rw [intervalIntegral.integral_comp_mul_left _ hx, mul_zero, mul_one,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => (hd t).hasDerivAt) (hsd.continuous.intervalIntegrable 0 x),
        h₀, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hc : ContDiff ℝ ∞ (Function.uncurry (fun x t : ℝ => deriv f (x * t))) :=
    hsd.comp (contDiff_fst.mul contDiff_snd)
  have hint := hc.parametric_integral (μ := MeasureTheory.volume) (s₀ := Ioc (0 : ℝ) 1)
    isCompact_Icc Ioc_subset_Icc_self (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  simp_rw [hrepr, intervalIntegral.integral_of_le zero_le_one]
  exact hint

/-- Both complex coefficients of an even smooth transfer with vanishing
lower-left zero-frequency entry are smooth on the entire real frequency axis. -/
theorem contDiff_transferA_and_transferB {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (he : Function.Even M) (h₀ : M 0 1 0 = 0)
    (hs : ∀ i j, ContDiff ℝ ∞ (fun x => M x i j)) :
    ContDiff ℝ ∞ (fun x => transferA x (M x)) ∧
      ContDiff ℝ ∞ (fun x => transferB x (M x)) := by
  have hq := contDiff_div_of_even
    (fun x => congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ => N 1 0) (he x)) h₀ (hs 1 0)
  have hp := contDiff_id.mul (hs 0 1)
  have hc : ContDiff ℝ ∞ (Complex.ofReal : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  constructor
  · simp_rw [transferA_eq_real_imag]
    exact ((hc.comp ((hs 0 0).add (hs 1 1))).add
      (contDiff_const.mul (hc.comp (hp.sub hq)))).div_const 2
  · simp_rw [transferB_eq_real_imag]
    exact ((hc.comp ((hs 0 0).sub (hs 1 1))).add
      (contDiff_const.mul (hc.comp (hp.add hq)))).div_const 2

end NLW
