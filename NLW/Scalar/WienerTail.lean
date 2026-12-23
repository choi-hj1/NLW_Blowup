module

public import NLW.Scalar.RiccatiCutoff
public import NLW.Scalar.WienerSeries
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Wiener tails and angle differentiation

Support away from the retained harmonics gives an exponentially small
unweighted tail. The exponential weight also controls all fixed orders of
angle differentiation on the even Fourier modes.
-/

public section

open Function
open scoped ContDiff

namespace NLW

/-- A bounded symbol vanishing on the retained even harmonics gives an
absolutely summable tail with exponential decay in the scale. -/
theorem wiener_tail_bound {a k C : ℝ} {f q : ℤ → ℂ} (ha : 0 ≤ a)
    (hf : WienerSummable a f) (hC : 0 ≤ C) (hbound : ∀ j, ‖q j‖ ≤ C)
    (hzero : ∀ j : ℤ, |2 * (j : ℝ)| ≤ k → q j = 0) :
    Summable (fun j => ‖q j * f j‖) ∧
      (∑' j : ℤ, ‖q j * f j‖) ≤ C * Real.exp (-a * k / 2) * wienerNorm a f := by
  have hpoint (j : ℤ) :
      ‖q j * f j‖ ≤ (C * Real.exp (-a * k / 2)) * (wienerWeight a j * ‖f j‖) := by
    by_cases hj : |2 * (j : ℝ)| ≤ k
    · rw [hzero j hj, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg hC (Real.exp_pos _).le)
        (mul_nonneg (wienerWeight_pos a j).le (norm_nonneg _))
    · have hj' : k / 2 ≤ |(j : ℝ)| := by
        rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at hj
        linarith only [lt_of_not_ge hj]
      have hweight : 1 ≤ Real.exp (-a * k / 2) * wienerWeight a j := by
        rw [wienerWeight, ← Real.exp_add]
        apply Real.one_le_exp
        linarith only [mul_le_mul_of_nonneg_left hj' ha]
      calc
        ‖q j * f j‖ ≤ C * ‖f j‖ := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hbound j) (norm_nonneg _)
        _ ≤ (Real.exp (-a * k / 2) * wienerWeight a j) * (C * ‖f j‖) :=
          le_mul_of_one_le_left (mul_nonneg hC (norm_nonneg _)) hweight
        _ = _ := by ring
  have hmajor := Summable.mul_left (C * Real.exp (-a * k / 2)) hf
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint hmajor
  refine ⟨hs, (hs.tsum_le_tsum hpoint hmajor).trans_eq ?_⟩
  rw [tsum_mul_left, wienerNorm]

/-- Each logarithmic scale derivative of the Riccati omission symbol has an
absolutely summable Fourier tail bounded by a constant depending only on its
order, times the exponential decay and the weighted input norm. -/
theorem exists_wiener_tail_bound_riccatiOmission (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a k : ℝ} {f : ℤ → ℂ}, 0 < a → 0 < k →
      WienerSummable a f →
      Summable (fun j : ℤ =>
        ‖Complex.ofReal ((scaleDeriv^[m] (riccatiOmission (2 * (j : ℝ)))) k) * f j‖) ∧
      (∑' j : ℤ,
        ‖Complex.ofReal ((scaleDeriv^[m] (riccatiOmission (2 * (j : ℝ)))) k) * f j‖) ≤
        C * Real.exp (-a * k / 2) * wienerNorm a f := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_iterate_scaleDeriv_riccatiOmission_le m
  refine ⟨C, hC, fun {a k f} ha hk hf => wiener_tail_bound ha.le hf hC ?_ ?_⟩
  · intro j
    rw [Complex.norm_real]
    exact hbound _ _ hk
  · intro j hj
    rw [iterate_scaleDeriv_riccatiOmission_eq_zero m hk hj, Complex.ofReal_zero]

/-- The norm of the differentiated Fourier term is bounded uniformly in the
angle by an explicit multiple of its exponentially weighted coefficient. -/
theorem norm_wiener_angle_term_le {a : ℝ} (ha : 0 < a) (m : ℕ) (g : ℤ → ℂ)
    (j : ℤ) (θ : ℝ) :
    ‖(2 * (j : ℂ) * Complex.I) ^ m * g j * wienerMode j θ‖ ≤
      ((m.factorial : ℝ) * (2 / a) ^ m) * (wienerWeight a j * ‖g j‖) := by
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hpow := (div_le_iff₀ hfac).mp
    (Real.pow_div_factorial_le_exp (a * |(j : ℝ)|) (mul_nonneg ha.le (abs_nonneg (j : ℝ))) m)
  have hscale : 2 * |(j : ℝ)| = (2 / a) * (a * |(j : ℝ)|) := by
    rw [← mul_assoc, div_mul_cancel₀ _ ha.ne']
  simp only [norm_mul, norm_pow, Complex.norm_two, Complex.norm_intCast,
    Complex.norm_I, norm_wienerMode, mul_one]
  rw [hscale, mul_pow]
  calc
    _ ≤ ((2 / a) ^ m * (Real.exp (a * |(j : ℝ)|) * m.factorial)) * ‖g j‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (pow_nonneg (div_nonneg (by norm_num) ha.le) _))
        (norm_nonneg _)
    _ = _ := by unfold wienerWeight; ring

/-- The differentiated Fourier terms at each angle are absolutely summable,
with a uniform bound in terms of the original Wiener norm. -/
theorem wiener_angle_sum_bound {a : ℝ} {g : ℤ → ℂ} (ha : 0 < a)
    (hg : WienerSummable a g) (m : ℕ) (θ : ℝ) :
    Summable (fun j : ℤ => ‖(2 * (j : ℂ) * Complex.I) ^ m * g j * wienerMode j θ‖) ∧
      (∑' j : ℤ, ‖(2 * (j : ℂ) * Complex.I) ^ m * g j * wienerMode j θ‖) ≤
        ((m.factorial : ℝ) * (2 / a) ^ m) * wienerNorm a g := by
  have hmajor := Summable.mul_left ((m.factorial : ℝ) * (2 / a) ^ m) hg
  have hpoint (j : ℤ) := norm_wiener_angle_term_le ha m g j θ
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint hmajor
  refine ⟨hs, (hs.tsum_le_tsum hpoint hmajor).trans_eq ?_⟩
  rw [tsum_mul_left, wienerNorm]

/-- The coefficients of every fixed angle derivative have a bounded unweighted
absolute sum. -/
theorem wiener_angle_coeff_sum_bound {a : ℝ} {g : ℤ → ℂ} (ha : 0 < a)
    (hg : WienerSummable a g) (m : ℕ) :
    Summable (fun j : ℤ => ‖(2 * (j : ℂ) * Complex.I) ^ m * g j‖) ∧
      (∑' j : ℤ, ‖(2 * (j : ℂ) * Complex.I) ^ m * g j‖) ≤
        ((m.factorial : ℝ) * (2 / a) ^ m) * wienerNorm a g := by
  simpa only [norm_mul, norm_wienerMode, mul_one] using wiener_angle_sum_bound ha hg m 0

/-- Angle differentiation of a Fourier mode multiplies it by its imaginary frequency. -/
theorem hasDerivAt_wienerMode (j : ℤ) (θ : ℝ) :
    HasDerivAt (wienerMode j) ((2 * (j : ℂ) * Complex.I) * wienerMode j θ) θ := by
  have harg := (((hasDerivAt_id θ).const_mul (2 * (j : ℝ))).ofReal_comp).const_mul Complex.I
  have h := harg.cexp
  convert h using 1
  · rfl
  · change (2 * (j : ℂ) * Complex.I) * wienerMode j θ =
      wienerMode j θ * (Complex.I * ((2 * (j : ℝ) * 1 : ℝ) : ℂ))
    simp only [mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
    ring

private theorem hasDerivAt_wienerAngleTerm (m : ℕ) (j : ℤ) (c : ℂ) (θ : ℝ) :
    HasDerivAt (fun t => (2 * (j : ℂ) * Complex.I) ^ m * c * wienerMode j t)
      ((2 * (j : ℂ) * Complex.I) ^ (m + 1) * c * wienerMode j θ) θ := by
  convert (hasDerivAt_wienerMode j θ).const_mul ((2 * (j : ℂ) * Complex.I) ^ m * c)
    using 1
  rw [pow_succ]
  ring

/-- Iterated differentiation of an individual Fourier term raises its
imaginary frequency to the derivative order. -/
theorem iteratedDeriv_wiener_term (m : ℕ) (j : ℤ) (c : ℂ) (θ : ℝ) :
    iteratedDeriv m (fun t => c * wienerMode j t) θ =
      (2 * (j : ℂ) * Complex.I) ^ m * c * wienerMode j θ := by
  induction m generalizing θ with
  | zero => simp only [iteratedDeriv_zero, pow_zero, one_mul]
  | succ m ih =>
    rw [iteratedDeriv_succ, funext ih]
    exact (hasDerivAt_wienerAngleTerm m j c θ).deriv

private theorem hasDerivAt_wienerAngleSum {a : ℝ} {g : ℤ → ℂ} (ha : 0 < a)
    (hg : WienerSummable a g) (m : ℕ) (θ : ℝ) :
    HasDerivAt (fun t => ∑' j : ℤ, (2 * (j : ℂ) * Complex.I) ^ m * g j * wienerMode j t)
      (∑' j : ℤ, (2 * (j : ℂ) * Complex.I) ^ (m + 1) * g j * wienerMode j θ) θ := by
  exact hasDerivAt_tsum (y₀ := θ)
    (g := fun j : ℤ => fun t => (2 * (j : ℂ) * Complex.I) ^ m * g j * wienerMode j t)
    (g' := fun j : ℤ => fun t => (2 * (j : ℂ) * Complex.I) ^ (m + 1) * g j * wienerMode j t)
    (Summable.mul_left (((m + 1).factorial : ℝ) * (2 / a) ^ (m + 1)) hg)
    (fun j => hasDerivAt_wienerAngleTerm m j (g j))
    (fun j t => norm_wiener_angle_term_le ha (m + 1) g j t)
    (wiener_angle_sum_bound ha hg m θ).1.of_norm θ

/-- Every iterated angle derivative of a Wiener evaluation is the pointwise
sum obtained by differentiating its Fourier terms. -/
theorem iteratedDeriv_wienerEval {a : ℝ} {g : ℤ → ℂ} (ha : 0 < a)
    (hg : WienerSummable a g) (m : ℕ) (θ : ℝ) :
    iteratedDeriv m (wienerEval g) θ =
      ∑' j : ℤ, (2 * (j : ℂ) * Complex.I) ^ m * g j * wienerMode j θ := by
  induction m generalizing θ with
  | zero => simp only [iteratedDeriv_zero, pow_zero, one_mul, wienerEval]
  | succ m ih =>
    rw [iteratedDeriv_succ, funext ih]
    exact (hasDerivAt_wienerAngleSum ha hg m θ).deriv

/-- The iterated derivative commutes pointwise with summation of the Fourier series. -/
theorem iteratedDeriv_wienerEval_eq_tsum {a : ℝ} {g : ℤ → ℂ} (ha : 0 < a)
    (hg : WienerSummable a g) (m : ℕ) (θ : ℝ) :
    iteratedDeriv m (wienerEval g) θ =
      ∑' j : ℤ, iteratedDeriv m (fun t => g j * wienerMode j t) θ := by
  simp only [iteratedDeriv_wiener_term, iteratedDeriv_wienerEval ha hg]

/-- The derivative of each iterated angle derivative is the next Fourier sum. -/
theorem hasDerivAt_iteratedDeriv_wienerEval {a : ℝ} {g : ℤ → ℂ} (ha : 0 < a)
    (hg : WienerSummable a g) (m : ℕ) (θ : ℝ) :
    HasDerivAt (iteratedDeriv m (wienerEval g))
      (∑' j : ℤ, (2 * (j : ℂ) * Complex.I) ^ (m + 1) * g j * wienerMode j θ) θ := by
  rw [funext (iteratedDeriv_wienerEval ha hg m)]
  exact hasDerivAt_wienerAngleSum ha hg m θ

/-- The angle evaluation of an exponentially weighted Wiener series is smooth. -/
theorem contDiff_wienerEval {a : ℝ} {g : ℤ → ℂ} (ha : 0 < a)
    (hg : WienerSummable a g) : ContDiff ℝ ∞ (wienerEval g) := by
  rw [contDiff_infty]
  intro n
  exact contDiff_of_differentiable_iteratedDeriv fun m _ θ =>
    (hasDerivAt_iteratedDeriv_wienerEval ha hg m θ).differentiableAt

/-- Every pointwise angle derivative is bounded by the same constant as its
absolutely convergent Fourier series. -/
theorem norm_iteratedDeriv_wienerEval_le {a : ℝ} {g : ℤ → ℂ} (ha : 0 < a)
    (hg : WienerSummable a g) (m : ℕ) (θ : ℝ) :
    ‖iteratedDeriv m (wienerEval g) θ‖ ≤
      ((m.factorial : ℝ) * (2 / a) ^ m) * wienerNorm a g := by
  rw [iteratedDeriv_wienerEval ha hg m θ]
  obtain ⟨hs, hbound⟩ := wiener_angle_sum_bound ha hg m θ
  exact (norm_tsum_le_tsum_norm hs).trans hbound

end NLW
