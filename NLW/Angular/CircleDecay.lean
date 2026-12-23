module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Fourier coefficient decay for periodic functions

Repeated integration by parts gives a bound on each nonzero coefficient in terms of the
corresponding iterated derivative. Compactness then yields rapid decay and absolute summability.
-/

public section

namespace NLW

open Set MeasureTheory
open scoped ContDiff

variable {T : ℝ} {f : ℝ → ℂ}

/-- An upper bound on the norm over one period also bounds every normalized coefficient. -/
theorem norm_fourierCoeffOn_le (hT : 0 < T) {M : ℝ}
    (hM : ∀ x ∈ Icc 0 T, ‖f x‖ ≤ M) (k : ℤ) :
    ‖AddCircle.fourierCoeffOn hT f k‖ ≤ M := by
  rw [AddCircle.fourierCoeffOn_eq_integral, norm_smul, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg (one_div_nonneg.mpr hT.le)]
  have hi : ‖∫ x in 0..T, AddCircle.fourier (-k) (x : AddCircle T) • f x‖ ≤ M * T := by
    simpa only [sub_zero, abs_of_pos hT] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun x : ℝ => AddCircle.fourier (-k) (x : AddCircle T) • f x)
        (a := 0) (b := T) (C := M) fun x hx => by
          rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
          exact hM x (Ioc_subset_Icc_self (uIoc_of_le hT.le ▸ hx)))
  calc
    _ ≤ (1 / T) * (M * T) := mul_le_mul_of_nonneg_left hi (one_div_nonneg.mpr hT.le)
    _ = M := by field_simp

private theorem periodic_iteratedDeriv (hp : Function.Periodic f T) (n : ℕ) :
    Function.Periodic (iteratedDeriv n f) T := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    intro x
    rw [← deriv_comp_add_const]
    exact congrArg (fun g : ℝ → ℂ => deriv g x) (funext ih)

/-- At a nonzero frequency, repeated integration by parts expresses the coefficient
in terms of the coefficient of the iterated derivative. -/
theorem fourierCoeffOn_eq_pow_mul_iteratedDeriv (hT : 0 < T)
    (hp : Function.Periodic f T) (n : ℕ) (hf : ContDiff ℝ n f) {k : ℤ} (hk : k ≠ 0) :
    AddCircle.fourierCoeffOn hT f k =
      ((T : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ))) ^ n *
        AddCircle.fourierCoeffOn hT (iteratedDeriv n f) k := by
  induction n with
  | zero => simp only [iteratedDeriv_zero, pow_zero, one_mul]
  | succ n ih =>
    have hb := periodic_iteratedDeriv hp n 0
    rw [zero_add] at hb
    have hd (x : ℝ) : HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f x) x := by
      rw [iteratedDeriv_succ]
      exact (hf.differentiable_iteratedDeriv' n x).hasDerivAt
    have hstep := AddCircle.fourierCoeffOn_of_hasDerivAt hT hk (fun x _ => hd x)
      ((hf.continuous_iteratedDeriv' (n + 1)).intervalIntegrable 0 T)
    have hrec : AddCircle.fourierCoeffOn hT (iteratedDeriv n f) k =
        ((T : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ))) *
          AddCircle.fourierCoeffOn hT (iteratedDeriv (n + 1) f) k := by
      rw [hstep]
      simp only [hb, sub_self, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero,
        neg_mul, div_eq_mul_inv, one_mul, inv_neg, mul_neg, neg_neg]
      ac_rfl
    rw [ih (hf.of_le (by exact_mod_cast Nat.le_succ n)), hrec]
    simp only [pow_succ, mul_assoc]

private theorem one_le_abs_intCast {k : ℤ} (hk : k ≠ 0) : 1 ≤ |(k : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast (show (1 : ℤ) ≤ |k| from (abs_pos.mpr hk : 0 < |k|))

/-- Bounds on the norms of the function and its derivative of order n over one period
give a uniform polynomially weighted coefficient bound. -/
theorem one_add_abs_pow_mul_norm_fourierCoeffOn_le (hT : 0 < T)
    (hp : Function.Periodic f T) (n : ℕ) (hf : ContDiff ℝ n f) {M₀ Mₙ : ℝ}
    (h₀ : ∀ x ∈ Icc 0 T, ‖f x‖ ≤ M₀)
    (hₙ : ∀ x ∈ Icc 0 T, ‖iteratedDeriv n f x‖ ≤ Mₙ) (k : ℤ) :
    (1 + |(k : ℝ)|) ^ n * ‖AddCircle.fourierCoeffOn hT f k‖ ≤
      max M₀ ((T / Real.pi) ^ n * Mₙ) := by
  by_cases hk : k = 0
  · subst k
    simp only [Int.cast_zero, abs_zero, add_zero, one_pow, one_mul]
    exact (norm_fourierCoeffOn_le hT h₀ 0).trans (le_max_left _ _)
  have ha := one_le_abs_intCast hk
  have hap : 0 < |(k : ℝ)| := lt_of_lt_of_le zero_lt_one ha
  have hratio : (1 + |(k : ℝ)|) * (T / (2 * Real.pi * |(k : ℝ)|)) ≤ T / Real.pi := by
    calc
      _ ≤ (2 * |(k : ℝ)|) * (T / (2 * Real.pi * |(k : ℝ)|)) :=
        mul_le_mul_of_nonneg_right (by linarith only [ha]) (by positivity)
      _ = _ := by field_simp [Real.pi_ne_zero, hap.ne']
  rw [fourierCoeffOn_eq_pow_mul_iteratedDeriv hT hp n hf hk, norm_mul, norm_pow,
    norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_of_nonneg hT.le, Complex.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_two, Complex.norm_intCast, ← mul_assoc, ← mul_pow]
  refine le_trans ?_ (le_max_right _ _)
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hratio n)
    (norm_fourierCoeffOn_le hT hₙ k) (norm_nonneg _) (by positivity)

private theorem exists_nonneg_bound_on_Icc {g : ℝ → ℂ} (hT : 0 < T) (hg : Continuous g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc 0 T, ‖g x‖ ≤ M := by
  obtain ⟨x, _, hx⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) hg.norm.continuousOn
  exact ⟨‖g x‖, norm_nonneg _, fun y hy => hx hy⟩

/-- Every polynomial weight times the norm of the coefficients of a smooth periodic
function is uniformly bounded. -/
theorem exists_one_add_abs_pow_mul_norm_fourierCoeffOn_le (hT : 0 < T)
    (hp : Function.Periodic f T) (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ k : ℤ, (1 + |(k : ℝ)|) ^ n * ‖AddCircle.fourierCoeffOn hT f k‖ ≤ C := by
  have hfn : ContDiff ℝ n f := hf.of_le (by simp)
  obtain ⟨M₀, hM₀, h₀⟩ := exists_nonneg_bound_on_Icc hT hf.continuous
  obtain ⟨Mₙ, _, hₙ⟩ := exists_nonneg_bound_on_Icc hT (hfn.continuous_iteratedDeriv' n)
  exact ⟨max M₀ ((T / Real.pi) ^ n * Mₙ), hM₀.trans (le_max_left _ _),
    one_add_abs_pow_mul_norm_fourierCoeffOn_le hT hp n hfn h₀ hₙ⟩

/-- The coefficients are absolutely summable with every polynomial weight. -/
theorem summable_one_add_abs_pow_mul_norm_fourierCoeffOn (hT : 0 < T)
    (hp : Function.Periodic f T) (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    Summable (fun k : ℤ => (1 + |(k : ℝ)|) ^ n * ‖AddCircle.fourierCoeffOn hT f k‖) := by
  obtain ⟨C, _, hbound⟩ :=
    exists_one_add_abs_pow_mul_norm_fourierCoeffOn_le hT hp hf (n + 2)
  have hseries : Summable (fun k : ℤ => |(k : ℝ)| ^ (-(2 : ℝ))) :=
    Real.summable_abs_int_rpow (by norm_num)
  apply (hseries.mul_left C).of_norm_bounded_eventually
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with k hk
  have ha : 0 < |(k : ℝ)| := lt_of_lt_of_le zero_lt_one (one_le_abs_intCast hk)
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg ha.le, Real.rpow_two,
    ← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos ha 2)).2
  calc
    _ ≤ ((1 + |(k : ℝ)|) ^ n * ‖AddCircle.fourierCoeffOn hT f k‖) *
          (1 + |(k : ℝ)|) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le (by linarith) 2) (by positivity)
    _ = (1 + |(k : ℝ)|) ^ (n + 2) * ‖AddCircle.fourierCoeffOn hT f k‖ := by
      rw [pow_add]
      ac_rfl
    _ ≤ C := hbound k

/-- The complex Fourier coefficients of a smooth periodic function are summable. -/
theorem summable_fourierCoeffOn (hT : 0 < T) (hp : Function.Periodic f T)
    (hf : ContDiff ℝ ∞ f) :
    Summable (AddCircle.fourierCoeffOn hT f) :=
  Summable.of_norm (by
    simpa only [pow_zero, one_mul] using
      summable_one_add_abs_pow_mul_norm_fourierCoeffOn hT hp hf 0)

end NLW
