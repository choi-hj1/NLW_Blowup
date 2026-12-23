module

public import NLW.Angular.BurgersIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Radial derivatives of the incoming damping and displacement -/

public section

namespace NLW

private theorem hasDerivAt_incident_exp (b κ : ℝ) :
    HasDerivAt (fun x => Real.exp (-b * (x - 1))) (-b * Real.exp (-b * (κ - 1))) κ := by
  simpa only [mul_one, mul_comm] using (((hasDerivAt_id' κ).sub_const 1).const_mul (-b)).exp

/-- Each radial derivative of the exponential contributes a factor of `-b`. -/
theorem iteratedDeriv_incident_exp (b : ℝ) (m : ℕ) (κ : ℝ) :
    iteratedDeriv m (fun x => Real.exp (-b * (x - 1))) κ =
      (-b) ^ m * Real.exp (-b * (κ - 1)) := by
  induction m generalizing κ with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, funext ih,
      ((hasDerivAt_incident_exp b κ).const_mul ((-b) ^ m)).deriv, pow_succ]
    ring

theorem abs_iteratedDeriv_incident_exp {b : ℝ} (hb : 0 < b) (m : ℕ) (κ : ℝ) :
    |iteratedDeriv m (fun x => Real.exp (-b * (x - 1))) κ| =
      b ^ m * Real.exp (-b * (κ - 1)) := by
  rw [iteratedDeriv_incident_exp, abs_mul, abs_pow, abs_neg, abs_of_pos hb,
    abs_of_pos (Real.exp_pos _)]

private theorem pow_mul_incident_exp_le_const {b κ : ℝ} (hb : 0 < b) (hκ : 1 ≤ κ) (k : ℕ) :
    κ ^ k * Real.exp (-b * (κ - 1)) ≤ Real.exp b * (k.factorial : ℝ) / b ^ k := by
  have hκ₀ := zero_le_one.trans hκ
  have hfac : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hpow : (b * κ) ^ k ≤ Real.exp (b * κ) * (k.factorial : ℝ) :=
    (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp (b * κ) (mul_nonneg hb.le hκ₀) k)
  have hprod : (b * κ) ^ k * Real.exp (-(b * κ)) ≤ (k.factorial : ℝ) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).2 (by simpa only [mul_comm] using hpow)
  calc
    _ = Real.exp b / b ^ k * ((b * κ) ^ k * Real.exp (-(b * κ))) := by
      rw [show -b * (κ - 1) = b + -(b * κ) by ring, Real.exp_add, mul_pow]
      field_simp [hb.ne']
    _ ≤ Real.exp b / b ^ k * (k.factorial : ℝ) :=
      mul_le_mul_of_nonneg_left hprod (div_nonneg (Real.exp_pos _).le (pow_nonneg hb.le _))
    _ = _ := by ring

private theorem pow_mul_incident_exp_le {b κ : ℝ} (hb : 0 < b) (hκ : 1 ≤ κ) (k : ℕ) :
    κ ^ k * Real.exp (-b * (κ - 1)) ≤
      (Real.exp (b / 2) * (k.factorial : ℝ) / (b / 2) ^ k) * Real.exp (-(b / 2) * (κ - 1)) := by
  have hsplit : Real.exp (-b * (κ - 1)) =
      Real.exp (-(b / 2) * (κ - 1)) * Real.exp (-(b / 2) * (κ - 1)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_mul_incident_exp_le_const (half_pos hb) hκ k) (Real.exp_pos _).le

/-- Multiplication by any fixed radial power preserves exponential decay
at half the damping rate, with an explicit constant. -/
theorem pow_mul_abs_iteratedDeriv_incident_exp_le {b κ : ℝ} (hb : 0 < b) (hκ : 1 ≤ κ) (m k : ℕ) :
    κ ^ k * |iteratedDeriv m (fun x => Real.exp (-b * (x - 1))) κ| ≤
      (b ^ m * Real.exp (b / 2) * (k.factorial : ℝ) / (b / 2) ^ k) *
        Real.exp (-(b / 2) * (κ - 1)) := by
  rw [abs_iteratedDeriv_incident_exp hb]
  calc
    _ = b ^ m * (κ ^ k * Real.exp (-b * (κ - 1))) := by ring
    _ ≤ b ^ m * ((Real.exp (b / 2) * (k.factorial : ℝ) / (b / 2) ^ k) *
        Real.exp (-(b / 2) * (κ - 1))) :=
      mul_le_mul_of_nonneg_left (pow_mul_incident_exp_le hb hκ k) (pow_nonneg hb.le _)
    _ = _ := by ring

private theorem exists_iteratedDeriv_quadratic_mul_incident_exp (b : ℝ) (m : ℕ) :
    ∀ A B C : ℝ, ∃ A' B' C' : ℝ,
      iteratedDeriv m (fun x => (A * x ^ 2 + B * x + C) * Real.exp (-b * (x - 1))) =
        fun x => (A' * x ^ 2 + B' * x + C') * Real.exp (-b * (x - 1)) := by
  induction m with
  | zero => exact fun A B C => ⟨A, B, C, iteratedDeriv_zero⟩
  | succ m ih =>
    intro A B C
    rw [iteratedDeriv_succ']
    have hderiv :
        deriv (fun x => (A * x ^ 2 + B * x + C) * Real.exp (-b * (x - 1))) =
          fun x => ((-b * A) * x ^ 2 + (2 * A - b * B) * x + (B - b * C)) *
            Real.exp (-b * (x - 1)) := by
      funext x
      have hid := hasDerivAt_id' x
      have hpoly := (((hid.fun_pow 2).const_mul A).fun_add (hid.const_mul B)).add_const C
      rw [(hpoly.fun_mul (hasDerivAt_incident_exp b x)).deriv]
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
      ring
    rw [hderiv]
    exact ih _ _ _

/-- Every positive derivative of the displacement primitive decays even
after multiplication by a fixed radial power. -/
theorem exists_bound_pow_mul_iteratedDeriv_succ_burgIntegral {b : ℝ} (hb : 0 < b) (m k : ℕ) :
    ∃ C ≥ 0, ∀ κ : ℝ, 1 ≤ κ →
      κ ^ k * |iteratedDeriv (m + 1) (burgIntegral b) κ| ≤
        C * Real.exp (-(b / 2) * (κ - 1)) := by
  obtain ⟨A, B, D, hpolynomial⟩ :=
    exists_iteratedDeriv_quadratic_mul_incident_exp b m (b ^ 2) 0 0
  have hderiv : deriv (burgIntegral b) = fun x =>
      (b ^ 2 * x ^ 2 + 0 * x + 0) * Real.exp (-b * (x - 1)) := by
    funext x
    simpa only [zero_mul, add_zero] using (hasDerivAt_burgIntegral hb x).deriv
  let S := |A| + |B| + |D|
  let C := S * (Real.exp (b / 2) * ((k + 2).factorial : ℝ) / (b / 2) ^ (k + 2))
  have hS : 0 ≤ S := add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro κ hκ
  have hκ₀ := zero_le_one.trans hκ
  have hκ₂ : κ ≤ κ ^ 2 := by
    simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hκ hκ₀
  have hpoly : |A * κ ^ 2 + B * κ + D| ≤ S * κ ^ 2 := by
    calc
      _ ≤ |A * κ ^ 2| + |B * κ| + |D| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ |A| * κ ^ 2 + |B| * κ ^ 2 + |D| * κ ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg κ), abs_of_nonneg hκ₀]
        exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hκ₂ (abs_nonneg _)))
          (by
            simpa only [mul_one] using
              mul_le_mul_of_nonneg_left (hκ.trans hκ₂) (abs_nonneg D))
      _ = _ := by dsimp only [S]; ring
  rw [iteratedDeriv_succ', hderiv, hpolynomial, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ κ ^ k * (S * κ ^ 2 * Real.exp (-b * (κ - 1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le) (pow_nonneg hκ₀ _)
    _ = S * (κ ^ (k + 2) * Real.exp (-b * (κ - 1))) := by rw [pow_add]; ring
    _ ≤ _ := by
      dsimp only [C]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_mul_incident_exp_le hb hκ (k + 2)) hS

/-- The displacement primitive and all its fixed derivatives are uniformly
bounded on the radial half-line. -/
theorem exists_bound_iteratedDeriv_burgIntegral {b : ℝ} (hb : 0 < b) (m : ℕ) :
    ∃ C ≥ 0, ∀ κ : ℝ, 1 ≤ κ → |iteratedDeriv m (burgIntegral b) κ| ≤ C := by
  cases m with
  | zero =>
    refine ⟨b + 2 + 2 / b, by positivity, ?_⟩
    intro κ hκ
    rw [iteratedDeriv_zero, abs_of_nonneg (burgIntegral_nonneg hb hκ)]
    exact burgIntegral_le hb hκ
  | succ m =>
    obtain ⟨C, hC, hbound⟩ := exists_bound_pow_mul_iteratedDeriv_succ_burgIntegral hb m 0
    refine ⟨C, hC, fun κ hκ => ?_⟩
    have hdecay : Real.exp (-(b / 2) * (κ - 1)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos hb).le) (sub_nonneg.mpr hκ))
    exact (by simpa only [pow_zero, one_mul] using hbound κ hκ :
      |iteratedDeriv (m + 1) (burgIntegral b) κ| ≤ C * Real.exp (-(b / 2) * (κ - 1))).trans
        (mul_le_of_le_one_right hC hdecay)

end NLW
