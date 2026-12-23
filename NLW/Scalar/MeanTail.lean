module

public import NLW.Scalar.MeanBracket
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import NLW.Scalar.TailGain

/-! # Tail weights for arithmetic means

The truncated bracket power obeys a maximum bound under a one-step mean update.
At the fourth-power output cutoff it controls the unscaled bracket power.
-/

public section

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `n`th power of the bracket at `x / j`, restricted to brackets at least `H⁻²`. -/
@[expose] noncomputable def meanTailWeight (H : ℝ) (n j : ℕ) (x : E) : ℝ :=
  let b := japaneseBracket ((j : ℝ)⁻¹ • x)
  if H ^ (-2 : ℝ) ≤ b then b ^ n else 0

/-- The tail weight of the updated mean is bounded by the larger of the old mean's
weight and the new term's weight. -/
theorem meanTailWeight_succ_le_max {H : ℝ} (hH : 0 < H) (n : ℕ)
    {j : ℕ} (hj : 0 < j) (x y : E) :
    meanTailWeight H n (j + 1) (x + y) ≤ max (meanTailWeight H n j x) (meanTailWeight H n 1 y) := by
  have hmon : Monotone (fun b : ℝ => if H ^ (-2 : ℝ) ≤ b then b ^ n else 0) := by
    intro a b hab
    change (if H ^ (-2 : ℝ) ≤ a then a ^ n else 0) ≤ (if H ^ (-2 : ℝ) ≤ b then b ^ n else 0)
    by_cases ha : H ^ (-2 : ℝ) ≤ a
    · rw [ite_eq_left ha, ite_eq_left (ha.trans hab)]
      exact pow_le_pow_left₀ ((Real.rpow_pos_of_pos hH _).le.trans ha) hab n
    · rw [ite_eq_right ha]
      by_cases hb : H ^ (-2 : ℝ) ≤ b
      · rw [ite_eq_left hb]
        exact pow_nonneg ((Real.rpow_pos_of_pos hH _).le.trans hb) n
      · rw [ite_eq_right hb]
  simpa only [meanTailWeight, Nat.cast_one, inv_one, one_smul] using
    monotone_japaneseBracket_mean_succ_le_max hmon x y hj

/-- Rescaling the argument by the reciprocal of `a ≥ 1` loses at most a factor `a`
in the Japanese bracket. -/
theorem japaneseBracket_le_mul_japaneseBracket_inv_smul {a : ℝ} (ha : 1 ≤ a) (x : E) :
    japaneseBracket x ≤ a * japaneseBracket (a⁻¹ • x) := by
  have hapos : 0 < a := zero_lt_one.trans_le ha
  have hnorm : ‖x‖ = a * ‖a⁻¹ • x‖ := by
    rw [← norm_smul_of_nonneg hapos.le, smul_smul, mul_inv_cancel₀ hapos.ne', one_smul]
  calc
    japaneseBracket x ≤ Real.sqrt (a ^ 2 * (1 + ‖a⁻¹ • x‖ ^ 2)) := by
      unfold japaneseBracket
      apply Real.sqrt_le_sqrt
      rw [mul_add, mul_one, ← mul_pow, ← hnorm]
      exact add_le_add (one_le_pow₀ ha) le_rfl
    _ = a * japaneseBracket (a⁻¹ • x) := by
      rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq hapos.le, japaneseBracket]

/-- At the fourth-power output cutoff, the truncated mean weight controls the full
bracket power at cost `j ^ n` when `j * H ^ 2 ≤ 1`. -/
theorem japaneseBracket_pow_le_mul_meanTailWeight {H : ℝ} (hH : 0 < H) (n : ℕ)
    {j : ℕ} (hj : 0 < j) (hscale : (j : ℝ) * H ^ 2 ≤ 1) (x : E)
    (houtput : H ^ (-4 : ℝ) ≤ japaneseBracket x) :
    japaneseBracket x ^ n ≤ (j : ℝ) ^ n * meanTailWeight H n j x := by
  have hjReal : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hjOne : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hbracket := japaneseBracket_le_mul_japaneseBracket_inv_smul hjOne x
  have hcutoff : H ^ (-2 : ℝ) ≤ H ^ (-4 : ℝ) / (j : ℝ) := by
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [Nat.cast_succ] at hscale ⊢
    exact inv_sq_le_inv_fourth_div hH p (by simpa only [mul_comm] using hscale)
  have hmean : H ^ (-2 : ℝ) ≤ japaneseBracket ((j : ℝ)⁻¹ • x) :=
    hcutoff.trans ((div_le_iff₀ hjReal).mpr (by
      simpa only [mul_comm] using houtput.trans hbracket))
  rw [meanTailWeight, ite_eq_left hmean, ← mul_pow]
  exact pow_le_pow_left₀ (japaneseBracket_pos x).le hbracket n

end NLW
