module

public import NLW.Angular.SpectralCutoff
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The scalar homogeneous heat trace correction -/

public section

namespace NLW

/-- The homogeneous correction at time `x` for eigenvalue `μ`, cutoff scale `b`,
initial time `a`, and input coefficient `c`. -/
@[expose] noncomputable def heatTraceMode (μ b a c x : ℝ) : ℝ :=
  -(1 / 4) * Real.exp (-μ * (x - a)) * (1 - spectralCutoff (b * μ)) / μ * c

/-- The correction vanishes at eigenvalue zero. -/
@[simp] theorem heatTraceMode_zero (b a c x : ℝ) : heatTraceMode 0 b a c x = 0 := by
  simp only [heatTraceMode, div_zero, zero_mul]

/-- The scalar correction solves the homogeneous heat equation at every time. -/
theorem hasDerivAt_heatTraceMode (μ b a c x : ℝ) :
    HasDerivAt (heatTraceMode μ b a c) (-μ * heatTraceMode μ b a c x) x := by
  have harg : HasDerivAt (fun y : ℝ => -μ * (y - a)) (-μ) x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).sub_const a).const_mul (-μ)
  unfold heatTraceMode
  convert (((harg.exp.const_mul (-(1 / 4))).mul_const
    (1 - spectralCutoff (b * μ))).div_const μ).mul_const c using 1
  ring

/-- Multiplication by the Laplace eigenvalue `-4 * μ` recovers the high-frequency
heat multiplier, including at eigenvalue zero. -/
theorem neg_four_mul_heatTraceMode (μ b a c x : ℝ) :
    -4 * μ * heatTraceMode μ b a c x =
      Real.exp (-μ * (x - a)) * (1 - spectralCutoff (b * μ)) * c := by
  by_cases hμ : μ = 0
  · subst μ
    have hcut : spectralCutoff 0 = 1 := spectralCutoff_eq_one (by norm_num)
    simp only [mul_zero, zero_mul, hcut, sub_self]
  · unfold heatTraceMode
    field_simp [hμ]

private theorem exp_neg_le_factorial_div_pow (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ Real.exp 1 * (Nat.factorial j : ℝ) / (1 + t) ^ j := by
  have hbase : 0 < 1 + t := add_pos_of_pos_of_nonneg zero_lt_one ht
  have hfact : 0 < (Nat.factorial j : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  have hpow := (div_le_iff₀ hfact).mp (Real.pow_div_factorial_le_exp (1 + t) hbase.le j)
  apply (le_div_iff₀ (pow_pos hbase j)).mpr
  calc
    Real.exp (-t) * (1 + t) ^ j ≤ Real.exp (-t) * (Real.exp (1 + t) * j.factorial) :=
      mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = Real.exp 1 * j.factorial := by
      rw [← mul_assoc, ← Real.exp_add, show -t + (1 + t) = 1 by ring]

/-- On the forward half-line the correction decays to every polynomial order on
scale `b`. The same constant controls the eigenvalue-weighted mode without the
factor `b`. -/
theorem exists_heatTraceMode_rapid_bounds (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ b a c x : ℝ}, 0 ≤ μ → 1 ≤ b → a ≤ x →
      |heatTraceMode μ b a c x| ≤ C * b * |c| / (1 + (x - a) / b) ^ j ∧
      |μ * heatTraceMode μ b a c x| ≤ C * |c| / (1 + (x - a) / b) ^ j := by
  let C : ℝ := Real.exp 1 * j.factorial / 4
  have hC : 0 < C := by positivity
  refine ⟨C, hC, ?_⟩
  intro μ b a c x hμ hb hx
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  have ht : 0 ≤ (x - a) / b := div_nonneg (sub_nonneg.mpr hx) hbpos.le
  by_cases hgap : b * μ ≤ 1
  · have hcut : spectralCutoff (b * μ) = 1 :=
      spectralCutoff_eq_one (by rwa [abs_of_nonneg (mul_nonneg hbpos.le hμ)])
    simp only [heatTraceMode, hcut, sub_self, mul_zero, zero_div, zero_mul, abs_zero]
    exact ⟨by positivity, by positivity⟩
  · have hgap' : 1 ≤ b * μ := (lt_of_not_ge hgap).le
    have htime : (x - a) / b ≤ μ * (x - a) := by
      apply (div_le_iff₀ hbpos).mpr
      calc
        x - a = 1 * (x - a) := (one_mul _).symm
        _ ≤ (b * μ) * (x - a) := mul_le_mul_of_nonneg_right hgap' (sub_nonneg.mpr hx)
        _ = μ * (x - a) * b := by ring
    have hdecay : Real.exp (-μ * (x - a)) ≤
        (Real.exp 1 * (Nat.factorial j : ℝ)) / (1 + (x - a) / b) ^ j :=
      (Real.exp_le_exp.mpr (by simpa only [neg_mul] using neg_le_neg htime)).trans
        (exp_neg_le_factorial_div_pow j ht)
    have hcut := spectralCutoff_mem_Icc (b * μ)
    have hcut_nonneg : 0 ≤ 1 - spectralCutoff (b * μ) := sub_nonneg.mpr hcut.2
    have hcut_le : 1 - spectralCutoff (b * μ) ≤ 1 := sub_le_self _ hcut.1
    have htrace : 4 * |μ * heatTraceMode μ b a c x| =
        Real.exp (-μ * (x - a)) * (1 - spectralCutoff (b * μ)) * |c| := by
      have h := congrArg abs (neg_four_mul_heatTraceMode μ b a c x)
      rw [mul_assoc, abs_mul (-4 : ℝ), abs_neg, abs_of_nonneg (by norm_num : 0 ≤ (4 : ℝ)),
        abs_mul (_ * _) c, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hcut_nonneg)] at h
      exact h
    have hweighted : |μ * heatTraceMode μ b a c x| ≤ C * |c| / (1 + (x - a) / b) ^ j := by
      apply (mul_le_mul_iff_right₀ (by norm_num : 0 < (4 : ℝ))).mp
      rw [htrace]
      calc
        _ ≤ Real.exp (-μ * (x - a)) * |c| := by
          exact mul_le_mul_of_nonneg_right
            (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hcut_le (Real.exp_pos _).le)
            (abs_nonneg _)
        _ ≤ _ := by
          convert mul_le_mul_of_nonneg_right hdecay (abs_nonneg c) using 1
          dsimp only [C]
          ring
    refine ⟨?_, hweighted⟩
    calc
      |heatTraceMode μ b a c x| ≤ b * |μ * heatTraceMode μ b a c x| := by
        rw [abs_mul, abs_of_nonneg hμ, ← mul_assoc]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hgap' (abs_nonneg (heatTraceMode μ b a c x))
      _ ≤ b * (C * |c| / (1 + (x - a) / b) ^ j) := mul_le_mul_of_nonneg_left hweighted hbpos.le
      _ = _ := by ring

end NLW
