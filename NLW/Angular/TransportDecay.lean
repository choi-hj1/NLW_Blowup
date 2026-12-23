module

public import NLW.Angular.DampedTransport

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Polynomial decay under damped transport -/

public section

namespace NLW

/-- Half the exponential damping absorbs any fixed natural power, uniformly for `b ≥ B`. -/
theorem exists_nonneg_exp_neg_half_mul_add_pow_le {B : ℝ} (hB : 0 < B) (j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {b u : ℝ}, B ≤ b → 0 ≤ u →
      Real.exp (-(b / 2) * u) * (1 + u) ^ j ≤ K := by
  let d : ℝ := B / 2
  have hd : 0 < d := half_pos hB
  have hfactorial : 0 < (j.factorial : ℝ) := by positivity
  refine ⟨(j.factorial : ℝ) / d ^ j * Real.exp d, by positivity, ?_⟩
  intro b u hb hu
  have hu' : 0 ≤ 1 + u := by linarith only [hu]
  have hpow : (1 + u) ^ j ≤ (j.factorial : ℝ) / d ^ j * Real.exp (d * (1 + u)) := by
    have h := (div_le_iff₀ hfactorial).mp
      (Real.pow_div_factorial_le_exp (d * (1 + u)) (mul_nonneg hd.le hu') j)
    rw [mul_pow, mul_comm (d ^ j)] at h
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (pow_pos hd _)).mpr (h.trans_eq (mul_comm _ _))
  have hexp : Real.exp (-(b / 2) * u) ≤ Real.exp (-d * u) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by dsimp [d]; linarith only [hb]) hu)
  calc
    Real.exp (-(b / 2) * u) * (1 + u) ^ j ≤ Real.exp (-d * u) * (1 + u) ^ j :=
      mul_le_mul_of_nonneg_right hexp (pow_nonneg hu' _)
    _ ≤ Real.exp (-d * u) * ((j.factorial : ℝ) / d ^ j * Real.exp (d * (1 + u))) :=
      mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = (j.factorial : ℝ) / d ^ j * Real.exp d := by
      rw [mul_left_comm, ← Real.exp_add, show -d * u + d * (1 + u) = d by ring]

/-- A continuous source bounded with polynomial weight `(1 + t)^j` gives the same
weighted bound for its damped integral, with a constant depending only on `B` and `j`. -/
theorem exists_nonneg_abs_dampedIntegral_mul_pow_le {B : ℝ} (hB : 0 < B) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a x b M : ℝ} {g : ℝ → ℝ},
      0 ≤ a → a ≤ x → B ≤ b → 0 ≤ M → Continuous g →
      (∀ t ∈ Set.Icc a x, |g t| * (1 + t) ^ j ≤ M) →
      |dampedIntegral b a g x| * (1 + x) ^ j ≤ C * M := by
  obtain ⟨K, hK, hdecay⟩ := exists_nonneg_exp_neg_half_mul_add_pow_le hB j
  refine ⟨K / (B / 2), div_nonneg hK (half_pos hB).le, ?_⟩
  intro a x b M g ha hax hb hM hg hsource
  have hx : 0 ≤ x := ha.trans hax
  have hxpow : 0 ≤ (1 + x) ^ j := by positivity
  have hbhalf : 0 < b / 2 := half_pos (hB.trans_le hb)
  have hkernel (d : ℝ) : Continuous (fun t : ℝ => Real.exp (-d * (x - t))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc a x) :
      |Real.exp (-b * (x - t)) * g t| * (1 + x) ^ j ≤
        (K * M) * Real.exp (-(b / 2) * (x - t)) := by
    have ht₀ : 0 ≤ t := ha.trans ht.1
    have hu : 0 ≤ x - t := sub_nonneg.mpr ht.2
    have hweight : (1 + x) ^ j ≤ (1 + t) ^ j * (1 + (x - t)) ^ j := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      nlinarith only [mul_nonneg ht₀ hu]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ (Real.exp (-b * (x - t)) * |g t|) * ((1 + t) ^ j * (1 + (x - t)) ^ j) :=
        mul_le_mul_of_nonneg_left hweight (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
      _ = Real.exp (-(b / 2) * (x - t)) *
          ((Real.exp (-(b / 2) * (x - t)) * (1 + (x - t)) ^ j) *
            (|g t| * (1 + t) ^ j)) := by
        rw [show -b * (x - t) = -(b / 2) * (x - t) + -(b / 2) * (x - t) by ring,
          Real.exp_add]
        ring
      _ ≤ _ := by
        rw [mul_comm (K * M)]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact mul_le_mul (hdecay hb hu) (hsource t ht) (by positivity) hK
  have hmass : dampedIntegral (b / 2) a (fun _ => 1) x ≤ 1 / (b / 2) :=
    (le_abs_self _).trans (abs_dampedIntegral_le hbhalf hax (fun _ _ => by simp))
  calc
    |dampedIntegral b a g x| * (1 + x) ^ j ≤
        (∫ t in a..x, |Real.exp (-b * (x - t)) * g t|) * (1 + x) ^ j := by
      unfold dampedIntegral
      exact mul_le_mul_of_nonneg_right (intervalIntegral.abs_integral_le_integral_abs hax) hxpow
    _ ≤ ∫ t in a..x, (K * M) * Real.exp (-(b / 2) * (x - t)) := by
      rw [← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_mono_on hax
        ((((hkernel b).mul hg).abs.mul continuous_const).intervalIntegrable _ _)
        ((continuous_const.mul (hkernel (b / 2))).intervalIntegrable _ _) hpoint
    _ = (K * M) * dampedIntegral (b / 2) a (fun _ => 1) x := by
      rw [intervalIntegral.integral_const_mul, dampedIntegral]
      simp only [mul_one]
    _ ≤ (K * M) * (1 / (b / 2)) := mul_le_mul_of_nonneg_left hmass (mul_nonneg hK hM)
    _ ≤ (K * M) * (1 / (B / 2)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left zero_le_one (half_pos hB) (by linarith only [hb]))
        (mul_nonneg hK hM)
    _ = (K / (B / 2)) * M := by ring

end NLW
