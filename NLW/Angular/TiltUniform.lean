module

public import NLW.Angular.TiltExpansion
public import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform error in the second-order graph tilt

The exact normalized tilt identity gives a pointwise remainder bound in terms
of a common bound on the coefficients. The estimate is uniform over all such data.
-/

public section

namespace NLW

/-- A common bound on the two trace coefficients controls the deviation of the
denominator from one. -/
theorem abs_graph_trace_sub_one_le {ε M q u2 : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hq : |q| ≤ M) (hu2 : |u2| ≤ M) :
    |(1 + ε * q + ε ^ 2 * u2) - 1| ≤ 2 * (ε * M) := by
  have hM : 0 ≤ M := (abs_nonneg q).trans hq
  have hεsq : ε ^ 2 ≤ ε := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hε₁ hε
  have hlinear : |ε * q| ≤ ε * M := by
    rw [abs_mul, abs_of_nonneg hε]
    exact mul_le_mul_of_nonneg_left hq hε
  have hquadratic : |ε ^ 2 * u2| ≤ ε * M := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
    exact mul_le_mul hεsq hu2 (abs_nonneg _) hε
  calc
    _ = |ε * q + ε ^ 2 * u2| := by
      congr 1
      ring
    _ ≤ |ε * q| + |ε ^ 2 * u2| := abs_add_le _ _
    _ ≤ ε * M + ε * M := add_le_add hlinear hquadratic
    _ = _ := by ring

/-- The squared component varies by at most three times the square of the
coefficient bound times epsilon. -/
private theorem abs_sq_perturbation_le {ε M x y : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |(x + ε * y) ^ 2 - x ^ 2| ≤ 3 * M ^ 2 * ε := by
  have hM : 0 ≤ M := (abs_nonneg x).trans hx
  have hshift : |ε * y| ≤ ε * M := by
    rw [abs_mul, abs_of_nonneg hε]
    exact mul_le_mul_of_nonneg_left hy hε
  have hsum : |2 * x + ε * y| ≤ 3 * M := by
    have hdouble : |2 * x| ≤ 2 * M := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left hx (by norm_num)
    have hshift' : |ε * y| ≤ M := by
      simpa only [one_mul] using hshift.trans (mul_le_mul_of_nonneg_right hε₁ hM)
    exact (abs_add_le _ _).trans (by linarith only [hdouble, hshift'])
  calc
    _ = |ε * y * (2 * x + ε * y)| := by
      congr 1
      ring
    _ = |ε * y| * |2 * x + ε * y| := abs_mul _ _
    _ ≤ (ε * M) * (3 * M) :=
      mul_le_mul hshift hsum (abs_nonneg _) (mul_nonneg hε hM)
    _ = _ := by ring

/-- For uniformly bounded frozen coefficients, the trace denominator is at
least one half and the normalized tilt differs from its second-order
coefficient by at most `13 * M ^ 3 * ε`. The terms `Q`, `c`, and `q1` cancel
from the error. -/
theorem graph_tilt_div_sq_error_le {ε M Q c B1 q q1 u2 : ℝ} {g g1 : ℝ × ℝ}
    (hM : 1 ≤ M) (hε : 0 < ε) (hεM : ε ≤ 1 / (4 * M))
    (_hQ : |Q| ≤ M) (_hc : |c| ≤ M) (hB1 : |B1| ≤ M) (hq : |q| ≤ M)
    (_hq1 : |q1| ≤ M) (hu2 : |u2| ≤ M)
    (hg₁ : |g.1| ≤ M) (hg₂ : |g.2| ≤ M) (hg1₁ : |g1.1| ≤ M) (hg1₂ : |g1.2| ≤ M) :
    1 / 2 ≤ 1 + ε * q + ε ^ 2 * u2 ∧
    |graphTilt ε (1 + ε ^ 2 * (Q + c) + ε ^ 3 * B1)
        (1 + ε * q + ε ^ 2 * u2) (ε ^ 2 * q + ε ^ 3 * q1)
        (ε ^ 2 • g + ε ^ 3 • g1) / ε ^ 2 -
      (Q + c + u2 - q ^ 2 - q1 + planarNormSq g / 4)| ≤ 13 * M ^ 3 * ε := by
  let U := 1 + ε * q + ε ^ 2 * u2
  have hM₀ : 0 ≤ M := by linarith only [hM]
  have hεprod : ε * (4 * M) ≤ 1 :=
    (le_div_iff₀ (by linarith only [hM] : 0 < 4 * M)).mp hεM
  have hε₁ : ε ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hM hε.le
    linarith only [h, hεprod]
  have htrace : |U - 1| ≤ 2 * (ε * M) := abs_graph_trace_sub_one_le hε.le hε₁ hq hu2
  have hU : 1 / 2 ≤ U := by
    have h := neg_abs_le (U - 1)
    linarith only [h, htrace, hεprod]
  refine ⟨hU, ?_⟩
  have hU₀ : 0 < U := by linarith only [hU]
  have hM₂ : M ≤ M ^ 2 := by
    simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hM hM₀
  have hM₃ : M ^ 2 ≤ M ^ 3 := by
    simpa only [one_mul, pow_succ M 2, mul_comm M (M ^ 2)] using
      mul_le_mul_of_nonneg_right hM (sq_nonneg M)
  have hcoefficient : |u2 - q ^ 2| ≤ 2 * M ^ 2 := by
    have hq_sq : q ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by simpa only [abs_of_nonneg hM₀] using hq)
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_of_nonneg (sq_nonneg q)]
    linarith only [hu2, hM₂, hq_sq]
  have hcross : |-(ε * (q * u2))| ≤ M ^ 2 * ε := by
    rw [abs_neg, abs_mul, abs_of_nonneg hε.le, abs_mul, mul_comm (M ^ 2) ε, pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hq hu2 (abs_nonneg _) hM₀) hε.le
  have hcorrection : |(u2 - q ^ 2) * (U - 1)| ≤ 4 * M ^ 3 * ε := by
    rw [abs_mul]
    calc
      _ ≤ (2 * M ^ 2) * (2 * (ε * M)) :=
        mul_le_mul hcoefficient htrace (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hreciprocal :
      |(u2 - q * (q + ε * u2)) / U - (u2 - q ^ 2)| ≤ 10 * M ^ 3 * ε := by
    rw [div_sub' hU₀.ne']
    have hnum : u2 - q * (q + ε * u2) - U * (u2 - q ^ 2) =
        -(ε * (q * u2)) - (u2 - q ^ 2) * (U - 1) := by ring
    rw [hnum, abs_div, abs_of_nonneg hU₀.le]
    apply (div_le_iff₀ hU₀).mpr
    calc
      _ ≤ |-(ε * (q * u2))| + |(u2 - q ^ 2) * (U - 1)| := by
        rw [sub_eq_add_neg (-(ε * (q * u2))) ((u2 - q ^ 2) * (U - 1))]
        simpa only [abs_neg] using
          abs_add_le (-(ε * (q * u2))) (-((u2 - q ^ 2) * (U - 1)))
      _ ≤ 5 * M ^ 3 * ε := by
        linarith only [hcross, hcorrection, mul_le_mul_of_nonneg_right hM₃ hε.le]
      _ = (10 * M ^ 3 * ε) * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hU (by positivity)
  have hangular : |(planarNormSq (g + ε • g1) - planarNormSq g) / 4| ≤ 2 * M ^ 3 * ε := by
    have hfirst := abs_sq_perturbation_le hε.le hε₁ hg₁ hg1₁
    have hsecond := abs_sq_perturbation_le hε.le hε₁ hg₂ hg1₂
    change |(((g.1 + ε * g1.1) ^ 2 + (g.2 + ε * g1.2) ^ 2) -
      (g.1 ^ 2 + g.2 ^ 2)) / 4| ≤ _
    have hsplit : (g.1 + ε * g1.1) ^ 2 + (g.2 + ε * g1.2) ^ 2 - (g.1 ^ 2 + g.2 ^ 2) =
        ((g.1 + ε * g1.1) ^ 2 - g.1 ^ 2) + ((g.2 + ε * g1.2) ^ 2 - g.2 ^ 2) := by ring
    rw [hsplit, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    exact (abs_add_le _ _).trans (by
      linarith only [hfirst, hsecond, mul_le_mul_of_nonneg_right hM₃ hε.le,
        mul_nonneg (sq_nonneg M) hε.le])
  have hB : |ε * B1| ≤ M ^ 3 * ε := by
    rw [abs_mul, abs_of_nonneg hε.le, mul_comm (M ^ 3) ε]
    exact mul_le_mul_of_nonneg_left (hB1.trans (hM₂.trans hM₃)) hε.le
  rw [graph_tilt_div_sq_eq Q c B1 q q1 u2 g g1 hε.ne' hU₀.ne']
  change |Q + c + ε * B1 + (u2 - q * (q + ε * u2)) / U - q1 +
    planarNormSq (g + ε • g1) / 4 - (Q + c + u2 - q ^ 2 - q1 + planarNormSq g / 4)| ≤ _
  calc
    _ = |(ε * B1 + ((u2 - q * (q + ε * u2)) / U - (u2 - q ^ 2))) +
        (planarNormSq (g + ε • g1) - planarNormSq g) / 4| := by
      congr 1
      ring
    _ ≤ (|ε * B1| + |(u2 - q * (q + ε * u2)) / U - (u2 - q ^ 2)|) +
        |(planarNormSq (g + ε • g1) - planarNormSq g) / 4| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by linarith only [hB, hreciprocal, hangular]

end NLW
