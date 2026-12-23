module

public import NLW.Scalar.RiccatiEncoded
public import NLW.Scalar.WienerEvaluation
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # Smoothness and mixed derivative bounds for the cutoff Riccati branch

The quadratic fixed-point theorem controls the selected branch in the weighted
Wiener space. Bounded angle evaluation transfers the decay estimates to the
Fourier series and identifies both orders of mixed differentiation.
-/

public section

open Set
open scoped ContDiff

namespace NLW

variable {a k : ℝ} {V : ℤ → ℂ}

/-- The selected encoded branch is smooth above the square-root threshold.
Every logarithmic derivative has a uniform inverse-square bound there. -/
theorem contDiffOn_and_iteratedLogDeriv_bound_riccatiEncodedSolution
    (ha : 0 ≤ a) (hV : WienerSummable a V) :
    ContDiffOn ℝ ∞ (riccatiEncodedSolution a V) (Ioi (max 1 (4 * Real.sqrt (wienerNorm a V)))) ∧
      ∀ n, ∃ C ≥ (0 : ℝ), ∀ k ∈ Ioi (max 1 (4 * Real.sqrt (wienerNorm a V))),
        ‖iteratedLogDeriv n (riccatiEncodedSolution a V) k‖ ≤ C / k ^ 2 := by
  let s := Ioi (max 1 (4 * Real.sqrt (wienerNorm a V)))
  have hs : IsOpen s := isOpen_Ioi
  have hone (q : ℝ) (hq : q ∈ s) : 1 ≤ q := (le_max_left _ _).trans (mem_Ioi.mp hq).le
  have hvalid (q : ℝ) (hq : q ∈ s) : riccatiSolutionValid a V q :=
    riccatiSolutionValid_of_sqrt_threshold ha hV hq
  have hB : ContDiffOn ℝ ∞ (riccatiEncodedBilinear ha hV) s :=
    (contDiffOn_riccatiBilinearLift_comp ha hV contDiffOn_riccatiDiagonal).mono
      (fun q hq => zero_lt_one.trans_le (hone q hq))
  have hw (q : ℝ) (hq : q ∈ s) : 0 ≤ 1 / q ^ 2 ∧ 1 / q ^ 2 ≤ 1 := by
    refine ⟨one_div_nonneg.mpr (sq_nonneg q), ?_⟩
    simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (hone q hq) (n := 2))
  have hBw (n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ q ∈ s,
      ‖iteratedLogDeriv n (riccatiEncodedBilinear ha hV) q‖ ≤ C * (1 / q ^ 2) := by
    obtain ⟨C, hC, hbound⟩ := exists_norm_iteratedLogDeriv_riccatiDiagonal_le n
    refine ⟨wienerNorm a V * C, mul_nonneg (wienerNorm_nonneg _ _) hC, fun q hq => ?_⟩
    have hpos : 0 < q := zero_lt_one.trans_le (hone q hq)
    calc
      _ ≤ wienerNorm a V * ‖iteratedLogDeriv n riccatiDiagonal q‖ :=
        norm_iteratedLogDeriv_riccatiBilinearLift_le ha hV isOpen_Ioi contDiffOn_riccatiDiagonal n hpos
      _ ≤ wienerNorm a V * (C / q ^ 2) :=
        mul_le_mul_of_nonneg_left (hbound q hpos) (wienerNorm_nonneg _ _)
      _ = _ := by rw [mul_one_div, mul_div_assoc]
  have h := contDiffOn_and_iteratedLogDeriv_bound_of_quadratic_fixed_point
    (c := wienerEncodedUnit a) hs hB
    (fun q hq => riccatiEncodedSolution_eq ha hV (hvalid q hq))
    (fun q hq => norm_riccatiEncodedSolution_lt_one (hvalid q hq))
    (fun q hq => lipschitzOnWith_riccatiEncodedBilinear ha hV (hvalid q hq)) hw hBw
  simpa only [mul_one_div] using h

/-- Each fixed-angle derivative of the evaluated branch is smooth in the scale. -/
theorem contDiffOn_iteratedDeriv_wienerEval_riccatiSolution
    (ha : 0 < a) (hV : WienerSummable a V) (m : ℕ) (θ : ℝ) :
    ContDiffOn ℝ ∞ (fun q => iteratedDeriv m (wienerEval (riccatiSolution a V q)) θ)
      (Ioi (max 1 (4 * Real.sqrt (wienerNorm a V)))) := by
  simpa only [Function.comp_def, wienerAngleEvalCLM_eq_iteratedDeriv,
    wienerDecode_riccatiEncodedSolution] using
    (wienerAngleEvalCLM a ha m θ).contDiff.comp_contDiffOn
      (contDiffOn_and_iteratedLogDeriv_bound_riccatiEncodedSolution ha.le hV).1

/-- The actual mixed derivative is bounded angle evaluation of the encoded logarithmic jet. -/
theorem iteratedLogDeriv_iteratedDeriv_wienerEval_riccatiSolution_eq
    (ha : 0 < a) (hV : WienerSummable a V) (m r : ℕ) (θ : ℝ)
    (hk : max 1 (4 * Real.sqrt (wienerNorm a V)) < k) :
    iteratedLogDeriv r (fun q => iteratedDeriv m (wienerEval (riccatiSolution a V q)) θ) k =
      wienerAngleEvalCLM a ha m θ (iteratedLogDeriv r (riccatiEncodedSolution a V) k) := by
  simpa only [wienerAngleEvalCLM_eq_iteratedDeriv, wienerDecode_riccatiEncodedSolution] using
    iteratedLogDeriv_wienerAngleEvalCLM a ha m r θ isOpen_Ioi
      (contDiffOn_and_iteratedLogDeriv_bound_riccatiEncodedSolution ha.le hV).1 hk

/-- Any number of angle and logarithmic derivatives commute on the evaluated branch. -/
theorem iteratedLogDeriv_iteratedDeriv_wienerEval_riccatiSolution_comm
    (ha : 0 < a) (hV : WienerSummable a V) (m r : ℕ) (θ : ℝ)
    (hk : max 1 (4 * Real.sqrt (wienerNorm a V)) < k) :
    iteratedLogDeriv r (fun q => iteratedDeriv m (wienerEval (riccatiSolution a V q)) θ) k =
      iteratedDeriv m (fun t => iteratedLogDeriv r (fun q => wienerEval (riccatiSolution a V q) t) k) θ := by
  simpa only [wienerDecode_riccatiEncodedSolution] using
    iteratedLogDeriv_iteratedDeriv_wienerEval_decode a ha m r θ isOpen_Ioi
      (contDiffOn_and_iteratedLogDeriv_bound_riccatiEncodedSolution ha.le hV).1 hk

/-- At fixed logarithmic order, the inverse-square bound holds at every angle
and every angle order with the explicit Wiener differentiation factor. -/
theorem exists_norm_iteratedLogDeriv_iteratedDeriv_wienerEval_riccatiSolution_le
    (ha : 0 < a) (hV : WienerSummable a V) (r : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (m : ℕ) (θ k : ℝ), max 1 (4 * Real.sqrt (wienerNorm a V)) < k →
      ‖iteratedLogDeriv r (fun q => iteratedDeriv m (wienerEval (riccatiSolution a V q)) θ) k‖ ≤
        ((m.factorial : ℝ) * (2 / a) ^ m) * (C / k ^ 2) := by
  obtain ⟨C, hC, hbound⟩ :=
    (contDiffOn_and_iteratedLogDeriv_bound_riccatiEncodedSolution ha.le hV).2 r
  refine ⟨C, hC, fun m θ k hk => ?_⟩
  rw [iteratedLogDeriv_iteratedDeriv_wienerEval_riccatiSolution_eq ha hV m r θ hk]
  have hangle := norm_wienerAngleEvalCLM_le a ha m θ
  calc
    _ ≤ ‖wienerAngleEvalCLM a ha m θ‖ * ‖iteratedLogDeriv r (riccatiEncodedSolution a V) k‖ :=
      (wienerAngleEvalCLM a ha m θ).le_opNorm _
    _ ≤ ((m.factorial : ℝ) * (2 / a) ^ m) * (C / k ^ 2) :=
      mul_le_mul hangle (hbound k hk) (norm_nonneg _) ((norm_nonneg _).trans hangle)

end NLW
