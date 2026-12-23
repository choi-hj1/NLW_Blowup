module

public import NLW.Scalar.RiccatiProjector
public import NLW.Scalar.RiccatiTailEvaluation
public import NLW.Scalar.RiccatiDifferential
import NLW.Scalar.RiccatiGapBounds
import NLW.Scalar.RiccatiHighScale
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Frozen Riccati metric error (Section 8.8, Lemma 8.12 and Lemma 8.13)

The frozen error for either sign is the real metric differential applied to
the evaluated omitted tail. This identity preserves the tail's exponential
decay through all logarithmic scale derivatives.
-/

public section

open Set
open scoped ComplexConjugate ContDiff Matrix Matrix.Norms.Elementwise

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

/-- The real-linear metric derivative equals the direct differential used in the tail estimates. -/
theorem riccati_metric_deriv_eq_differential (z v : ℂ) :
    riccatiMetricDeriv z v = riccatiDifferential z v := by
  have hnum : v * conj z + z * conj v = ((2 * (conj z * v).re : ℝ) : ℂ) := by
    rw [← Complex.add_conj, map_mul, starRingEnd_self_apply, mul_comm (conj z) v]
  have hcoef :
      (v * conj z + z * conj v) / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 =
        (((2 * (conj z * v).re) / (1 - ‖z‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_pow, hnum]
  rw [riccati_metric_deriv_apply, riccatiDifferential, add_comm, hcoef]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]

/-- The first metric for `false` and the other metric for `true`, in the order
`(Y₋, Y₊)`. -/
@[expose] noncomputable def riccatiSignMetric (other : Bool) (z : ℂ) : Mat :=
  if other then riccatiOtherMetric z else riccatiMetric z

/-- The angle derivative and the two frozen matrix products for the selected branch. -/
@[expose] noncomputable def riccatiFrozenMetricError
    (other : Bool) (a : ℝ) (V : ℂ → ℂ) (k θ : ℝ) : Mat :=
  let g := wienerEval (riccatiSolution a (stripFourierCoeff V) k)
  let M := fun t => riccatiSignMetric other (g t)
  let A := riccatiAngleMatrix k ((V θ).re / (2 * k))
  deriv M θ + Aᴴ * M θ + M θ * A

private theorem norm_riccati_eval_le_half {a k : ℝ} {f : ℤ → ℂ}
    (hv : riccatiSolutionValid a f k) (θ : ℝ) :
    ‖wienerEval (riccatiSolution a f k) θ‖ ≤ 1 / 2 := by
  calc
    _ ≤ wienerNorm a (riccatiSolution a f k) :=
      norm_wienerEval_le hv.1 (riccatiSolution_spec hv).1 θ
    _ ≤ 4 * wienerNorm a f / k ^ 2 := wienerNorm_riccatiSolution_le a f k
    _ ≤ 1 / 2 :=
      (div_le_iff₀ (pow_pos hv.2.2.1 2)).2 (by linarith only [hv.2.2.2])

/-- At each angle the actual frozen matrix error equals the differential applied
to the scalar angle residual. Both sign metrics have this same error. -/
theorem riccati_frozen_metric_error_eq_differential {a k : ℝ} {V : ℂ → ℂ}
    (ha : 0 < a) (hv : riccatiSolutionValid a (stripFourierCoeff V) k)
    (other : Bool) (θ : ℝ) :
    riccatiFrozenMetricError other a V k θ =
      riccatiDifferential (wienerEval (riccatiSolution a (stripFourierCoeff V) k) θ)
        (riccatiAnalyticAngleResidual a V k θ) := by
  have hg := hasDerivAt_riccatiSolution_angle ha (stripFourierCoeff V) k θ
  have hz := (norm_riccati_eval_le_half hv θ).trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
  cases other
  · simp only [riccatiFrozenMetricError, riccatiSignMetric, Bool.false_eq_true, ite_false,
      riccatiAnalyticAngleResidual, (hasDerivAt_riccati_metric hg hz).deriv, hg.deriv]
    rw [riccati_metric_frozen_residual _ _ hz, riccati_metric_deriv_eq_differential]
  · simp only [riccatiFrozenMetricError, riccatiSignMetric, ite_true,
      riccatiAnalyticAngleResidual, (hasDerivAt_riccati_other_metric hg hz).deriv, hg.deriv]
    rw [riccati_other_metric_frozen_residual _ _ hz, riccati_metric_deriv_eq_differential]

private theorem iteratedLogDeriv_eqOn {s : Set ℝ} (hs : IsOpen s) {f g : ℝ → Mat}
    (h : EqOn f g s) (n : ℕ) :
    EqOn (iteratedLogDeriv n f) (iteratedLogDeriv n g) s := by
  induction n with
  | zero => simpa only [iteratedLogDeriv_zero] using h
  | succ n ih =>
    intro k hk
    rw [iteratedLogDeriv_succ, iteratedLogDeriv_succ, ih.deriv hs hk]

/-- Every logarithmic jet of the actual frozen error has the omitted tail's
inverse-linear and exponential decay, uniformly in angle and sign. -/
theorem exists_norm_iteratedLogDeriv_riccati_frozen_metric_error_le
    {a : ℝ} {V : ℂ → ℂ} (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ => V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (hreal : ∀ θ : ℝ, (V θ).im = 0) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ k > max 1 (4 * Real.sqrt (wienerNorm a (stripFourierCoeff V))),
      ∀ θ : ℝ, ∀ other : Bool,
        ‖iteratedLogDeriv n (fun q => riccatiFrozenMetricError other a V q θ) k‖ ≤
          C / k * Real.exp (-a * k / 2) := by
  let f := stripFourierCoeff V
  let s := Ioi (max 1 (4 * Real.sqrt (wienerNorm a f)))
  let g : ℝ → ℝ → ℂ := fun θ k => wienerEval (riccatiSolution a f k) θ
  let r : ℝ → ℝ → ℂ := fun θ k => riccatiAnalyticAngleResidual a V k θ
  have hs : IsOpen s := isOpen_Ioi
  have hs₁ : s ⊆ Ioi 1 := fun _ hk => (le_max_left _ _).trans_lt hk
  have hf : WienerSummable a f := summable_weighted_stripFourierCoeff ha hV hper
  have hv (k : ℝ) (hk : k ∈ s) : riccatiSolutionValid a f k :=
    riccatiSolutionValid_of_sqrt_threshold ha.le hf hk
  have hg (θ : ℝ) : ContDiffOn ℝ ∞ (g θ) s := by
    simpa only [iteratedDeriv_zero] using
      contDiffOn_iteratedDeriv_wienerEval_riccatiSolution ha hf 0 θ
  have hsmall (θ k : ℝ) (hk : k ∈ s) : ‖g θ k‖ ≤ 1 / 2 :=
    norm_riccati_eval_le_half (hv k hk) θ
  have hdecay (m : ℕ) : ∃ C ≥ (0 : ℝ), ∀ θ k, k ∈ s →
      ‖iteratedLogDeriv m (g θ) k‖ ≤ C / k ^ 2 := by
    obtain ⟨C, hC, hb⟩ :=
      exists_norm_iteratedLogDeriv_iteratedDeriv_wienerEval_riccatiSolution_le ha hf m
    refine ⟨C, hC, fun θ k hk => ?_⟩
    simpa only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one,
      one_mul] using hb 0 θ k hk
  have hbound (m : ℕ) : ∃ C ≥ (0 : ℝ), ∀ θ k, k ∈ s →
      ‖iteratedLogDeriv m (g θ) k‖ ≤ C := by
    obtain ⟨C, hC, hb⟩ := hdecay m
    refine ⟨C, hC, fun θ k hk => (hb θ k hk).trans ?_⟩
    exact div_le_self hC (one_le_pow₀ (hs₁ hk).le)
  obtain ⟨hr, hrB⟩ :=
    contDiffOn_and_exists_norm_iteratedLogDeriv_riccatiAnalyticAngleResidual_le ha hV hper hreal
  have hrB' (m : ℕ) : ∃ C ≥ (0 : ℝ), ∀ θ k, k ∈ s →
      ‖iteratedLogDeriv m (r θ) k‖ ≤ C * (k⁻¹ * Real.exp (-a * k / 2)) := by
    obtain ⟨C, hC, hb⟩ := hrB m
    exact ⟨C, hC, fun θ k hk => by simpa only [div_eq_mul_inv, mul_assoc] using hb k hk θ⟩
  obtain ⟨C, hC, hb⟩ := exists_norm_iteratedLogDeriv_riccatiDifferential_le hs
    (fun k hk => mul_nonneg (inv_nonneg.mpr (zero_le_one.trans (hs₁ hk).le))
      (Real.exp_pos (-a * k / 2)).le) hg hr hsmall hbound
    (exists_norm_iteratedLogDeriv_riccati_gap_inv_le_const hs hs₁ hg hsmall hdecay) hrB' n
  refine ⟨C, hC, fun k hk θ other => ?_⟩
  have he : EqOn (fun q => riccatiFrozenMetricError other a V q θ)
      (fun q => riccatiDifferential (g θ q) (r θ q)) s :=
    fun q hq => riccati_frozen_metric_error_eq_differential ha (hv q hq) other θ
  rw [iteratedLogDeriv_eqOn hs he n hk]
  simpa only [div_eq_mul_inv, mul_assoc] using hb θ k hk

private theorem iteratedLogDeriv_const_smul_matrix (n : ℕ) (c : ℝ) (f : ℝ → Mat) :
    iteratedLogDeriv n (fun k => c • f k) = fun k => c • iteratedLogDeriv n f k := by
  induction n with
  | zero => simp only [iteratedLogDeriv_zero]
  | succ n ih =>
    funext k
    rw [iteratedLogDeriv_succ, iteratedLogDeriv_succ, ih, deriv_fun_const_smul_field, smul_comm]

/-- Dividing either frozen error by a fixed fast scale `H` gives a uniform
`H ^ (7 / 2)` bound on every logarithmic jet above the logarithmic cutoff. -/
theorem exists_norm_iteratedLogDeriv_riccati_frozen_metric_error_div_le
    {a : ℝ} {V : ℂ → ℂ} (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ => V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (hreal : ∀ θ : ℝ, (V θ).im = 0) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ k > max 1 (4 * Real.sqrt (wienerNorm a (stripFourierCoeff V))),
      ∀ (θ : ℝ) (other : Bool) (H : ℝ), 0 < H → H ≤ 1 →
        9 * Real.log (1 / H) ≤ a * k →
        ‖iteratedLogDeriv n (fun q => H⁻¹ • riccatiFrozenMetricError other a V q θ) k‖ ≤
          C * H ^ (7 / 2 : ℝ) := by
  obtain ⟨C, hC, hb⟩ :=
    exists_norm_iteratedLogDeriv_riccati_frozen_metric_error_le ha hV hper hreal n
  refine ⟨C, hC, fun k hk θ other H hH hHle hscale => ?_⟩
  have hk₁ : 1 ≤ k := (le_max_left _ _).trans hk.le
  rw [iteratedLogDeriv_const_smul_matrix, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hH.le)]
  calc
    _ ≤ H⁻¹ * (C / k * Real.exp (-a * k / 2)) :=
      mul_le_mul_of_nonneg_left (hb k hk θ other) (inv_nonneg.mpr hH.le)
    _ = C * ((k⁻¹ * Real.exp (-a * k / 2)) / H) := by
      simp only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
    _ ≤ C * H ^ (7 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left (riccati_high_scale_tail_le hH hHle hk₁ hscale) hC

end NLW
