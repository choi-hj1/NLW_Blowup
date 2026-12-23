module

public import NLW.Scalar.RiccatiAnalytic
public import NLW.Scalar.RiccatiAnalyticTail
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Ring

/-! # Angle evaluation of the analytic Riccati tail (Section 8.8, Lemma 8.12)

Evaluation of the signed residual is contractive on unweighted ℓ¹, with the
same bound at every angle. The residual is the angle derivative minus the
Riccati right-hand side, so the omitted forcing enters with a minus sign.
-/

public section

open Filter Set
open scoped ContDiff ENNReal lp Topology

namespace NLW

private theorem one_toReal_pos : 0 < (1 : ℝ≥0∞).toReal := by
  simp only [ENNReal.toReal_one, zero_lt_one]

private theorem summable_norm_eval_term (x : ℓ¹(ℤ, ℂ)) (θ : ℝ) :
    Summable (fun j => ‖x j * wienerMode j θ‖) := by
  simpa only [norm_mul, norm_wienerMode, mul_one, ENNReal.toReal_one, Real.rpow_one] using
    x.memℓp.summable one_toReal_pos

private theorem norm_wienerEval_lp_one_le (x : ℓ¹(ℤ, ℂ)) (θ : ℝ) :
    ‖wienerEval (fun j => x j) θ‖ ≤ ‖x‖ := by
  rw [wienerEval, lp.norm_eq_tsum_rpow one_toReal_pos]
  simpa only [norm_mul, norm_wienerMode, mul_one, ENNReal.toReal_one, div_one, Real.rpow_one] using
    norm_tsum_le_tsum_norm (summable_norm_eval_term x θ)

/-- Fourier evaluation at a real angle is a bounded complex-linear map on unweighted ℓ¹. -/
noncomputable def wienerEvalL1CLM (θ : ℝ) : ℓ¹(ℤ, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x => wienerEval (fun j => x j) θ
      map_add' := fun x y => by
        simp only [wienerEval, FunLike.coe_add, Pi.add_apply, add_mul]
        exact (summable_norm_eval_term x θ).of_norm.tsum_add
          (summable_norm_eval_term y θ).of_norm
      map_smul' := fun c x => by
        simp only [wienerEval, FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply,
          smul_eq_mul, mul_assoc, tsum_mul_left] }
    1 (fun x => by
      change ‖wienerEval (fun j => x j) θ‖ ≤ 1 * ‖x‖
      rw [one_mul]
      exact norm_wienerEval_lp_one_le x θ)

/-- The bounded evaluation map sums the ordinary Fourier series. -/
@[simp] theorem wienerEvalL1CLM_apply (θ : ℝ) (x : ℓ¹(ℤ, ℂ)) :
    wienerEvalL1CLM θ x = wienerEval (fun j => x j) θ := by
  unfold wienerEvalL1CLM
  rfl

/-- The operator norm is at most one, uniformly in the angle. -/
theorem norm_wienerEvalL1CLM_le (θ : ℝ) : ‖wienerEvalL1CLM θ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [wienerEvalL1CLM_apply, one_mul]
  exact norm_wienerEval_lp_one_le x θ

/-- Evaluation of the signed residual multiplies the evaluated omission by `-i/(2k)`. -/
theorem wienerEvalL1CLM_riccatiResidualL1_eq_omission {a : ℝ} {f : ℤ → ℂ}
    (ha : 0 ≤ a) (hf : WienerSummable a f) (k θ : ℝ) :
    wienerEvalL1CLM θ (riccatiResidualL1 ha hf k) =
      (-Complex.I / (2 * (k : ℂ))) *
        wienerEvalL1CLM θ (riccatiOmissionOperator a ha k
          (riccatiPotentialProduct ha hf (wienerEncodedUnit a + riccatiEncodedSolution a f k)
            (wienerEncodedUnit a + riccatiEncodedSolution a f k))) := by
  rw [riccatiResidualL1_eq_omission, map_smul, smul_eq_mul]

variable {a : ℝ} {V : ℂ → ℂ}

/-- The graph defect uses the actual angle derivative of the evaluated analytic branch. -/
@[expose] noncomputable def riccatiAnalyticAngleResidual (a : ℝ) (V : ℂ → ℂ) (k θ : ℝ) : ℂ :=
  let g := wienerEval (riccatiSolution a (stripFourierCoeff V) k)
  riccatiResidual k ((V θ).re / (2 * k)) (g θ) (deriv g θ)

/-- Evaluating the signed vector gives the pointwise Riccati residual on the
square-root contraction range. For a real trace, its real parameter is exactly
the trace divided by twice the scale. -/
theorem wienerEvalL1CLM_riccatiResidualL1_eq_angle (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ => V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    {k : ℝ} (hk : max 1 (4 * Real.sqrt (wienerNorm a (stripFourierCoeff V))) < k)
    (θ : ℝ) (hreal : (V θ).im = 0) :
    wienerEvalL1CLM θ (riccatiResidualL1 ha.le (summable_weighted_stripFourierCoeff ha hV hper) k) =
      riccatiAnalyticAngleResidual a V k θ := by
  let hf : WienerSummable a (stripFourierCoeff V) :=
    summable_weighted_stripFourierCoeff ha hV hper
  have hv := riccatiSolutionValid_of_sqrt_threshold ha.le hf hk
  obtain ⟨hg, _, hfix⟩ := riccatiSolution_spec hv
  have he := wienerEval_riccati_residual_eq ha.le hv.2.2.1 hf hg hfix θ
  rw [wienerEval_stripFourierCoeff ha hV hper θ] at he
  have htrace : ((V θ).re : ℂ) = V θ := by
    apply Complex.ext
    · exact Complex.ofReal_re _
    · rw [Complex.ofReal_im, hreal]
  change wienerEvalL1CLM θ (riccatiResidualL1 ha.le hf k) = _
  rw [wienerEvalL1CLM_apply,
    show (fun j => riccatiResidualL1 ha.le hf k j) =
      riccatiCoefficientResidual (stripFourierCoeff V) k
        (riccatiSolution a (stripFourierCoeff V) k) from
      funext (riccatiResidualL1_apply ha.le hf k)]
  rw [← he, riccatiAnalyticAngleResidual, riccatiResidual, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_ofNat, htrace, div_eq_mul_inv, div_eq_mul_inv]
  ring

private theorem iteratedLogDeriv_congr_eventuallyEq {f g : ℝ → ℂ} {k : ℝ}
    (h : f =ᶠ[𝓝 k] g) (n : ℕ) :
    iteratedLogDeriv n f =ᶠ[𝓝 k] iteratedLogDeriv n g := by
  induction n with
  | zero => simpa only [iteratedLogDeriv_zero] using h
  | succ n ih =>
    filter_upwards [eventually_eventually_nhds.2 ih] with q hq
    change iteratedLogDeriv n f =ᶠ[𝓝 q] iteratedLogDeriv n g at hq
    rw [iteratedLogDeriv_succ, iteratedLogDeriv_succ, hq.deriv_eq]

/-- Every logarithmic derivative of the actual residual is the evaluation of
the corresponding unweighted coefficient jet. -/
theorem iteratedLogDeriv_riccatiAnalyticAngleResidual_eq (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ => V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (n : ℕ) {k : ℝ} (hk : max 1 (4 * Real.sqrt (wienerNorm a (stripFourierCoeff V))) < k)
    (θ : ℝ) (hreal : (V θ).im = 0) :
    iteratedLogDeriv n (fun q => riccatiAnalyticAngleResidual a V q θ) k =
      wienerEvalL1CLM θ (iteratedLogDeriv n
        (riccatiResidualL1 ha.le (summable_weighted_stripFourierCoeff ha hV hper)) k) := by
  let hf : WienerSummable a (stripFourierCoeff V) :=
    summable_weighted_stripFourierCoeff ha hV hper
  let L := (wienerEvalL1CLM θ).restrictScalars ℝ
  have he : (fun q => riccatiAnalyticAngleResidual a V q θ) =ᶠ[𝓝 k]
      L ∘ riccatiResidualL1 ha.le hf :=
    (eventually_gt_nhds hk).mono fun _ hq =>
      (wienerEvalL1CLM_riccatiResidualL1_eq_angle ha hV hper hq θ hreal).symm
  rw [(iteratedLogDeriv_congr_eventuallyEq he n).eq_of_nhds]
  exact iteratedLogDeriv_clm_comp L isOpen_Ioi
    (contDiffOn_and_exists_norm_iteratedLogDeriv_riccatiResidualL1_le ha hf).1 n hk

/-- For a strip potential with real trace, the pointwise residual is smooth in
scale, and every logarithmic derivative has an exponential bound with a
constant independent of angle. -/
theorem contDiffOn_and_exists_norm_iteratedLogDeriv_riccatiAnalyticAngleResidual_le
    (ha : 0 < a) (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ => V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (hreal : ∀ θ : ℝ, (V θ).im = 0) :
    (∀ θ : ℝ, ContDiffOn ℝ ∞ (fun q => riccatiAnalyticAngleResidual a V q θ)
      (Ioi (max 1 (4 * Real.sqrt (wienerNorm a (stripFourierCoeff V)))))) ∧
      ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ k > max 1 (4 * Real.sqrt (wienerNorm a (stripFourierCoeff V))),
        ∀ θ : ℝ, ‖iteratedLogDeriv n (fun q => riccatiAnalyticAngleResidual a V q θ) k‖ ≤
          C / k * Real.exp (-a * k / 2) := by
  let hf : WienerSummable a (stripFourierCoeff V) :=
    summable_weighted_stripFourierCoeff ha hV hper
  obtain ⟨hs, hb⟩ := contDiffOn_and_exists_norm_iteratedLogDeriv_riccatiResidualL1_le ha hf
  constructor
  · intro θ
    exact (hs.continuousLinearMap_comp ((wienerEvalL1CLM θ).restrictScalars ℝ)).congr
      (fun _ hq => (wienerEvalL1CLM_riccatiResidualL1_eq_angle ha hV hper hq θ (hreal θ)).symm)
  · intro n
    obtain ⟨C, hC, hbound⟩ := hb n
    refine ⟨C, hC, fun k hk θ => ?_⟩
    rw [iteratedLogDeriv_riccatiAnalyticAngleResidual_eq ha hV hper n hk θ (hreal θ)]
    exact (norm_wienerEval_lp_one_le _ θ).trans (hbound k hk)

end NLW
