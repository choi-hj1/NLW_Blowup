module

public import NLW.Scalar.RiccatiBranch
public import NLW.Scalar.RiccatiOmissionOperator
public import NLW.Scalar.RiccatiResidual
import NLW.Scalar.RiccatiProductBounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Logarithmic derivative bounds for the Riccati residual (Section 8.8, Lemma 8.12)

The signed residual on the selected branch is the unweighted output of the
omission operator applied to the encoded Wiener product. Its logarithmic
derivatives retain the exponential gain of the operator and the inverse-scale
factor of the Riccati forcing.
-/

public section

open Filter Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "X" => lp (fun _ : ℤ => ℂ) 1

variable {a : ℝ} {V : ℤ → ℂ}

private noncomputable def unitBranch (a : ℝ) (V : ℤ → ℂ) (k : ℝ) : X :=
  wienerEncodedUnit a + riccatiEncodedSolution a V k

private noncomputable def potentialInput (ha : 0 ≤ a) (hV : WienerSummable a V) (k : ℝ) : X :=
  riccatiPotentialProduct ha hV (unitBranch a V k) (unitBranch a V k)

private noncomputable def omittedInput (ha : 0 ≤ a) (hV : WienerSummable a V) (k : ℝ) : X :=
  riccatiOmissionOperator a ha k (potentialInput ha hV k)

private noncomputable def residualPhase : X →L[ℝ] X :=
  ContinuousLinearMap.lsmul ℝ ℂ (-Complex.I / 2 : ℂ)

/-- The signed coefficient residual on the selected branch, as an unweighted ℓ¹ vector. -/
noncomputable def riccatiResidualL1 (ha : 0 ≤ a) (hV : WienerSummable a V) (k : ℝ) : X :=
  residualPhase (k⁻¹ • omittedInput ha hV k)

/-- The residual vector is the omission operator on the encoded coefficients of
`V (1 + g)^2`, multiplied by `-i/(2k)`. -/
theorem riccatiResidualL1_eq_omission (ha : 0 ≤ a) (hV : WienerSummable a V) (k : ℝ) :
    riccatiResidualL1 ha hV k =
      (-Complex.I / (2 * (k : ℂ))) • riccatiOmissionOperator a ha k
        (riccatiPotentialProduct ha hV (wienerEncodedUnit a + riccatiEncodedSolution a V k)
          (wienerEncodedUnit a + riccatiEncodedSolution a V k)) := by
  rw [riccatiResidualL1, residualPhase, ContinuousLinearMap.lsmul_apply,
    ← Complex.coe_smul, smul_smul, Complex.ofReal_inv, div_mul_eq_div_div, div_eq_mul_inv]
  rfl

/-- The unweighted vector agrees coordinate by coordinate with the signed Riccati residual. -/
@[simp] theorem riccatiResidualL1_apply (ha : 0 ≤ a) (hV : WienerSummable a V) (k : ℝ) (j : ℤ) :
    riccatiResidualL1 ha hV k j = riccatiCoefficientResidual V k (riccatiSolution a V k) j := by
  rw [riccatiResidualL1_eq_omission, FunLike.coe_smul, Pi.smul_apply, riccatiOmissionOperator_apply,
    wienerDecode_riccatiPotentialProduct, wienerDecode_add, wienerDecode_encodedUnit,
    wienerDecode_riccatiEncodedSolution, riccatiCoefficientResidual, riccatiInput,
    Pi.smul_apply, Complex.real_smul]
  simp only [smul_eq_mul, neg_div]
  ring

private theorem iteratedLogDeriv_unitBranch_succ (n : ℕ) :
    iteratedLogDeriv (n + 1) (unitBranch a V) = iteratedLogDeriv (n + 1) (riccatiEncodedSolution a V) := by
  induction n with
  | zero =>
    funext q
    simp only [iteratedLogDeriv_succ, iteratedLogDeriv_zero]
    change q • deriv (wienerEncodedUnit a + riccatiEncodedSolution a V ·) q =
      q • deriv (riccatiEncodedSolution a V) q
    rw [deriv_const_add]
  | succ n ih =>
    funext q
    rw [iteratedLogDeriv_succ, iteratedLogDeriv_succ, ih]

private theorem iteratedLogDeriv_inv_eq (n : ℕ) {k : ℝ} (hk : 0 < k) :
    iteratedLogDeriv n (Inv.inv : ℝ → ℝ) k = (-1 : ℝ) ^ n * k⁻¹ := by
  induction n generalizing k with
  | zero => simp only [iteratedLogDeriv_zero, pow_zero, one_mul]
  | succ n ih =>
    have he : iteratedLogDeriv n (Inv.inv : ℝ → ℝ) =ᶠ[𝓝 k]
        fun q => (-1 : ℝ) ^ n * q⁻¹ :=
      (eventually_gt_nhds hk).mono fun _ hq => ih hq
    have hd := ((hasDerivAt_inv hk.ne').const_mul ((-1 : ℝ) ^ n)).congr_of_eventuallyEq he
    rw [iteratedLogDeriv_succ, hd.deriv, smul_eq_mul, pow_succ]
    field_simp
    ring

/-- The signed residual is smooth as an unweighted ℓ¹ vector, and every logarithmic
derivative has the exponential tail bound at the same large-scale threshold as the branch. -/
theorem contDiffOn_and_exists_norm_iteratedLogDeriv_riccatiResidualL1_le
    (ha : 0 < a) (hV : WienerSummable a V) :
    ContDiffOn ℝ ∞ (riccatiResidualL1 ha.le hV) (Ioi (max 1 (4 * Real.sqrt (wienerNorm a V)))) ∧
      ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ k > max 1 (4 * Real.sqrt (wienerNorm a V)),
        ‖iteratedLogDeriv n (riccatiResidualL1 ha.le hV) k‖ ≤ C / k * Real.exp (-a * k / 2) := by
  let s := Ioi (max 1 (4 * Real.sqrt (wienerNorm a V)))
  have hs : IsOpen s := isOpen_Ioi
  have hlarge : ∀ k ∈ s, 1 ≤ k :=
    fun _ hk => (le_max_left _ _).trans (mem_Ioi.mp hk).le
  have hpos : ∀ k ∈ s, 0 < k := fun k hk => zero_lt_one.trans_le (hlarge k hk)
  obtain ⟨hg, hgb⟩ := contDiffOn_and_iteratedLogDeriv_bound_riccatiEncodedSolution ha.le hV
  have hu : ContDiffOn ℝ ∞ (unitBranch a V) s := contDiffOn_const.add hg
  have hub (n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ k ∈ s,
      ‖iteratedLogDeriv n (unitBranch a V) k‖ ≤ C * (fun _ : ℝ => (1 : ℝ)) k := by
    cases n with
    | zero =>
      refine ⟨2, by norm_num, fun k hk => ?_⟩
      have hnorm := (norm_riccatiEncodedSolution_lt_one
        (riccatiSolutionValid_of_sqrt_threshold ha.le hV hk)).le
      simp only [iteratedLogDeriv_zero, mul_one, unitBranch]
      calc
        _ ≤ ‖wienerEncodedUnit a‖ + ‖riccatiEncodedSolution a V k‖ := norm_add_le _ _
        _ ≤ 1 + 1 := by
          rw [norm_wienerEncodedUnit]
          exact add_le_add le_rfl hnorm
        _ = 2 := by norm_num
    | succ n =>
      obtain ⟨C, hC, hbound⟩ := hgb (n + 1)
      refine ⟨C, hC, fun k hk => ?_⟩
      rw [iteratedLogDeriv_unitBranch_succ, mul_one]
      exact (hbound k hk).trans (div_le_self hC (one_le_pow₀ (hlarge k hk)))
  have hp : ContDiffOn ℝ ∞ (potentialInput ha.le hV) s :=
    (hu.continuousLinearMap_comp (riccatiPotentialProduct ha.le hV)).clm_apply hu
  have hpb (n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ k ∈ s,
      ‖iteratedLogDeriv n (potentialInput ha.le hV) k‖ ≤ C * (fun _ : ℝ => (1 : ℝ)) k := by
    unfold potentialInput
    simpa only [mul_one] using
      exists_norm_iteratedLogDeriv_bilinear_apply_le (riccatiPotentialProduct ha.le hV)
        hs hu hu hub hub n
  have hO : ContDiffOn ℝ ∞ (riccatiOmissionOperator a ha.le) s :=
    (contDiffOn_riccatiOmissionOperator a ha.le).mono hpos
  have hOb (n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ k ∈ s,
      ‖iteratedLogDeriv n (riccatiOmissionOperator a ha.le) k‖ ≤ C * Real.exp (-a * k / 2) := by
    obtain ⟨C, hC, hbound⟩ := exists_norm_iteratedLogDeriv_riccatiOmissionOperator_le n
    exact ⟨C, hC, fun k hk => hbound ha (hpos k hk)⟩
  have ho : ContDiffOn ℝ ∞ (omittedInput ha.le hV) s := hO.clm_apply hp
  have hob (n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ k ∈ s,
      ‖iteratedLogDeriv n (omittedInput ha.le hV) k‖ ≤ C * Real.exp (-a * k / 2) := by
    unfold omittedInput
    simpa only [mul_one] using
      exists_norm_iteratedLogDeriv_clm_apply_le hs hO hp hOb hpb n
  have hi : ContDiffOn ℝ ∞ (Inv.inv : ℝ → ℝ) s :=
    contDiffOn_id.inv (fun k hk => (hpos k hk).ne')
  have hib (n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ k ∈ s,
      ‖iteratedLogDeriv n (Inv.inv : ℝ → ℝ) k‖ ≤ C * k⁻¹ := by
    refine ⟨1, zero_le_one, fun k hk => ?_⟩
    rw [iteratedLogDeriv_inv_eq n (hpos k hk), norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, one_mul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hpos k hk).le)]
  have hr : ContDiffOn ℝ ∞ (fun k => k⁻¹ • omittedInput ha.le hV k) s := hi.smul ho
  refine ⟨hr.continuousLinearMap_comp residualPhase, fun n => ?_⟩
  obtain ⟨C, hC, hb⟩ := exists_norm_iteratedLogDeriv_bilinear_apply_le
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] X →L[ℝ] X) hs hi ho hib hob n
  refine ⟨‖residualPhase‖ * C, mul_nonneg (norm_nonneg _) hC, fun k hk => ?_⟩
  change ‖iteratedLogDeriv n (residualPhase ∘ (fun q => q⁻¹ • omittedInput ha.le hV q)) k‖ ≤ _
  rw [iteratedLogDeriv_clm_comp residualPhase hs hr n hk]
  calc
    _ ≤ ‖residualPhase‖ * ‖iteratedLogDeriv n (fun q => q⁻¹ • omittedInput ha.le hV q) k‖ :=
      residualPhase.le_opNorm _
    _ ≤ ‖residualPhase‖ * (C * (k⁻¹ * Real.exp (-a * k / 2))) :=
      mul_le_mul_of_nonneg_left (by simpa only [ContinuousLinearMap.lsmul_apply] using hb k hk)
        (norm_nonneg _)
    _ = _ := by simp only [div_eq_mul_inv, mul_assoc]

/-- Logarithmic differentiation of the residual vector gives the actual coefficient jets. -/
theorem iteratedLogDeriv_riccatiResidualL1_apply (ha : 0 < a) (hV : WienerSummable a V)
    (n : ℕ) {k : ℝ} (hk : max 1 (4 * Real.sqrt (wienerNorm a V)) < k) (j : ℤ) :
    iteratedLogDeriv n (riccatiResidualL1 ha.le hV) k j =
      iteratedLogDeriv n (fun q => riccatiCoefficientResidual V q (riccatiSolution a V q) j) k := by
  let L := lp.evalCLM ℝ (fun _ : ℤ => ℂ) 1 j
  have he : L ∘ riccatiResidualL1 ha.le hV =
      fun q => riccatiCoefficientResidual V q (riccatiSolution a V q) j := by
    funext q
    exact riccatiResidualL1_apply ha.le hV q j
  change L (iteratedLogDeriv n (riccatiResidualL1 ha.le hV) k) = _
  rw [← iteratedLogDeriv_clm_comp L isOpen_Ioi
    (contDiffOn_and_exists_norm_iteratedLogDeriv_riccatiResidualL1_le ha hV).1 n hk, he]

/-- The unweighted absolute sum of the signed residual's order-`n` logarithmic derivatives satisfies
the exponential bound for the remainder in the proof of Lemma 8.12. -/
theorem exists_sum_norm_iteratedLogDeriv_riccatiCoefficientResidual_le
    (ha : 0 < a) (hV : WienerSummable a V) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ k > max 1 (4 * Real.sqrt (wienerNorm a V)),
      Summable (fun j =>
        ‖iteratedLogDeriv n (fun q => riccatiCoefficientResidual V q (riccatiSolution a V q) j) k‖) ∧
      (∑' j, ‖iteratedLogDeriv n (fun q => riccatiCoefficientResidual V q (riccatiSolution a V q) j) k‖)
        ≤ C / k * Real.exp (-a * k / 2) := by
  obtain ⟨C, hC, hb⟩ := (contDiffOn_and_exists_norm_iteratedLogDeriv_riccatiResidualL1_le ha hV).2 n
  refine ⟨C, hC, fun k hk => ?_⟩
  simp_rw [← iteratedLogDeriv_riccatiResidualL1_apply ha hV n hk]
  let x := iteratedLogDeriv n (riccatiResidualL1 ha.le hV) k
  have hp : 0 < (1 : ℝ≥0∞).toReal := by simp only [ENNReal.toReal_one, zero_lt_one]
  constructor
  · simpa only [ENNReal.toReal_one, Real.rpow_one] using x.memℓp.summable hp
  · have hn : ‖x‖ = ∑' j, ‖x j‖ := by
      simpa only [ENNReal.toReal_one, div_one, Real.rpow_one] using lp.norm_eq_tsum_rpow hp x
    exact hn ▸ hb k hk

end NLW
