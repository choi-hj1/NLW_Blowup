module

public import NLW.Scalar.RiccatiMap
import NLW.Scalar.WienerTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The Fourier and angle Riccati residuals (Section 8.8, Lemma 8.12) -/

public section

namespace NLW

variable {a k : ℝ} {V g : ℤ → ℂ}

/-- The signed residual consists of the part of the input removed by the cutoff. -/
@[expose] noncomputable def riccatiCoefficientResidual (V : ℤ → ℂ) (k : ℝ) (g : ℤ → ℂ) (j : ℤ) : ℂ :=
  -(riccatiOmission (2 * (j : ℝ)) k : ℂ) * riccatiInput V k g j

/-- Applying the angle operator to a fixed point gives the exact coefficient residual. -/
theorem riccati_coeff_residual_eq (hk : 0 < k) (hfix : riccatiMap V k g = g) (j : ℤ) :
    (2 * (j : ℂ) * Complex.I - 2 * (k : ℂ) * Complex.I) * g j - riccatiInput V k g j =
      riccatiCoefficientResidual V k g j := by
  have hj := congrFun hfix j
  have hsymbol :
      2 * (j : ℂ) * Complex.I - 2 * (k : ℂ) * Complex.I =
        Complex.I * (((2 * (j : ℝ) : ℝ) : ℂ) - 2 * (k : ℂ)) := by
    push_cast
    ring
  rw [riccatiCoefficientResidual, ofReal_riccatiOmission_eq_sub _ hk, hsymbol, ← hj, riccatiMap]
  ring

/-- At exact resonance the fixed point vanishes and the entire input mode is omitted. -/
theorem riccati_resonance (hk : 0 < k) (hfix : riccatiMap V k g = g)
    {j : ℤ} (hj : (j : ℝ) = k) :
    g j = 0 ∧ riccatiCoefficientResidual V k g j = -riccatiInput V k g j := by
  have hband : 3 * k / 4 ≤ |(j : ℝ)| := by
    rw [hj, abs_of_pos hk]
    linarith only [hk]
  constructor
  · exact (congrFun hfix j).symm.trans (riccatiMap_eq_zero V g hk hband)
  · have harg : 2 * (j : ℝ) / k = 2 := by
      rw [hj, mul_div_cancel_right₀ _ hk.ne']
    rw [riccatiCoefficientResidual, riccatiOmission, harg,
      riccatiCutoff_eq_zero (by norm_num : (3 : ℝ) / 2 ≤ |(2 : ℝ)|)]
    simp only [sub_zero, Complex.ofReal_one, neg_mul, one_mul]

private theorem riccatiOmission_eq_zero_on_band (hk : 0 < k) {j : ℤ}
    (hj : |2 * (j : ℝ)| ≤ k) : riccatiOmission (2 * (j : ℝ)) k = 0 := by
  have harg : |2 * (j : ℝ) / k| ≤ 1 := by
    rw [abs_div, abs_of_pos hk, div_le_iff₀ hk, one_mul]
    exact hj
  simp only [riccatiOmission, riccatiCutoff_eq_one harg, sub_self]

/-- The coefficient residual vanishes throughout the cutoff plateau. -/
theorem riccatiResidual_eq_zero (hk : 0 < k) {j : ℤ} (hj : |2 * (j : ℝ)| ≤ k) :
    riccatiCoefficientResidual V k g j = 0 := by
  simp only [riccatiCoefficientResidual, riccatiOmission_eq_zero_on_band hk hj,
    Complex.ofReal_zero, neg_zero, zero_mul]

/-- The input norm on the unit ball is at most twice the potential norm divided by the scale. -/
theorem wienerNorm_riccatiInput_le_of_le_one (ha : 0 ≤ a) (hk : 0 < k)
    (hV : WienerSummable a V) (hg : WienerSummable a g) (hgn : wienerNorm a g ≤ 1) :
    wienerNorm a (riccatiInput V k g) ≤ 2 * wienerNorm a V / k := by
  let u : ℤ → ℂ := Pi.single (0 : ℤ) 1 + g
  have hc : WienerSummable a (Pi.single (0 : ℤ) (1 : ℂ)) := wienerSummable_single_zero a 1
  have hu : WienerSummable a u := hc.add hg
  have hun : wienerNorm a u ≤ 2 := by
    have h := wienerNorm_add_le hc hg
    rw [wienerNorm_single_zero, norm_one] at h
    exact h.trans (by linarith only [hgn])
  have huu : wienerNorm a (wienerConv u u) ≤ 2 * 2 :=
    (wienerNorm_conv_le ha hu hu).trans (mul_self_le_mul_self (wienerNorm_nonneg a u) hun)
  have hscalar : ‖Complex.I / (2 * (k : ℂ))‖ = 1 / (2 * k) := by
    rw [norm_div, Complex.norm_I, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos (by norm_num) hk)]
  change wienerNorm a ((Complex.I / (2 * (k : ℂ))) • wienerConv V (wienerConv u u)) ≤ _
  rw [wienerNorm_smul (hV.conv (hu.conv hu ha) ha), hscalar]
  calc
    _ ≤ (1 / (2 * k)) * (wienerNorm a V * wienerNorm a (wienerConv u u)) :=
      mul_le_mul_of_nonneg_left (wienerNorm_conv_le ha hV (hu.conv hu ha))
        (div_nonneg zero_le_one (mul_nonneg (by norm_num) hk.le))
    _ ≤ (1 / (2 * k)) * (wienerNorm a V * (2 * 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huu (wienerNorm_nonneg a V))
        (div_nonneg zero_le_one (mul_nonneg (by norm_num) hk.le))
    _ = _ := by ring

/-- The residual is absolutely summable with an exponential gain over the weighted input. -/
theorem riccatiResidual_sum_bound (ha : 0 ≤ a) (hk : 0 < k)
    (hV : WienerSummable a V) (hg : WienerSummable a g) :
    Summable (fun j => ‖riccatiCoefficientResidual V k g j‖) ∧
      (∑' j, ‖riccatiCoefficientResidual V k g j‖) ≤
        Real.exp (-a * k / 2) * wienerNorm a (riccatiInput V k g) := by
  have hbound (j : ℤ) : ‖-(riccatiOmission (2 * (j : ℝ)) k : ℂ)‖ ≤ 1 := by
    rw [norm_neg, Complex.norm_real, riccatiOmission, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (riccatiCutoff_le_one _))]
    exact sub_le_self 1 (riccatiCutoff_nonneg _)
  have hzero (j : ℤ) (hj : |2 * (j : ℝ)| ≤ k) : -(riccatiOmission (2 * (j : ℝ)) k : ℂ) = 0 := by
    rw [riccatiOmission_eq_zero_on_band hk hj, Complex.ofReal_zero, neg_zero]
  simpa only [riccatiCoefficientResidual, one_mul] using
    wiener_tail_bound ha (wienerSummable_riccatiInput (k := k) ha hV hg) zero_le_one hbound hzero

/-- The coefficient residual of a unit-ball fixed point has an exponentially small absolute sum. -/
theorem riccati_coeff_residual_sum_bound (ha : 0 ≤ a) (hk : 0 < k)
    (hV : WienerSummable a V) (hg : WienerSummable a g) (hgn : wienerNorm a g ≤ 1)
    (hfix : riccatiMap V k g = g) :
    Summable (fun j : ℤ =>
      ‖(2 * (j : ℂ) * Complex.I - 2 * (k : ℂ) * Complex.I) * g j - riccatiInput V k g j‖) ∧
      (∑' j : ℤ,
        ‖(2 * (j : ℂ) * Complex.I - 2 * (k : ℂ) * Complex.I) * g j - riccatiInput V k g j‖) ≤
        (2 * wienerNorm a V / k) * Real.exp (-a * k / 2) := by
  obtain ⟨hs, hb⟩ := riccatiResidual_sum_bound ha hk hV hg
  simp only [riccati_coeff_residual_eq hk hfix]
  exact ⟨hs, hb.trans ((mul_le_mul_of_nonneg_left
    (wienerNorm_riccatiInput_le_of_le_one ha hk hV hg hgn) (Real.exp_pos _).le).trans_eq
      (mul_comm _ _))⟩

/-- Evaluation of the nonlinear convolution input yields the pointwise Riccati forcing. -/
theorem wienerEval_riccatiInput (ha : 0 ≤ a) (hV : WienerSummable a V)
    (hg : WienerSummable a g) (θ : ℝ) :
    wienerEval (riccatiInput V k g) θ =
      (Complex.I / (2 * (k : ℂ))) * wienerEval V θ * (1 + wienerEval g θ) ^ 2 := by
  let c : ℤ → ℂ := Pi.single (0 : ℤ) 1
  have hc : WienerSummable a c := wienerSummable_single_zero a 1
  have hu : WienerSummable a (c + g) := hc.add hg
  have hEval : wienerEval (c + g) θ = 1 + wienerEval g θ := by
    unfold wienerEval
    simp only [Pi.add_apply, add_mul]
    rw [((summable_norm_wienerEval ha hc θ).of_norm).tsum_add
      ((summable_norm_wienerEval ha hg θ).of_norm)]
    exact congrArg (· + _) (wienerEval_single_zero 1 θ)
  calc
    _ = (Complex.I / (2 * (k : ℂ))) *
        wienerEval (wienerConv V (wienerConv (c + g) (c + g))) θ := by
      simp only [riccatiInput, c, wienerEval, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]
    _ = _ := by
      rw [wienerEval_conv ha hV (hu.conv hu ha), wienerEval_conv ha hu hu, hEval, pow_two, mul_assoc]

/-- The angle Riccati residual is the evaluation of the omitted Fourier input.
The fixed point has finite Fourier support, which permits angle differentiation. -/
theorem wienerEval_riccati_residual_eq (ha : 0 ≤ a) (hk : 0 < k)
    (hV : WienerSummable a V) (hg : WienerSummable a g) (hfix : riccatiMap V k g = g) (θ : ℝ) :
    deriv (wienerEval g) θ - 2 * (k : ℂ) * Complex.I * wienerEval g θ -
      (Complex.I / (2 * (k : ℂ))) * wienerEval V θ * (1 + wienerEval g θ) ^ 2 =
      wienerEval (riccatiCoefficientResidual V k g) θ := by
  have hg' : WienerSummable 1 g := hfix ▸ wienerSummable_riccatiMap 1 V g hk
  have hd := hasDerivAt_iteratedDeriv_wienerEval zero_lt_one hg' 0 θ
  simp only [iteratedDeriv_zero, Nat.zero_add, pow_one] at hd
  have hsD := ((wiener_angle_sum_bound zero_lt_one hg' 1 θ).1).of_norm
  simp only [pow_one] at hsD
  have hsG := (summable_norm_wienerEval ha hg θ).of_norm
  have hsL := hsG.mul_left (2 * (k : ℂ) * Complex.I)
  have hsF := (summable_norm_wienerEval ha (wienerSummable_riccatiInput (k := k) ha hV hg) θ).of_norm
  rw [hd.deriv, ← wienerEval_riccatiInput ha hV hg, wienerEval, ← tsum_mul_left]
  change (∑' j : ℤ, 2 * (j : ℂ) * Complex.I * g j * wienerMode j θ) -
      (∑' j : ℤ, (2 * (k : ℂ) * Complex.I) * (g j * wienerMode j θ)) -
      (∑' j : ℤ, riccatiInput V k g j * wienerMode j θ) = _
  rw [← hsD.tsum_sub hsL, ← (hsD.sub hsL).tsum_sub hsF]
  unfold wienerEval
  apply tsum_congr
  intro j
  rw [← riccati_coeff_residual_eq hk hfix j]
  ring

/-- The evaluated Riccati equation has the same explicit residual bound at every angle. -/
theorem norm_wienerEval_riccati_residual_le (ha : 0 ≤ a) (hk : 0 < k)
    (hV : WienerSummable a V) (hg : WienerSummable a g) (hgn : wienerNorm a g ≤ 1)
    (hfix : riccatiMap V k g = g) (θ : ℝ) :
    ‖deriv (wienerEval g) θ - 2 * (k : ℂ) * Complex.I * wienerEval g θ -
      (Complex.I / (2 * (k : ℂ))) * wienerEval V θ * (1 + wienerEval g θ) ^ 2‖ ≤
      (2 * wienerNorm a V / k) * Real.exp (-a * k / 2) := by
  obtain ⟨hs, hb⟩ := riccati_coeff_residual_sum_bound ha hk hV hg hgn hfix
  simp only [riccati_coeff_residual_eq hk hfix] at hs hb
  rw [wienerEval_riccati_residual_eq ha hk hV hg hfix, wienerEval]
  refine (norm_tsum_le_tsum_norm ?_).trans ?_
  · simpa only [norm_mul, norm_wienerMode, mul_one] using hs
  · simpa only [norm_mul, norm_wienerMode, mul_one] using hb

end NLW
