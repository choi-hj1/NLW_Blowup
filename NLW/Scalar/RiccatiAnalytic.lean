module

public import NLW.Scalar.RiccatiSolution
public import NLW.Scalar.RiccatiFrame
public import NLW.Scalar.RiccatiResidual
import NLW.Scalar.StripFourierInversion
import NLW.Scalar.WienerTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The analytic Riccati frame

The cutoff solution evaluated on the real angle gives an invertible periodic
frame with exponentially small off-diagonal entries.
-/

public section

open Function Set
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise

namespace NLW

variable {a k : ℝ} {V : ℂ → ℂ}

/-- Fourier inversion in the evaluation convention of the weighted Wiener algebra. -/
theorem wienerEval_stripFourierCoeff (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ => V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (θ : ℝ) : wienerEval (stripFourierCoeff V) θ = V θ := by
  rw [stripFourier_inversion ha hV hper θ, wienerEval]
  apply tsum_congr
  intro j
  rw [wienerMode]
  congr 2
  push_cast
  ring

/-- The angle derivative of the selected solution is its differentiated Fourier sum. -/
theorem hasDerivAt_riccatiSolution_angle (ha : 0 < a) (f : ℤ → ℂ) (k θ : ℝ) :
    HasDerivAt (wienerEval (riccatiSolution a f k))
      (∑' j : ℤ, 2 * (j : ℂ) * Complex.I * riccatiSolution a f k j * wienerMode j θ) θ := by
  simpa only [iteratedDeriv_zero, Nat.zero_add, pow_one] using
    hasDerivAt_iteratedDeriv_wienerEval ha (wienerSummable_riccatiSolution a f k) 0 θ

/-- The selected cutoff solution is pi-periodic as a function of the angle. -/
theorem periodic_riccatiSolution_angle (a : ℝ) (f : ℤ → ℂ) (k : ℝ) :
    Periodic (wienerEval (riccatiSolution a f k)) Real.pi := by
  intro θ
  simp only [wienerEval]
  apply tsum_congr
  intro j
  have hphase : Complex.I * ((2 * (j : ℝ) * (θ + Real.pi) : ℝ) : ℂ) =
      Complex.I * ((2 * (j : ℝ) * θ : ℝ) : ℂ) +
        (j : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [wienerMode, hphase, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, wienerMode]

/-- Beyond the linear contraction threshold the evaluated solution lies in the closed half-disk. -/
theorem norm_riccatiSolution_angle_le_half (ha : 0 ≤ a) {f : ℤ → ℂ}
    (hk : 1 + 8 * wienerNorm a f ≤ k) (θ : ℝ) :
    ‖wienerEval (riccatiSolution a f k) θ‖ ≤ 1 / 2 := by
  obtain ⟨hpos, _, hsq⟩ := riccatiMap_scale_bounds hk
  calc
    _ ≤ wienerNorm a (riccatiSolution a f k) :=
      norm_wienerEval_le ha (wienerSummable_riccatiSolution a f k) θ
    _ ≤ 4 * wienerNorm a f / k ^ 2 := wienerNorm_riccatiSolution_le a f k
    _ ≤ 1 / 2 := (div_le_iff₀ (pow_pos hpos 2)).mpr (by linarith only [hsq])

/-- The periodic normalized frame for the selected solution has the explicit
two-sided inverse and preserves the indefinite current. -/
theorem riccati_solution_frame_inverse (ha : 0 ≤ a) {f : ℤ → ℂ}
    (hk : 1 + 8 * wienerNorm a f ≤ k) (θ : ℝ) :
    let z := wienerEval (riccatiSolution a f k) θ
    riccatiFrame z * riccatiInverseFrame z = 1 ∧
      riccatiInverseFrame z * riccatiFrame z = 1 ∧
      (riccatiFrame z)ᴴ * riccatiCurrent * riccatiFrame z = riccatiCurrent := by
  have hz := (norm_riccatiSolution_angle_le_half ha hk θ).trans_lt (by norm_num : 1 / 2 < (1 : ℝ))
  obtain ⟨hRT, hTR⟩ := riccati_frame_inverse_products hz
  exact ⟨hRT, hTR, riccati_frame_preserves_current hz⟩

/-- The normalized frame and its explicit inverse are within
`8 * wienerNorm a f / k ^ 2` of the identity in the entrywise maximum norm. -/
theorem riccati_solution_frame_sub_one_norm (ha : 0 ≤ a) {f : ℤ → ℂ}
    (hk : 1 + 8 * wienerNorm a f ≤ k) (θ : ℝ) :
    let z := wienerEval (riccatiSolution a f k) θ
    let bound := 8 * wienerNorm a f / k ^ 2
    ‖riccatiFrame z - 1‖ ≤ bound ∧ ‖riccatiInverseFrame z - 1‖ ≤ bound := by
  intro z bound
  have hnorm : ‖z‖ ≤ 4 * wienerNorm a f / k ^ 2 :=
    (norm_wienerEval_le ha (wienerSummable_riccatiSolution a f k) θ).trans
      (wienerNorm_riccatiSolution_le a f k)
  have hbound : 2 * ‖z‖ ≤ bound :=
    (mul_le_mul_of_nonneg_left hnorm (by norm_num)).trans_eq (by dsimp only [bound]; ring)
  obtain ⟨hR, hT⟩ := riccati_frame_sub_one_norm (norm_riccatiSolution_angle_le_half ha hk θ)
  exact ⟨hR.trans hbound, hT.trans hbound⟩

/-- The two diagonal entries are purely imaginary, and their frequencies
differ from `-k` and `k` by at most the displayed inverse-scale bound. -/
theorem riccati_analytic_transformed_diagonal (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ => V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (hk : 1 + 8 * wienerNorm a (stripFourierCoeff V) ≤ k) (θ : ℝ) :
    let W := wienerNorm a (stripFourierCoeff V)
    let g := wienerEval (riccatiSolution a (stripFourierCoeff V) k)
    let B := riccatiTransformed k ((V θ).re / (2 * k)) g θ
    (∀ i, (B i i).re = 0) ∧
      |(B 0 0).im + k| ≤ ((4 / 3) * (4 + 9 / 8 + 4 / a) * W) / k ∧
      |(B 1 1).im - k| ≤ ((4 / 3) * (4 + 9 / 8 + 4 / a) * W) / k := by
  intro W g B
  let f := stripFourierCoeff V
  have hW : 0 ≤ W := wienerNorm_nonneg a f
  have hk₁ : 1 ≤ k := by linarith only [hk, hW]
  have hk₀ : 0 < k := zero_lt_one.trans_le hk₁
  have hk₂ : k ≤ k ^ 2 := by
    simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hk₁ hk₀.le
  have hhalf : ‖g θ‖ ≤ 1 / 2 := norm_riccatiSolution_angle_le_half ha.le hk θ
  have hlt : ‖g θ‖ < 1 := hhalf.trans_lt (by norm_num)
  have hsum := wienerSummable_riccatiSolution a f k
  have hg : HasDerivAt g (deriv g θ) θ :=
    (hasDerivAt_riccatiSolution_angle ha f k θ).differentiableAt.hasDerivAt
  have hgn : ‖g θ‖ ≤ 4 * W / k ^ 2 :=
    (norm_wienerEval_le ha.le hsum θ).trans (wienerNorm_riccatiSolution_le a f k)
  have hv : ‖deriv g θ‖ ≤ (2 / a) * (4 * W / k ^ 2) := by
    have h := norm_iteratedDeriv_wienerEval_le ha hsum 1 θ
    norm_num [iteratedDeriv_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (wienerNorm_riccatiSolution_le a f k)
      (div_nonneg (by norm_num) ha.le))
  have hd : |(V θ).re / (2 * k)| ≤ W / (2 * k) := by
    rw [abs_div, abs_of_pos (mul_pos (by norm_num) hk₀)]
    refine div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans ?_) (by positivity)
    rw [← wienerEval_stripFourierCoeff ha hV hper θ]
    exact norm_wienerEval_le ha.le (summable_weighted_stripFourierCoeff ha hV hper) θ
  have hfirst : 2 * |k| * ‖g θ‖ ^ 2 ≤ 4 * W / k := by
    rw [abs_of_pos hk₀]
    have h := mul_le_mul_of_nonneg_right hhalf
      (mul_nonneg (norm_nonneg (g θ)) hk₀.le)
    calc
      _ ≤ k * ‖g θ‖ := by linarith only [h]
      _ ≤ k * (4 * W / k ^ 2) := mul_le_mul_of_nonneg_left hgn hk₀.le
      _ = _ := by field_simp
  have hlast : ‖g θ‖ * ‖deriv g θ‖ ≤ (4 / a) * W / k := by
    calc
      _ ≤ (1 / 2) * ((2 / a) * (4 * W / k ^ 2)) :=
        mul_le_mul hhalf hv (norm_nonneg _) (by norm_num)
      _ = (4 / a) * W / k ^ 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (div_nonneg (by norm_num) ha.le) hW) hk₀ hk₂
  have herr : (4 / 3) * (2 * |k| * ‖g θ‖ ^ 2 + (9 / 4) * |(V θ).re / (2 * k)| +
      ‖g θ‖ * ‖deriv g θ‖) ≤ ((4 / 3) * (4 + 9 / 8 + 4 / a) * W) / k := by
    calc
      _ ≤ (4 / 3) * (4 * W / k + (9 / 4) * (W / (2 * k)) + (4 / a) * W / k) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add hfirst (mul_le_mul_of_nonneg_left hd (by norm_num))) hlast)
          (by norm_num)
      _ = _ := by ring
  obtain ⟨h₀, h₁⟩ := riccati_transformed_diagonal_error_bound k ((V θ).re / (2 * k)) hg hhalf
  exact ⟨riccati_transformed_diagonal_re k ((V θ).re / (2 * k)) hg hlt, h₀.trans herr, h₁.trans herr⟩

private theorem ofReal_riccatiTrace_div {θ : ℝ} (hreal : (V θ).im = 0) :
    (((V θ).re / (2 * k) : ℝ) : ℂ) = V θ / (2 * (k : ℂ)) := by
  have hV : ((V θ).re : ℂ) = V θ := by
    apply Complex.ext
    · exact Complex.ofReal_re _
    · rw [Complex.ofReal_im, hreal]
  rw [Complex.ofReal_div, hV, Complex.ofReal_mul, Complex.ofReal_ofNat]

private theorem riccati_angle_residual_eq_trace {g : ℝ → ℂ} {θ : ℝ}
    (hreal : (V θ).im = 0) :
    riccatiResidual k ((V θ).re / (2 * k)) (g θ) (deriv g θ) =
      deriv g θ - 2 * (k : ℂ) * Complex.I * g θ -
        (Complex.I / (2 * (k : ℂ))) * V θ * (1 + g θ) ^ 2 := by
  rw [riccatiResidual, ofReal_riccatiTrace_div hreal]
  simp only [div_eq_mul_inv]
  ring

/-- The actual angle residual of the selected solution is the Fourier evaluation
of its signed omitted input. -/
theorem riccati_analytic_angle_residual_eq (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ => V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (hk : 1 + 8 * wienerNorm a (stripFourierCoeff V) ≤ k)
    (θ : ℝ) (hreal : (V θ).im = 0) :
    let f := stripFourierCoeff V
    let g := wienerEval (riccatiSolution a f k)
    riccatiResidual k ((V θ).re / (2 * k)) (g θ) (deriv g θ) =
      wienerEval (riccatiCoefficientResidual f k (riccatiSolution a f k)) θ := by
  intro f g
  have hv := riccatiSolutionValid_stripFourierCoeff ha hV hper hk
  obtain ⟨hs, _, hf⟩ := riccatiSolution_spec hv
  have h := wienerEval_riccati_residual_eq ha.le hv.2.2.1 hv.2.1 hs hf θ
  rw [wienerEval_stripFourierCoeff ha hV hper θ] at h
  exact (riccati_angle_residual_eq_trace hreal).trans h

/-- The off-diagonal entries are the negative omitted input and its negative
conjugate divided by the normalization gap. -/
theorem riccati_analytic_transformed_off_diagonal_eq (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ => V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (hk : 1 + 8 * wienerNorm a (stripFourierCoeff V) ≤ k)
    (θ : ℝ) (hreal : (V θ).im = 0) :
    let f := stripFourierCoeff V
    let g := wienerEval (riccatiSolution a f k)
    let B := riccatiTransformed k ((V θ).re / (2 * k)) g θ
    let e := wienerEval (riccatiCoefficientResidual f k (riccatiSolution a f k)) θ
    let Δ : ℂ := ((1 - ‖g θ‖ ^ 2 : ℝ) : ℂ)
    B 1 0 = -e / Δ ∧ B 0 1 = -conj e / Δ := by
  intro f g B e Δ
  have hg : HasDerivAt g (deriv g θ) θ :=
    (hasDerivAt_riccatiSolution_angle ha f k θ).differentiableAt.hasDerivAt
  have hlt := (norm_riccatiSolution_angle_le_half ha.le hk θ).trans_lt (by norm_num : 1 / 2 < (1 : ℝ))
  have hre := riccati_analytic_angle_residual_eq ha hV hper hk θ hreal
  change riccatiResidual k ((V θ).re / (2 * k)) (g θ) (deriv g θ) = e at hre
  obtain ⟨h₁, h₀⟩ := riccati_transformed_off_diagonal k ((V θ).re / (2 * k)) hg hlt
  rw [hre] at h₁ h₀
  exact ⟨h₁, h₀⟩

/-- Both off-diagonal entries of the actual transformed angle generator obey
the exponential tail bound uniformly in angle. The threshold applies at
every real scale beyond it, including integer scales. -/
theorem riccati_analytic_transformed_off_diagonal_norm (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ => V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (hk : 1 + 8 * wienerNorm a (stripFourierCoeff V) ≤ k)
    (θ : ℝ) (hreal : (V θ).im = 0) :
    let f := stripFourierCoeff V
    let g := wienerEval (riccatiSolution a f k)
    let B := riccatiTransformed k ((V θ).re / (2 * k)) g θ
    let bound := ((8 / 3) * wienerNorm a f) / k * Real.exp (-a * k / 2)
    ‖B 1 0‖ ≤ bound ∧ ‖B 0 1‖ ≤ bound := by
  intro f g B bound
  have hv := riccatiSolutionValid_stripFourierCoeff ha hV hper hk
  obtain ⟨hs, hn, hf⟩ := riccatiSolution_spec hv
  have hpos := hv.2.2.1
  have hg : HasDerivAt g (deriv g θ) θ :=
    (hasDerivAt_riccatiSolution_angle ha f k θ).differentiableAt.hasDerivAt
  have hhalf := norm_riccatiSolution_angle_le_half ha.le hk θ
  obtain ⟨h₁, h₀⟩ := riccati_transformed_off_diagonal_norm k ((V θ).re / (2 * k)) hg hhalf
  have hb := norm_wienerEval_riccati_residual_le ha.le hpos hv.2.1 hs hn hf θ
  rw [wienerEval_stripFourierCoeff ha hV hper θ] at hb
  have hre : riccatiResidual k ((V θ).re / (2 * k)) (g θ) (deriv g θ) = _ :=
    riccati_angle_residual_eq_trace hreal
  rw [← hre] at hb
  have hbound : (4 / 3) * ‖riccatiResidual k ((V θ).re / (2 * k)) (g θ) (deriv g θ)‖ ≤ bound :=
    (mul_le_mul_of_nonneg_left hb (by norm_num)).trans_eq (by dsimp only [bound]; ring)
  exact ⟨h₁.trans hbound, h₀.trans hbound⟩

/-- At exact resonance the selected solution has zero coefficient and the
residual retains the entire forcing coefficient with negative sign. -/
theorem riccati_solution_exact_resonance (h : riccatiSolutionValid a (stripFourierCoeff V) k)
    {j : ℤ} (hj : (j : ℝ) = k) :
    let f := stripFourierCoeff V
    let g := riccatiSolution a f k
    g j = 0 ∧ riccatiCoefficientResidual f k g j = -riccatiInput f k g j :=
  riccati_resonance h.2.2.1 (riccatiMap_riccatiSolution h) hj

end NLW
