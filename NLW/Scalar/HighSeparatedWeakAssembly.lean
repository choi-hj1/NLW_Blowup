module

public import NLW.Scalar.HighSeparatedIntegratedCurrent
public import NLW.Scalar.HighSignedIntegratedCurrent
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Module

/-! # Weak evolution on the separated high-frequency sheets -/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff Matrix Matrix.Norms.Elementwise Topology

namespace NLW

/-- In the order `(Y₋, Y₊)`, the displacement and velocity rows give the free
signed rates with common drift, potential on the sum, and the actual lower
matrix and forcing. Here `P` is the potential generator divided by two. -/
theorem high_separated_signed_physical_rate
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A B P R : E →L[ℂ] E) (c : ℝ) (z₁ z₂ f₁ f₂ : E) (other : Bool) :
    let sign := if other then highSignPlus else highSignMinus
    let y := sign z₁ z₂
    let v := (if other then highSignMinus else highSignPlus) z₁ z₂
    let s := if other then Complex.I else -Complex.I
    sign (A z₂ - Complex.I • B z₁ + R z₁ + f₁)
      (-A z₁ - (2 : ℂ) • P z₁ - Complex.I • B z₂ - ((2 * c : ℝ) : ℂ) • z₂ + f₂) =
      s • (A y + P (y + v)) - Complex.I • B y +
        (1 / 2 : ℂ) • R (y + v) - (c : ℂ) • (y - v) + sign f₁ f₂ := by
  cases other <;>
    simp only [Bool.false_eq_true, ↓reduceIte, highSignPlus, highSignMinus,
      map_add, map_sub, map_smul] <;>
    match_scalars <;> ring_nf <;> simp [pow_two, Complex.I_mul_I] <;> ring

/-- The two algebraic signs of a Bochner weak time row follow by applying
the same free coordinate map to the state and the physical rate. -/
theorem high_separated_sign_of_weak_rows
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {z₁ z₂ f₁ f₂ : ℝ → E} {a b : ℝ}
    (hz₁ : LocallyIntegrable z₁ volume) (hz₂ : LocallyIntegrable z₂ volume)
    (hf₁ : LocallyIntegrable f₁ volume) (hf₂ : LocallyIntegrable f₂ volume)
    (hw₁ : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t, deriv φ t • z₁ t) = -(∫ t, φ t • f₁ t))
    (hw₂ : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t, deriv φ t • z₂ t) = -(∫ t, φ t • f₂ t)) (other : Bool) :
    let sign := if other then highSignPlus else highSignMinus
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t, deriv φ t • sign (z₁ t) (z₂ t)) = -(∫ t, φ t • sign (f₁ t) (f₂ t)) := by
  intro sign φ hφ hφc hφs
  have hz (z : ℝ → E) (h : LocallyIntegrable z volume) :
      Integrable (fun t ↦ deriv φ t • z t) :=
    h.integrable_smul_left_of_hasCompactSupport
      ((contDiff_infty_iff_deriv.mp hφ).2.continuous) hφc.deriv
  have hf (f : ℝ → E) (h : LocallyIntegrable f volume) :
      Integrable (fun t ↦ φ t • f t) :=
    h.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
  have hcomb (d : ℂ) :
      (∫ t, deriv φ t • ((1 / 2 : ℂ) • (z₁ t + d • z₂ t))) =
        -(∫ t, φ t • ((1 / 2 : ℂ) • (f₁ t + d • f₂ t))) := by
    simp only [smul_comm (_ : ℝ) (_ : ℂ), smul_add]
    simp_rw [← smul_add (1 / 2 : ℂ), integral_smul]
    rw [integral_add (f := fun t ↦ deriv φ t • z₁ t) (g := fun t ↦ d • (deriv φ t • z₂ t))
      (hz z₁ hz₁) ((hz z₂ hz₂).smul d),
      integral_add (f := fun t ↦ φ t • f₁ t) (g := fun t ↦ d • (φ t • f₂ t))
        (hf f₁ hf₁) ((hf f₂ hf₂).smul d)]
    rw [integral_smul, integral_smul, hw₁ φ hφ hφc hφs, hw₂ φ hφ hφc hφs, smul_neg,
      ← neg_add, smul_neg]
  cases other
  · simpa only [sign, Bool.false_eq_true, ↓reduceIte, highSignMinus] using hcomb Complex.I
  · simpa only [sign, ↓reduceIte, highSignPlus, sub_eq_add_neg, neg_smul]
      using hcomb (-Complex.I)


section Cutoff

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

/-- A common bounded Fourier multiplier tending to one can be removed
from both slots of the integrated midpoint pairing. The domination is
by the original, untruncated kernel of each entry. -/
theorem tendsto_integral_high_separated_cutoff_pairing
    {τ : Measure ℝ} [SFinite τ] {μ : Measure Space} [SFinite μ]
    {q : ℝ → Space → Space → Mat} {u v : ℝ → Fin 2 → Space → ℂ}
    {m : ℕ → Space → ℝ}
    (hm : ∀ n, Measurable (m n)) (hb : ∀ n x, |m n x| ≤ 1)
    (hl : ∀ x, Tendsto (fun n ↦ m n x) atTop (𝓝 1))
    (hi : ∀ i j, Integrable (fun p : ℝ × (Space × Space) ↦
      highQuadraticKernel (q p.1) (u p.1) (v p.1) i j p.2) (τ.prod (μ.prod volume))) :
    Tendsto (fun n ↦ ∫ t, highQuadraticPairing μ (q t)
      (fun j x ↦ m n x • u t j x) (fun i x ↦ m n x • v t i x) ∂τ)
      atTop (𝓝 (∫ t, highQuadraticPairing μ (q t) (u t) (v t) ∂τ)) := by
  let σ := τ.prod (μ.prod (volume : Measure Space))
  let K (i j : Fin 2) (p : ℝ × (Space × Space)) :=
    highQuadraticKernel (q p.1) (u p.1) (v p.1) i j p.2
  let Kc (n : ℕ) (i j : Fin 2) (p : ℝ × (Space × Space)) :=
    highQuadraticKernel (q p.1) (fun k x ↦ m n x • u p.1 k x)
      (fun k x ↦ m n x • v p.1 k x) i j p.2
  have he n i j (p : ℝ × (Space × Space)) :
      Kc n i j p = ((m n (p.2.2 - p.2.1) * m n p.2.2 : ℝ) : ℂ) * K i j p := by
    simp only [Kc, K, highQuadraticKernel, Complex.real_smul, map_mul,
      Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have hmeas n i j : AEStronglyMeasurable (Kc n i j) σ := by
    rw [show Kc n i j = _ from funext (he n i j)]
    exact (Complex.continuous_ofReal.measurable.comp
      (((hm n).comp (measurable_snd.snd.sub measurable_snd.fst)).mul
        ((hm n).comp measurable_snd.snd))).aestronglyMeasurable.mul (hi i j).aestronglyMeasurable
  have hdom n i j (p : ℝ × (Space × Space)) : ‖Kc n i j p‖ ≤ ‖K i j p‖ := by
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_mul_of_nonneg_right (hb n _) (abs_nonneg _)).trans (by rw [one_mul]; exact hb n _))
  have hic n i j : Integrable (Kc n i j) σ :=
    (hi i j).norm.mono' (hmeas n i j) (.of_forall (hdom n i j))
  have hlim i j : Tendsto (fun n ↦ ∫ p, Kc n i j p ∂σ) atTop (𝓝 (∫ p, K i j p ∂σ)) := by
    apply tendsto_integral_of_dominated_convergence (fun p ↦ ‖K i j p‖)
      (fun n ↦ hmeas n i j) ((hi i j).norm) (fun n ↦ .of_forall (hdom n i j))
    apply Eventually.of_forall
    intro p
    have hmprod : Tendsto (fun n ↦ m n (p.2.2 - p.2.1) * m n p.2.2) atTop (𝓝 1) := by
      simpa only [one_mul] using (hl (p.2.2 - p.2.1)).mul (hl p.2.2)
    have ht := ((Complex.continuous_ofReal.tendsto 1).comp hmprod).mul_const (K i j p)
    rw [Complex.ofReal_one, one_mul] at ht
    exact ht.congr fun n ↦ (he n i j p).symm
  have hs (L : Fin 2 → Fin 2 → ℝ × (Space × Space) → ℂ)
      (hL : ∀ i j, Integrable (L i j) σ) :
      (∫ t, ∑ i, ∑ j, ∫ p, L i j (t, p) ∂(μ.prod volume) ∂τ) =
        ∑ i, ∑ j, ∫ p, L i j p ∂σ := by
    simp only [Fin.sum_univ_two]
    let F (i j : Fin 2) (t : ℝ) := ∫ p, L i j (t, p) ∂(μ.prod volume)
    have hF i j : Integrable (F i j) τ := (hL i j).integral_prod_left
    change (∫ t, ((F 0 0 + F 0 1) + (F 1 0 + F 1 1)) t ∂τ) = _
    rw [integral_add' ((hF 0 0).add (hF 0 1)) ((hF 1 0).add (hF 1 1)),
      integral_add' (hF 0 0) (hF 0 1), integral_add' (hF 1 0) (hF 1 1)]
    exact congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (integral_prod _ (hL 0 0)).symm (integral_prod _ (hL 0 1)).symm)
      (congrArg₂ (· + ·) (integral_prod _ (hL 1 0)).symm (integral_prod _ (hL 1 1)).symm)
  have ht : Tendsto (fun n ↦ ∑ i, ∑ j, ∫ p, Kc n i j p ∂σ) atTop
      (𝓝 (∑ i, ∑ j, ∫ p, K i j p ∂σ)) := by
    simpa only [Fin.sum_univ_two] using
      ((hlim 0 0).add (hlim 0 1)).add ((hlim 1 0).add (hlim 1 1))
  have heq : (∫ t, highQuadraticPairing μ (q t) (u t) (v t) ∂τ) =
      ∑ i, ∑ j, ∫ p, K i j p ∂σ := hs K hi
  rw [heq]
  exact ht.congr fun n ↦ (hs (Kc n) (hic n)).symm

end Cutoff


section TimeCutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- At a fixed spatial cutoff the two weak rows give the real matrix product
rule on the time-mollified fields. The support of the test is interior to
the interval on which the original weak equations hold. -/
theorem integral_high_separated_mollified_matrix_current
    {a₀ a b b₀ r : ℝ} {A : Fin 2 → Fin 2 → ℝ → E →L[ℂ] E}
    {z f : Fin 2 → ℝ → E} {ρ : ℝ → ℝ}
    (hab : a ≤ b) (ha : a₀ < a - r) (hb : b + r < b₀)
    (hz : ∀ i, LocallyIntegrable (z i) volume)
    (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ Icc (-r) r)
    (hw : ∀ i (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a₀ b₀ →
      (∫ t, deriv φ t • z i t) = -(∫ t, φ t • f i t))
    (hA : ∀ i j, ContDiff ℝ 1 (A i j))
    (hAs : ∀ i j, tsupport (A i j) ⊆ Ioo a b) :
    let U (i : Fin 2) (t : ℝ) := ∫ s, ρ (t - s) • z i s
    let W (i : Fin 2) (t : ℝ) := ∫ s, ρ (t - s) • f i s
    ∀ i j, (∫ t in a..b,
      (inner ℂ (U i t) (deriv (A i j) t (U j t) + A i j t (W j t))).re +
        (inner ℂ (W i t) (A i j t (U j t))).re) = 0 := by
  intro U W i j
  let T (t : ℝ) := Complex.I • A i j t
  have hT : ContDiff ℝ 1 T := ContDiff.const_smul Complex.I (hA i j)
  have hTs : tsupport T ⊆ Ioo a b := by
    apply subset_trans _ (hAs i j)
    apply closure_mono
    intro t ht hzero
    exact ht (by simp [T, hzero])
  have h := integral_high_signed_mollified_current hab ha hb (hz i) (hz j)
    hρ hρs (hw i) (hw j) hT hTs
  have hd (t : ℝ) : deriv T t = Complex.I • deriv (A i j) t :=
    deriv_fun_const_smul Complex.I ((hA i j).differentiable one_ne_zero t)
  change (∫ t in a..b,
    (inner ℂ (U i t) (deriv T t (U j t) + T t (W j t))).im +
      (inner ℂ (W i t) (T t (U j t))).im) = 0 at h
  have hI (L : E →L[ℂ] E) (v : E) : (Complex.I • L) v = Complex.I • L v := rfl
  simpa only [hd, T, hI, ← smul_add, inner_smul_right,
    Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
    using h

end TimeCutoff


/-- The projection error on either separated sheet is quadratic in the
reciprocal magnitude. The estimate holds at the endpoint itself and has
the same constant on both sheets. -/
theorem exists_high_separated_reciprocal_projection_error
    {a : ℝ} {V : ℂ → ℂ} (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ ↦ V (z + (Real.pi : ℂ))) V (horizontalStrip a)) :
    ∃ C ≥ 0, ∀ (other : Bool) {N θ r : ℝ} (Q : ℝ → ℝ),
      max 1 (4 * Real.sqrt (wienerNorm a (stripFourierCoeff V))) < 10 * N →
      r ∈ Ico 0 (1 / 10 : ℝ) →
      ‖highRiccatiReciprocalTest other a V N θ Q r -
        highRiccatiTestAtInfinity other (Q r)‖ ≤ |Q r| * C * r ^ 2 / N ^ 2 := by
  obtain ⟨C, hC, hb⟩ := exists_norm_iteratedLogDeriv_riccati_solution_metric_sub_zero_le ha
    (summable_weighted_stripFourierCoeff ha hV hper) 0
  refine ⟨C, hC, fun other N θ r Q hN hr ↦ by
    have hN₀ : 0 < N := by
      have h := (le_max_left (1 : ℝ) _).trans_lt hN
      linarith
    by_cases hzero : r = 0
    · simp [hzero, highRiccatiReciprocalTest]
    · have hr₀ := lt_of_le_of_ne hr.1 (Ne.symm hzero)
      have hk : 10 * N < N / r := by
        apply (lt_div_iff₀ hr₀).2
        have h := mul_lt_mul_of_pos_left hr.2 (mul_pos (by norm_num : (0 : ℝ) < 10) hN₀)
        convert h using 1; ring
      rw [highRiccatiReciprocalTest, ite_eq_right hzero,
        high_riccati_test_eq_on_high_support other a V N θ (N / r) (Q r) hN₀ hk,
        highRiccatiTestAtInfinity, ← smul_sub, norm_smul, Real.norm_eq_abs]
      have hm := hb θ (N / r) (hN.trans hk)
      simp only [iteratedLogDeriv_zero] at hm
      have hm' : ‖riccatiSignMetric other
          (wienerEval (riccatiSolution a (stripFourierCoeff V) (N / r)) θ) -
          riccatiSignMetric other 0‖ ≤ C / (N / r) ^ 2 := by
        cases other
        · exact hm.1
        · exact hm.2
      calc
        _ ≤ |Q r| * (C / (N / r) ^ 2) := mul_le_mul_of_nonneg_left hm' (abs_nonneg _)
        _ = _ := by rw [div_pow, div_div_eq_mul_div]; ring⟩


/-- The midpoint Weyl action commutes with the scalar free-coordinate map
whenever the two untransformed kernels are integrable. -/
theorem high_separated_weyl_fourier_op_sign {μ : Measure Space}
    (q : Space → Space → ℂ) (u v : Space → ℂ) (x : Space)
    (hu : Integrable (fun z ↦ q z (x - (1 / 2 : ℝ) • z) * u (x - z)) μ)
    (hv : Integrable (fun z ↦ q z (x - (1 / 2 : ℝ) • z) * v (x - z)) μ)
    (other : Bool) :
    let sign := if other then highSignPlus else highSignMinus
    weylFourierOp μ q (fun y ↦ sign (u y) (v y)) x =
      sign (weylFourierOp μ q u x) (weylFourierOp μ q v x) := by
  intro sign
  have hlinear (d : ℂ) :
      weylFourierOp μ q (fun y ↦ (1 / 2 : ℂ) * (u y + d * v y)) x =
        (1 / 2 : ℂ) * (weylFourierOp μ q u x + d * weylFourierOp μ q v x) := by
    unfold weylFourierOp
    have h (z : Space) :
        q z (x - (1 / 2 : ℝ) • z) * ((1 / 2 : ℂ) * (u (x - z) + d * v (x - z))) =
          (1 / 2 : ℂ) * (q z (x - (1 / 2 : ℝ) • z) * u (x - z) +
            d * (q z (x - (1 / 2 : ℝ) • z) * v (x - z))) := by ring
    simp_rw [h, integral_const_mul]
    rw [integral_add (g := fun z ↦ d * (q z (x - (1 / 2 : ℝ) • z) * v (x - z)))
      hu (hv.const_mul d), integral_const_mul]
  cases other
  · simpa only [sign, Bool.false_eq_true, ↓reduceIte, highSignMinus, smul_eq_mul] using hlinear Complex.I
  · simpa only [sign, ↓reduceIte, highSignPlus, smul_eq_mul, neg_mul, sub_eq_add_neg]
      using hlinear (-Complex.I)

/-- On the physical positive-frequency displacement and velocity rows the
lower and forcing outputs enter the mixed radian test through the same
signed rate used in the separated matrix current. -/
theorem high_separated_radian_rate_of_physical_rows
    {μ : Measure Space} (f b p : Space → Space → ℂ)
    (Z : (Space → ℂ) × (Space → ℂ)) (R F₁ F₂ : Space → ℂ) (c : ℝ) (x : Space)
    (hf₁ : Integrable (fun z ↦ f z (x - (1 / 2 : ℝ) • z) * Z.1 (x - z)) μ)
    (hf₂ : Integrable (fun z ↦ f z (x - (1 / 2 : ℝ) • z) * Z.2 (x - z)) μ)
    (hb₁ : Integrable (fun z ↦ b z (x - (1 / 2 : ℝ) • z) * Z.1 (x - z)) μ)
    (hb₂ : Integrable (fun z ↦ b z (x - (1 / 2 : ℝ) • z) * Z.2 (x - z)) μ)
    (other : Bool) :
    let sign := if other then highSignPlus else highSignMinus
    let Y (y : Space) := sign (Z.1 y) (Z.2 y)
    let V (y : Space) := (if other then highSignMinus else highSignPlus) (Z.1 y) (Z.2 y)
    sign (weylFourierOp μ f Z.2 x - Complex.I * weylFourierOp μ b Z.1 x + R x + F₁ x)
      (-weylFourierOp μ f Z.1 x - 2 * weylFourierOp μ p Z.1 x -
        Complex.I * weylFourierOp μ b Z.2 x - (2 * (c : ℂ)) * Z.2 x + F₂ x) =
      highCrossRadianRate μ f b p other Y V
        (fun y ↦ (1 / 2 : ℂ) * R y - (c : ℂ) * (Y y - V y) + sign (F₁ y) (F₂ y)) x := by
  intro sign Y V
  have hsum : (fun y ↦ Y y + V y) = Z.1 := by
    funext y
    cases other <;>
      simp only [Y, V, sign, Bool.false_eq_true, ↓reduceIte, highSignPlus, highSignMinus,
        smul_eq_mul] <;> ring
  unfold highCrossRadianRate
  rw [hsum]
  have hf := high_separated_weyl_fourier_op_sign f Z.1 Z.2 x hf₁ hf₂ other
  have hb := high_separated_weyl_fourier_op_sign b Z.1 Z.2 x hb₁ hb₂ other
  change weylFourierOp μ f Y x = _ at hf
  change weylFourierOp μ b Y x = _ at hb
  rw [hf, hb]
  cases other <;>
    simp only [Y, V, sign, Bool.false_eq_true, ↓reduceIte, highSignPlus, highSignMinus,
      smul_eq_mul] <;> ring_nf <;> simp [pow_two, Complex.I_mul_I] <;> ring


/-- A fixed bounded spatial regularizer carries both physical weak equations
to the two free-coordinate rows, preserving the rate used in the tested
matrix product rule. -/
theorem high_separated_projected_sign_of_weak_rows
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (P : E →L[ℂ] F) {z₁ z₂ f₁ f₂ : ℝ → E} {a b : ℝ}
    (hz₁ : LocallyIntegrable z₁ volume) (hz₂ : LocallyIntegrable z₂ volume)
    (hf₁ : LocallyIntegrable f₁ volume) (hf₂ : LocallyIntegrable f₂ volume)
    (hw₁ : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t, deriv φ t • z₁ t) = -(∫ t, φ t • f₁ t))
    (hw₂ : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t, deriv φ t • z₂ t) = -(∫ t, φ t • f₂ t)) (other : Bool) :
    let sign := if other then highSignPlus else highSignMinus
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t, deriv φ t • sign (P (z₁ t)) (P (z₂ t))) =
        -(∫ t, φ t • sign (P (f₁ t)) (P (f₂ t))) := by
  let Pℝ := P.restrictScalars ℝ
  have hlocal {u : ℝ → E} (hu : LocallyIntegrable u volume) :
      LocallyIntegrable (fun t ↦ P (u t)) volume :=
    locallyIntegrable_iff.mpr fun K hK ↦ Pℝ.integrable_comp (hu.integrableOn_isCompact hK)
  have hproj {u v : ℝ → E} (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable v volume)
      (hw : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
        (∫ t, deriv φ t • u t) = -(∫ t, φ t • v t))
      (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
      (hφs : tsupport φ ⊆ Ioo a b) :
      (∫ t, deriv φ t • P (u t)) = -(∫ t, φ t • P (v t)) := by
    have h₁ := hu.integrable_smul_left_of_hasCompactSupport
      ((contDiff_infty_iff_deriv.mp hφ).2.continuous) hφc.deriv
    have h₂ := hv.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
    change (∫ t, deriv φ t • Pℝ (u t)) = -(∫ t, φ t • Pℝ (v t))
    simp only [← Pℝ.map_smul]
    rw [Pℝ.integral_comp_comm h₁, Pℝ.integral_comp_comm h₂, hw φ hφ hφc hφs, map_neg]
  exact high_separated_sign_of_weak_rows (hlocal hz₁) (hlocal hz₂)
    (hlocal hf₁) (hlocal hf₂) (hproj hz₁ hf₁ hw₁) (hproj hz₂ hf₂ hw₂) other


/-- A common Fourier weight commutes with the two signs of the actual
positive-frequency state. This identifies the Hilbert-space rows with
the scalar rows used in the midpoint kernels, including after cutoff. -/
theorem high_separated_positive_frequency_sign_ae
    {μ : Measure Space} {q : Space → Space → ℂ} {χ : ℝ → ℝ}
    {H : ℝ} {w v : Space → ℂ} {m : Space → ℝ}
    {z₁ z₂ : Lp ℂ 2 (volume : Measure Space)}
    (hz₁ : z₁ =ᵐ[volume] fun x ↦ m x • (positiveFrequencyState μ q χ H w v).1 x)
    (hz₂ : z₂ =ᵐ[volume] fun x ↦ m x • (positiveFrequencyState μ q χ H w v).2 x)
    (other : Bool) :
    let sign := if other then highSignPlus else highSignMinus
    (sign z₁ z₂ : Lp ℂ 2 (volume : Measure Space)) =ᵐ[volume]
      fun x ↦ m x • (if other then highSignPlus else highSignMinus)
        ((positiveFrequencyState μ q χ H w v).1 x) ((positiveFrequencyState μ q χ H w v).2 x) := by
  intro sign
  cases other
  · change ((1 / 2 : ℂ) • (z₁ + Complex.I • z₂) : Lp ℂ 2 volume) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℂ) (z₁ + Complex.I • z₂),
      Lp.coeFn_add z₁ (Complex.I • z₂), Lp.coeFn_smul Complex.I z₂, hz₁, hz₂]
      with x hhalf hsum hI h₁ h₂
    simp only [Pi.smul_apply, Pi.add_apply] at hhalf hsum hI
    rw [hhalf, hsum, hI, h₁, h₂]
    simp only [Bool.false_eq_true, ↓reduceIte, highSignMinus, Complex.real_smul, smul_eq_mul]
    ring
  · change ((1 / 2 : ℂ) • (z₁ - Complex.I • z₂) : Lp ℂ 2 volume) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℂ) (z₁ - Complex.I • z₂),
      Lp.coeFn_sub z₁ (Complex.I • z₂), Lp.coeFn_smul Complex.I z₂, hz₁, hz₂]
      with x hhalf hsub hI h₁ h₂
    simp only [Pi.smul_apply, Pi.sub_apply] at hhalf hsub hI
    rw [hhalf, hsub, hI, h₁, h₂]
    simp only [↓reduceIte, highSignPlus, Complex.real_smul, smul_eq_mul]
    ring


/-- The smooth upper cutoff used for the generator commutator also exhausts
every integrable tested midpoint kernel at fixed physical scale. -/
theorem tendsto_integral_high_separated_carrier_cutoff_pairing
    {τ : Measure ℝ} [SFinite τ] {μ : Measure Space} [SFinite μ]
    {q : ℝ → Space → Space → Matrix (Fin 2) (Fin 2) ℂ}
    {u v : ℝ → Fin 2 → Space → ℂ} {χ : ℝ → ℝ}
    (hχ : Continuous χ) (hχ₀ : χ 0 = 1) (hb : ∀ r, |χ r| ≤ 1)
    (hi : ∀ i j, Integrable (fun p : ℝ × (Space × Space) ↦
      highQuadraticKernel (q p.1) (u p.1) (v p.1) i j p.2) (τ.prod (μ.prod volume))) :
    Tendsto (fun n : ℕ ↦ ∫ t, highQuadraticPairing μ (q t)
      (fun j x ↦ carrierP χ (n : ℝ)⁻¹ x • u t j x)
      (fun i x ↦ carrierP χ (n : ℝ)⁻¹ x • v t i x) ∂τ)
      atTop (𝓝 (∫ t, highQuadraticPairing μ (q t) (u t) (v t) ∂τ)) := by
  apply tendsto_integral_high_separated_cutoff_pairing
    (m := fun n ↦ carrierP χ (n : ℝ)⁻¹) (fun n ↦ hχ.measurable.comp
      (lipschitzWith_japaneseBracket.continuous.measurable.const_mul (n : ℝ)⁻¹))
    (fun n x ↦ hb ((n : ℝ)⁻¹ * japaneseBracket x)) _ hi
  intro x
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hnat
  have hm : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * japaneseBracket x) atTop (𝓝 0) := by
    simpa only [zero_mul] using hinv.mul_const (japaneseBracket x)
  change Tendsto (χ ∘ fun n : ℕ ↦ (n : ℝ)⁻¹ * japaneseBracket x) atTop (𝓝 1)
  rw [← hχ₀]
  exact (hχ.tendsto 0).comp hm


/-- The real product rule of a two-by-two test applied to the mollified
projections of the physical displacement and velocity weak rows. The
test can select either separated Riccati sheet. -/
theorem integral_high_separated_mollified_physical_current
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (P : E →L[ℂ] F) {a₀ a b b₀ r : ℝ} {A : Fin 2 → Fin 2 → ℝ → F →L[ℂ] F}
    {z₁ z₂ f₁ f₂ : ℝ → E} {ρ : ℝ → ℝ}
    (hab : a ≤ b) (ha : a₀ < a - r) (hb : b + r < b₀)
    (hz₁ : LocallyIntegrable z₁ volume) (hz₂ : LocallyIntegrable z₂ volume)
    (hf₁ : LocallyIntegrable f₁ volume) (hf₂ : LocallyIntegrable f₂ volume)
    (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ Icc (-r) r)
    (hw₁ : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a₀ b₀ →
      (∫ t, deriv φ t • z₁ t) = -(∫ t, φ t • f₁ t))
    (hw₂ : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a₀ b₀ →
      (∫ t, deriv φ t • z₂ t) = -(∫ t, φ t • f₂ t))
    (hA : ∀ i j, ContDiff ℝ 1 (A i j))
    (hAs : ∀ i j, tsupport (A i j) ⊆ Ioo a b) :
    let Y (i : Fin 2) (t : ℝ) :=
      (if decide (i = 1) then highSignPlus else highSignMinus) (P (z₁ t)) (P (z₂ t))
    let V (i : Fin 2) (t : ℝ) :=
      (if decide (i = 1) then highSignPlus else highSignMinus) (P (f₁ t)) (P (f₂ t))
    let U (i : Fin 2) (t : ℝ) := ∫ s, ρ (t - s) • Y i s
    let W (i : Fin 2) (t : ℝ) := ∫ s, ρ (t - s) • V i s
    ∀ i j, (∫ t in a..b,
      (inner ℂ (U i t) (deriv (A i j) t (U j t) + A i j t (W j t))).re +
        (inner ℂ (W i t) (A i j t (U j t))).re) = 0 := by
  intro Y V U W
  have hlocal {u : ℝ → E} (hu : LocallyIntegrable u volume) :
      LocallyIntegrable (fun t ↦ P (u t)) volume :=
    locallyIntegrable_iff.mpr fun K hK ↦
      (P.restrictScalars ℝ).integrable_comp (hu.integrableOn_isCompact hK)
  have hY (i : Fin 2) : LocallyIntegrable (Y i) volume := by
    by_cases h : i = 1
    · have he : Y i = (1 / 2 : ℂ) • ((fun t ↦ P (z₁ t)) - Complex.I • (fun t ↦ P (z₂ t))) := by
        funext t
        simp only [Y, h, decide_true, ↓reduceIte, highSignPlus, Pi.smul_apply, Pi.sub_apply]
      rw [he]
      exact ((hlocal hz₁).sub ((hlocal hz₂).smul Complex.I)).smul (1 / 2 : ℂ)
    · have he : Y i = (1 / 2 : ℂ) • ((fun t ↦ P (z₁ t)) + Complex.I • (fun t ↦ P (z₂ t))) := by
        funext t
        simp only [Y, h, decide_false, Bool.false_eq_true, ↓reduceIte,
          highSignMinus, Pi.smul_apply, Pi.add_apply]
      rw [he]
      exact ((hlocal hz₁).add ((hlocal hz₂).smul Complex.I)).smul (1 / 2 : ℂ)
  exact integral_high_separated_mollified_matrix_current (z := Y) (f := V)
    hab ha hb hY hρ hρs
    (fun i ↦ high_separated_projected_sign_of_weak_rows P hz₁ hz₂ hf₁ hf₂
      hw₁ hw₂ (decide (i = 1))) hA hAs

end NLW
