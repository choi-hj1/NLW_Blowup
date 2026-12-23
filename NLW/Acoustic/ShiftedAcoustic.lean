module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Ring

/-! # Exponential shifts of acoustic graph variations

The time coordinate is taken on a lift. The shifted coefficients use only the
constant rates of the differentiation fields on that coordinate, so their
definition also applies to derivatives on the torus. Coefficients multiply
ordered derivatives in nondivergence form.
-/

public section

open scoped BigOperators Topology
open ContinuousLinearMap Filter Finset

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differentiate a scalar function along a chart vector field. -/
@[expose] noncomputable def acousticFieldDeriv (v : E → E) (f : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ f x (v x)

private theorem differentiableAt_acousticFieldDeriv {v : E → E} {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hv : DifferentiableAt ℝ v x) :
    DifferentiableAt ℝ (acousticFieldDeriv v f) x :=
  (hf.fderiv_right_succ (n := 1)).differentiableAt_one.clm_apply hv

private theorem acousticFieldDeriv_exp_mul (a : E →L[ℝ] ℝ) (γ : ℝ)
    (v : E → E) {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) :
    acousticFieldDeriv v (fun y => Real.exp (-γ * a y) * f y) x =
      Real.exp (-γ * a x) * (acousticFieldDeriv v f x - γ * a (v x) * f x) := by
  change fderiv ℝ ((fun y => Real.exp (-γ * a y)) * f) x (v x) = _
  rw [(((a.hasFDerivAt (x := x)).const_mul (-γ)).exp.mul hf.hasFDerivAt).fderiv]
  simp only [acousticFieldDeriv, add_apply, smul_apply, smul_eq_mul]
  ring

private theorem exp_mul_exp_neg_mul (γ t : ℝ) :
    Real.exp (γ * t) * Real.exp (-γ * t) = 1 := by
  rw [← Real.exp_add, show γ * t + -γ * t = 0 by ring, Real.exp_zero]

/-- Conjugation subtracts the shift times the clock rate from one field derivative. -/
theorem exp_mul_acousticFieldDeriv_exp_mul (a : E →L[ℝ] ℝ) (γ : ℝ)
    (v : E → E) {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) :
    Real.exp (γ * a x) * acousticFieldDeriv v (fun y => Real.exp (-γ * a y) * f y) x =
      acousticFieldDeriv v f x - γ * a (v x) * f x := by
  rw [acousticFieldDeriv_exp_mul a γ v hf, ← mul_assoc, exp_mul_exp_neg_mul, one_mul]

/-- Conjugation of an ordered pair of field derivatives with constant clock rates.
The inner field's clock rate need only be constant in a neighborhood of the point. -/
theorem exp_mul_acousticFieldDeriv₂_exp_mul (a : E →L[ℝ] ℝ) (γ : ℝ)
    (v w : E → E) {r : ℝ} {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hw : DifferentiableAt ℝ w x) (hr : ∀ᶠ y in 𝓝 x, a (w y) = r) :
    Real.exp (γ * a x) *
        acousticFieldDeriv v (acousticFieldDeriv w (fun y => Real.exp (-γ * a y) * f y)) x =
      acousticFieldDeriv v (acousticFieldDeriv w f) x -
        γ * (r * acousticFieldDeriv v f x + a (v x) * acousticFieldDeriv w f x) +
        γ ^ 2 * a (v x) * r * f x := by
  have heq : acousticFieldDeriv w (fun y => Real.exp (-γ * a y) * f y) =ᶠ[𝓝 x]
      fun y => Real.exp (-γ * a y) * (acousticFieldDeriv w f y - γ * r * f y) := by
    filter_upwards [hf.eventually (by simp), hr] with y hy hyr
    rw [acousticFieldDeriv_exp_mul a γ w (hy.differentiableAt (by decide)), hyr]
  have hdf := hf.differentiableAt (by decide)
  have hdw := differentiableAt_acousticFieldDeriv hf hw
  have hdiff : DifferentiableAt ℝ (fun y => acousticFieldDeriv w f y - γ * r * f y) x :=
    hdw.sub (hdf.const_mul (γ * r))
  have hsub : acousticFieldDeriv v (fun y => acousticFieldDeriv w f y - γ * r * f y) x =
      acousticFieldDeriv v (acousticFieldDeriv w f) x -
        γ * r * acousticFieldDeriv v f x := by
    change fderiv ℝ (acousticFieldDeriv w f - (fun y => γ * r * f y)) x (v x) = _
    rw [(hdw.hasFDerivAt.sub (hdf.hasFDerivAt.const_mul (γ * r))).fderiv]
    rfl
  have houter : acousticFieldDeriv v
        (acousticFieldDeriv w (fun y => Real.exp (-γ * a y) * f y)) x =
      acousticFieldDeriv v
        (fun y => Real.exp (-γ * a y) * (acousticFieldDeriv w f y - γ * r * f y)) x :=
    DFunLike.congr_fun (heq.fderiv_eq (𝕜 := ℝ)) (v x)
  rw [houter, exp_mul_acousticFieldDeriv_exp_mul a γ v hdiff, hsub]
  ring

/-- Coefficients of a scalar second-order linear variation in an ordered frame.
The principal coefficients need not be symmetric. -/
structure AcousticVariationCoefficients (ι E : Type*) where
  /-- Coefficient of the (i)-th differentiation applied after the (j)-th. -/
  principal : E → ι → ι → ℝ
  /-- Coefficient of one differentiation. -/
  first : E → ι → ℝ
  /-- Coefficient of multiplication. -/
  zeroth : E → ℝ

namespace AcousticVariationCoefficients

variable {ι : Type*} [Fintype ι]

/-- Apply the graph variation represented by these coefficients. -/
@[expose] noncomputable def eval (L : AcousticVariationCoefficients ι E)
    (v : ι → E → E) (f : E → ℝ) (x : E) : ℝ :=
  (∑ i, ∑ j, L.principal x i j * acousticFieldDeriv (v i) (acousticFieldDeriv (v j) f) x) +
    (∑ i, L.first x i * acousticFieldDeriv (v i) f x) + L.zeroth x * f x

/-- First-order contraction with the clock rates, from both positions in each ordered pair. -/
@[expose] noncomputable def firstClock (L : AcousticVariationCoefficients ι E)
    (r : ι → ℝ) (x : E) (i : ι) : ℝ :=
  ∑ j, (L.principal x i j + L.principal x j i) * r j

/-- Linear zeroth-order contraction with the clock rates. -/
@[expose] noncomputable def zerothClock (L : AcousticVariationCoefficients ι E)
    (r : ι → ℝ) (x : E) : ℝ :=
  ∑ i, L.first x i * r i

/-- Quadratic zeroth-order contraction with the clock rates. -/
@[expose] noncomputable def quadraticClock (L : AcousticVariationCoefficients ι E)
    (r : ι → ℝ) (x : E) : ℝ :=
  ∑ i, ∑ j, L.principal x i j * r i * r j

/-- The explicit coefficient shift for the replacement of a field by the field minus
`γ` times its clock rate. -/
@[expose] noncomputable def shift (L : AcousticVariationCoefficients ι E)
    (r : ι → ℝ) (γ : ℝ) : AcousticVariationCoefficients ι E where
  principal := L.principal
  first := fun x i => L.first x i - γ * L.firstClock r x i
  zeroth := fun x => L.zeroth x - γ * L.zerothClock r x + γ ^ 2 * L.quadraticClock r x

/-- Exponential conjugation gives the stated coefficient shift, with every
mixed and pure temporal derivative included in the ordered double sum. -/
theorem eval_shift_eq_conjugation (L : AcousticVariationCoefficients ι E)
    (a : E →L[ℝ] ℝ) (γ : ℝ) (v : ι → E → E) (r : ι → ℝ)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hv : ∀ i, DifferentiableAt ℝ (v i) x)
    (hr : ∀ i, ∀ᶠ y in 𝓝 x, a (v i y) = r i) :
    (L.shift r γ).eval v f x =
      Real.exp (γ * a x) * L.eval v (fun y => Real.exp (-γ * a y) * f y) x := by
  let d (i : ι) := acousticFieldDeriv (v i) f x
  let dd (i j : ι) := acousticFieldDeriv (v i) (acousticFieldDeriv (v j) f) x
  have houter (i : ι) : a (v i x) = r i := mem_of_mem_nhds (hr i)
  have h₁ (i : ι) := exp_mul_acousticFieldDeriv_exp_mul a γ (v i)
    (hf.differentiableAt (by decide))
  have h₂ (i j : ι) := exp_mul_acousticFieldDeriv₂_exp_mul a γ (v i) (v j) hf (hv j) (hr j)
  have hzero : Real.exp (γ * a x) * (Real.exp (-γ * a x) * f x) = f x := by
    rw [← mul_assoc, exp_mul_exp_neg_mul, one_mul]
  have hprincipal : Real.exp (γ * a x) *
      (∑ i, ∑ j, L.principal x i j *
        acousticFieldDeriv (v i) (acousticFieldDeriv (v j)
          (fun y => Real.exp (-γ * a y) * f y)) x) =
      ∑ i, ∑ j, L.principal x i j *
        (dd i j - γ * (r j * d i + r i * d j) + γ ^ 2 * r i * r j * f x) := by
    simp only [mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [mul_left_comm, h₂ i j, houter i]
  have hfirst : Real.exp (γ * a x) *
      (∑ i, L.first x i * acousticFieldDeriv (v i) (fun y => Real.exp (-γ * a y) * f y) x) =
      ∑ i, L.first x i * (d i - γ * r i * f x) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_left_comm, h₁ i, houter i]
  have hcombine :
      (∑ i, ∑ j, L.principal x i j * (r j * d i + r i * d j)) =
        ∑ i, L.firstClock r x i * d i := by
    simp only [firstClock, mul_add, add_mul, sum_add_distrib, sum_mul]
    congr 1
    · apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    · rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
  have hs₂ (i j : ι) : L.principal x i j *
        (dd i j - γ * (r j * d i + r i * d j) + γ ^ 2 * r i * r j * f x) =
      L.principal x i j * dd i j -
        γ * (L.principal x i j * (r j * d i + r i * d j)) +
        γ ^ 2 * (L.principal x i j * r i * r j) * f x := by ring
  have hs₁ (i : ι) : L.first x i * (d i - γ * r i * f x) =
      L.first x i * d i - γ * (L.first x i * r i) * f x := by ring
  simp only [eval, shift]
  rw [mul_add, mul_add, hprincipal, hfirst, mul_left_comm (Real.exp (γ * a x)) (L.zeroth x), hzero]
  simp_rw [hs₂, hs₁]
  simp only [sub_mul, add_mul, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
  rw [hcombine]
  unfold zerothClock quadraticClock
  dsimp only [d, dd]
  have hclock :
      (∑ i, γ * L.firstClock r x i * acousticFieldDeriv (v i) f x) =
        γ * (∑ i, L.firstClock r x i * acousticFieldDeriv (v i) f x) := by
    rw [mul_sum]
    exact sum_congr rfl (fun i _ => mul_assoc _ _ _)
  rw [hclock]
  ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Conjugation leaves the principal coefficients fixed. -/
@[simp] theorem shift_principal (L : AcousticVariationCoefficients ι E)
    (r : ι → ℝ) (γ : ℝ) : (L.shift r γ).principal = L.principal := rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The first-order coefficient change is linear in the absolute shift. -/
theorem abs_shift_first_sub (L : AcousticVariationCoefficients ι E)
    (r : ι → ℝ) (γ : ℝ) (x : E) (i : ι) :
    |(L.shift r γ).first x i - L.first x i| = |γ| * |L.firstClock r x i| := by
  rw [show (L.shift r γ).first x i - L.first x i = -(γ * L.firstClock r x i) by
    unfold shift
    ring, abs_neg, abs_mul]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The zeroth-order coefficient change has separate linear and quadratic bounds. -/
theorem abs_shift_zeroth_sub_le (L : AcousticVariationCoefficients ι E)
    (r : ι → ℝ) (γ : ℝ) (x : E) :
    |(L.shift r γ).zeroth x - L.zeroth x| ≤
      |γ| * |L.zerothClock r x| + |γ| ^ 2 * |L.quadraticClock r x| := by
  rw [show (L.shift r γ).zeroth x - L.zeroth x =
    -(γ * L.zerothClock r x) + γ ^ 2 * L.quadraticClock r x by
    unfold shift
    ring]
  calc
    _ ≤ |-(γ * L.zerothClock r x)| + |γ ^ 2 * L.quadraticClock r x| := abs_add_le _ _
    _ = _ := by rw [abs_neg, abs_mul, abs_mul, abs_pow]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- In a time-space frame the mixed coefficients enter in both orders.
The pure time coefficient supplies the quadratic shift. -/
theorem shift_time_coefficients [DecidableEq ι] (L : AcousticVariationCoefficients ι E)
    (t : ι) (γ : ℝ) (x : E) :
    let S := L.shift (fun i => if i = t then 1 else 0) γ
    (∀ i, S.first x i = L.first x i - γ * (L.principal x i t + L.principal x t i)) ∧
      S.zeroth x = L.zeroth x - γ * L.first x t + γ ^ 2 * L.principal x t t := by
  simp [shift, firstClock, zerothClock, quadraticClock, mul_ite]

/-- The difference of the operators is exactly the action of the first- and
zeroth-order coefficient differences on the first jet. -/
theorem eval_shift_sub (L : AcousticVariationCoefficients ι E)
    (r : ι → ℝ) (γ : ℝ) (v : ι → E → E) (f : E → ℝ) (x : E) :
    (L.shift r γ).eval v f x - L.eval v f x =
      (∑ i, ((L.shift r γ).first x i - L.first x i) * acousticFieldDeriv (v i) f x) +
        ((L.shift r γ).zeroth x - L.zeroth x) * f x := by
  simp only [eval, shift_principal, sub_mul, sum_sub_distrib]
  ring

/-- The operator difference acts on the first jet only. With its components
bounded by `M`, the estimate is uniform wherever the displayed coefficient
contractions have uniform bounds. -/
theorem abs_eval_shift_sub_le (L : AcousticVariationCoefficients ι E)
    (r : ι → ℝ) (γ : ℝ) (v : ι → E → E) (f : E → ℝ) (x : E)
    {M : ℝ} (hf : |f x| ≤ M) (hd : ∀ i, |acousticFieldDeriv (v i) f x| ≤ M) :
    |(L.shift r γ).eval v f x - L.eval v f x| ≤
      ((|γ| + |γ| ^ 2) *
        ((∑ i, |L.firstClock r x i|) + |L.zerothClock r x| + |L.quadraticClock r x|)) * M := by
  let S := L.shift r γ
  rw [L.eval_shift_sub]
  calc
    _ ≤ |∑ i, (S.first x i - L.first x i) * acousticFieldDeriv (v i) f x| +
        |(S.zeroth x - L.zeroth x) * f x| := abs_add_le _ _
    _ ≤ (∑ i, (|γ| * |L.firstClock r x i|) * M) +
        (|γ| * |L.zerothClock r x| + |γ| ^ 2 * |L.quadraticClock r x|) * M := by
      apply add_le_add
      · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
        rw [abs_mul, L.abs_shift_first_sub]
        exact mul_le_mul_of_nonneg_left (hd i) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      · rw [abs_mul]
        exact mul_le_mul (L.abs_shift_zeroth_sub_le r γ x) hf (abs_nonneg _)
          (add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (mul_nonneg (sq_nonneg _) (abs_nonneg _)))
    _ ≤ _ := by
      rw [← sum_mul, ← mul_sum, ← add_mul]
      apply mul_le_mul_of_nonneg_right _ ((abs_nonneg _).trans hf)
      have hlinear : |γ| ≤ |γ| + |γ| ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      have hquadratic : |γ| ^ 2 ≤ |γ| + |γ| ^ 2 := le_add_of_nonneg_left (abs_nonneg _)
      rw [mul_add, mul_add, add_assoc]
      exact add_le_add
        (mul_le_mul_of_nonneg_right hlinear (sum_nonneg fun i _ => abs_nonneg _))
        (add_le_add (mul_le_mul_of_nonneg_right hlinear (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hquadratic (abs_nonneg _)))

private theorem acousticFieldDeriv_const_mul (v : E → E) (f : E → ℝ) (c : ℝ) :
    acousticFieldDeriv v (fun y => c * f y) = fun x => c * acousticFieldDeriv v f x := by
  have h := fderiv_const_smul_field (𝕜 := ℝ) (f := f) c
  change fderiv ℝ (fun y => c * f y) = c • fderiv ℝ f at h
  funext x
  simp only [acousticFieldDeriv, h, Pi.smul_apply, smul_apply, smul_eq_mul]

/-- Constant factors in the variation factor out of the differential operator. -/
theorem eval_const_mul (L : AcousticVariationCoefficients ι E)
    (v : ι → E → E) (f : E → ℝ) (c : ℝ) (x : E) :
    L.eval v (fun y => c * f y) x = c * L.eval v f x := by
  simp only [eval, acousticFieldDeriv_const_mul, mul_left_comm c, mul_add, mul_sum]

/-- For `H(τ) = h exp(-δ τ)`, the weight `H^n` gives the shift `γ = nδ`. For the slow time direction
the clock rate is one, giving the `∂_τ - nδ` in `NLW.trialShiftedTime` from
`NLW.Scalar.TrialCoefficients`. The phase correction of degree `n - 1` in the degree-`n` scalar
residual therefore uses `γ = (n - 1)δ`. -/
theorem eval_trial_power (L : AcousticVariationCoefficients ι E)
    (a : E →L[ℝ] ℝ) (h δ : ℝ) (n : ℕ) (v : ι → E → E) (r : ι → ℝ)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hv : ∀ i, DifferentiableAt ℝ (v i) x)
    (hr : ∀ i, ∀ᶠ y in 𝓝 x, a (v i y) = r i) :
    L.eval v (fun y => (h * Real.exp (-δ * a y)) ^ n * f y) x =
      (h * Real.exp (-δ * a x)) ^ n * (L.shift r ((n : ℝ) * δ)).eval v f x := by
  let γ : ℝ := (n : ℝ) * δ
  have hp (y : E) : (h * Real.exp (-δ * a y)) ^ n = h ^ n * Real.exp (-γ * a y) := by
    rw [mul_pow, ← Real.exp_natCast_mul, show (n : ℝ) * (-δ * a y) = -γ * a y by
      dsimp [γ]
      ring]
  simp_rw [hp, mul_assoc]
  rw [L.eval_const_mul, L.eval_shift_eq_conjugation a γ v r hf hv hr, ← mul_assoc (Real.exp (-γ * a x)),
    mul_comm (Real.exp (-γ * a x)) (Real.exp (γ * a x)), exp_mul_exp_neg_mul, one_mul]

end AcousticVariationCoefficients
end NLW

end
