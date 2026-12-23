module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integral lift of the oscillator transfer phase -/

public section

namespace NLW

/-- The real phase starting at π, obtained by integrating the imaginary logarithmic derivative. -/
@[expose] noncomputable def phaseArgument (A : ℝ → ℂ) (u : ℝ) : ℝ :=
  Real.pi + ∫ t in (0 : ℝ)..u, (deriv A t / A t).im

/-- The integral phase starts at π. -/
@[simp] theorem phaseArgument_zero (A : ℝ → ℂ) : phaseArgument A 0 = Real.pi := by
  simp only [phaseArgument, intervalIntegral.integral_same, add_zero]

private theorem continuous_logarithmic_derivative {A : ℝ → ℂ}
    (hA : ContDiff ℝ 1 A) (hnz : ∀ u, A u ≠ 0) :
    Continuous (fun u => deriv A u / A u) :=
  hA.continuous_deriv_one.div hA.continuous hnz

/-- The phase derivative is the imaginary part of the logarithmic derivative of the amplitude. -/
theorem hasDerivAt_phaseArgument {A : ℝ → ℂ}
    (hA : ContDiff ℝ 1 A) (hnz : ∀ u, A u ≠ 0) (u : ℝ) :
    HasDerivAt (phaseArgument A) (deriv A u / A u).im u := by
  have hIm := Complex.continuous_im.comp (continuous_logarithmic_derivative hA hnz)
  exact (intervalIntegral.integral_hasDerivAt_right (hIm.intervalIntegrable 0 u)
    hIm.stronglyMeasurable.stronglyMeasurableAtFilter hIm.continuousAt).const_add Real.pi

/-- The integral phase is continuously differentiable on the real line. -/
theorem contDiff_phaseArgument {A : ℝ → ℂ}
    (hA : ContDiff ℝ 1 A) (hnz : ∀ u, A u ≠ 0) :
    ContDiff ℝ 1 (phaseArgument A) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u => (hasDerivAt_phaseArgument hA hnz u).differentiableAt, ?_⟩
  have hderiv : deriv (phaseArgument A) = fun u => (deriv A u / A u).im :=
    funext fun u => (hasDerivAt_phaseArgument hA hnz u).deriv
  rw [hderiv]
  exact Complex.continuous_im.comp (continuous_logarithmic_derivative hA hnz)

/-- Exponentiating the integral phase gives the unit complex amplitude when the amplitude
starts at minus one. -/
theorem exp_phaseArgument_eq_div_norm {A : ℝ → ℂ}
    (hA : ContDiff ℝ 1 A) (hnz : ∀ u, A u ≠ 0) (h₀ : A 0 = -1) (u : ℝ) :
    Complex.exp ((phaseArgument A u : ℂ) * Complex.I) = A u / (‖A u‖ : ℂ) := by
  let P : ℝ → ℂ := fun x => ∫ t in (0 : ℝ)..x, deriv A t / A t
  have hq := continuous_logarithmic_derivative hA hnz
  have hP (x : ℝ) : HasDerivAt P (deriv A x / A x) x :=
    intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable 0 x)
      hq.stronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt
  have hprod (x : ℝ) : HasDerivAt (fun t => A t * Complex.exp (-P t)) 0 x := by
    have hx := (hA.differentiable (by simp) x).hasDerivAt.mul (hP x).neg.cexp
    convert hx using 1
    field_simp [hnz x]
    ring
  have hconst : A u * Complex.exp (-P u) = -1 := by
    calc
      _ = A 0 * Complex.exp (-P 0) :=
        is_const_of_deriv_eq_zero (fun x => (hprod x).differentiableAt)
          (fun x => (hprod x).deriv) u 0
      _ = -1 := by simp only [P, intervalIntegral.integral_same, neg_zero, Complex.exp_zero,
        mul_one, h₀]
  have hrepr : A u = -Complex.exp (P u) := by
    rw [Complex.exp_neg, ← div_eq_mul_inv] at hconst
    rw [(div_eq_iff (Complex.exp_ne_zero _)).mp hconst, neg_one_mul]
  have him : phaseArgument A u = Real.pi + (P u).im := by
    rw [phaseArgument]
    congr 1
    exact intervalIntegral.intervalIntegral_im (hq.intervalIntegrable 0 u)
  have hphase : Complex.exp ((phaseArgument A u : ℂ) * Complex.I) =
      -Complex.exp (((P u).im : ℂ) * Complex.I) := by
    rw [him, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
  have hnorm : ‖A u‖ = Real.exp (P u).re := by
    rw [hrepr, norm_neg, Complex.norm_exp]
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hnz u)))).2
  rw [hphase, hnorm, Complex.ofReal_exp, hrepr, neg_mul, ← Complex.exp_add, add_comm,
    Complex.re_add_im]

/-- A unit lower bound for the amplitude gives the amplitude derivative norm as a bound
for the absolute phase derivative. -/
theorem abs_deriv_phaseArgument_le {A : ℝ → ℂ}
    (hA : ContDiff ℝ 1 A) (hnz : ∀ u, A u ≠ 0) {u : ℝ} (hu : 1 ≤ ‖A u‖) :
    |deriv (phaseArgument A) u| ≤ ‖deriv A u‖ := by
  rw [(hasDerivAt_phaseArgument hA hnz u).deriv]
  calc
    _ ≤ ‖deriv A u / A u‖ := Complex.abs_im_le_norm _
    _ = ‖deriv A u‖ / ‖A u‖ := norm_div _ _
    _ ≤ ‖deriv A u‖ := div_le_self (norm_nonneg _) hu

/-- The exact derivative of the index function used to choose the oscillator gap centers. -/
theorem hasDerivAt_phase_index {A : ℝ → ℂ}
    (hA : ContDiff ℝ 1 A) (hnz : ∀ u, A u ≠ 0) (η k : ℝ) :
    HasDerivAt (fun t => t + phaseArgument A (t / η) / Real.pi)
      (1 + (deriv A (k / η) / A (k / η)).im / (Real.pi * η)) k := by
  have h := (hasDerivAt_id k).add
    (((hasDerivAt_phaseArgument hA hnz (k / η)).comp k
      ((hasDerivAt_id k).div_const η)).div_const Real.pi)
  change HasDerivAt (fun t => t + phaseArgument A (t / η) / Real.pi)
    (1 + (deriv A (k / η) / A (k / η)).im * (1 / η) / Real.pi) k at h
  simpa only [mul_one_div, div_div, mul_comm η Real.pi] using h

/-- For positive scale the index derivative differs from one by at most C / (π * η)
where the amplitude has norm at least one and derivative norm at most C. -/
theorem abs_deriv_phase_index_sub_one_le {A : ℝ → ℂ}
    (hA : ContDiff ℝ 1 A) (hnz : ∀ u, A u ≠ 0) {C η k : ℝ} (hη : 0 < η)
    (hamp : 1 ≤ ‖A (k / η)‖) (hbound : ‖deriv A (k / η)‖ ≤ C) :
    |deriv (fun t => t + phaseArgument A (t / η) / Real.pi) k - 1| ≤
      C / (Real.pi * η) := by
  rw [(hasDerivAt_phase_index hA hnz η k).deriv, add_sub_cancel_left, abs_div,
    abs_of_pos (mul_pos Real.pi_pos hη)]
  apply div_le_div_of_nonneg_right _ (mul_nonneg Real.pi_pos.le hη.le)
  rw [← (hasDerivAt_phaseArgument hA hnz (k / η)).deriv]
  exact (abs_deriv_phaseArgument_le hA hnz hamp).trans hbound

/-- At scale π * η at least 2 * C, the phase index derivative lies between one half
and three halves wherever the amplitude and its derivative satisfy the stated bounds. -/
theorem deriv_phase_index_bounds {A : ℝ → ℂ}
    (hA : ContDiff ℝ 1 A) (hnz : ∀ u, A u ≠ 0) {C η k : ℝ} (hη : 0 < η)
    (hlarge : 2 * C ≤ Real.pi * η) (hamp : 1 ≤ ‖A (k / η)‖)
    (hbound : ‖deriv A (k / η)‖ ≤ C) :
    let F := fun t => t + phaseArgument A (t / η) / Real.pi
    1 / 2 ≤ deriv F k ∧ deriv F k ≤ 3 / 2 := by
  have herr : C / (Real.pi * η) ≤ 1 / 2 := by
    apply (div_le_iff₀ (mul_pos Real.pi_pos hη)).2
    linarith only [hlarge]
  have h := abs_deriv_phase_index_sub_one_le hA hnz hη hamp hbound
  obtain ⟨hlo, hhi⟩ := abs_le.mp (h.trans herr)
  dsimp only
  constructor <;> linarith only [hlo, hhi]

/-- For sufficiently large scale, all secant slopes of the phase index on the nonnegative
half-line lie between one half and three halves. -/
theorem phase_index_sub_bounds {A : ℝ → ℂ}
    (hA : ContDiff ℝ 1 A) (hnz : ∀ u, A u ≠ 0) {C η x y : ℝ} (hη : 0 < η)
    (hlarge : 2 * C ≤ Real.pi * η) (hamp : ∀ u ≥ 0, 1 ≤ ‖A u‖)
    (hbound : ∀ u ≥ 0, ‖deriv A u‖ ≤ C) (hx : 0 ≤ x) (hxy : x ≤ y) :
    let F := fun t => t + phaseArgument A (t / η) / Real.pi
    (1 / 2) * (y - x) ≤ F y - F x ∧ F y - F x ≤ (3 / 2) * (y - x) := by
  let F := fun t => t + phaseArgument A (t / η) / Real.pi
  change (1 / 2) * (y - x) ≤ F y - F x ∧ F y - F x ≤ (3 / 2) * (y - x)
  have hF : Differentiable ℝ F :=
    fun k => (hasDerivAt_phase_index hA hnz η k).differentiableAt
  have hslopes (k : ℝ) (hk : k ∈ interior (Set.Ici (0 : ℝ))) :
      1 / 2 ≤ deriv F k ∧ deriv F k ≤ 3 / 2 :=
    have hku := div_nonneg (interior_subset hk : 0 ≤ k) hη.le
    deriv_phase_index_bounds hA hnz hη hlarge (hamp _ hku) (hbound _ hku)
  have hy : 0 ≤ y := hx.trans hxy
  have hconvex : Convex ℝ (Set.Ici (0 : ℝ)) := convex_Ici 0
  exact ⟨hconvex.mul_sub_le_image_sub_of_le_deriv hF.continuous.continuousOn
      hF.differentiableOn (fun k hk => (hslopes k hk).1) x hx y hy hxy,
    hconvex.image_sub_le_mul_sub_of_deriv_le hF.continuous.continuousOn
      hF.differentiableOn (fun k hk => (hslopes k hk).2) x hx y hy hxy⟩

end NLW
