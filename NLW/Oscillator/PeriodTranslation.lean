module

public import NLW.Oscillator.HillEnergy
public import NLW.Oscillator.PeriodicForm

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Hill transfers and periodic forms in the centered time coordinate

Translation identifies elapsed-time evolution with evolution in actual time.
-/

public section

open Set WithLp
open scoped ContDiff Matrix Matrix.Norms.Elementwise

namespace NLW

variable {V : ℝ → ℝ} {k σ h θ : ℝ}

/-- The phase transfer for a translated potential advances between the
corresponding translated endpoints of the original evolution. -/
theorem hill_fundamental_matrix_translate (hV : Continuous V) (a c d : ℝ) :
    hillFundamentalMatrix k (hV.comp (continuous_id.add (continuous_const (y := a)))) c d =
      hillFundamentalMatrix k hV (c + a) (d + a) := by
  let hW : Continuous (fun t => V (t + a)) := hV.comp (continuous_id.add continuous_const)
  change hillFundamentalMatrix k hW c d = _
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  let p : ℝ × ℝ := (v 0, v 1)
  have hv : ![p.1, p.2] = v := by
    funext i
    fin_cases i <;> rfl
  rw [← hv, hill_fundamental_matrix_mulVec, hill_fundamental_matrix_mulVec]
  have hd (t : ℝ) :
      HasDerivAt (fun s => hillSolution k hV (c + a) p (s + a))
        (hillGenerator k (V (t + a)) (hillSolution k hV (c + a) p (t + a))) t := by
    simpa only [Function.comp_def, one_smul] using
      (hasDerivAt_hillSolution (u := k) (a := c + a) hV p (t + a)).scomp t
        ((hasDerivAt_id' t).add_const a)
  have heq := eq_hill_solution (a := c) hW hd
  rw [hill_solution_initial] at heq
  rw [show hillSolution k hV (c + a) p (d + a) = hillSolution k hW c p d
    from congrFun heq d]

/-- Normalizing the velocity commutes with translation of the time origin. -/
theorem normalized_hill_transfer_translate (hV : Continuous V) (a c d : ℝ) :
    normalizedHillTransfer k (hV.comp (continuous_id.add (continuous_const (y := a)))) c d =
      normalizedHillTransfer k hV (c + a) (d + a) := by
  simp only [normalizedHillTransfer, hill_fundamental_matrix_translate (k := k) hV a c d]

/-- Elapsed times zero and π correspond to actual times −π/2 and π/2. -/
theorem normalized_hill_transfer_centered_period (hV : Continuous V) :
    normalizedHillTransfer k
        (hV.comp (continuous_id.add (continuous_const (y := -(Real.pi / 2))))) 0 Real.pi =
      normalizedHillTransfer k hV (-(Real.pi / 2)) (Real.pi / 2) := by
  simpa only [zero_add, show Real.pi + -(Real.pi / 2) = Real.pi / 2 by ring] using
    normalized_hill_transfer_translate (k := k) hV (-(Real.pi / 2)) 0 Real.pi

private theorem normalized_hill_transfer_centered_apply (hV : Continuous V) (θ : ℝ) :
    normalizedHillTransfer k
        (hV.comp (continuous_id.add (continuous_const (y := -(Real.pi / 2)))))
        0 (θ + Real.pi / 2) =
      normalizedHillTransfer k hV (-(Real.pi / 2)) θ := by
  simpa only [zero_add, add_neg_cancel_right] using
    normalized_hill_transfer_translate (k := k) hV (-(Real.pi / 2)) 0 (θ + Real.pi / 2)

/-- The periodic gap form in actual Hill time, with initial time −π/2. -/
@[expose] noncomputable def centeredPeriodicHillForm (k σ h : ℝ) (hV : Continuous V)
    (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  periodicHillForm k σ h
    (hV.comp (continuous_id.add (continuous_const (y := -(Real.pi / 2)))))
    (θ + Real.pi / 2)

/-- The centered form has period π. -/
theorem periodic_centeredPeriodicHillForm (k σ h : ℝ) (hV : Continuous V) :
    Function.Periodic (centeredPeriodicHillForm k σ h hV) Real.pi :=
  (periodic_periodicHillForm k σ h _).add_const (Real.pi / 2)

/-- The centered form is symmetric at each actual time. -/
theorem isSymm_centeredPeriodicHillForm (k σ h : ℝ) (hV : Continuous V) (θ : ℝ) :
    (centeredPeriodicHillForm k σ h hV θ).IsSymm :=
  isSymm_periodicHillForm k σ h _ _

/-- The centered form is continuously differentiable for a continuous periodic potential. -/
theorem contDiff_centeredPeriodicHillForm (hV : Continuous V) (hk : k ≠ 0)
    (hper : Function.Periodic V Real.pi) : ContDiff ℝ 1 (centeredPeriodicHillForm k σ h hV) :=
  (contDiff_periodicHillForm _ hk (hper.add_const (-(Real.pi / 2)))).comp
    (contDiff_id.add contDiff_const)

private theorem centered_mem_elapsed_period
    (hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) : θ + Real.pi / 2 ∈ Icc 0 Real.pi :=
  ⟨by linarith only [hθ.1], by linarith only [hθ.2]⟩

/-- On the centered closed period, the form is the pullback by the inverse
transfer from the left endpoint, using the actual monodromy. -/
theorem centered_periodic_hill_form_eq (hV : Continuous V) (hk : k ≠ 0)
    (hper : Function.Periodic V Real.pi) (hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    centeredPeriodicHillForm k σ h hV θ =
      gapPullback (normalizedHillTransfer k hV (-(Real.pi / 2)) θ)⁻¹
        (gapMatrix σ h (normalizedHillTransfer k hV (-(Real.pi / 2)) (Real.pi / 2))
          (θ + Real.pi / 2)) := by
  let hW : Continuous (fun t => V (t + -(Real.pi / 2))) :=
    hV.comp (continuous_id.add continuous_const)
  have heq := (periodic_hill_form_eventuallyEq (σ := σ) (h := h) hW hk
    (hper.add_const (-(Real.pi / 2))) (centered_mem_elapsed_period hθ)).eq_of_nhds
  change centeredPeriodicHillForm k σ h hV θ = _ at heq
  simpa only [hillGapPullback, normalized_hill_transfer_centered_apply hV,
    normalized_hill_transfer_centered_period hV] using heq

/-- In actual time, the covariant derivative is the inverse-transfer pullback
of the derivative of the interpolated gap matrix. -/
theorem deriv_centered_periodic_hill_form_add (hV : Continuous V) (hk : k ≠ 0)
    (hper : Function.Periodic V Real.pi) (hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    deriv (centeredPeriodicHillForm k σ h hV) θ +
        (scaledHillGenerator k (V θ))ᵀ * centeredPeriodicHillForm k σ h hV θ +
        centeredPeriodicHillForm k σ h hV θ * scaledHillGenerator k (V θ) =
      gapPullback (normalizedHillTransfer k hV (-(Real.pi / 2)) θ)⁻¹
        (deriv (gapMatrix σ h (normalizedHillTransfer k hV (-(Real.pi / 2)) (Real.pi / 2)))
          (θ + Real.pi / 2)) := by
  let hW : Continuous (fun t => V (t + -(Real.pi / 2))) :=
    hV.comp (continuous_id.add continuous_const)
  have hWper := hper.add_const (-(Real.pi / 2))
  have hd := ((contDiff_periodicHillForm (σ := σ) (h := h) hW hk hWper).differentiable
    (by simp) (θ + Real.pi / 2)).hasDerivAt.scomp θ
      ((hasDerivAt_id' θ).add_const (Real.pi / 2))
  have hderiv : deriv (centeredPeriodicHillForm k σ h hV) θ =
      deriv (periodicHillForm k σ h hW) (θ + Real.pi / 2) := by
    have heq := hd.deriv
    rw [one_smul] at heq
    exact heq
  rw [hderiv]
  simpa only [centeredPeriodicHillForm, add_neg_cancel_right,
    normalized_hill_transfer_centered_apply hV, normalized_hill_transfer_centered_period hV] using
    deriv_periodic_hill_form_add (σ := σ) (h := h) hW hk hWper (centered_mem_elapsed_period hθ)

/-- The three quadratic bounds of the gap certificate give the actual-time
covariant derivative bound in inverse-transfer coordinates. -/
theorem deriv_centered_periodic_hill_form_quadratic_lower_bound
    (hV : Continuous V) (hk : k ≠ 0) (hper : Function.Periodic V Real.pi) (hh : 0 < h)
    (hgap : let M := normalizedHillTransfer k hV (-(Real.pi / 2)) (Real.pi / 2)
      ∀ y : Fin 2 → ℝ,
        h / 2 * (y 0 ^ 2 + y 1 ^ 2) ≤ y ⬝ᵥ (gapForm σ M *ᵥ y) ∧
        (y 0 ^ 2 + y 1 ^ 2) / 4 ≤ (M *ᵥ y) 0 ^ 2 + (M *ᵥ y) 1 ^ 2 ∧
        (M *ᵥ y) 0 ^ 2 + (M *ᵥ y) 1 ^ 2 ≤ 4 * (y 0 ^ 2 + y 1 ^ 2))
    (hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) (x : Fin 2 → ℝ) :
    let S := centeredPeriodicHillForm k σ h hV
    let A := scaledHillGenerator k (V θ)
    h / 160 * ‖toLp 2 ((normalizedHillTransfer k hV (-(Real.pi / 2)) θ)⁻¹ *ᵥ x)‖ ^ 2 ≤
      x ⬝ᵥ ((deriv S θ + Aᵀ * S θ + S θ * A) *ᵥ x) := by
  dsimp only
  rw [deriv_centered_periodic_hill_form_add hV hk hper hθ, gap_pullback_quadratic,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  obtain ⟨hinc, hlo, hhi⟩ := hgap ((normalizedHillTransfer k hV (-(Real.pi / 2)) θ)⁻¹ *ᵥ x)
  exact deriv_gap_matrix_quadratic_lower_bound hh (centered_mem_elapsed_period hθ).1
    (centered_mem_elapsed_period hθ).2 _ hinc hlo hhi

private theorem normalized_hill_transfer_eq_scaled (hV : Continuous V) (hk : k ≠ 0) (a b : ℝ) :
    normalizedHillTransfer k hV a b = hillScaledFundamentalMatrix k hV a b := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  let p : ℝ × ℝ := (v 0, v 1)
  have hv : ![p.1, p.2] = v := by
    funext i
    fin_cases i <;> rfl
  rw [← hv, normalized_hill_transfer_mulVec, hill_scaled_fundamental_matrix_mulVec hV hk]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Above a positive frequency cutoff, the centered covariant derivative has
a Euclidean lower bound uniform in frequency, given explicitly by the potential
supremum on the centered period. -/
theorem deriv_centered_periodic_hill_form_euclidean_lower_bound
    (hV : Continuous V) {κ : ℝ} (hκ : 0 < κ) (hk : κ ≤ k)
    (hper : Function.Periodic V Real.pi) (hh : 0 < h)
    (hgap : let M := normalizedHillTransfer k hV (-(Real.pi / 2)) (Real.pi / 2)
      ∀ y : Fin 2 → ℝ,
        h / 2 * (y 0 ^ 2 + y 1 ^ 2) ≤ y ⬝ᵥ (gapForm σ M *ᵥ y) ∧
        (y 0 ^ 2 + y 1 ^ 2) / 4 ≤ (M *ᵥ y) 0 ^ 2 + (M *ᵥ y) 1 ^ 2 ∧
        (M *ᵥ y) 0 ^ 2 + (M *ᵥ y) 1 ^ 2 ≤ 4 * (y 0 ^ 2 + y 1 ^ 2))
    (hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) (x : Fin 2 → ℝ) :
    let S := centeredPeriodicHillForm k σ h hV
    let A := scaledHillGenerator k (V θ)
    h / 160 / Real.exp (2 * (hillPotentialSup V (-(Real.pi / 2)) (Real.pi / 2) / κ * Real.pi)) *
        ‖toLp 2 x‖ ^ 2 ≤
      x ⬝ᵥ ((deriv S θ + Aᵀ * S θ + S θ * A) *ᵥ x) := by
  let T := normalizedHillTransfer k hV (-(Real.pi / 2)) θ
  let y := T⁻¹ *ᵥ x
  let E := Real.exp (2 * (hillPotentialSup V (-(Real.pi / 2)) (Real.pi / 2) / κ * Real.pi))
  have hk₀ := (hκ.trans_le hk).ne'
  have ha : -(Real.pi / 2) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨le_rfl, by linarith only [Real.pi_pos]⟩
  have hTy : T *ᵥ y = x := by
    have hunit : IsUnit T.det := by
      change IsUnit (normalizedHillTransfer k hV (-(Real.pi / 2)) θ).det
      rw [det_normalized_hill_transfer hV hk₀]
      exact isUnit_one
    rw [show y = T⁻¹ *ᵥ x from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
      Matrix.one_mulVec]
  have hforward : ‖toLp 2 x‖ ^ 2 ≤ E * ‖toLp 2 y‖ ^ 2 := by
    have hbound := hill_scaled_fundamental_matrix_norm_sq_le hV hκ hk ha hθ y
    rw [← normalized_hill_transfer_eq_scaled hV hk₀,
      show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring] at hbound
    change ‖toLp 2 (T *ᵥ y)‖ ^ 2 ≤ E * ‖toLp 2 y‖ ^ 2 at hbound
    rw [hTy] at hbound
    exact hbound
  have hE : 0 < E := Real.exp_pos _
  dsimp only
  calc
    h / 160 / E * ‖toLp 2 x‖ ^ 2 = h / 160 * (‖toLp 2 x‖ ^ 2 / E) := by ring
    _ ≤ h / 160 * ‖toLp 2 y‖ ^ 2 :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hE).mpr (by simpa only [mul_comm] using hforward))
        (div_nonneg hh.le (by norm_num))
    _ ≤ _ := deriv_centered_periodic_hill_form_quadratic_lower_bound hV hk₀ hper hh hgap hθ x

end NLW
