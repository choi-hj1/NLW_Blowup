module

public import NLW.Oscillator.RealTransfer
public import NLW.Oscillator.TransferBasis

import NLW.Oscillator.ZeroTransfer
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Transfer from real oscillator solutions

The Wronskian fixes the determinant and determines the evolution of arbitrary
initial data in a normalized basis. Time reversal then identifies the inverse
transfer for an even potential. The real calculation includes zero frequency.
-/

public section

open Set
open scoped Matrix

namespace NLW

/-- Position and velocity solve the scalar Hill equation with coefficient `q` on `s`. -/
structure IsHillSolutionOn (q : ℝ → ℝ) (s : Set ℝ) (X V : ℝ → ℝ) : Prop where
  hasDeriv_position : ∀ t ∈ s, HasDerivAt X (V t) t
  hasDeriv_velocity : ∀ t ∈ s, HasDerivAt V (-(q t * X t)) t

/-- The two solutions' regular free coefficients at time `t`, arranged as columns. -/
@[expose] noncomputable def realSolutionTransfer (u t : ℝ) (X V Y Z : ℝ → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let x := realTransferCoords u t (X t, V t)
  let y := realTransferCoords u t (Y t, Z t)
  !![x.1, y.1; x.2, y.2]

/-- The regular free change of coordinates preserves the alternating form on phase data. -/
theorem real_transfer_coords_wronskian (u t : ℝ) (x y : ℝ × ℝ) :
    (realTransferCoords u t x).1 * (realTransferCoords u t y).2 -
      (realTransferCoords u t x).2 * (realTransferCoords u t y).1 =
      x.1 * y.2 - x.2 * y.1 := by
  calc
    _ = (regularCos u t ^ 2 + u ^ 2 * regularSin u t ^ 2) * (x.1 * y.2 - x.2 * y.1) := by
      dsimp only [realTransferCoords]
      ring
    _ = _ := by rw [regular_free_basis_det, one_mul]

/-- The determinant of the column matrix equals the phase-space Wronskian. -/
theorem det_real_solution_transfer_eq_wronskian (u t : ℝ) (X V Y Z : ℝ → ℝ) :
    (realSolutionTransfer u t X V Y Z).det = X t * Z t - V t * Y t := by
  rw [realSolutionTransfer, Matrix.det_fin_two_of]
  simpa only [mul_comm (realTransferCoords u t (Y t, Z t)).1] using
    real_transfer_coords_wronskian u t (X t, V t) (Y t, Z t)

variable {q W X V Y Z F G : ℝ → ℝ} {a b u T : ℝ}

/-- A twice differentiable scalar solution gives a position–velocity solution. -/
theorem IsHillSolutionOn.of_deriv {s : Set ℝ}
    (hX : ∀ t ∈ s, DifferentiableAt ℝ X t)
    (hV : ∀ t ∈ s, DifferentiableAt ℝ (deriv X) t)
    (hODE : ∀ t ∈ s, deriv (deriv X) t + q t * X t = 0) :
    IsHillSolutionOn q s X (deriv X) :=
  ⟨fun t ht => (hX t ht).hasDerivAt, fun t ht =>
    (hV t ht).hasDerivAt.congr_deriv (eq_neg_of_add_eq_zero_left (hODE t ht))⟩

/-- The Wronskian agrees at both endpoints, including for a singleton interval. -/
theorem IsHillSolutionOn.wronskian_eq (hx : IsHillSolutionOn q (Icc a b) X V)
    (hy : IsHillSolutionOn q (Icc a b) Y Z) (hab : a ≤ b) :
    X b * Z b - V b * Y b = X a * Z a - V a * Y a := by
  rcases hab.eq_or_lt with rfl | hab
  · rfl
  · exact wronskian_eq_of_hasDerivAt_on_Icc hab hx.hasDeriv_position hx.hasDeriv_velocity
      hy.hasDeriv_position hy.hasDeriv_velocity

/-- Normalizing the two input columns to the standard basis gives determinant one. -/
theorem det_real_solution_transfer (hab : a ≤ b)
    (hx : IsHillSolutionOn q (Icc a b) X V) (hy : IsHillSolutionOn q (Icc a b) Y Z)
    (hx₀ : realTransferCoords u a (X a, V a) = (1, 0))
    (hy₀ : realTransferCoords u a (Y a, Z a) = (0, 1)) :
    (realSolutionTransfer u b X V Y Z).det = 1 := by
  rw [det_real_solution_transfer_eq_wronskian, hx.wronskian_eq hy hab,
    ← det_real_solution_transfer_eq_wronskian u a X V Y Z]
  simp [realSolutionTransfer, hx₀, hy₀, Matrix.det_fin_two_of]

private theorem coords_wronskian_eq (u : ℝ) (hab : a ≤ b)
    (hx : IsHillSolutionOn q (Icc a b) X V) (hy : IsHillSolutionOn q (Icc a b) Y Z) :
    (realTransferCoords u b (X b, V b)).1 * (realTransferCoords u b (Y b, Z b)).2 -
      (realTransferCoords u b (X b, V b)).2 * (realTransferCoords u b (Y b, Z b)).1 =
    (realTransferCoords u a (X a, V a)).1 * (realTransferCoords u a (Y a, Z a)).2 -
      (realTransferCoords u a (X a, V a)).2 * (realTransferCoords u a (Y a, Z a)).1 := by
  rw [real_transfer_coords_wronskian, real_transfer_coords_wronskian, hx.wronskian_eq hy hab]

/-- The normalized columns determine the endpoint data of every solution.
The two conserved Wronskians with the basis solutions give its unique coefficients. -/
theorem real_solution_transfer_mulVec (hab : a ≤ b)
    (hx : IsHillSolutionOn q (Icc a b) X V) (hy : IsHillSolutionOn q (Icc a b) Y Z)
    (hf : IsHillSolutionOn q (Icc a b) F G)
    (hx₀ : realTransferCoords u a (X a, V a) = (1, 0))
    (hy₀ : realTransferCoords u a (Y a, Z a) = (0, 1)) :
    let p := realTransferCoords u a (F a, G a)
    let r := realTransferCoords u b (F b, G b)
    realSolutionTransfer u b X V Y Z *ᵥ ![p.1, p.2] = ![r.1, r.2] := by
  let x := realTransferCoords u b (X b, V b)
  let y := realTransferCoords u b (Y b, Z b)
  let p := realTransferCoords u a (F a, G a)
  let r := realTransferCoords u b (F b, G b)
  have h₁ : r.1 * y.2 - r.2 * y.1 = p.1 := by
    simpa [hy₀] using coords_wronskian_eq u hab hf hy
  have h₂ : x.1 * r.2 - x.2 * r.1 = p.2 := by
    simpa [hx₀] using coords_wronskian_eq u hab hx hf
  have hdet : x.1 * y.2 - y.1 * x.2 = 1 := by
    simpa only [realSolutionTransfer, Matrix.det_fin_two_of] using
      det_real_solution_transfer hab hx hy hx₀ hy₀
  have hr₁ : x.1 * p.1 + y.1 * p.2 = r.1 := by
    calc
      _ = (x.1 * y.2 - y.1 * x.2) * r.1 := by rw [← h₁, ← h₂]; ring
      _ = _ := by rw [hdet, one_mul]
  have hr₂ : x.2 * p.1 + y.2 * p.2 = r.2 := by
    calc
      _ = (x.1 * y.2 - y.1 * x.2) * r.2 := by rw [← h₁, ← h₂]; ring
      _ = _ := by rw [hdet, one_mul]
  change realSolutionTransfer u b X V Y Z *ᵥ ![p.1, p.2] = ![r.1, r.2]
  funext i
  fin_cases i
  · simpa [realSolutionTransfer, Matrix.mulVec, dotProduct, Fin.sum_univ_two, x, y] using hr₁
  · simpa [realSolutionTransfer, Matrix.mulVec, dotProduct, Fin.sum_univ_two, x, y] using hr₂

/-- Time reversal of a solution on a centered interval reverses its velocity. -/
theorem IsHillSolutionOn.reflect (hx : IsHillSolutionOn q (Icc (-T) T) X V)
    (heven : ∀ t ∈ Icc (-T) T, q (-t) = q t) :
    IsHillSolutionOn q (Icc (-T) T) (fun t => X (-t)) (fun t => -V (-t)) := by
  have hmem (t : ℝ) (ht : t ∈ Icc (-T) T) : -t ∈ Icc (-T) T :=
    ⟨neg_le_neg ht.2, by simpa only [neg_neg] using neg_le_neg ht.1⟩
  constructor
  · intro t ht
    simpa only [Function.comp_def, mul_neg_one] using
      (hx.hasDeriv_position (-t) (hmem t ht)).comp t (hasDerivAt_id' t).neg
  · intro t ht
    rw [show (fun s : ℝ => -V (-s)) = -(fun s : ℝ => V (-s)) from
      funext fun s => (Pi.neg_apply (fun r : ℝ => V (-r)) s).symm]
    simpa only [Function.comp_def, mul_neg_one, neg_neg, heven t ht] using
      ((hx.hasDeriv_velocity (-t) (hmem t ht)).comp t (hasDerivAt_id' t).neg).neg

/-- Reversing time and velocity negates the regular sine coefficient. -/
theorem real_transfer_coords_neg_time (u t x v : ℝ) :
    realTransferCoords u (-t) (x, -v) =
      ((realTransferCoords u t (x, v)).1, -(realTransferCoords u t (x, v)).2) := by
  have hc : regularCos u (-t) = regularCos u t := by
    rw [regularCos, regularCos, mul_neg, Real.cos_neg]
  have hs : regularSin u (-t) = -regularSin u t := by
    by_cases hu : u = 0
    · simp [hu]
    · rw [regularSin_eq_sin_div hu, regularSin_eq_sin_div hu, mul_neg, Real.sin_neg, neg_div]
  apply Prod.ext <;> dsimp only [realTransferCoords] <;> rw [hc, hs] <;> ring

private theorem real_solution_transfer_reflect_columns (u t : ℝ) (X V Y Z : ℝ → ℝ) :
    realSolutionTransfer u t (fun s => X (-s)) (fun s => -V (-s))
      (fun s => Y (-s)) (fun s => -Z (-s)) =
    transferReflection * realSolutionTransfer u (-t) X V Y Z := by
  have h (x v : ℝ) : realTransferCoords u t (x, -v) =
      ((realTransferCoords u (-t) (x, v)).1, -(realTransferCoords u (-t) (x, v)).2) := by
    simpa only [neg_neg] using real_transfer_coords_neg_time u (-t) x v
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realSolutionTransfer, h, transferReflection, Matrix.diagonal_mul]

/-- A normalized transfer sends the initial coefficient columns of any two solutions
to their final coefficient columns. -/
theorem real_solution_transfer_mul (hab : a ≤ b)
    (hx : IsHillSolutionOn q (Icc a b) X V) (hy : IsHillSolutionOn q (Icc a b) Y Z)
    (hf : IsHillSolutionOn q (Icc a b) F G)
    {H K : ℝ → ℝ} (hh : IsHillSolutionOn q (Icc a b) H K)
    (hx₀ : realTransferCoords u a (X a, V a) = (1, 0))
    (hy₀ : realTransferCoords u a (Y a, Z a) = (0, 1)) :
    realSolutionTransfer u b X V Y Z * realSolutionTransfer u a F G H K =
      realSolutionTransfer u b F G H K := by
  have hf' := real_solution_transfer_mulVec hab hx hy hf hx₀ hy₀
  have hh' := real_solution_transfer_mulVec hab hx hy hh hx₀ hy₀
  ext i j
  fin_cases j
  · fin_cases i
    · simpa [realSolutionTransfer, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        using congrFun hf' 0
    · simpa [realSolutionTransfer, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        using congrFun hf' 1
  · fin_cases i
    · simpa [realSolutionTransfer, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        using congrFun hh' 0
    · simpa [realSolutionTransfer, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        using congrFun hh' 1

/-- At zero frequency the free data are the intercept and slope in the affine basis. -/
theorem real_solution_transfer_zero_freq (t : ℝ) (X V Y Z : ℝ → ℝ) :
    realSolutionTransfer 0 t X V Y Z =
      !![X t - t * V t, Y t - t * Z t; V t, Z t] := by
  simp [realSolutionTransfer, realTransferCoords]

variable (hT : 0 ≤ T)
    (hx : IsHillSolutionOn (fun t => u ^ 2 + W t) (Icc (-T) T) X V)
    (hy : IsHillSolutionOn (fun t => u ^ 2 + W t) (Icc (-T) T) Y Z)
    (hx₀ : realTransferCoords u (-T) (X (-T), V (-T)) = (1, 0))
    (hy₀ : realTransferCoords u (-T) (Y (-T), Z (-T)) = (0, 1))

include hT hx hy hx₀ hy₀

/-- For an even potential, time reversal conjugates the normalized transfer to its inverse. -/
theorem real_solution_transfer_reflection
    (heven : ∀ t ∈ Icc (-T) T, W (-t) = W t) :
    transferReflection * realSolutionTransfer u T X V Y Z * transferReflection =
      (realSolutionTransfer u T X V Y Z)⁻¹ := by
  let M := realSolutionTransfer u T X V Y Z
  let R := transferReflection
  have hab : -T ≤ T := (neg_nonpos.mpr hT).trans hT
  have hq (t : ℝ) (ht : t ∈ Icc (-T) T) : u ^ 2 + W (-t) = u ^ 2 + W t :=
    congrArg (fun w => u ^ 2 + w) (heven t ht)
  have hleft : realSolutionTransfer u (-T) X V Y Z = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [realSolutionTransfer, hx₀, hy₀]
  have hmul := real_solution_transfer_mul hab hx hy (hx.reflect hq) (hy.reflect hq) hx₀ hy₀
  rw [real_solution_transfer_reflect_columns, real_solution_transfer_reflect_columns,
    neg_neg, hleft, Matrix.mul_one] at hmul
  change M * (R * M) = R at hmul
  have hsq : R * R = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, transferReflection]
  have hunit : IsUnit M.det := by
    change IsUnit (realSolutionTransfer u T X V Y Z).det
    rw [det_real_solution_transfer hab hx hy hx₀ hy₀]
    exact isUnit_one
  change R * M * R = M⁻¹
  calc
    R * M * R = M⁻¹ * (M * (R * M) * R) := by
      rw [← Matrix.mul_assoc M⁻¹ (M * (R * M)) R,
        Matrix.nonsing_inv_mul_cancel_left (A := M) (R * M) hunit]
    _ = M⁻¹ := by rw [hmul, hsq, Matrix.mul_one]

/-- An even potential gives equal diagonal entries in the regular real transfer. -/
theorem real_solution_transfer_diagonal_eq
    (heven : ∀ t ∈ Icc (-T) T, W (-t) = W t) :
    realSolutionTransfer u T X V Y Z 0 0 = realSolutionTransfer u T X V Y Z 1 1 :=
  transfer_diagonal_eq_of_reflection
    (det_real_solution_transfer ((neg_nonpos.mpr hT).trans hT) hx hy hx₀ hy₀)
    (real_solution_transfer_reflection hT hx hy hx₀ hy₀ heven)

/-- At nonzero frequency the transmitted and reflected coefficients conserve signed norm. -/
theorem real_solution_transfer_norm_sq_sub (hu : u ≠ 0) :
    ‖transferA u (realSolutionTransfer u T X V Y Z)‖ ^ 2 -
      ‖transferB u (realSolutionTransfer u T X V Y Z)‖ ^ 2 = 1 :=
  transfer_norm_sq_sub hu
    (det_real_solution_transfer ((neg_nonpos.mpr hT).trans hT) hx hy hx₀ hy₀)

/-- For an even potential the reflected coefficient is purely imaginary. -/
theorem real_solution_transfer_b_mem_imaginary
    (heven : ∀ t ∈ Icc (-T) T, W (-t) = W t) :
    ∃ c : ℝ, transferB u (realSolutionTransfer u T X V Y Z) = Complex.I * (c : ℂ) :=
  transfer_b_mem_imaginary_of_reflection u
    (det_real_solution_transfer ((neg_nonpos.mpr hT).trans hT) hx hy hx₀ hy₀)
    (real_solution_transfer_reflection hT hx hy hx₀ hy₀ heven)

end NLW
