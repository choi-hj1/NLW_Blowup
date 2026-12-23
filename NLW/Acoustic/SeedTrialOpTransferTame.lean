module

public import NLW.Acoustic.SeedTrialOpTame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficients of the change of representation of an operator are polynomially bounded

Section 5.1. The coefficients of the fields of the ball in the outer representation, the factor `ε²
/ (4 κ)` and the ratio of the radii have derivatives of every order bounded by a power of `ε⁻¹`.
-/

public section

open Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Frame" => Option (Option (Fin 3))

private theorem two_le {k : ℕ} : ∀ q x, JoinedLinearOrderGood k q x → 2 ≤ q.ε⁻¹ :=
  fun _ _ h => h.two_le_inv

/-- The factor `ε² / (4 κ)`. -/
theorem seedTrialOpPoly_scale (n k : ℕ) : JoinedLinearOrderPoly n (JoinedLinearOrderGood k)
    fun q x => q.ε ^ 2 / (4 * q.kappa x) := by
  refine ((joinedLinearOrderPoly_source n k).inv two_le (b := 0) fun q x h => ?_).congr
    fun q x _ => Filter.Eventually.of_forall fun y => ?_
  · have hε := q.eps_pos
    have hκ := h.kappa_bounds.1
    have h₁ : q.ε ^ 2 ≤ 1 := pow_le_one₀ hε.le q.eps_lt_one.le
    rw [pow_zero, abs_of_nonneg (by positivity), le_div_iff₀ (by positivity)]
    linarith
  · exact (inv_div _ _).symm

/-- A power of `ε` or of `ε⁻¹`. -/
theorem seedTrialOpPoly_pow (n k a : ℕ) : JoinedLinearOrderPoly n (JoinedLinearOrderGood k)
    fun q _ => q.ε⁻¹ ^ a :=
  .const (a := a) fun q _ _ => (abs_of_nonneg (pow_nonneg (inv_pos.2 q.eps_pos).le _)).le

/-- The factor `ε / (2 κ)`. -/
theorem seedTrialOpPoly_step (n k : ℕ) : JoinedLinearOrderPoly n (JoinedLinearOrderGood k)
    fun q x => q.ε / (2 * q.kappa x) := by
  have h2 : JoinedLinearOrderPoly n (JoinedLinearOrderGood k) fun _ _ => (2 : ℝ) :=
    .const (a := 1) fun q x h => by
      rw [pow_one, abs_two]
      exact h.two_le_inv
  refine (h2.mul two_le ((seedTrialOpPoly_pow n k 1).mul two_le (seedTrialOpPoly_scale n k))).congr
    fun q x _ => Filter.Eventually.of_forall fun y => ?_
  have h₁ := q.eps_pos.ne'
  have h₂ := (q.kappa_pos y).ne'
  change q.ε / (2 * q.kappa y) = 2 * (q.ε⁻¹ ^ 1 * (q.ε ^ 2 / (4 * q.kappa y)))
  field_simp
  norm_num

/-- The factor `-2 κ / ε`. -/
theorem seedTrialOpPoly_height (n k : ℕ) : JoinedLinearOrderPoly n (JoinedLinearOrderGood k)
    fun q x => -(2 * q.kappa x / q.ε) := by
  have h2 : JoinedLinearOrderPoly n (JoinedLinearOrderGood k) fun q _ => -(q.ε / 2) :=
    .const (a := 0) fun q x h => by
      have h₁ := q.eps_pos
      have h₂ := q.eps_lt_one
      rw [pow_zero, abs_neg, abs_of_pos (by positivity)]
      linarith
  refine (h2.mul two_le (joinedLinearOrderPoly_source n k)).congr
    fun q x _ => Filter.Eventually.of_forall fun y => ?_
  have h₁ := q.eps_pos.ne'
  change -(2 * q.kappa y / q.ε) = -(q.ε / 2) * (4 * q.kappa y / q.ε ^ 2)
  field_simp
  ring

/-- The ratio `ε sinh ξ / J`. -/
theorem seedTrialOpPoly_ratio_inv (n k : ℕ) : JoinedLinearOrderPoly n (JoinedLinearOrderGood k)
    fun q x => q.radius x / q.S := by
  refine ((joinedLinearOrderPoly_ratio n k).inv two_le (b := 0) fun q x h => ?_).congr
    fun q x _ => Filter.Eventually.of_forall fun y => (inv_div _ _).symm
  rw [pow_zero, abs_of_pos (div_pos q.S_pos (q.radius_pos x)), one_le_div (q.radius_pos x)]
  exact h.range.sinh_radialXi_le h.kappa_bounds.1

section Coefficients

variable {X : Type*} {M N : ℕ}

private theorem zero_le (_ : X) : (0 : ℝ) ≤ 1 := zero_le_one

/-- The amplitude and the phase enter with one order less than the bounds at the point. -/
theorem seedTrialOpTame_rates (h : N + 1 ≤ M) :
    SeedTrialOpTame (X := X) M N (fun _ => 1) (fun q _ => q.amplitudeRate) ∧
      SeedTrialOpTame (X := X) M N (fun _ => 1) (fun q _ => q.phaseRate) :=
  ⟨.radial (fun q => q.contDiff_amplitudeRate)
      ((joinedLinearOrderPoly_amplitude N).mono fun _ _ hx => hx.of_le h),
    .radial (fun q => q.contDiff_phaseRate)
      ((joinedLinearOrderPoly_phase N).mono fun _ _ hx => hx.of_le h)⟩

/-- Section 5.1: the coefficients of first order of a field of the ball in the outer representation
have polynomially bounded derivatives. -/
theorem seedTrialOpTame_transfer₁ (h : N + 1 ≤ M) (k : Option (Fin 3)) (n : Frame) :
    SeedTrialOpTame (X := X) M N (fun _ => 1) fun q _ => seedTrialOpTransfer₁ q k n := by
  have hH : SeedTrialOpTame (X := X) M N (fun _ => 1) fun q _ => seedTrialOpHeight q :=
    .radial contDiff_seedTrialOpHeight (seedTrialOpPoly_height N M)
  have hS : SeedTrialOpTame (X := X) M N (fun _ => 1) fun q _ => seedTrialOpSpin q :=
    .radial contDiff_seedTrialOpSpin (joinedLinearOrderPoly_ratio N M)
  have hε (q : JoinedParams) (z : Outer) (_ : SeedTrialOpPlace M q z) : |q.ε⁻¹| ≤ q.ε⁻¹ ^ 1 := by
    rw [pow_one, abs_of_pos (inv_pos.2 q.eps_pos)]
  match k, n with
  | none, none => exact .zero zero_le
  | none, some none => exact SeedTrialOpTame.one.smul hε
  | none, some (some _) => exact .zero zero_le
  | some j, none => exact (SeedTrialOpTame.coordinate j).mul hH
  | some j, some none =>
    exact (((SeedTrialOpTame.coordinate j).mul (hH.mul (seedTrialOpTame_rates h).2)).smul hε).neg
  | some j, some (some i) =>
    change SeedTrialOpTame M N _ fun q _ => seedTrialOpSpin q * _
    refine hS.mul ?_
    split_ifs
    · exact .coordinate _
    · exact (SeedTrialOpTame.coordinate _).neg
    · exact .zero zero_le

theorem seedTrialOpTame_transfer₀ (h : N + 1 ≤ M) (k : Option (Fin 3)) :
    SeedTrialOpTame (X := X) M N (fun _ => 1) fun q _ => seedTrialOpTransfer₀ q k := by
  have hH : SeedTrialOpTame (X := X) M N (fun _ => 1) fun q _ => seedTrialOpHeight q :=
    .radial contDiff_seedTrialOpHeight (seedTrialOpPoly_height N M)
  match k with
  | none => exact .zero zero_le
  | some j => exact ((SeedTrialOpTame.coordinate j).mul (hH.mul (seedTrialOpTame_rates h).1)).neg

/-- The coefficients of the composition of two fields of the ball. -/
theorem seedTrialOpTame_transfer₂₁ (h : N + 2 ≤ M) (k l : Option (Fin 3)) (p : Frame) :
    SeedTrialOpTame (X := X) M N (fun _ => 1) fun q _ => seedTrialOpTransfer₂₁ q k l p := by
  have h' : N + 1 ≤ M := by omega
  refine .add zero_le (.add zero_le (.sum zero_le _ fun n _ => ?_) ?_) ?_
  · exact (seedTrialOpTame_transfer₁ h' k n).mul
      ((seedTrialOpTame_transfer₁ (N := N + 1) h l p).outerField zero_le n)
  · exact (seedTrialOpTame_transfer₁ h' k p).mul (seedTrialOpTame_transfer₀ h' l)
  · exact (seedTrialOpTame_transfer₀ h' k).mul (seedTrialOpTame_transfer₁ h' l p)

theorem seedTrialOpTame_transfer₂₀ (h : N + 2 ≤ M) (k l : Option (Fin 3)) :
    SeedTrialOpTame (X := X) M N (fun _ => 1) fun q _ => seedTrialOpTransfer₂₀ q k l := by
  have h' : N + 1 ≤ M := by omega
  refine .add zero_le (.sum zero_le _ fun n _ => ?_) ?_
  · exact (seedTrialOpTame_transfer₁ h' k n).mul
      ((seedTrialOpTame_transfer₀ (N := N + 1) h l).outerField zero_le n)
  · exact (seedTrialOpTame_transfer₀ h' k).mul (seedTrialOpTame_transfer₀ h' l)

theorem seedTrialOpTame_scale :
    SeedTrialOpTame (X := X) M N (fun _ => 1) fun q _ => seedTrialOpScale q :=
  .radial contDiff_seedTrialOpScale (seedTrialOpPoly_scale N M)

end Coefficients

end NLW
