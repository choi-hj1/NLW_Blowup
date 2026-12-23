module

public import NLW.Angular.LegendreSum
public import NLW.Angular.ZonalDifference
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact centered eigenvalue moments through degree three -/

public section

namespace NLW

private theorem zonalEigen_pred (h : ℝ) (l : ℕ) :
    zonalEigen h (l - 1) = zonalEigen h l - 2 * h ^ 2 * (l : ℝ) := by
  cases l with
  | zero => simp [zonalEigen]
  | succ l =>
    simp only [Nat.succ_sub_one, zonalEigen, Nat.cast_succ]
    ring

private theorem zonalEigen_succ (h : ℝ) (l : ℕ) :
    zonalEigen h (l + 1) = zonalEigen h l + 2 * h ^ 2 * ((l : ℝ) + 1) := by
  simp only [zonalEigen, Nat.cast_add, Nat.cast_one]
  ring

private def eigenCubic (h a b c d : ℝ) (l : ℕ) : ℝ :=
  a + b * zonalEigen h l + c * zonalEigen h l ^ 2 + d * zonalEigen h l ^ 3

private theorem zonal_difference_eigenCubic (h a b c d : ℝ) :
    zonalDifference (eigenCubic h a b c d) =
      eigenCubic h
        (-2 * h ^ 2 * b - 4 * h ^ 4 * c - 8 * h ^ 6 * d)
        (-8 * h ^ 2 * c - 28 * h ^ 4 * d) (-18 * h ^ 2 * d) 0 := by
  funext l
  unfold zonalDifference eigenCubic
  rw [zonalEigen_pred, zonalEigen_succ]
  unfold zonalEigen
  field_simp [show 2 * (l : ℝ) + 1 ≠ 0 by positivity]
  ring

/-- Two zonal differences annihilate the zeroth centered eigenvalue moment. -/
theorem zonal_difference_twice_centered_pow_zero (h : ℝ) (l : ℕ) :
    zonalDifference
      (zonalDifference (fun j => (zonalEigen h j - zonalEigen h l) ^ (0 : ℕ))) l = 0 := by
  have heq : (fun j => (zonalEigen h j - zonalEigen h l) ^ (0 : ℕ)) =
      eigenCubic h 1 0 0 0 := by
    funext j
    simp [eigenCubic]
  rw [heq, zonal_difference_eigenCubic, zonal_difference_eigenCubic]
  simp [eigenCubic]

/-- Two zonal differences annihilate the first centered eigenvalue moment. -/
theorem zonal_difference_twice_centered_pow_one (h : ℝ) (l : ℕ) :
    zonalDifference
      (zonalDifference (fun j => (zonalEigen h j - zonalEigen h l) ^ (1 : ℕ))) l = 0 := by
  have heq : (fun j => (zonalEigen h j - zonalEigen h l) ^ (1 : ℕ)) =
      eigenCubic h (-(zonalEigen h l)) 1 0 0 := by
    funext j
    simp only [pow_one, eigenCubic]
    ring
  rw [heq, zonal_difference_eigenCubic, zonal_difference_eigenCubic]
  simp [eigenCubic]

/-- The second centered eigenvalue moment of the twice-differenced sequence. -/
theorem zonal_difference_twice_centered_pow_two (h : ℝ) (l : ℕ) :
    zonalDifference
      (zonalDifference (fun j => (zonalEigen h j - zonalEigen h l) ^ 2)) l = 16 * h ^ 4 := by
  have heq : (fun j => (zonalEigen h j - zonalEigen h l) ^ 2) =
      eigenCubic h (zonalEigen h l ^ 2) (-2 * zonalEigen h l) 1 0 := by
    funext j
    unfold eigenCubic
    ring
  rw [heq, zonal_difference_eigenCubic, zonal_difference_eigenCubic]
  unfold eigenCubic
  ring

/-- The third centered eigenvalue moment of the twice-differenced sequence. -/
theorem zonal_difference_twice_centered_pow_three (h : ℝ) (l : ℕ) :
    zonalDifference
      (zonalDifference (fun j => (zonalEigen h j - zonalEigen h l) ^ 3)) l =
      96 * h ^ 4 * zonalEigen h l + 128 * h ^ 6 := by
  have heq : (fun j => (zonalEigen h j - zonalEigen h l) ^ 3) =
      eigenCubic h (-(zonalEigen h l ^ 3)) (3 * zonalEigen h l ^ 2) (-3 * zonalEigen h l) 1 := by
    funext j
    unfold eigenCubic
    ring
  rw [heq, zonal_difference_eigenCubic, zonal_difference_eigenCubic]
  unfold eigenCubic
  ring

end NLW
