module

public import NLW.Angular.FrequencyBounds
public import NLW.Angular.LatticeWeight
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
import NLW.Angular.Generators
import NLW.Angular.QuadraticSymbol
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Velocity bounds on the angular wave lattice -/

public section

namespace NLW

/-- The angular transport velocity after cancellation of the common frequency denominator. -/
@[expose] noncomputable def latticeVelocity (Λ : ℕ) (m : ℤ × ℤ) : ℝ × ℝ :=
  Λ • ((2 * quadValue m)⁻¹ • ((m.1 : ℝ), (m.2 : ℝ)))

private theorem quad_value_ne_zero_of_label_ne_zero {m : ℤ × ℤ} (hm : m ≠ 0) :
    quadValue m ≠ 0 := by
  have hzero : quadValue (0 : ℤ × ℤ) = 0 := by norm_num [quadValue]
  exact fun h ↦ hm (quad_value_injective (h.trans hzero.symm))

/-- Dividing the lattice wave vector by twice its temporal frequency cancels the
common denominator. -/
theorem lattice_velocity_eq_frequency_ratio (Λ : ℕ) {P : ℕ} (hP : 0 < P)
    {m : ℤ × ℤ} (hm : m ≠ 0) :
    latticeVelocity Λ m =
      (2 * (quadValue m / (P : ℝ)))⁻¹ •
        ((Λ : ℝ) * m.1 / P, (Λ : ℝ) * m.2 / P) := by
  have hP' : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  have hq := quad_value_ne_zero_of_label_ne_zero hm
  have hcoord (x : ℝ) : (Λ : ℝ) * ((2 * quadValue m)⁻¹ * x) =
      (2 * (quadValue m / (P : ℝ)))⁻¹ * ((Λ : ℝ) * x / P) := by
    field_simp [hP', hq]
  rw [latticeVelocity, ← Nat.cast_smul_eq_nsmul ℝ]
  exact Prod.ext (hcoord m.1) (hcoord m.2)

/-- The squared Euclidean length of the velocity gives the damping lower bound
for every nonzero angular label, including at zero scale. -/
theorem le_planar_norm_sq_lattice_velocity (Λ : ℕ) {m : ℤ × ℤ} (hm : m ≠ 0) :
    (Λ : ℝ) ^ 2 / 12 ≤ planarNormSq (latticeVelocity Λ m) := by
  have hq := quad_value_ne_zero_of_label_ne_zero hm
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hprojection :
      quadValue m ^ 2 ≤ 3 * planarNormSq ((m.1 : ℝ), (m.2 : ℝ)) := by
    change ((m.1 : ℝ) + Real.sqrt 2 * (m.2 : ℝ)) ^ 2 ≤
      3 * ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2)
    nlinarith only [sq_nonneg (Real.sqrt 2 * (m.1 : ℝ) - (m.2 : ℝ)),
      congrArg (fun x : ℝ ↦ x * ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2)) hs]
  rw [latticeVelocity, ← Nat.cast_smul_eq_nsmul ℝ, planar_norm_sq_smul, planar_norm_sq_smul]
  have hnormalized :
      1 / 12 ≤ (2 * quadValue m)⁻¹ ^ 2 * planarNormSq ((m.1 : ℝ), (m.2 : ℝ)) := by
    rw [inv_pow, mul_comm, ← div_eq_mul_inv]
    apply (le_div_iff₀ (sq_pos_of_ne_zero (mul_ne_zero (by norm_num) hq))).2
    nlinarith only [hprojection]
  simpa only [← mul_div_assoc, mul_one] using
    mul_le_mul_of_nonneg_left hnormalized (sq_nonneg (Λ : ℝ))

/-- The Euclidean length of the velocity is bounded by a quadratic polynomial
in the lattice weight, uniformly in the radial label. -/
theorem sqrt_planar_norm_sq_lattice_velocity_le (Λ : ℕ) (m z : ℤ × ℤ) :
    Real.sqrt (planarNormSq (latticeVelocity Λ m)) ≤
      (Λ : ℝ) / 2 * latticeWeight (m, z) ^ 2 := by
  have hm : 0 ≤ quadHeight m := by unfold quadHeight; positivity
  have hz : 0 ≤ quadHeight z := by unfold quadHeight; positivity
  have hweight : quadHeight m ≤ latticeWeight (m, z) := by
    change quadHeight m ≤ 1 + quadHeight m + quadHeight z
    linarith only [hz]
  have hlength : Real.sqrt (planarNormSq ((m.1 : ℝ), (m.2 : ℝ))) ≤ quadHeight m := by
    refine Real.sqrt_le_iff.mpr ⟨hm, ?_⟩
    change (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2 ≤ (|(m.1 : ℝ)| + 2 * |(m.2 : ℝ)|) ^ 2
    rw [← sq_abs (m.1 : ℝ), ← sq_abs (m.2 : ℝ)]
    nlinarith only [sq_nonneg |(m.2 : ℝ)|, mul_nonneg (abs_nonneg (m.1 : ℝ)) (abs_nonneg (m.2 : ℝ))]
  have hinv : |(2 * quadValue m)⁻¹| ≤ (1 / 2) * quadHeight m := by
    have h : quadValue m / (1 / 2) = 2 * quadValue m := by ring
    simpa only [h, abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)] using
      abs_inv_quad_value_div_le m (1 / 2)
  rw [latticeVelocity, ← Nat.cast_smul_eq_nsmul ℝ, planar_norm_sq_smul, planar_norm_sq_smul,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    Real.sqrt_sq_eq_abs, abs_of_nonneg (Nat.cast_nonneg Λ)]
  calc
    _ ≤ (Λ : ℝ) * ((1 / 2) * quadHeight m * quadHeight m) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hinv hlength (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) hm))
        (Nat.cast_nonneg Λ)
    _ = (Λ : ℝ) / 2 * quadHeight m ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hm hweight 2) (by positivity)

/-- The product norm obeys the same quadratic bound, uniformly in the radial label. -/
theorem norm_lattice_velocity_le (Λ : ℕ) (m z : ℤ × ℤ) :
    ‖latticeVelocity Λ m‖ ≤ (Λ : ℝ) / 2 * latticeWeight (m, z) ^ 2 := by
  refine le_trans ?_ (sqrt_planar_norm_sq_lattice_velocity_le Λ m z)
  rw [norm_prod_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [sq_abs, planarNormSq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · apply Real.le_sqrt_of_sq_le
    rw [sq_abs, planarNormSq]
    exact le_add_of_nonneg_left (sq_nonneg _)

end NLW
