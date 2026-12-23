module

public import NLW.Physical.PowerBound
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Topology.Algebra.Ring.Real

/-! # Clipped powers for the scalar wave equation -/

public section

namespace NLW

/-- The `p`th natural power after clipping the input to `[-R, R]` when `R` is nonnegative. -/
@[expose] noncomputable def clipPower (p : ℕ) (R x : ℝ) : ℝ :=
  (max (-R) (min R x)) ^ p

/-- Clipping preserves the ordinary power on `[-R, R]`. -/
theorem clipPower_eq_pow_of_abs_le (p : ℕ) {R x : ℝ} (hx : |x| ≤ R) :
    clipPower p R x = x ^ p := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx
  rw [clipPower, min_eq_right hhi, max_eq_right hlo]

private theorem abs_clip_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    |max (-R) (min R x)| ≤ R :=
  abs_le.mpr ⟨le_max_left _ _, max_le ((neg_nonpos.mpr hR).trans hR) (min_le_left _ _)⟩

/-- The absolute value of the clipped power is at most `R ^ p` on the whole line. -/
theorem abs_clipPower_le (p : ℕ) {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    |clipPower p R x| ≤ R ^ p := by
  rw [clipPower, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_clip_le hR x) p

/-- The clipped power has the global difference constant `p * R ^ (p - 1)`. -/
theorem abs_clipPower_sub_clipPower_le (p : ℕ) {R : ℝ} (hR : 0 ≤ R) (x y : ℝ) :
    |clipPower p R x - clipPower p R y| ≤ (p : ℝ) * R ^ (p - 1) * |x - y| := by
  have hmin : |min R x - min R y| ≤ |x - y| := by
    simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (x - y))] using
      abs_min_sub_min_le_max R x R y
  have hmax : |max (-R) (min R x) - max (-R) (min R y)| ≤ |min R x - min R y| := by
    simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (min R x - min R y))] using
      abs_max_sub_max_le_max (-R) (min R x) (-R) (min R y)
  unfold clipPower
  exact (abs_pow_sub_pow_le_of_abs_le p hR (abs_clip_le hR x) (abs_clip_le hR y)).trans
    (mul_le_mul_of_nonneg_left (hmax.trans hmin)
      (mul_nonneg (Nat.cast_nonneg p) (pow_nonneg hR _)))

/-- For every radius, the clipped power is continuous in its input. -/
theorem continuous_clipPower (p : ℕ) (R : ℝ) : Continuous (clipPower p R) := by
  unfold clipPower
  exact (continuous_const.max (continuous_const.min continuous_id)).pow p

/-- Inside their respective clipping intervals, two powers with ordered radii obey
the difference bound for the larger radius. -/
theorem abs_clipPower_sub_clipPower_le_of_le (p : ℕ) {R S x y : ℝ}
    (hRS : R ≤ S) (hx : |x| ≤ R) (hy : |y| ≤ S) :
    |clipPower p R x - clipPower p S y| ≤ (p : ℝ) * S ^ (p - 1) * |x - y| := by
  rw [clipPower_eq_pow_of_abs_le p hx, clipPower_eq_pow_of_abs_le p hy]
  have hxS := hx.trans hRS
  exact abs_pow_sub_pow_le_of_abs_le p ((abs_nonneg x).trans hxS) hxS hy

end NLW
