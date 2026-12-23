module

public import NLW.Angular.FrequencyBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Radial frequency detuning

The detuning of a sum of two modes is a weighted squared difference of their
normalized planar vectors. A resonant sum with nonzero temporal frequencies
therefore has collinear planar vectors.
-/

public section

namespace NLW

/-- The radial frequency detuning is a weighted square of the difference of the
planar vectors divided by their temporal frequencies. -/
theorem radial_frequency_detuning (u v : ℝ × ℝ) (a b : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    radialFrequency u a + radialFrequency v b - radialFrequency (u + v) (a + b) =
      (a * b / (4 * (a + b))) * planarNormSq (a⁻¹ • u - b⁻¹ • v) := by
  have hscaled : (a * v.1 - b * u.1, a * v.2 - b * u.2) =
      (-(a * b)) • (a⁻¹ • u - b⁻¹ • v) := by
    apply Prod.ext
    · change a * v.1 - b * u.1 = -(a * b) * (a⁻¹ * u.1 - b⁻¹ * v.1)
      field_simp [ha, hb]
      ring
    · change a * v.2 - b * u.2 = -(a * b) * (a⁻¹ * u.2 - b⁻¹ * v.2)
      field_simp [ha, hb]
      ring
  rw [radial_frequency_defect_eq_weighted_norm_sq u v a b ha hb hab,
    hscaled, planar_norm_sq_smul]
  field_simp [ha, hb, hab]

/-- If the two radial frequencies add to the radial frequency of their sum, the
planar determinant vanishes. -/
theorem planar_det_eq_zero_of_radial_frequency_add (u v : ℝ × ℝ) (a b : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0)
    (hres : radialFrequency u a + radialFrequency v b = radialFrequency (u + v) (a + b)) :
    planarDet u v = 0 := by
  have hdetuning := radial_frequency_detuning u v a b ha hb hab
  rw [hres, sub_self] at hdetuning
  have hcoeff : a * b / (4 * (a + b)) ≠ 0 :=
    div_ne_zero (mul_ne_zero ha hb) (mul_ne_zero (by norm_num) hab)
  have hnorm := (mul_eq_zero.mp hdetuning.symm).resolve_left hcoeff
  change (a⁻¹ * u.1 - b⁻¹ * v.1) ^ 2 + (a⁻¹ * u.2 - b⁻¹ * v.2) ^ 2 = 0 at hnorm
  have hcoords := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hnorm
  have hx : a⁻¹ * u.1 = b⁻¹ * v.1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hcoords.1)
  have hy : a⁻¹ * u.2 = b⁻¹ * v.2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hcoords.2)
  have hscaled_det : (a⁻¹ * b⁻¹) * planarDet u v = 0 := by
    calc
      (a⁻¹ * b⁻¹) * planarDet u v =
          (a⁻¹ * u.1) * (b⁻¹ * v.2) - (a⁻¹ * u.2) * (b⁻¹ * v.1) := by
            unfold planarDet
            ring
      _ = 0 := by rw [hx, hy, mul_comm (b⁻¹ * v.1), sub_self]
  exact (mul_eq_zero.mp hscaled_det).resolve_left (mul_ne_zero (inv_ne_zero ha) (inv_ne_zero hb))

/-- Negating both the planar vector and the temporal frequency negates the radial frequency. -/
theorem radial_frequency_neg_neg (u : ℝ × ℝ) (a : ℝ) :
    radialFrequency (-u) (-a) = -radialFrequency u a := by
  change ((-u.1) ^ 2 + (-u.2) ^ 2) / (4 * -a) =
    -((u.1 ^ 2 + u.2 ^ 2) / (4 * a))
  rw [neg_sq, neg_sq, mul_neg, div_neg]

end NLW
