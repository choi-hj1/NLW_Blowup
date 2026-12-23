module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar determinant identities for a three-wave interaction

The identities use the two Cartesian coordinates of the wave vectors. The
third wave vector is the sum of the first two.
-/

public section

namespace NLW

/-- The Euclidean dot product in Cartesian coordinates. -/
@[expose] def planarDot (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.1 + u.2 * v.2

/-- Squared Euclidean length in Cartesian coordinates. -/
@[expose] def planarNormSq (u : ℝ × ℝ) : ℝ :=
  u.1 ^ 2 + u.2 ^ 2

/-- The oriented planar determinant of two vectors. -/
@[expose] def planarDet (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.2 - u.2 * v.1

/-- The dot-product numerator in the cubic coefficient of a sum triple. -/
@[expose] def planarTripleNumerator (u v : ℝ × ℝ) : ℝ :=
  planarNormSq (u + v) * planarDot u v -
    planarNormSq u * planarDot v (u + v) - planarNormSq v * planarDot u (u + v)

/-- The dot-product numerator is minus twice the squared determinant. -/
theorem planar_triple_numerator_eq_neg_two_mul_det_sq (u v : ℝ × ℝ) :
    planarTripleNumerator u v = -2 * planarDet u v ^ 2 := by
  unfold planarTripleNumerator planarNormSq planarDot planarDet
  change
    ((u.1 + v.1) ^ 2 + (u.2 + v.2) ^ 2) * (u.1 * v.1 + u.2 * v.2) -
      (u.1 ^ 2 + u.2 ^ 2) * (v.1 * (u.1 + v.1) + v.2 * (u.2 + v.2)) -
      (v.1 ^ 2 + v.2 ^ 2) * (u.1 * (u.1 + v.1) + u.2 * (u.2 + v.2)) =
        -2 * (u.1 * v.2 - u.2 * v.1) ^ 2
  ring

/-- The temporal frequency obtained by projecting onto `(1, √2) / Λ`. -/
@[expose] noncomputable def projectedFrequency (Λ : ℝ) (u : ℝ × ℝ) : ℝ :=
  (u.1 + Real.sqrt 2 * u.2) / Λ

/-- Temporal frequencies add when wave vectors add. -/
theorem projected_frequency_add (Λ : ℝ) (u v : ℝ × ℝ) :
    projectedFrequency Λ (u + v) = projectedFrequency Λ u + projectedFrequency Λ v := by
  unfold projectedFrequency
  rw [← add_div]
  congr 1
  change u.1 + v.1 + Real.sqrt 2 * (u.2 + v.2) =
    u.1 + Real.sqrt 2 * u.2 + (v.1 + Real.sqrt 2 * v.2)
  ring

/-- The radial frequency for a vector with temporal frequency `n`. -/
@[expose] noncomputable def radialFrequency (u : ℝ × ℝ) (n : ℝ) : ℝ :=
  planarNormSq u / (4 * n)

/-- The radial frequency defect for additive temporal frequencies is a weighted square. -/
theorem radial_frequency_defect_eq_weighted_norm_sq
    (u v : ℝ × ℝ) (n m : ℝ) (hn : n ≠ 0) (hm : m ≠ 0) (hsum : n + m ≠ 0) :
    radialFrequency u n + radialFrequency v m - radialFrequency (u + v) (n + m) =
      planarNormSq (n * v.1 - m * u.1, n * v.2 - m * u.2) / (4 * n * m * (n + m)) := by
  unfold radialFrequency planarNormSq
  change
    (u.1 ^ 2 + u.2 ^ 2) / (4 * n) + (v.1 ^ 2 + v.2 ^ 2) / (4 * m) -
      ((u.1 + v.1) ^ 2 + (u.2 + v.2) ^ 2) / (4 * (n + m)) =
        ((n * v.1 - m * u.1) ^ 2 + (n * v.2 - m * u.2) ^ 2) / (4 * n * m * (n + m))
  field_simp [hn, hm, hsum]
  ring

/-- Projection weights turn the squared length into `3 det(u,v)^2 / Λ^2`. -/
theorem projected_weighted_norm_sq_eq_det_sq (Λ : ℝ) (u v : ℝ × ℝ) :
    planarNormSq (projectedFrequency Λ u * v.1 - projectedFrequency Λ v * u.1,
      projectedFrequency Λ u * v.2 - projectedFrequency Λ v * u.2) =
        3 * planarDet u v ^ 2 / Λ ^ 2 := by
  have hx : projectedFrequency Λ u * v.1 - projectedFrequency Λ v * u.1 =
      -(Real.sqrt 2 * planarDet u v) / Λ := by
    unfold projectedFrequency planarDet
    rw [div_mul_eq_mul_div₀, div_mul_eq_mul_div₀, div_sub_div_same]
    congr 1
    ring
  have hy : projectedFrequency Λ u * v.2 - projectedFrequency Λ v * u.2 =
      planarDet u v / Λ := by
    unfold projectedFrequency planarDet
    rw [div_mul_eq_mul_div₀, div_mul_eq_mul_div₀, div_sub_div_same]
    congr 1
    ring
  rw [hx, hy]
  unfold planarNormSq
  change (-(Real.sqrt 2 * planarDet u v) / Λ) ^ 2 +
    (planarDet u v / Λ) ^ 2 = 3 * planarDet u v ^ 2 / Λ ^ 2
  rw [div_pow, div_pow, ← add_div]
  congr 1
  rw [neg_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- The difference `sᵢ + sⱼ - sₗ` for the projected sum triple. -/
@[expose] noncomputable def radialFrequencyDefect (Λ : ℝ) (u v : ℝ × ℝ) : ℝ :=
  radialFrequency u (projectedFrequency Λ u) +
    radialFrequency v (projectedFrequency Λ v) -
    radialFrequency (u + v) (projectedFrequency Λ (u + v))

/-- The projected radial frequency defect is the squared determinant
times `3 / (4 Λ² nᵢ nⱼ nₗ)`. -/
theorem radial_frequency_defect_eq_det_sq (Λ : ℝ) (u v : ℝ × ℝ)
    (hu : projectedFrequency Λ u ≠ 0) (hv : projectedFrequency Λ v ≠ 0)
    (hsum : projectedFrequency Λ (u + v) ≠ 0) :
    radialFrequencyDefect Λ u v =
      3 * planarDet u v ^ 2 /
        (4 * Λ ^ 2 * projectedFrequency Λ u * projectedFrequency Λ v *
          projectedFrequency Λ (u + v)) := by
  unfold radialFrequencyDefect
  rw [projected_frequency_add Λ u v] at hsum ⊢
  rw [radial_frequency_defect_eq_weighted_norm_sq _ _ _ _ hu hv hsum,
    projected_weighted_norm_sq_eq_det_sq, div_div]
  congr 1
  ring

/-- The cubic contribution of one projected sum triple at amplitude `a`. -/
@[expose] noncomputable def threeWaveCoefficient (a Λ : ℝ) (u v : ℝ × ℝ) : ℝ :=
  a ^ 3 / 2 * (radialFrequencyDefect Λ u v +
    planarTripleNumerator u v /
      (16 * projectedFrequency Λ u * projectedFrequency Λ v * projectedFrequency Λ (u + v)))

/-- The cubic contribution factors with scale-dependent factor `1 - Λ² / 6`. -/
theorem three_wave_coefficient_eq_factor (a Λ : ℝ) (u v : ℝ × ℝ)
    (hΛ : Λ ≠ 0) (hu : projectedFrequency Λ u ≠ 0) (hv : projectedFrequency Λ v ≠ 0)
    (hsum : projectedFrequency Λ (u + v) ≠ 0) :
    threeWaveCoefficient a Λ u v =
      a ^ 3 / 2 * (1 - Λ ^ 2 / 6) * radialFrequencyDefect Λ u v := by
  unfold threeWaveCoefficient
  rw [planar_triple_numerator_eq_neg_two_mul_det_sq,
    radial_frequency_defect_eq_det_sq Λ u v hu hv hsum]
  field_simp [hΛ, hu, hv, hsum]
  ring

/-- At positive amplitude, positive input frequencies, and `Λ > √6`,
a nonzero planar determinant gives a strictly negative cubic contribution. -/
theorem three_wave_coefficient_neg (a Λ : ℝ) (u v : ℝ × ℝ)
    (ha : 0 < a) (hΛ : Real.sqrt 6 < Λ)
    (hu : 0 < projectedFrequency Λ u) (hv : 0 < projectedFrequency Λ v)
    (hdet : planarDet u v ≠ 0) :
    threeWaveCoefficient a Λ u v < 0 := by
  have hΛpos : 0 < Λ := (Real.sqrt_nonneg 6).trans_lt hΛ
  have hsum : 0 < projectedFrequency Λ (u + v) := by
    rw [projected_frequency_add]
    exact add_pos hu hv
  have hΛsq : 6 < Λ ^ 2 := by
    have hsq := (sq_lt_sq₀ (Real.sqrt_nonneg 6) hΛpos.le).2 hΛ
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)] at hsq
  have hfactor : 1 - Λ ^ 2 / 6 < 0 := by
    apply sub_neg.mpr
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 6)).2
    simpa only [one_mul] using hΛsq
  have hdefect : 0 < radialFrequencyDefect Λ u v := by
    rw [radial_frequency_defect_eq_det_sq Λ u v hu.ne' hv.ne' hsum.ne']
    have hdetSq : 0 < planarDet u v ^ 2 := sq_pos_of_ne_zero hdet
    positivity
  rw [three_wave_coefficient_eq_factor a Λ u v hΛpos.ne' hu.ne' hv.ne' hsum.ne']
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hfactor) hdefect

end NLW
