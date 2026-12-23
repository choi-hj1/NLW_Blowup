module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Orthogonal decomposition and Hessian estimates for the core rate in Section 7.7 -/

public section

open scoped InnerProductSpace

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Project a spatial vector along the unit direction `N` and rescale its two components
using `W` and `w`. The slice normalization becomes `z ^ 2 + ‖Y‖ ^ 2 = 1`. -/
theorem exists_core_rate_decomposition {N U : E} {v W w : ℝ}
    (hN : ‖N‖ = 1) (hW : 0 < W) (hw : 0 < w) (hWv : W = 1 - v ^ 2)
    (hU : ‖U‖ ^ 2 - ⟪v • N, U⟫_ℝ ^ 2 = w ^ 2 / W) :
    ∃ (z : ℝ) (Y : E), U = (w / √W) • ((z / √W) • N + Y) ∧
      ⟪N, Y⟫_ℝ = 0 ∧ z ^ 2 + ‖Y‖ ^ 2 = 1 := by
  let a := ⟪N, U⟫_ℝ
  let T := U - a • N
  have hs := Real.sqrt_pos.2 hW
  have hs_sq := Real.sq_sqrt hW.le
  have hNN : ⟪N, N⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hN, one_pow]
  have hT : ⟪N, T⟫_ℝ = 0 := by
    dsimp only [T]
    rw [inner_sub_right, real_inner_smul_right, hNN, mul_one, sub_self]
  have hdecomp : a • N + T = U := by
    dsimp only [T]
    rw [add_comm, sub_add_cancel]
  have hnorm : ‖U‖ ^ 2 = a ^ 2 + ‖T‖ ^ 2 := by
    have horth : ⟪a • N, T⟫_ℝ = 0 := by rw [real_inner_smul_left, hT, mul_zero]
    rw [← hdecomp, sq, norm_add_sq_eq_norm_sq_add_norm_sq_real horth, ← sq, ← sq,
      norm_smul, Real.norm_eq_abs, hN, mul_one, sq_abs]
  rw [real_inner_smul_left] at hU
  change ‖U‖ ^ 2 - (v * a) ^ 2 = w ^ 2 / W at hU
  have hweighted : W * a ^ 2 + ‖T‖ ^ 2 = w ^ 2 / W := by
    linear_combination hU - hnorm + a ^ 2 * hWv
  refine ⟨W / w * a, (√W / w) • T, ?_, ?_, ?_⟩
  · rw [smul_add, smul_smul, smul_smul]
    have hr : w / √W * (W / w * a / √W) = a := calc
      _ = W / (√W) ^ 2 * a := by field_simp [hw.ne', hs.ne']
      _ = a := by rw [hs_sq, div_self hW.ne', one_mul]
    have ht : w / √W * (√W / w) = 1 := by field_simp [hw.ne', hs.ne']
    rw [hr, ht, one_smul, hdecomp]
  · rw [real_inner_smul_right, hT, mul_zero]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hs hw)]
    calc
      (W / w * a) ^ 2 + (√W / w * ‖T‖) ^ 2 =
          W / w ^ 2 * (W * a ^ 2 + ‖T‖ ^ 2) := by
        simp only [mul_pow, div_pow, hs_sq]
        ring
      _ = 1 := by rw [hweighted]; field_simp [hw.ne', hW.ne']

/-- The two Hessian terms of the core rate combine to give radial coefficient `z ^ 2`
inside the factor `w / W`. The reciprocal `W` inside the angular correction remains. -/
theorem core_rate_hessian_cancellation (D : LinearMap.BilinForm ℝ E) (hD : D.IsSymm)
    {N U Y : E} {v W w z : ℝ} (hW : 0 < W) (hw : 0 < w) (hWv : W = 1 - v ^ 2)
    (hU : U = (w / √W) • ((z / √W) • N + Y)) (hnorm : z ^ 2 + ‖Y‖ ^ 2 = 1) :
    -(w / W ^ 2) * D (v • N) (v • N) + D U U / w =
      w / W * (z ^ 2 * D N N + 2 * z / √W * D N Y + D Y Y -
        (1 - W) / W * D N N * ‖Y‖ ^ 2) := by
  have hs := Real.sqrt_pos.2 hW
  have hs_sq := Real.sq_sqrt hW.le
  have hrad : z ^ 2 / (√W) ^ 2 - v ^ 2 / W =
      z ^ 2 - (1 - W) / W * ‖Y‖ ^ 2 := by
    rw [hs_sq, show ‖Y‖ ^ 2 = 1 - z ^ 2 by linarith only [hnorm],
      show v ^ 2 = 1 - W by linarith only [hWv]]
    field_simp [hW.ne']
    ring
  rw [hU]
  simp only [D.smul_left, D.smul_right, D.add_left, D.add_right, hD.eq Y N]
  calc
    _ = w / W * ((z ^ 2 / (√W) ^ 2 - v ^ 2 / W) * D N N +
        2 * z / √W * D N Y + D Y Y) := by
      rw [← hs_sq, Real.sqrt_sq hs.le]
      field_simp [hw.ne', hs.ne']
      ring
    _ = _ := by rw [hrad]; ring

/-- Transfer a reference angular coefficient to the perturbed Hessian. If the reference
radial entry is between zero and `C * Wb`, and the errors in `W` and the Hessian entries
are bounded by `e₀`, the angular coefficient loses at most `(1 + C) * e₀ / W`. -/
theorem core_rate_angular_lower_bound_of_reference (D : LinearMap.BilinForm ℝ E)
    {N Y : E} {W Wb e₀ C radialRef angularRef : ℝ}
    (hW : 0 < W) (hW₁ : W ≤ 1) (hWb : 0 < Wb) (he : 0 ≤ e₀)
    (hwidth : |W - Wb| ≤ e₀) (href₀ : 0 ≤ radialRef) (href : radialRef ≤ C * Wb)
    (hradial : D N N ≤ radialRef + e₀) (htangent : (angularRef - e₀) * ‖Y‖ ^ 2 ≤ D Y Y) :
    (angularRef - (1 - Wb) / Wb * radialRef - (1 + C) * e₀ / W) * ‖Y‖ ^ 2 ≤
      D Y Y - (1 - W) / W * D N N * ‖Y‖ ^ 2 := by
  have hwidth' : Wb - W ≤ e₀ := by linarith only [(abs_le.mp hwidth).1]
  have href' : radialRef / Wb ≤ C := (div_le_iff₀ hWb).2 href
  have hdiff : (1 - W) / W - (1 - Wb) / Wb = (Wb - W) / W / Wb := by
    field_simp [hW.ne', hWb.ne']
    ring
  have hshift : ((1 - W) / W - (1 - Wb) / Wb) * radialRef ≤ C * e₀ / W := calc
    _ = (Wb - W) * (radialRef / Wb) / W := by rw [hdiff]; ring
    _ ≤ e₀ * C / W := (div_le_div_iff_of_pos_right hW).2
      ((mul_le_mul_of_nonneg_right hwidth' (div_nonneg href₀ hWb.le)).trans
        (mul_le_mul_of_nonneg_left href' he))
    _ = _ := by ring
  have hradial' := mul_le_mul_of_nonneg_left hradial
    (div_nonneg (sub_nonneg.mpr hW₁) hW.le)
  have herr : e₀ + (1 - W) / W * e₀ + C * e₀ / W = (1 + C) * e₀ / W := by
    field_simp [hW.ne']
    ring
  have htotal : e₀ + (1 - W) / W * D N N ≤ (1 - Wb) / Wb * radialRef +
      (1 + C) * e₀ / W := by
    linarith only [hradial', hshift, herr]
  linarith only [htangent, mul_le_mul_of_nonneg_right htotal (sq_nonneg ‖Y‖)]

private theorem mixed_error_le (a b x : ℝ) (ha : 0 < a) :
    2 * b * x ≤ a / 2 * x ^ 2 + 2 * b ^ 2 / a := by
  have h : 0 ≤ (a * x - 2 * b) ^ 2 / (2 * a) :=
    div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) ha.le)
  calc
    2 * b * x ≤ 2 * b * x + (a * x - 2 * b) ^ 2 / (2 * a) := le_add_of_nonneg_right h
    _ = a / 2 * x ^ 2 + 2 * b ^ 2 / a := by field_simp [ha.ne']; ring

/-- Bound the full scalar expression in the core rate formula. The radial and conformal
losses are `radialLoss` and `conformalLoss`. Absorption retains half of `angular` and
costs `2 * e₀ ^ 2 / (angular * W)` inside the factor `w / W`. -/
theorem core_rate_lower_bound (D : LinearMap.BilinForm ℝ E) (hD : D.IsSymm)
    {N U gradw : E} {v W w wa e₀ angular radialLoss conformalLoss : ℝ}
    (hN : ‖N‖ = 1) (hW : 0 < W) (hw : 0 < w) (hWv : W = 1 - v ^ 2)
    (hU : ‖U‖ ^ 2 - ⟪v • N, U⟫_ℝ ^ 2 = w ^ 2 / W)
    (hangular : 0 < angular) (hradialLoss : 0 ≤ radialLoss)
    (hradial : -radialLoss ≤ D N N)
    (hmixed : ∀ Y : E, ⟪N, Y⟫_ℝ = 0 → |D N Y| ≤ e₀ * ‖Y‖)
    (hangularD : ∀ Y : E, ⟪N, Y⟫_ℝ = 0 →
      angular * ‖Y‖ ^ 2 ≤ D Y Y - (1 - W) / W * D N N * ‖Y‖ ^ 2)
    (hconformal : -conformalLoss ≤ -(wa / w) - 2 * ⟪v • N, gradw⟫_ℝ / W) :
    ∃ (z : ℝ) (Y : E), U = (w / √W) • ((z / √W) • N + Y) ∧
      ⟪N, Y⟫_ℝ = 0 ∧ z ^ 2 + ‖Y‖ ^ 2 = 1 ∧
      -conformalLoss + w / W * (angular / 2 * ‖Y‖ ^ 2 - radialLoss -
        2 * e₀ ^ 2 / (angular * W)) ≤
      -(wa / w) - 2 * ⟪v • N, gradw⟫_ℝ / W +
        (-(w / W ^ 2) * D (v • N) (v • N) + D U U / w) := by
  obtain ⟨z, Y, hUY, horth, hnorm⟩ := exists_core_rate_decomposition hN hW hw hWv hU
  refine ⟨z, Y, hUY, horth, hnorm, ?_⟩
  rw [core_rate_hessian_cancellation D hD hW hw hWv hUY hnorm]
  apply add_le_add hconformal (mul_le_mul_of_nonneg_left ?_ (div_nonneg hw.le hW.le))
  have hs := Real.sqrt_pos.2 hW
  have hz_sq : z ^ 2 ≤ 1 := by linarith only [hnorm, sq_nonneg ‖Y‖]
  have hz : |z| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).1
    rwa [sq_abs, one_pow]
  have hradial_term : -radialLoss ≤ z ^ 2 * D N N := calc
    -radialLoss ≤ z ^ 2 * (-radialLoss) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hz_sq) hradialLoss]
    _ ≤ z ^ 2 * D N N := mul_le_mul_of_nonneg_left hradial (sq_nonneg _)
  have hmixed_term : -(2 * z / √W * D N Y) ≤ 2 * (e₀ / √W) * ‖Y‖ := calc
    _ ≤ |2 * z / √W * D N Y| := neg_le_abs _
    _ = 2 / √W * (|z| * |D N Y|) := by
      rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num), abs_of_pos hs]
      ring
    _ ≤ 2 / √W * (1 * |D N Y|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz (abs_nonneg _)) (by positivity)
    _ ≤ 2 * (e₀ / √W) * ‖Y‖ := by
      rw [one_mul]
      calc
        _ ≤ 2 / √W * (e₀ * ‖Y‖) := mul_le_mul_of_nonneg_left (hmixed Y horth) (by positivity)
        _ = _ := by ring
  have hloss : 2 * (e₀ / √W) ^ 2 / angular = 2 * e₀ ^ 2 / (angular * W) := by
    rw [div_pow, Real.sq_sqrt hW.le]
    ring
  have habsorb := mixed_error_le angular (e₀ / √W) ‖Y‖ hangular
  rw [hloss] at habsorb
  linarith only [hradial_term, hmixed_term, habsorb, hangularD Y horth]

end NLW
