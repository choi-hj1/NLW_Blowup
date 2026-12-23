module

public import NLW.Angular.LayerEquation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Pointwise coefficient bounds for the short layer

A common error budget controls the moving inward tilt, inward velocity and
radial derivative, normalized graph curvature, and graph speed.
-/

public section

namespace NLW

private theorem layer_inv_product_bounds {Uin U δ : ℝ}
    (hsmall : δ ≤ 1 / 4) (hUin : |Uin - 1| ≤ δ) (hU : |U - 1| ≤ 2 * δ) :
    0 < Uin ∧ 0 < U ∧ 1 / (Uin * U) ≤ 4 ∧ |1 / (Uin * U) - 1| ≤ 16 * δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hUin
  have hin : (1 / 2 : ℝ) ≤ Uin := by linarith only [(abs_le.mp hUin).1, hsmall]
  have hout : (1 / 2 : ℝ) ≤ U := by linarith only [(abs_le.mp hU).1, hsmall]
  have hin_pos : 0 < Uin := by linarith only [hin]
  have hout_pos : 0 < U := by linarith only [hout]
  have hin_upper : Uin ≤ 3 / 2 := by linarith only [(abs_le.mp hUin).2, hsmall]
  have hprod : (1 / 4 : ℝ) ≤ Uin * U := by
    calc
      _ = (1 / 2 : ℝ) * (1 / 2) := by norm_num
      _ ≤ _ := mul_le_mul hin hout (by norm_num) hin_pos.le
  have hprod_pos := mul_pos hin_pos hout_pos
  have hcross : |Uin * (U - 1)| ≤ 3 * δ := by
    rw [abs_mul, abs_of_pos hin_pos]
    calc
      _ ≤ (3 / 2 : ℝ) * (2 * δ) :=
        mul_le_mul hin_upper hU (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have hdiff : |1 - Uin * U| ≤ 4 * δ := by
    rw [abs_sub_comm]
    calc
      _ = |Uin * (U - 1) + (Uin - 1)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith only [hcross, hUin]
  refine ⟨hin_pos, hout_pos, ?_, ?_⟩
  · exact (one_div_le_one_div_of_le (by norm_num) hprod).trans_eq (by norm_num)
  · rw [show 1 / (Uin * U) - 1 = (1 - Uin * U) / (Uin * U) by
          rw [sub_div, div_self hprod_pos.ne'],
      abs_div, abs_of_pos hprod_pos]
    apply (div_le_iff₀ hprod_pos).2
    calc
      _ ≤ 4 * δ := hdiff
      _ = 16 * δ * (1 / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by linarith only [hδ])

/-- Scalar estimates for the coefficients of the exact layer subtraction.
The inputs are the negative normalized inward tilt, negative normalized
graph Laplacian, actual inward radial derivative, and graph speed.
The curvature and inward radial derivative each contribute one copy of
the charge to the leading reaction coefficient. -/
theorem layer_coefficient_bounds {ε δ Uin U u tilt curvature radial dB Γ Z M N : ℝ}
    (hsmall : δ ≤ 1 / 4)
    (hUin : |Uin - 1| ≤ δ) (hu : Uin - U = ε ^ 2 * u)
    (hu_bound : |u| ≤ M) (hdecrement : ε ^ 2 * M ≤ δ)
    (htilt : |tilt - Γ| ≤ δ) (hcurvature : |curvature - Z| ≤ δ)
    (hradial : |radial - (-1 + Z)| ≤ δ) (hspeed : |dB - 1| ≤ δ) (hZ : |Z| ≤ N) :
    0 < Uin ∧ 0 < U ∧
      |(tilt + u / (Uin * U)) - (Γ + u)| ≤ (1 + 16 * M) * δ ∧
      |dB * (curvature + radial / (Uin * U)) - (-1 + 2 * Z)| ≤
        (33 + 26 * N) * δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hUin
  have hshift : |Uin - U| ≤ δ := by
    rw [hu, abs_mul, abs_of_nonneg (sq_nonneg ε)]
    exact (mul_le_mul_of_nonneg_left hu_bound (sq_nonneg ε)).trans hdecrement
  have hU : |U - 1| ≤ 2 * δ := by
    have h := abs_sub_le U Uin 1
    rw [abs_sub_comm U Uin] at h
    linarith only [h, hshift, hUin]
  obtain ⟨hin_pos, hout_pos, hinv_upper, hinv⟩ := layer_inv_product_bounds hsmall hUin hU
  refine ⟨hin_pos, hout_pos, ?_, ?_⟩
  · calc
      _ = |(tilt - Γ) + u * (1 / (Uin * U) - 1)| := by congr 1; ring
      _ ≤ |tilt - Γ| + |u * (1 / (Uin * U) - 1)| := abs_add_le _ _
      _ ≤ δ + M * (16 * δ) := by
        rw [abs_mul]
        exact add_le_add htilt (mul_le_mul hu_bound hinv (abs_nonneg _)
          ((abs_nonneg u).trans hu_bound))
      _ = _ := by ring
  · have hinv_nonneg := one_div_nonneg.mpr (mul_pos hin_pos hout_pos).le
    have hN : 0 ≤ N := (abs_nonneg _).trans hZ
    have hlead_radial : |(-1 : ℝ) + Z| ≤ 1 + N := by
      calc
        _ ≤ |(-1 : ℝ)| + |Z| := abs_add_le _ _
        _ ≤ _ := by simpa only [abs_neg, abs_one] using add_le_add (le_refl (1 : ℝ)) hZ
    have hradial_error :
        |radial / (Uin * U) - (-1 + Z)| ≤ (20 + 16 * N) * δ := by
      calc
        _ = |(radial - (-1 + Z)) * (1 / (Uin * U)) +
            (-1 + Z) * (1 / (Uin * U) - 1)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ δ * 4 + (1 + N) * (16 * δ) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hinv_nonneg]
          exact add_le_add (mul_le_mul hradial hinv_upper hinv_nonneg hδ)
            (mul_le_mul hlead_radial hinv (abs_nonneg _) (by linarith only [hN]))
        _ = _ := by ring
    have hreaction :
        |curvature + radial / (Uin * U) - (-1 + 2 * Z)| ≤ (21 + 16 * N) * δ := by
      calc
        _ = |(curvature - Z) + (radial / (Uin * U) - (-1 + Z))| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ δ + (20 + 16 * N) * δ := add_le_add hcurvature hradial_error
        _ = _ := by ring
    have hspeed_abs : |dB| ≤ 3 / 2 := by
      calc
        _ = |(dB - 1) + 1| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := by rw [abs_one]; linarith only [hspeed, hsmall]
    have hlead_reaction : |(-1 : ℝ) + 2 * Z| ≤ 1 + 2 * N := by
      calc
        _ ≤ |(-1 : ℝ)| + |2 * Z| := abs_add_le _ _
        _ ≤ _ := by
          rw [abs_neg, abs_one, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
          exact add_le_add (le_refl (1 : ℝ))
            (mul_le_mul_of_nonneg_left hZ (show (0 : ℝ) ≤ 2 by norm_num))
    calc
      _ = |dB * (curvature + radial / (Uin * U) - (-1 + 2 * Z)) +
          (dB - 1) * (-1 + 2 * Z)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ (3 / 2) * ((21 + 16 * N) * δ) + δ * (1 + 2 * N) := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul hspeed_abs hreaction (abs_nonneg _) (by norm_num))
          (mul_le_mul hspeed hlead_reaction (abs_nonneg _) hδ)
      _ ≤ _ := by nlinarith only [hδ]

/-- The time coefficient has a positive uniform lower bound if its leading
value has a positive margin and the error consumes at most half that margin. -/
theorem layer_time_coefficient_lower_bound {A Γ u γ η : ℝ}
    (hγ : 0 < γ) (hleading : γ ≤ Γ + u) (herror : |A - (Γ + u)| ≤ η)
    (hsmall : η ≤ γ / 2) :
    0 < γ / 2 ∧ γ / 2 ≤ A := by
  exact ⟨half_pos hγ, by linarith only [hleading, (abs_le.mp herror).1, hsmall]⟩

/-- The coefficient bounds for the actual graph traces and directional
derivatives in `flat_graph_layer_equation`. The curvature input compares
the graph Laplacian to `-4 * ε ^ 2 * Z` from the leading graph profile.
The estimates are uniform wherever the input budgets and the bounds on
`u` and `Z` hold with common constants. A positive margin for `Γ + u`
also gives a positive lower bound for the exact time coefficient. -/
theorem flat_graph_layer_coefficient_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R Rin : ℝ × E → ℝ) (B : ℝ → E → ℝ) (x D0 Y1 Y2 : E)
    {ε r dB Γ Z K M N : ℝ} (hε : ε ≠ 0)
    (hsmall : ε * K ≤ 1 / 4) (hdecrement : ε ^ 2 * M ≤ ε * K)
    (hspeed : |dB - 1| ≤ ε * K) (hZ : |Z| ≤ N) :
    let P := (B r x, x)
    let U := R P
    let Uin := Rin P
    let u := (Uin - U) / ε ^ 2
    let Ein := graphTilt ε (B r x) Uin (fderiv ℝ (B r) x D0)
      (fderiv ℝ (B r) x Y1, fderiv ℝ (B r) x Y2)
    let y2B := graphSecond (B r) x Y1 + graphSecond (B r) x Y2
    let A := -Ein / ε ^ 2 + u / (Uin * U)
    let c := dB * (-y2B / (4 * ε ^ 2) + fderiv ℝ Rin P (1, 0) / (Uin * U))
    |Uin - 1| ≤ ε * K →
    |u| ≤ M →
    |-Ein / ε ^ 2 - Γ| ≤ ε * K →
    |y2B + 4 * ε ^ 2 * Z| ≤ (4 * ε ^ 2) * (ε * K) →
    |fderiv ℝ Rin P (1, 0) - (-1 + Z)| ≤ ε * K →
    0 < Uin ∧ 0 < U ∧
      |A - (Γ + u)| ≤ (1 + 16 * M) * (ε * K) ∧
      |c - (-1 + 2 * Z)| ≤ (33 + 26 * N) * (ε * K) ∧
      (∀ {γ : ℝ}, 0 < γ → γ ≤ Γ + u → (1 + 16 * M) * (ε * K) ≤ γ / 2 →
        0 < γ / 2 ∧ γ / 2 ≤ A) := by
  intro P U Uin u Ein y2B A c hUin hu_bound htilt hgraph hradial
  have hu : Uin - U = ε ^ 2 * u := by
    change Uin - U = ε ^ 2 * ((Uin - U) / ε ^ 2)
    rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero 2 hε)]
  have hden : 0 < 4 * ε ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hε)
  have hcurvature : |-y2B / (4 * ε ^ 2) - Z| ≤ ε * K := by
    rw [show -y2B / (4 * ε ^ 2) - Z = -(y2B + 4 * ε ^ 2 * Z) / (4 * ε ^ 2) by
          field_simp
          ring, abs_div, abs_neg, abs_of_pos hden]
    exact (div_le_iff₀ hden).2 (hgraph.trans_eq (mul_comm _ _))
  obtain ⟨hin_pos, hout_pos, hA, hc⟩ :=
    layer_coefficient_bounds hsmall hUin hu hu_bound hdecrement htilt hcurvature
      hradial hspeed hZ
  refine ⟨hin_pos, hout_pos, hA, hc, ?_⟩
  intro γ hγ hleading herror
  exact layer_time_coefficient_lower_bound hγ hleading hA herror

end NLW
