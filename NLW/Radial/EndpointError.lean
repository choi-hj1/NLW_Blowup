module

public import NLW.Radial.CutScale
public import NLW.Radial.Expansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import NLW.Radial.Tail

/-! # Suppression of the initial discrepancy in radial transport -/

public section

open Filter Set
open scoped BigOperators Topology

namespace NLW

/-- If the ratio of the expansion scale to the positive radius is at most one,
the absolute expansion is bounded by the factorial sum times the inverse radius. -/
theorem abs_radialExpansion_le_factorial_sum (n : ℕ) {D r : ℝ}
    (hD : 0 ≤ D) (hr : 0 < r) (hDr : D ≤ r) :
    |radialExpansion D n r| ≤
      (1 / r) * ∑ i ∈ Finset.range (n + 1), (i.factorial : ℝ) := by
  have hnonneg : 0 ≤ radialExpansion D n r := by
    unfold radialExpansion
    exact Finset.sum_nonneg fun i _ =>
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hD _)) (pow_nonneg hr.le _)
  rw [abs_of_nonneg hnonneg, radialExpansion, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc
    _ = ((i.factorial : ℝ) / r) * (D / r) ^ i := by
      rw [div_pow, pow_succ r]
      field_simp [hr.ne', pow_ne_zero i hr.ne']
    _ ≤ ((i.factorial : ℝ) / r) * 1 :=
      mul_le_mul_of_nonneg_left
        (pow_le_one₀ (div_nonneg hD hr.le) ((div_le_one hr).mpr hDr))
        (div_nonneg (Nat.cast_nonneg _) hr.le)
    _ = _ := by rw [mul_one, div_eq_mul_inv, one_div, mul_comm]

/-- Above the radial cutoff, every fixed order of the expansion and the
initial inverse-epsilon bound are absorbed by the exponential transport tail. -/
theorem eventually_radial_endpoint_error_le_pow (n m : ℕ) {ℓ D : ℝ}
    (hℓ : 0 < ℓ) (hD : 0 < D) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ R : ℝ, 1 / (8 * radialCut ε) ≤ R →
      (D / ε + |radialExpansion (2 * (ε ^ 2 * ℓ)) n (R / 2)|) *
        Real.exp (-R / (4 * (ε ^ 2 * ℓ))) ≤ ε ^ m := by
  let S : ℝ := ∑ i ∈ Finset.range (n + 1), (i.factorial : ℝ)
  let C := D + 16 * S
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hC : 0 < C := add_pos_of_pos_of_nonneg hD (mul_nonneg (by norm_num) hS)
  have htail := eventually_radial_tail_le_pow m 1 C hℓ
  have hεK := tendsto_mul_radialCut_zero.eventually (Iio_mem_nhds zero_lt_one)
  have hLK := (tendsto_sq_mul_radialCut_zero ℓ).eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 32))
  filter_upwards [htail, hεK, hLK, eventually_mem_nhdsWithin] with ε htailε hεK hLK hε
  intro R hR
  have hεpos : 0 < ε := hε
  let K := radialCut ε
  let L := ε ^ 2 * ℓ
  have hK : 0 < K := radialCut_pos hεpos
  have hL : 0 < L := mul_pos (pow_pos hεpos _) hℓ
  have hεK' : ε * K < 1 := hεK
  have hLK' : L * K < 1 / 32 := hLK
  have hcut : 0 < 8 * K := mul_pos (by norm_num) hK
  have hRpos : 0 < R := (one_div_pos.mpr hcut).trans_le hR
  have h4L : 4 * L ≤ R := by
    refine ((le_div_iff₀ hcut).mpr ?_).trans hR
    calc
      (4 * L) * (8 * K) = 32 * (L * K) := by ring
      _ ≤ 1 := by linarith only [hLK']
  have hRinv : 1 / (R / 2) ≤ 16 / ε := by
    calc
      _ = 2 / R := by rw [one_div_div]
      _ ≤ 2 / (1 / (8 * K)) :=
        div_le_div_of_nonneg_left (by norm_num) (one_div_pos.mpr hcut) hR
      _ = 16 * K := by rw [div_div_eq_mul_div, div_one]; ring
      _ ≤ _ := by
        apply (le_div_iff₀ hεpos).mpr
        rw [mul_right_comm, mul_assoc]
        linarith only [hεK']
  have hExpansion : |radialExpansion (2 * L) n (R / 2)| ≤ (16 / ε) * S :=
    (abs_radialExpansion_le_factorial_sum n (mul_nonneg zero_le_two hL.le)
      (half_pos hRpos) (by linarith only [h4L])).trans
      (mul_le_mul_of_nonneg_right hRinv hS)
  have hEnvelope : D / ε + |radialExpansion (2 * L) n (R / 2)| ≤ |C| * (1 / ε) ^ 1 := by
    calc
      _ ≤ D / ε + (16 / ε) * S := add_le_add le_rfl hExpansion
      _ = _ := by rw [abs_of_pos hC, pow_one]; dsimp only [C]; ring
  have hcut_tail : 1 / (16 * ε ^ (-(1 / 32 : ℝ))) ≤ R := by
    have heq : ε ^ (-(1 / 32 : ℝ)) = K := by
      change _ = radialCut ε
      rw [radialCut, neg_div]
    rw [heq]
    exact (div_le_div_of_nonneg_left zero_le_one hcut (by linarith only [hK])).trans hR
  exact (mul_le_mul_of_nonneg_right hEnvelope (Real.exp_nonneg _)).trans (htailε R hcut_tail)

end NLW
