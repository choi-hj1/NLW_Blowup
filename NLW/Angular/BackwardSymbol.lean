module

public import NLW.Angular.HighHeat
public import NLW.Angular.SourceProjection
import NLW.Angular.LargeScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The backward low-frequency symbol for the spherical heat source -/

public section

open scoped BigOperators

namespace NLW

/-- A degree cutoff with `2 ≤ L * h` contains every nonzero low-pass mode. -/
theorem spectralCutoff_zonalEigen_eq_zero_of_le {L l : ℕ} {h : ℝ}
    (hh : 0 ≤ h) (hL : 2 ≤ (L : ℝ) * h) (hl : L ≤ l) :
    spectralCutoff (zonalEigen h l) = 0 := by
  have hprod : 2 ≤ (l : ℝ) * h :=
    hL.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hh)
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hprod 2
  apply spectralCutoff_eq_zero
  unfold zonalEigen
  rw [abs_of_nonneg (by positivity)]
  nlinarith only [hsq, mul_nonneg (sq_nonneg h) (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]

/-- Rescaling the eigenvalue by `b + t` identifies the backward source multiplier
with the zonal low-pass heat operator at negative rescaled time. -/
theorem tsum_backward_heatSourceMode_eq_zonalLowHeat {f : ℝ → Space → ℝ}
    {r b x t : ℝ} (hf : Continuous (f t)) (hr : 0 < r) (hb : 1 ≤ b)
    (hx : 0 ≤ x) (hxt : x ≤ t) {L : ℕ}
    (hL : 2 ≤ (L : ℝ) * (Real.sqrt (b + t) * r)) (y : UnitSphere) :
    (∑' l : ℕ, Real.exp (zonalEigen r l * (t - x)) *
      spectralCutoff ((b + t) * zonalEigen r l) * heatSourceMode f y l t) =
      zonalLowHeat L (Real.sqrt (b + t) * r) (-(t - x) / (b + t))
        (fun z : UnitSphere => f t (z : Space)) y := by
  have hbt : 0 < b + t := by linarith only [hb, hx.trans hxt]
  have hh : 0 < Real.sqrt (b + t) * r := mul_pos (Real.sqrt_pos.mpr hbt) hr
  have heig (l : ℕ) : zonalEigen (Real.sqrt (b + t) * r) l = (b + t) * zonalEigen r l := by
    simp only [zonalEigen, mul_pow, Real.sq_sqrt hbt.le]
    ring
  rw [tsum_eq_sum (s := Finset.range L)]
  · have hslice : Continuous (fun z : UnitSphere => f t (z : Space)) :=
      hf.comp continuous_subtypeVal
    rw [zonalLowHeat, zonalApply_eq_sum_legendre_integrals _ _ hslice y]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hexp : -((b + t) * zonalEigen r l) * (-(t - x) / (b + t)) =
        zonalEigen r l * (t - x) := by
      field_simp [hbt.ne']
    rw [heig, hexp, heatSourceMode, zonalIntegral]
    ring
  · intro l hl
    have hl' : L ≤ l := Nat.le_of_not_lt fun h => hl (Finset.mem_range.mpr h)
    rw [← heig, spectralCutoff_zonalEigen_eq_zero_of_le hh.le hL hl', mul_zero, zero_mul]

/-- The backward low-frequency source multiplier is uniformly bounded by a
constant times the spatial supremum bound on the source slice. -/
theorem exists_abs_tsum_backward_heatSourceMode_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℝ → Space → ℝ} {r b x t : ℝ},
      Continuous (f t) → 0 < r → 1 ≤ b → 0 ≤ x → x ≤ t →
      ∀ {M : ℝ}, (∀ z : UnitSphere, |f t (z : Space)| ≤ M) → ∀ y : UnitSphere,
        |∑' l : ℕ, Real.exp (zonalEigen r l * (t - x)) *
          spectralCutoff ((b + t) * zonalEigen r l) * heatSourceMode f y l t| ≤ C * M := by
  obtain ⟨C, hC, hbound⟩ := exists_zonalLowHeat_bound_all_scales
  refine ⟨C, hC, ?_⟩
  intro f r b x t hf hr hb hx hxt M hM y
  have hbt : 0 < b + t := by linarith only [hb, hx.trans hxt]
  have hh : 0 < Real.sqrt (b + t) * r := mul_pos (Real.sqrt_pos.mpr hbt) hr
  have htime : |-(t - x) / (b + t)| ≤ 1 := by
    rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hxt) hbt.le)]
    exact (div_le_one hbt).mpr (by linarith only [hb, hx])
  obtain ⟨L, hL, hlow⟩ := hbound hh
  rw [tsum_backward_heatSourceMode_eq_zonalLowHeat hf hr hb hx hxt hL y]
  exact hlow htime (hf.comp continuous_subtypeVal) hM y

end NLW
