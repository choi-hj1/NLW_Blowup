module

public import NLW.Angular.HighHeat
public import NLW.Angular.SourceProjection
import NLW.Angular.LargeScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Rescaling and uniform bounds for the forward source heat symbol -/

public section

open scoped ContDiff

namespace NLW

/-- Multiplying the spectral scale by a square root multiplies each eigenvalue
by the radicand. -/
theorem zonalEigen_sqrt_mul {s : ℝ} (hs : 0 ≤ s) (r : ℝ) (l : ℕ) :
    zonalEigen (Real.sqrt s * r) l = s * zonalEigen r l := by
  simp only [zonalEigen, mul_pow, Real.sq_sqrt hs]
  ring

/-- Rescale the forward source multiplier to the fixed high-pass cutoff.
The equality holds termwise, so it needs no regularity of the source. -/
theorem tsum_forward_heatSourceMode_eq_zonalHighHeat (f : ℝ → Space → ℝ)
    {b t : ℝ} (hbt : 0 < b + t) (r x : ℝ) (y : UnitSphere) :
    (∑' l : ℕ, Real.exp (-zonalEigen r l * (x - t)) *
        (1 - spectralCutoff ((b + t) * zonalEigen r l)) * heatSourceMode f y l t) =
      zonalHighHeat (Real.sqrt (b + t) * r) ((x - t) / (b + t))
        (fun z : UnitSphere => f t (z : Space)) y := by
  rw [zonalHighHeat]
  refine tsum_congr fun l => ?_
  rw [zonalEigen_sqrt_mul hbt.le]
  have hexp : -((b + t) * zonalEigen r l) * ((x - t) / (b + t)) =
      -zonalEigen r l * (x - t) := by
    field_simp [hbt.ne']
  rw [hexp, heatSourceMode, zonalIntegral]
  ring

/-- At positive forward time the source multiplier has polynomial decay
of arbitrary order, uniformly in the spectral scale and both times. -/
theorem exists_abs_tsum_forward_heatSourceMode_le (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r b t x : ℝ}, 0 < r → 0 < b + t → t < x →
      ∀ {f : ℝ → Space → ℝ}, Continuous (fun z : UnitSphere => f t (z : Space)) →
        ∀ {M : ℝ}, (∀ z : UnitSphere, |f t (z : Space)| ≤ M) → ∀ y : UnitSphere,
          |∑' l : ℕ, Real.exp (-zonalEigen r l * (x - t)) *
              (1 - spectralCutoff ((b + t) * zonalEigen r l)) * heatSourceMode f y l t| ≤
            C * M * ((b + t) / (b + x)) ^ j := by
  obtain ⟨C, hC, hbound⟩ := exists_zonalHighHeat_bound_all_scales j
  refine ⟨C, hC, ?_⟩
  intro r b t x hr hbt htx f hf M hM y
  rw [tsum_forward_heatSourceMode_eq_zonalHighHeat f hbt]
  have htime : 0 < (x - t) / (b + t) := div_pos (sub_pos.mpr htx) hbt
  have hratio : 1 + (x - t) / (b + t) = (b + x) / (b + t) := by
    rw [one_add_div hbt.ne']
    congr 1
    ring
  simpa only [hratio, div_eq_mul_inv (C * M), ← inv_pow, inv_div] using
    hbound (mul_pos (Real.sqrt_pos.mpr hbt) hr) htime hf hM y

/-- At coincident times, the smooth source's high-pass series sums to the source
minus the finite low-pass operator, provided the degree cutoff contains the low modes. -/
theorem hasSum_forward_heatSourceMode_diagonal {f : ℝ → Space → ℝ} {t h : ℝ}
    (hf : ContDiff ℝ ∞ (f t)) (hh : 0 < h) {L : ℕ} (hL : 2 ≤ (L : ℝ) * h)
    (y : UnitSphere) :
    HasSum (fun l : ℕ => (1 - spectralCutoff (zonalEigen h l)) * heatSourceMode f y l t)
      (f t (y : Space) - zonalLowHeat L h 0 (fun z : UnitSphere => f t (z : Space)) y) := by
  let low (l : ℕ) := spectralCutoff (zonalEigen h l) * heatSourceMode f y l t
  have hzero (l : ℕ) (hl : l ∉ Finset.range L) : low l = 0 := by
    have hl' : L ≤ l := Nat.le_of_not_gt (fun hlt => hl (Finset.mem_range.mpr hlt))
    have hprod : 2 ≤ (l : ℝ) * h :=
      hL.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl') hh.le)
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hprod 2
    have hcut : spectralCutoff (zonalEigen h l) = 0 := by
      apply spectralCutoff_eq_zero
      refine le_trans ?_ (le_abs_self _)
      unfold zonalEigen
      nlinarith only [hsq, mul_nonneg (sq_nonneg h) (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
    simp only [low, hcut, zero_mul]
  have hlow : HasSum low (zonalLowHeat L h 0 (fun z : UnitSphere => f t (z : Space)) y) := by
    rw [zonalLowHeat, zonalApply_eq_sum_legendre_integrals _ _
      (f := fun z : UnitSphere => f t (z : Space))
      (hf.continuous.comp continuous_subtypeVal) y]
    simp only [mul_zero, Real.exp_zero, one_mul]
    have hsum : HasSum low (∑ l ∈ Finset.range L, low l) :=
      hasSum_sum_of_ne_finset_zero hzero
    convert hsum using 1
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [low, heatSourceMode, zonalIntegral]
    ring
  simpa only [sub_mul, one_mul, low] using (hasSum_heatSourceMode hf y).sub hlow

/-- Smooth spatial slices have a uniform bound on the diagonal of the
forward source multiplier. -/
theorem exists_abs_tsum_forward_heatSourceMode_diagonal_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r b t : ℝ}, 0 < r → 0 < b + t →
      ∀ {f : ℝ → Space → ℝ}, ContDiff ℝ ∞ (f t) →
        ∀ {M : ℝ}, (∀ z : UnitSphere, |f t (z : Space)| ≤ M) → ∀ y : UnitSphere,
          |∑' l : ℕ, (1 - spectralCutoff ((b + t) * zonalEigen r l)) *
              heatSourceMode f y l t| ≤ C * M := by
  obtain ⟨C, hC, hbound⟩ := exists_zonalLowHeat_bound_all_scales
  refine ⟨1 + C, add_nonneg zero_le_one hC, ?_⟩
  intro r b t hr hbt f hf M hM y
  have hh : 0 < Real.sqrt (b + t) * r := mul_pos (Real.sqrt_pos.mpr hbt) hr
  obtain ⟨L, hL, hlow⟩ := hbound hh
  simp_rw [← zonalEigen_sqrt_mul hbt.le]
  rw [(hasSum_forward_heatSourceMode_diagonal hf hh hL y).tsum_eq]
  calc
    _ ≤ |f t (y : Space)| + |zonalLowHeat L (Real.sqrt (b + t) * r) 0
        (fun z : UnitSphere => f t (z : Space)) y| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (f t (y : Space)) (-zonalLowHeat L
        (Real.sqrt (b + t) * r) 0 (fun z : UnitSphere => f t (z : Space)) y)
    _ ≤ M + C * M := add_le_add (hM y)
      (hlow (by simp) (hf.continuous.comp continuous_subtypeVal) hM y)
    _ = (1 + C) * M := by rw [add_mul, one_mul]

end NLW
