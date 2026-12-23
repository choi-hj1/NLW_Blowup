module

public import NLW.Angular.HeatSplit
public import NLW.Angular.LowHeat
import NLW.Angular.LowMode
import NLW.Angular.ShortHeat
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform estimates for the high-pass zonal heat operator -/

public section

open Filter MeasureTheory
open scoped BigOperators

namespace NLW

/-- The heat operator with the initial low-frequency cutoff removed. -/
@[expose] noncomputable def zonalHighHeat (h t : ℝ) (f : UnitSphere → ℝ) (y : UnitSphere) : ℝ :=
  ∑' l : ℕ, (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen h l) * t) *
    (1 - spectralCutoff (zonalEigen h l)) *
    (∫ z : UnitSphere, legendre l (inner ℝ (y : Space) (z : Space)) * f z ∂sphereProb)

/-- The exponentially weighted low-frequency cutoff at the original spectral scale. -/
@[expose] noncomputable def zonalLowHeat (L : ℕ) (h t : ℝ) (f : UnitSphere → ℝ)
    (y : UnitSphere) : ℝ :=
  zonalApply L (fun l => Real.exp (-(zonalEigen h l) * t) * spectralCutoff (zonalEigen h l)) f y

private theorem summable_zonal_heat_test_coeff {h t : ℝ} (hh : 0 < h) (ht : 0 < t)
    {a : ℕ → ℝ} (ha : ∀ l, |a l| ≤ 1) {f : UnitSphere → ℝ} {M : ℝ}
    (hM : ∀ z, |f z| ≤ M) (y : UnitSphere) :
    Summable (fun l : ℕ => (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen h l) * t) * a l *
      (∫ z : UnitSphere, legendre l (inner ℝ (y : Space) (z : Space)) * f z ∂sphereProb)) := by
  let w (l : ℕ) := (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen h l) * t)
  have hsum : Summable (fun l => w l * M) := by
    simpa only [w, pow_zero, mul_one] using (summable_zonalHeat_weighted hh ht 0 0).mul_right M
  refine hsum.of_norm_bounded fun l => ?_
  have hI : |∫ z : UnitSphere, legendre l (inner ℝ (y : Space) (z : Space)) * f z ∂sphereProb| ≤ M := by
    have hpoint (z : UnitSphere) : ‖legendre l (inner ℝ (y : Space) (z : Space)) * f z‖ ≤ M := by
      have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
      have hz : ‖(z : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
      have hinner := abs_real_inner_le_norm (y : Space) (z : Space)
      rw [hy, hz, one_mul] at hinner
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_legendre_le_one l hinner)).trans (hM z)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := sphereProb) (Eventually.of_forall hpoint)
  have hw : 0 ≤ w l := by dsimp only [w]; positivity
  change ‖w l * a l * _‖ ≤ w l * M
  rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg hw, abs_mul]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) (ha l)).trans hI) hw

/-- The high-pass operator is the full heat series minus the compact low-pass
operator for any degree cutoff large enough to contain the low modes. -/
theorem zonalHighHeat_eq_full_sub_low {h t : ℝ} (hh : 0 < h) (ht : 0 < t)
    {L : ℕ} (hLlo : 2 ≤ (L : ℝ) * h)
    {f : UnitSphere → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ z, |f z| ≤ M) (y : UnitSphere) :
    zonalHighHeat h t f y =
      (∑' l : ℕ, (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen h l) * t) *
        (∫ z : UnitSphere, legendre l (inner ℝ (y : Space) (z : Space)) * f z ∂sphereProb)) -
      zonalLowHeat L h t f y := by
  let w (l : ℕ) := (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen h l) * t)
  let I (l : ℕ) := ∫ z : UnitSphere, legendre l (inner ℝ (y : Space) (z : Space)) * f z ∂sphereProb
  let a (l : ℕ) := spectralCutoff (zonalEigen h l)
  have hfull : Summable (fun l => w l * I l) := by
    simpa only [w, I, mul_one] using
      summable_zonal_heat_test_coeff hh ht (a := fun _ => 1) (fun _ => by simp) hM y
  have hlow : Summable (fun l => w l * a l * I l) :=
    summable_zonal_heat_test_coeff hh ht (a := a)
      (fun l => abs_le.mpr ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (spectralCutoff_mem_Icc _).1,
        (spectralCutoff_mem_Icc _).2⟩) hM y
  have hsupport (l : ℕ) (hl : L ≤ l) : a l = 0 := by
    have hprod : 2 ≤ (l : ℝ) * h :=
      hLlo.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hh.le)
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hprod 2
    apply spectralCutoff_eq_zero
    unfold zonalEigen
    rw [abs_of_nonneg (by positivity)]
    nlinarith only [hsq, mul_nonneg (sq_nonneg h) (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have hlow_eq : (∑' l, w l * a l * I l) = zonalLowHeat L h t f y := by
    rw [tsum_eq_sum (s := Finset.range L)]
    · rw [zonalLowHeat, zonalApply_eq_sum_legendre_integrals _ _ hf y]
      refine Finset.sum_congr rfl fun l _ => ?_
      dsimp only [w, a, I]
      ring
    · intro l hl
      rw [hsupport l (le_of_not_gt fun h => hl (Finset.mem_range.mpr h)), mul_zero, zero_mul]
  change (∑' l, w l * (1 - a l) * I l) = (∑' l, w l * I l) - zonalLowHeat L h t f y
  simp only [mul_sub, mul_one, sub_mul]
  rw [hfull.tsum_sub hlow, hlow_eq]

/-- The compact low-pass heat operator stays uniformly bounded up to time one. -/
theorem exists_zonalLowHeat_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} {h : ℝ}, 0 < h → h ≤ 1 / 2 →
      2 ≤ (L : ℝ) * h → (L : ℝ) * h ≤ 3 →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → ∀ {f : UnitSphere → ℝ}, Continuous f →
        ∀ {M : ℝ}, (∀ z, |f z| ≤ M) → ∀ y : UnitSphere, |zonalLowHeat L h t f y| ≤ C * M := by
  obtain ⟨B, hB, hbound⟩ := exists_spectralCutoff_derivative_bounds
  refine ⟨30618000000 * (16 * B * Real.exp 2), by positivity, ?_⟩
  intro L h hh hh₂ hLlo hLhi t ht ht₁ f hf M hM y
  have hzero (x : ℝ) (hx : 2 ≤ x) : spectralCutoff x = 0 :=
    spectralCutoff_eq_zero (hx.trans (le_abs_self x))
  have htime : |-t| ≤ 1 := by rwa [abs_neg, abs_of_nonneg ht]
  have hs := abs_zonalApply_exp_mul_compact_symbol_le
    (contDiff_spectralCutoff.of_le (by simp)) hzero (fun x _ => hbound x) htime
    hh hh₂ hLlo hLhi hf hM y
  unfold zonalLowHeat
  simpa only [neg_mul, mul_comm t (zonalEigen h _)] using hs

/-- The high-pass heat operator decays uniformly at each polynomial rate for
times at least one, independently of the positive spectral scale. -/
theorem exists_zonalHighHeat_bound_of_one_le (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, 0 < h → h ≤ 1 / 2 →
      ∀ {t : ℝ}, 1 ≤ t → ∀ {f : UnitSphere → ℝ}, Continuous f →
        ∀ {M : ℝ}, (∀ z, |f z| ≤ M) → ∀ y : UnitSphere,
          |zonalHighHeat h t f y| ≤ C * M / (1 + t) ^ k := by
  obtain ⟨C, hC, hbound⟩ := exists_tsum_abs_heatShell_le k
  refine ⟨C, hC, ?_⟩
  intro h hh hh₂ t ht f hf M hM y
  obtain ⟨L, _, hLlo, hLhi⟩ := exists_zonal_low_mode_cutoff hh hh₂
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hs := summable_abs_heatShell hh hh₂ hLlo hLhi hf hM ht₀ y
  unfold zonalHighHeat
  rw [← tsum_heatShell_eq_tsum_high_pass hh hh₂ hLlo hLhi ht₀ hf y]
  have hnorm : |∑' j, heatShell L h t j f y| ≤ ∑' j, |heatShell L h t j f y| := by
    simpa only [Real.norm_eq_abs] using
      norm_tsum_le_tsum_norm (f := fun j => heatShell L h t j f y) (by simpa only [Real.norm_eq_abs] using hs)
  exact hnorm.trans (hbound hh hh₂ hLlo hLhi hf hM ht y)

/-- The high-pass heat operator is uniformly bounded for positive times up to one. -/
theorem exists_zonalHighHeat_bound_of_le_one :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, 0 < h → h ≤ 1 / 2 →
      ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ {f : UnitSphere → ℝ}, Continuous f →
        ∀ {M : ℝ}, (∀ z, |f z| ≤ M) → ∀ y : UnitSphere, |zonalHighHeat h t f y| ≤ C * M := by
  obtain ⟨C, hC, hfull⟩ := exists_abs_tsum_full_heat_le_of_le_one
  obtain ⟨D, hD, hlow⟩ := exists_zonalLowHeat_bound
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  intro h hh hh₂ t ht ht₁ f hf M hM y
  obtain ⟨L, _, hLlo, hLhi⟩ := exists_zonal_low_mode_cutoff hh hh₂
  rw [zonalHighHeat_eq_full_sub_low hh ht hLlo hf hM y]
  have habs (x z : ℝ) : |x - z| ≤ |x| + |z| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-z)
  exact ((habs _ _).trans
    (add_le_add (hfull hh hh₂ ht ht₁ hf hM y) (hlow hh hh₂ hLlo hLhi ht.le ht₁ hf hM y))).trans_eq
      (add_mul _ _ _).symm

/-- The high-pass heat operator has a uniform bound at any fixed polynomial
order of time decay, valid for all positive times. -/
theorem exists_zonalHighHeat_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, 0 < h → h ≤ 1 / 2 →
      ∀ {t : ℝ}, 0 < t → ∀ {f : UnitSphere → ℝ}, Continuous f →
        ∀ {M : ℝ}, (∀ z, |f z| ≤ M) → ∀ y : UnitSphere,
          |zonalHighHeat h t f y| ≤ C * M / (1 + t) ^ k := by
  obtain ⟨C, hC, hlarge⟩ := exists_zonalHighHeat_bound_of_one_le k
  obtain ⟨D, hD, hsmall⟩ := exists_zonalHighHeat_bound_of_le_one
  let A := max C ((2 : ℝ) ^ k * D)
  refine ⟨A, hC.trans (le_max_left _ _), ?_⟩
  intro h hh hh₂ t ht f hf M hM y
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM y)
  have hden : 0 < (1 + t) ^ k := by positivity
  rcases le_total 1 t with ht₁ | ht₁
  · exact (hlarge hh hh₂ ht₁ hf hM y).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hM₀) hden.le)
  · apply (le_div_iff₀ hden).mpr
    calc
      _ ≤ (D * M) * (2 : ℝ) ^ k :=
        mul_le_mul (hsmall hh hh₂ ht ht₁ hf hM y)
          (pow_le_pow_left₀ (by positivity) (by linarith only [ht₁]) k)
          hden.le (mul_nonneg hD hM₀)
      _ = ((2 : ℝ) ^ k * D) * M := by ring
      _ ≤ A * M := mul_le_mul_of_nonneg_right (le_max_right _ _) hM₀

end NLW
