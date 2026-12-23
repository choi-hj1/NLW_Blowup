module

public import NLW.Angular.HighHeat
import NLW.Angular.ShortHeat
import NLW.Angular.LowMode
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Zonal heat estimates at all positive spectral scales -/

public section

open Filter MeasureTheory
open scoped BigOperators ContDiff

namespace NLW

private theorem abs_legendre_integral_le {f : UnitSphere → ℝ} {M : ℝ}
    (hM : ∀ z, |f z| ≤ M) (y : UnitSphere) (l : ℕ) :
    |∫ z : UnitSphere, legendre l (inner ℝ (y : Space) (z : Space)) * f z ∂sphereProb| ≤ M := by
  have hpoint (z : UnitSphere) : ‖legendre l (inner ℝ (y : Space) (z : Space)) * f z‖ ≤ M := by
    have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
    have hz : ‖(z : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
    have hinner := abs_real_inner_le_norm (y : Space) (z : Space)
    rw [hy, hz, one_mul] at hinner
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_legendre_le_one l hinner)).trans (hM z)
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := sphereProb) (Eventually.of_forall hpoint)

private theorem zonalEigen_half_le {h : ℝ} (hh : 1 / 2 ≤ h) (l : ℕ) :
    zonalEigen (1 / 2) l ≤ zonalEigen h l := by
  unfold zonalEigen
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hh 2) (by positivity))
    (by positivity)

/-- At spectral scales at least one half, the low-frequency cutoff vanishes
from degree three onward. -/
theorem spectralCutoff_zonalEigen_eq_zero_of_three_le {h : ℝ} (hh : 1 / 2 ≤ h)
    {l : ℕ} (hl : 3 ≤ l) : spectralCutoff (zonalEigen h l) = 0 := by
  apply spectralCutoff_eq_zero
  refine le_trans ?_ ((zonalEigen_half_le hh l).trans (le_abs_self _))
  have hl' : (3 : ℝ) ≤ l := by exact_mod_cast hl
  unfold zonalEigen
  nlinarith only [hl', mul_nonneg (sub_nonneg.mpr hl') (show 0 ≤ (l : ℝ) by positivity)]

/-- At spectral scales at least one half the first three degrees suffice to
control the low-pass operator for either sign of time. -/
theorem abs_zonalLowHeat_three_le {h t : ℝ} (hh : 1 / 2 ≤ h) (ht : |t| ≤ 1)
    {f : UnitSphere → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ z, |f z| ≤ M)
    (y : UnitSphere) : |zonalLowHeat 3 h t f y| ≤ (9 * Real.exp 2) * M := by
  have hM₀ := (abs_nonneg _).trans (hM y)
  rw [zonalLowHeat, zonalApply_eq_sum_legendre_integrals _ _ hf y]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ l ∈ Finset.range 3, (2 * (l : ℝ) + 1) * (Real.exp 2 * M) := by
      refine Finset.sum_le_sum fun l _ => ?_
      have heig : 0 ≤ zonalEigen h l := by unfold zonalEigen; positivity
      by_cases hcut : 2 ≤ zonalEigen h l
      · have hzero := spectralCutoff_eq_zero (hcut.trans (le_abs_self _))
        rw [hzero, mul_zero, mul_zero, zero_mul, abs_zero]
        positivity
      · have he : Real.exp (-(zonalEigen h l) * t) ≤ Real.exp 2 := by
          apply Real.exp_le_exp.mpr
          rw [neg_mul, ← mul_neg]
          exact (mul_le_of_le_one_right heig (by linarith only [(abs_le.mp ht).1])).trans
            (le_of_not_ge hcut)
        have ha := spectralCutoff_mem_Icc (zonalEigen h l)
        simp only [abs_mul, abs_of_nonneg (show 0 ≤ 2 * (l : ℝ) + 1 by positivity),
          abs_of_pos (Real.exp_pos _), abs_of_nonneg ha.1]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_of_le_one_right (Real.exp_pos _).le ha.2 |>.trans he)
            (abs_legendre_integral_le hM y l) (abs_nonneg _) (Real.exp_pos _).le)
          (by positivity)
    _ = _ := by norm_num [Finset.sum_range_succ]; ring

/-- The fourth term of the larger finite low pass vanishes at large scales. -/
theorem zonalLowHeat_four_eq_three {h : ℝ} (hh : 1 / 2 ≤ h) (t : ℝ)
    {f : UnitSphere → ℝ} (hf : Continuous f) (y : UnitSphere) :
    zonalLowHeat 4 h t f y = zonalLowHeat 3 h t f y := by
  simp only [zonalLowHeat, zonalApply_eq_sum_legendre_integrals _ _ hf y]
  rw [show (4 : ℕ) = 3 + 1 by decide, Finset.sum_range_succ,
    spectralCutoff_zonalEigen_eq_zero_of_three_le hh (le_refl 3), mul_zero, mul_zero,
    zero_mul, add_zero]

private noncomputable def zonalHeatMajorant (l : ℕ) : ℝ :=
  (2 * (l : ℝ) + 1) * Real.exp (-zonalEigen (1 / 2) l)

private theorem summable_zonalHeatMajorant : Summable zonalHeatMajorant := by
  unfold zonalHeatMajorant
  simpa only [pow_zero, mul_one] using
    (summable_zonalHeat_weighted (r := 1 / 2) (s := 1) (by norm_num) (by norm_num) 0 0)

private theorem zonalHeatMajorant_nonneg (l : ℕ) : 0 ≤ zonalHeatMajorant l := by
  unfold zonalHeatMajorant
  positivity

private theorem abs_tsum_heat_modes_le {h t : ℝ} {a : ℕ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hcoeff : ∀ l, |Real.exp (-(zonalEigen h l) * t) * a l| ≤
      Real.exp (-zonalEigen (1 / 2) l) * D)
    {f : UnitSphere → ℝ} {M : ℝ} (hM : ∀ z, |f z| ≤ M) (y : UnitSphere) :
    |∑' l : ℕ, (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen h l) * t) * a l *
      (∫ z : UnitSphere, legendre l (inner ℝ (y : Space) (z : Space)) * f z ∂sphereProb)| ≤
        (∑' l, zonalHeatMajorant l) * (D * M) := by
  let g (l : ℕ) := (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen h l) * t) * a l *
    (∫ z : UnitSphere, legendre l (inner ℝ (y : Space) (z : Space)) * f z ∂sphereProb)
  have hM₀ := (abs_nonneg _).trans (hM y)
  have hmajor (l : ℕ) : |g l| ≤ zonalHeatMajorant l * (D * M) := by
    have hdeg : 0 ≤ 2 * (l : ℝ) + 1 := by positivity
    calc
      |g l| = (2 * (l : ℝ) + 1) * (|Real.exp (-(zonalEigen h l) * t) * a l| *
           |∫ z : UnitSphere, legendre l (inner ℝ (y : Space) (z : Space)) * f z ∂sphereProb|) := by
        dsimp only [g]
        rw [mul_assoc (2 * (l : ℝ) + 1), abs_mul, abs_mul, abs_of_nonneg hdeg, mul_assoc]
      _ ≤ (2 * (l : ℝ) + 1) * ((Real.exp (-zonalEigen (1 / 2) l) * D) * M) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (hcoeff l) (abs_legendre_integral_le hM y l) (abs_nonneg _)
            (mul_nonneg (Real.exp_pos _).le hD)) hdeg
      _ = _ := by unfold zonalHeatMajorant; ring
  have hsum := summable_zonalHeatMajorant.mul_right (D * M)
  have hnorm : Summable (fun l => ‖g l‖) :=
    hsum.of_nonneg_of_le (fun _ => norm_nonneg _) (by simpa only [Real.norm_eq_abs] using hmajor)
  change |∑' l, g l| ≤ _
  calc
    _ ≤ ∑' l, ‖g l‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' l, zonalHeatMajorant l * (D * M) :=
      Summable.tsum_le_tsum (by simpa only [Real.norm_eq_abs] using hmajor) hnorm hsum
    _ = _ := tsum_mul_right

/-- The full heat series is bounded uniformly over all positive scales and times. -/
theorem exists_abs_tsum_full_heat_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h t : ℝ}, 0 < h → 0 < t →
      ∀ {f : UnitSphere → ℝ}, Continuous f → ∀ {M : ℝ}, (∀ z, |f z| ≤ M) →
        ∀ y : UnitSphere,
          |∑' l : ℕ, (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen h l) * t) *
            (∫ z : UnitSphere, legendre l (inner ℝ (y : Space) (z : Space)) * f z ∂sphereProb)| ≤ C * M := by
  obtain ⟨C, hC, hsmall⟩ := exists_abs_tsum_full_heat_le_of_le_one
  let A := ∑' l, zonalHeatMajorant l
  refine ⟨max C A, hC.trans (le_max_left _ _), ?_⟩
  intro h t hh ht f hf M hM y
  let r := Real.sqrt t * h
  have hr : 0 < r := mul_pos (Real.sqrt_pos.mpr ht) hh
  have heig (l : ℕ) : zonalEigen r l = zonalEigen h l * t := by
    simp only [zonalEigen, r, mul_pow, Real.sq_sqrt ht.le]
    ring
  have hM₀ := (abs_nonneg _).trans (hM y)
  by_cases hr₂ : r ≤ 1 / 2
  · have hs := hsmall hr hr₂ zero_lt_one le_rfl hf hM y
    simp only [mul_one, heig, neg_mul] at hs ⊢
    exact hs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hM₀)
  · have hcoeff (l : ℕ) : |Real.exp (-(zonalEigen h l) * t) * (1 : ℝ)| ≤
          Real.exp (-zonalEigen (1 / 2) l) * 1 := by
        rw [mul_one, mul_one, abs_of_pos (Real.exp_pos _), neg_mul, ← heig]
        exact Real.exp_le_exp.mpr (neg_le_neg (zonalEigen_half_le (le_of_not_ge hr₂) l))
    have hs := abs_tsum_heat_modes_le (a := fun _ => 1) zero_le_one hcoeff hM y
    simp only [mul_one, one_mul] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hM₀)

private theorem exists_zonalHighHeat_bound_large_of_one_le (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h t : ℝ}, 1 / 2 ≤ h → 1 ≤ t →
      ∀ {f : UnitSphere → ℝ} {M : ℝ}, (∀ z, |f z| ≤ M) → ∀ y : UnitSphere,
        |zonalHighHeat h t f y| ≤ C * M / (1 + t) ^ k := by
  let A := ∑' l, zonalHeatMajorant l
  have hA : 0 ≤ A := tsum_nonneg zonalHeatMajorant_nonneg
  refine ⟨A * (Real.exp 2 * k.factorial), by positivity, ?_⟩
  intro h t hh ht f M hM y
  have hM₀ := (abs_nonneg _).trans (hM y)
  have hcoeff (l : ℕ) : |Real.exp (-(zonalEigen h l) * t) * (1 - spectralCutoff (zonalEigen h l))| ≤
      Real.exp (-zonalEigen (1 / 2) l) * Real.exp (1 - t) := by
    have heig : 0 ≤ zonalEigen h l := by unfold zonalEigen; positivity
    by_cases hgap : zonalEigen h l ≤ 1
    · rw [spectralCutoff_eq_one (by rwa [abs_of_nonneg heig]), sub_self, mul_zero, abs_zero]
      positivity
    · have ha := spectralCutoff_mem_Icc (zonalEigen h l)
      have ha₀ : 0 ≤ 1 - spectralCutoff (zonalEigen h l) := sub_nonneg.mpr ha.2
      have ha₁ : 1 - spectralCutoff (zonalEigen h l) ≤ 1 := sub_le_self _ ha.1
      rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le ha₀), ← Real.exp_add]
      refine (mul_le_of_le_one_right (Real.exp_pos _).le ha₁).trans (Real.exp_le_exp.mpr ?_)
      have hs := mul_le_mul_of_nonneg_right (le_of_not_ge hgap) (sub_nonneg.mpr ht)
      linarith only [hs, zonalEigen_half_le hh l]
  have hs := abs_tsum_heat_modes_le (Real.exp_pos _).le hcoeff hM y
  have hbase : 0 < 1 + t := by linarith only [ht]
  have hfact : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hpow := (div_le_iff₀ hfact).mp (Real.pow_div_factorial_le_exp (1 + t) hbase.le k)
  apply (le_div_iff₀ (pow_pos hbase k)).mpr
  calc
    |zonalHighHeat h t f y| * (1 + t) ^ k ≤ (A * (Real.exp (1 - t) * M)) * (1 + t) ^ k :=
      mul_le_mul_of_nonneg_right hs (pow_nonneg hbase.le _)
    _ = (A * M) * (Real.exp (1 - t) * (1 + t) ^ k) := by ring
    _ ≤ (A * M) * (Real.exp (1 - t) * (Real.exp (1 + t) * k.factorial)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le) (mul_nonneg hA hM₀)
    _ = A * (Real.exp 2 * k.factorial) * M := by
      rw [← mul_assoc (Real.exp (1 - t)), ← Real.exp_add, show 1 - t + (1 + t) = 2 by ring]
      ring

/-- The high-pass heat estimate is uniform over all positive scales and times. -/
theorem exists_zonalHighHeat_bound_all_scales (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h t : ℝ}, 0 < h → 0 < t →
      ∀ {f : UnitSphere → ℝ}, Continuous f → ∀ {M : ℝ}, (∀ z, |f z| ≤ M) →
        ∀ y : UnitSphere, |zonalHighHeat h t f y| ≤ C * M / (1 + t) ^ k := by
  obtain ⟨C, hC, hsmall⟩ := exists_zonalHighHeat_bound k
  obtain ⟨D, _, hlong⟩ := exists_zonalHighHeat_bound_large_of_one_le k
  obtain ⟨E, hE, hfull⟩ := exists_abs_tsum_full_heat_le
  let F := (2 : ℝ) ^ k * (E + 9 * Real.exp 2)
  let A := max C (max D F)
  refine ⟨A, hC.trans (le_max_left _ _), ?_⟩
  intro h t hh ht f hf M hM y
  have hM₀ := (abs_nonneg _).trans (hM y)
  have hden : 0 < (1 + t) ^ k := by positivity
  by_cases hh₂ : h ≤ 1 / 2
  · exact (hsmall hh hh₂ ht hf hM y).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hM₀) hden.le)
  · have hh₂' : 1 / 2 ≤ h := le_of_not_ge hh₂
    by_cases ht₁ : 1 ≤ t
    · exact (hlong hh₂' ht₁ hM y).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_left D F).trans (le_max_right _ _)) hM₀) hden.le)
    · have hs : |zonalHighHeat h t f y| ≤ (E + 9 * Real.exp 2) * M := by
        have hL : 2 ≤ (4 : ℕ) * h := by norm_num; linarith only [hh₂']
        rw [zonalHighHeat_eq_full_sub_low hh ht hL hf hM y, zonalLowHeat_four_eq_three hh₂' t hf y]
        have hshort : |t| ≤ 1 := by
          rw [abs_of_pos ht]
          exact le_of_not_ge ht₁
        have habs (x z : ℝ) : |x - z| ≤ |x| + |z| := by
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-z)
        exact ((habs _ _).trans
          (add_le_add (hfull hh ht hf hM y) (abs_zonalLowHeat_three_le hh₂' hshort hf hM y))).trans_eq
            (add_mul _ _ _).symm
      apply (le_div_iff₀ hden).mpr
      calc
        _ ≤ ((E + 9 * Real.exp 2) * M) * (2 : ℝ) ^ k :=
          mul_le_mul hs (pow_le_pow_left₀ (by positivity) (by linarith only [le_of_not_ge ht₁]) k)
            hden.le (by positivity)
        _ = F * M := by dsimp only [F]; ring
        _ ≤ A * M := mul_le_mul_of_nonneg_right
          ((le_max_right D F).trans (le_max_right _ _)) hM₀

/-- At every positive scale, a finite sum containing all the low modes is
uniformly bounded for time of magnitude at most one. -/
theorem exists_zonalLowHeat_bound_all_scales :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, 0 < h → ∃ L : ℕ, 2 ≤ (L : ℝ) * h ∧
      ∀ {t : ℝ}, |t| ≤ 1 → ∀ {f : UnitSphere → ℝ}, Continuous f →
        ∀ {M : ℝ}, (∀ z, |f z| ≤ M) → ∀ y : UnitSphere, |zonalLowHeat L h t f y| ≤ C * M := by
  obtain ⟨B, hB, hbound⟩ := exists_spectralCutoff_derivative_bounds
  let C := 30618000000 * (16 * B * Real.exp 2)
  refine ⟨max C (9 * Real.exp 2), (by positivity : (0 : ℝ) ≤ 9 * Real.exp 2).trans (le_max_right _ _), ?_⟩
  intro h hh
  by_cases hh₂ : h ≤ 1 / 2
  · obtain ⟨L, _, hLlo, hLhi⟩ := exists_zonal_low_mode_cutoff hh hh₂
    refine ⟨L, hLlo, ?_⟩
    intro t ht f hf M hM y
    have hzero (x : ℝ) (hx : 2 ≤ x) : spectralCutoff x = 0 :=
      spectralCutoff_eq_zero (hx.trans (le_abs_self x))
    have htime : |-t| ≤ 1 := by rwa [abs_neg]
    have hs := abs_zonalApply_exp_mul_compact_symbol_le
      (contDiff_spectralCutoff.of_le (by simp)) hzero (fun x _ => hbound x) htime
      hh hh₂ hLlo hLhi hf hM y
    have hs' : |zonalLowHeat L h t f y| ≤ C * M := by
      unfold zonalLowHeat
      simpa only [neg_mul, mul_comm t (zonalEigen h _)] using hs
    exact hs'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ((abs_nonneg _).trans (hM y)))
  · have hh₂' : 1 / 2 ≤ h := le_of_not_ge hh₂
    refine ⟨4, by norm_num; linarith only [hh₂'], ?_⟩
    intro t ht f hf M hM y
    rw [zonalLowHeat_four_eq_three hh₂' t hf y]
    exact (abs_zonalLowHeat_three_le hh₂' ht hf hM y).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ((abs_nonneg _).trans (hM y)))

end NLW
