module

public import NLW.Angular.HeatSplit

import NLW.Angular.LowHeat
import NLW.Angular.LowMode
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform short-time control of the full zonal heat operator -/

public section

open MeasureTheory
open scoped BigOperators ContDiff

namespace NLW

/-- The full spherical heat series is uniformly bounded at every positive time
up to one, independently of the spectral scale. Rescaling time reduces the
bound to the low-frequency cutoff and dyadic heat shells at time one. -/
theorem exists_abs_tsum_full_heat_le_of_le_one :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {h t : ℝ}, 0 < h → h ≤ 1 / 2 → 0 < t → t ≤ 1 →
        ∀ {f : UnitSphere → ℝ}, Continuous f → ∀ {M : ℝ}, (∀ z, |f z| ≤ M) →
        ∀ y : UnitSphere,
          |∑' l : ℕ, (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen h l) * t) *
            (∫ z : UnitSphere, legendre l (inner ℝ (y : Space) (z : Space)) * f z ∂sphereProb)| ≤ C * M := by
  obtain ⟨C, hC, hshell⟩ := exists_tsum_abs_heatShell_le 0
  obtain ⟨B, hB, hcut⟩ := exists_spectralCutoff_derivative_bounds
  let C₀ : ℝ := 30618000000 * (16 * B * Real.exp 2)
  have hC₀ : 0 ≤ C₀ := by
    have hB₀ : 0 ≤ B := zero_le_one.trans hB
    positivity
  refine ⟨C₀ + C, add_nonneg hC₀ hC, ?_⟩
  intro h t hh hh₂ ht ht₁ f hf M hM y
  let r := Real.sqrt t * h
  have hr : 0 < r := mul_pos (Real.sqrt_pos.mpr ht) hh
  have hr₂ : r ≤ 1 / 2 := by
    have hs : Real.sqrt t ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht₁
    exact (mul_le_of_le_one_left hh.le hs).trans hh₂
  have heig (l : ℕ) : zonalEigen r l = zonalEigen h l * t := by
    simp only [zonalEigen, r, mul_pow, Real.sq_sqrt ht.le]
    ring
  obtain ⟨L, _, hLlo, hLhi⟩ := exists_zonal_low_mode_cutoff hr hr₂
  let I (l : ℕ) :=
    ∫ z : UnitSphere, legendre l (inner ℝ (y : Space) (z : Space)) * f z ∂sphereProb
  let w (l : ℕ) := (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen r l))
  let c (l : ℕ) := spectralCutoff (zonalEigen r l)
  let P (l : ℕ) := w l * c l * I l
  let G (l : ℕ) := w l * (1 - c l) * I l
  have hI (l : ℕ) : |I l| ≤ M := by
    have hp (z : UnitSphere) : ‖legendre l (inner ℝ (y : Space) (z : Space)) * f z‖ ≤ M := by
      have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
      have hz : ‖(z : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
      have hi := abs_real_inner_le_norm (y : Space) (z : Space)
      rw [hy, hz, one_mul] at hi
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_legendre_le_one l hi)).trans (hM z)
    simpa only [I, Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := sphereProb) (Filter.Eventually.of_forall hp)
  have hw (l : ℕ) : 0 ≤ w l := by dsimp only [w]; positivity
  have hmajorant : Summable (fun l => w l * M) := by
    simpa only [w, pow_zero, mul_one] using
      (summable_zonalHeat_weighted hr zero_lt_one 0 0).mul_right M
  have hsum {d : ℕ → ℝ} (hd : ∀ l, d l ∈ Set.Icc 0 1) :
      Summable (fun l => w l * d l * I l) := by
    apply hmajorant.of_norm_bounded
    intro l
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg (hw l), abs_mul,
      abs_of_nonneg (hd l).1]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (abs_nonneg _) (hd l).2).trans (hI l)) (hw l)
  have hcut_range (l : ℕ) : c l ∈ Set.Icc 0 1 := spectralCutoff_mem_Icc _
  have hPsum : Summable P := hsum hcut_range
  have hGsum : Summable G :=
    hsum fun l => ⟨sub_nonneg.mpr (hcut_range l).2, sub_le_self _ (hcut_range l).1⟩
  have hfull : (∑' l : ℕ, (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen h l) * t) * I l) =
      (∑' l, P l) + ∑' l, G l := by
    rw [← hPsum.tsum_add hGsum]
    refine tsum_congr fun l => ?_
    simp only [P, G, w, heig, neg_mul]
    ring
  have hPfin : (∑' l, P l) =
      zonalApply L (fun l => Real.exp (-(zonalEigen r l)) * c l) f y := by
    rw [tsum_eq_sum (s := Finset.range L)]
    · rw [zonalApply_eq_sum_legendre_integrals _ _ hf y]
      refine Finset.sum_congr rfl fun l _ => ?_
      dsimp only [P, w, I]
      ring
    · intro l hl
      have hL : L ≤ l := le_of_not_gt fun hlt => hl (Finset.mem_range.mpr hlt)
      have hrl : 2 ≤ (l : ℝ) * r :=
        hLlo.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL) hr.le)
      have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hrl 2
      have hzero : c l = 0 := by
        apply spectralCutoff_eq_zero
        rw [abs_of_nonneg (by unfold zonalEigen; positivity)]
        unfold zonalEigen
        nlinarith only [hs, mul_nonneg (sq_nonneg r) (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
      simp only [P, hzero, mul_zero, zero_mul]
  have hPlow : |∑' l, P l| ≤ C₀ * M := by
    rw [hPfin]
    have hzero (x : ℝ) (hx : 2 ≤ x) : spectralCutoff x = 0 :=
      spectralCutoff_eq_zero (hx.trans (le_abs_self x))
    simpa only [C₀, c, neg_one_mul] using
      abs_zonalApply_exp_mul_compact_symbol_le (contDiff_spectralCutoff.of_le (by simp)) hzero
        (fun x _ => hcut x) (by norm_num : |(-1 : ℝ)| ≤ 1) hr hr₂ hLlo hLhi hf hM y
  have hGhigh : |∑' l, G l| ≤ C * M := by
    have heq : (∑' j, heatShell L r 1 j f y) = ∑' l, G l := by
      simpa only [G, w, I, c, mul_one] using
        tsum_heatShell_eq_tsum_high_pass hr hr₂ hLlo hLhi zero_lt_one hf y
    rw [← heq]
    have hnorm : Summable (fun j => ‖heatShell L r 1 j f y‖) := by
      simpa only [Real.norm_eq_abs] using summable_abs_heatShell hr hr₂ hLlo hLhi hf hM zero_lt_one y
    refine (by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm :
      |∑' j, heatShell L r 1 j f y| ≤ ∑' j, |heatShell L r 1 j f y|).trans ?_
    simpa only [pow_zero, div_one] using hshell hr hr₂ hLlo hLhi hf hM le_rfl y
  change |∑' l : ℕ, (2 * (l : ℝ) + 1) * Real.exp (-(zonalEigen h l) * t) * I l| ≤ _
  rw [hfull, add_mul]
  exact (abs_add_le _ _).trans (add_le_add hPlow hGhigh)

end NLW
