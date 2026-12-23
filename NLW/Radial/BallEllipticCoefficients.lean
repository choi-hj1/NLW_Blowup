module

public import NLW.Radial.BallEllipticCalculus
public import NLW.Radial.BallEllipticData
public import NLW.Radial.BallEllipticEven

import NLW.Oscillator.LowTransferSmooth
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Derivatives of the velocity field near the center of the ball

Section 5.1, (5.1), and Section 5.5 (the elliptic part of (5.44)). The theorem
`exists_velocity_jets_near_center` bounds the derivatives of the velocity field through order `n`,
in a unit chart at points near the center of the ball, by a multiple of a bound on the derivatives
of the odd radial velocity `v` through order `2 n + 1` on `[0, 1]`. The field is recovered from the
even function `v r / sinh r`. Only the velocity field near the center is treated here; for the
coefficients of `L_b` see `BallEllipticRegular` and `BallEllipticEventual`.
-/

public section

open Filter Metric Set
open scoped ContDiff RealInnerProductSpace Topology

namespace NLW

/-- Bounds of the derivatives of a profile are bounds of derivatives at each point. -/
theorem ballPointJetLe_real_iff {n : ℕ} {f : ℝ → ℝ} {s Λ : ℝ} :
    BallPointJetLe n f s Λ ↔ ∀ j ≤ n, |iteratedDeriv j f s| ≤ Λ := by
  simp only [BallPointJetLe, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]

private theorem chartRadius_nonneg (y x : Space) : 0 ≤ acousticChartRadius y x :=
  Real.arsinh_nonneg_iff.mpr (norm_nonneg _)

/-- The profile `v r / sinh r` of the velocity field. -/
private noncomputable def velocityProfile (v : ℝ → ℝ) (r : ℝ) : ℝ := dslope v 0 r * (sinhc r)⁻¹

private theorem contDiff_sinhc_inv : ContDiff ℝ ∞ fun r : ℝ => (sinhc r)⁻¹ :=
  contDiff_sinhc.inv fun r => (sinhc_pos r).ne'

private theorem contDiff_velocityProfile {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (velocityProfile v) := (contDiff_dslope_zero hv).mul contDiff_sinhc_inv

private theorem even_dslope {v : ℝ → ℝ} (ho : Function.Odd v) : Function.Even (dslope v 0) := by
  intro r
  rcases eq_or_ne r 0 with rfl | hr
  · rw [neg_zero]
  · rw [dslope_of_ne _ (neg_ne_zero.mpr hr), dslope_of_ne _ hr, slope_def_field, slope_def_field,
      ho r, ho.map_zero, sub_zero, sub_zero, sub_zero, sub_zero, neg_div_neg_eq]

private theorem even_velocityProfile {v : ℝ → ℝ} (ho : Function.Odd v) :
    Function.Even (velocityProfile v) := fun r => by
  simp only [velocityProfile, even_dslope ho r, sinhc_even r]

private theorem abs_iteratedDeriv_dslope_le {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) {j : ℕ} {B : ℝ}
    (hB : ∀ s ∈ Icc (0 : ℝ) 1, |iteratedDeriv (j + 1) v s| ≤ B) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    |iteratedDeriv j (dslope v 0) r| ≤ B := by
  rw [iteratedDeriv_dslope_zero_eq_intervalIntegral hv j]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := B)
    (f := fun t => t ^ j * iteratedDeriv (j + 1) v (t * r)) (by
      intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      have hm : t * r ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg ht.1.le hr.1,
        (mul_le_of_le_one_left hr.1 ht.2).trans hr.2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht.1.le j)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht.1.le ht.2)).trans (hB _ hm))
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using h

private theorem exists_fixed_profile_bound {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, BallPointJetLe n f s C := by
  choose A hA using fun j : ℕ => (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (m := j) (by simp)).continuousOn
  refine ⟨∑ j ∈ Finset.range (n + 1), |A j|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun s hs i hi => (hA i s hs).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun j => |A j|) (fun j _ => abs_nonneg _)
    (Finset.mem_range.mpr (by omega))

/-- The derivatives of the velocity field in a unit chart near the center of the
ball. The field is smooth through the center. -/
theorem exists_velocity_jets_near_center (n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v →
    Function.Odd v → ∀ B : ℝ, (∀ j ≤ 2 * n + 1, ∀ s ∈ Icc (0 : ℝ) 1, |iteratedDeriv j v s| ≤ B) →
    ∀ x y : Space, ‖x‖ ≤ 1 → ‖joinedHyperboloidBoost x y‖ ≤ 1 →
      BallPointJetLe n (acousticChartVelocity v y) x (C * B) := by
  obtain ⟨E, hE, he⟩ := exists_iteratedFDeriv_even_chartRadius_le n
  obtain ⟨S, hS, hs⟩ := exists_fixed_profile_bound contDiff_sinhc_inv (2 * n)
  obtain ⟨H, hH, hh⟩ := exists_fixed_profile_bound Real.contDiff_cosh (2 * n)
  let P := 2 ^ (2 * n) * S
  let Q := 2 ^ (2 * n) * (P * H)
  refine ⟨2 ^ n * (E * Q) + 2 ^ n * (E * P * Real.sinh 2), by
    have := Real.sinh_nonneg_iff.mpr (zero_le_two (α := ℝ)); positivity, ?_⟩
  intro v hv ho B hB x y hx hxy
  have hp := contDiff_velocityProfile hv
  have hpe := even_velocityProfile ho
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Nat.zero_le _) 0 ⟨le_rfl, zero_le_one⟩)
  have hr : max 1 (acousticChartRadius y x) = 1 := max_eq_left (by
    refine (Real.arsinh_le_arsinh.mpr hxy).trans ?_
    rw [← Real.sinh_le_sinh, Real.sinh_arsinh]
    exact Real.self_le_sinh_iff.mpr zero_le_one)
  have h₁ (s : ℝ) (hs' : s ∈ Icc (0 : ℝ) 1) : BallPointJetLe (2 * n) (velocityProfile v) s (P * B) := by
    have h := BallPointJetLe.mul (n := 2 * n) (x := s) (Λ := B) (contDiff_dslope_zero hv)
      contDiff_sinhc_inv (ballPointJetLe_real_iff.mpr fun j hj =>
        abs_iteratedDeriv_dslope_le hv (fun t ht => hB (j + 1) (by omega) t ht) hs') (hs s hs')
    exact h.mono le_rfl (by simp only [P]; ring_nf; exact le_rfl)
  have h₂ (s : ℝ) (hs' : s ∈ Icc (0 : ℝ) 1) :
      BallPointJetLe (2 * n) (fun r => velocityProfile v r * Real.cosh r) s (Q * B) := by
    have h := (h₁ s hs').mul hp Real.contDiff_cosh (hh s hs')
    exact h.mono le_rfl (by simp only [Q]; ring_nf; exact le_rfl)
  have k₁ : BallPointJetLe n (fun z => velocityProfile v (acousticChartRadius y z)) x (E * (P * B)) :=
    he _ hp hpe x y _ hx fun j hj s hs₀ hs₁ =>
      ballPointJetLe_real_iff.mp (h₁ s ⟨hs₀, hs₁.trans_eq hr⟩) j hj
  have hce : Function.Even fun r => velocityProfile v r * Real.cosh r := fun r => by
    simp only [hpe r, Real.cosh_neg]
  have k₂ : BallPointJetLe n
      (fun z => velocityProfile v (acousticChartRadius y z) * Real.cosh (acousticChartRadius y z)) x
      (E * (Q * B)) :=
    he _ (hp.mul Real.contDiff_cosh) hce x y _ hx fun j hj s hs₀ hs₁ =>
      ballPointJetLe_real_iff.mp (h₂ s ⟨hs₀, hs₁.trans_eq hr⟩) j hj
  have hid : BallPointJetLe n (fun z : Space => z) x 1 := by
    intro i hi
    rcases i with _ | i
    · rw [norm_iteratedFDeriv_zero]; exact hx
    · have h₀ : fderiv ℝ (fun z : Space => z) = fun _ => ContinuousLinearMap.id ℝ Space :=
        funext fun z => fderiv_fun_id
      rw [← norm_iteratedFDeriv_fderiv, h₀]
      exact (BallPointJetLe.const i x _ i le_rfl).trans ContinuousLinearMap.norm_id_le
  have c₁ := contDiff_even_comp_acousticChartRadius hp hpe y
  have c₂ := contDiff_even_comp_acousticChartRadius (hp.mul Real.contDiff_cosh) hce y
  have hy := norm_center_le_of_boost_le_one hx hxy
  have hform : acousticChartVelocity v y = fun z =>
      (velocityProfile v (acousticChartRadius y z) * Real.cosh (acousticChartRadius y z)) • z -
        velocityProfile v (acousticChartRadius y z) • y := by
    funext z
    simp only [acousticChartVelocity, velocityProfile, div_eq_mul_inv, smul_sub, smul_smul]
  rw [hform]
  have h := (k₂.smul c₂ contDiff_id hid).sub (c₂.smul contDiff_id) (c₁.smul contDiff_const)
    (k₁.smul c₁ (contDiff_const (c := y)) ((BallPointJetLe.const n x y).mono le_rfl hy))
  exact h.mono le_rfl (by ring_nf; exact le_rfl)

end NLW
