module

public import NLW.Angular.IncidentSeries

import NLW.Angular.BurgersSquare
import NLW.Angular.LabelDistinct
import NLW.Angular.LineAverage
import NLW.Angular.LineOrthogonality
import NLW.Angular.MeanSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # The angular mean of the squared incident field

The first sourced mean uses the square of the incident field. Distinct incident
directions give vanishing mixed terms, and the diagonal contributions are the
full-period square integrals of the damped Burgers profiles.
-/

public section

open scoped BigOperators ContDiff Interval

namespace NLW

/-- The normalized angular mean of the squared incident field is half the sum of
the squared damped amplitudes at their backward spatial footpoints. The formula
holds at each point of the slab with quarter-bounded angular displacement. -/
theorem angularMean_qIn_sq {N Λ : ℕ} (hN : 0 < N) {δ : ℝ} {lam : ℝ × ℝ → ℝ}
    (hQ : ∀ i, IsIncidentWave N (Λ : ℝ) δ lam i (incidentWave N Λ lam i))
    {κ : ℝ} (hκ : 1 - δ ≤ κ) (y : ℝ × ℝ) (x : ℝ)
    (hquarter : ∀ i : AngularIndex N,
      |angularTemporal N i * incidentAmplitude N Λ lam (y - (κ - 1) • incidentVelocity N Λ i) *
        burgIntegral (angularDamping N Λ i) κ| ≤ 1 / 4) :
    angularMean (fun θ => qIn N Λ lam κ y θ x ^ 2) =
      (1 / 2) * ∑ i : AngularIndex N,
        (incidentAmplitude N Λ lam (y - (κ - 1) • incidentVelocity N Λ i) *
          Real.exp (-angularDamping N Λ i * (κ - 1))) ^ 2 := by
  let Q (i : AngularIndex N) (t : ℝ) := incidentWave N Λ lam i (κ, y, t)
  let φ (i : AngularIndex N) := angularOffset N i - angularRadial N Λ i * x
  let f (i : AngularIndex N) (θ : ℝ × ℝ) := Q i (angularPhase (angularLabel N i) (φ i) θ)
  have hsmooth (i : AngularIndex N) : ContDiff ℝ ∞ (Q i) := by
    simpa only [add_zero] using (hQ i).contDiff_angle_shift hκ y 0
  have hperiod (i : AngularIndex N) : Function.Periodic (Q i) (2 * Real.pi) :=
    ((hQ i).2.2.2.1 κ hκ y).1
  have hmean (i : AngularIndex N) : (∫ t in (0 : ℝ)..(2 * Real.pi), Q i t) = 0 :=
    ((hQ i).2.2.2.1 κ hκ y).2
  have hcontinuous (i : AngularIndex N) : Continuous (f i) :=
    (hsmooth i).continuous.comp (continuous_angularPhase _ _)
  have htotal (θ : ℝ × ℝ) : qIn N Λ lam κ y θ x = ∑ i, f i θ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f, Q, φ, angularPhase, add_sub_assoc]
  have hmixed {i j : AngularIndex N} (hij : i ≠ j) :
      angularMean (fun θ => f i θ * f j θ) = 0 :=
    angular_mean_mul_angular_phase_eq_zero_of_angular_label_det_ne_zero
      (q := (angularLabel N i, 0)) (r := (angularLabel N j, 0))
      (angular_label_det_ne_zero_of_ne hij) (hsmooth i) (hsmooth j)
      (hperiod i) (hperiod j) (hmean i) (hmean j) (φ i) (φ j)
  have hdiagonal (i : AngularIndex N) : angularMean (fun θ => f i θ * f i θ) =
      (1 / 2) * (incidentAmplitude N Λ lam (y - (κ - 1) • incidentVelocity N Λ i) *
        Real.exp (-angularDamping N Λ i * (κ - 1))) ^ 2 := by
    have hlabel : angularLabel N i ≠ 0 := fun h =>
      (angular_label_snd_pos hN i).ne' (congrArg Prod.snd h)
    have hsmall := (hquarter i).trans_lt (by norm_num : (1 : ℝ) / 4 < 1)
    have hsquare := integral_burgWave_sq hsmall
    have hp : Function.Periodic (fun t => Q i t ^ 2) (2 * Real.pi) :=
      fun t => congrArg (fun a : ℝ => a ^ 2) (hperiod i t)
    simp only [← pow_two, f]
    rw [angularMean_comp_angularPhase (f := fun t => Q i t ^ 2)
      ((hsmooth i).continuous.pow 2) hp hlabel (φ i),
      show (∫ t in (0 : ℝ)..(2 * Real.pi), Q i t ^ 2) = _ from hsquare]
    field_simp [Real.pi_ne_zero]
  calc
    _ = angularMean (fun θ => ∑ i, ∑ j, (1 : ℝ) * (f i θ * f j θ)) := by
      congr 1
      funext θ
      rw [htotal, pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum, one_mul]
    _ = ∑ i, ∑ j, (1 : ℝ) * angularMean (fun θ => f i θ * f j θ) :=
      angularMean_weighted_double_sum (fun _ _ => 1) (fun i j =>
        (hcontinuous i).mul (hcontinuous j))
    _ = _ := by
      simp only [one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
        (fun j _ hji => hmixed (Ne.symm hji)), hdiagonal i]

/-- One positive left extension, fixed before the choice of envelope, gives the
explicit incident-square mean for all slow points and radial phases. -/
theorem exists_incident_square_common_slab {N Λ : ℕ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    ∃ δ > (0 : ℝ), ∀ lam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ lam →
      (∀ y, lam y ∈ Set.Icc (0 : ℝ) 1) →
      ∀ κ : ℝ, 1 - δ ≤ κ → ∀ (y : ℝ × ℝ) (x : ℝ),
        angularMean (fun θ => qIn N Λ lam κ y θ x ^ 2) =
          (1 / 2) * ∑ i : AngularIndex N,
            (incidentAmplitude N Λ lam (y - (κ - 1) • incidentVelocity N Λ i) *
              Real.exp (-angularDamping N Λ i * (κ - 1))) ^ 2 := by
  have hΛreal : (4 : ℝ) ≤ Λ := Nat.cast_le.mpr hΛ
  have hNpos : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
  have hden : 0 < (Λ : ℝ) ^ 2 * (N : ℝ) :=
    mul_pos (pow_pos (zero_lt_four.trans_le hΛreal) 2) (Nat.cast_pos.mpr hNpos)
  obtain ⟨δ₁, hδ₁, hfamily⟩ := exists_incident_wave_family hΛreal hN
  obtain ⟨δ₂, hδ₂, hquarter⟩ := exists_incident_common_slab hΛreal hN
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun lam hlam hrange κ hκ y x => ?_⟩
  have hamp (z : ℝ × ℝ) : |incidentAmplitude N Λ lam z| ≤ 245760 / ((Λ : ℝ) ^ 2 * N) := by
    rw [incidentAmplitude, abs_div, abs_of_pos hden,
      abs_of_nonneg (mul_nonneg (by norm_num) (hrange z).1)]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by norm_num) (hrange z).2) hden.le
  refine angularMean_qIn_sq hNpos (hfamily lam hlam hrange)
    ((sub_le_sub_left (min_le_left δ₁ δ₂) 1).trans hκ) y x (fun i => ?_)
  exact hquarter i (hamp (y - (κ - 1) • incidentVelocity N Λ i))
    ((sub_le_sub_left (min_le_right δ₁ δ₂) 1).trans hκ)

end NLW
