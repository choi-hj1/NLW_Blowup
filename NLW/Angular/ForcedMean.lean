module

public import NLW.Angular.ForcedPeriod

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-! # Angular means of forced Burgers waves on finite covers -/

public section

open MeasureTheory Set
open scoped Interval

namespace NLW

private theorem integral_period_translate {g : ℝ → ℝ} {P : ℝ} (hg : Continuous g)
    (hp : Function.Periodic g P) (c : ℝ) :
    (∫ z in c..c + P, g z) = ∫ z in 0..P, g z := by
  have hshift : (∫ z in P..c + P, g z) = ∫ z in 0..c, g z := by
    refine (by simpa only [zero_add] using
      (intervalIntegral.integral_comp_add_right (a := 0) (b := c) g P).symm :
      (∫ z in P..c + P, g z) = ∫ z in (0 : ℝ)..c, g (z + P)).trans ?_
    exact intervalIntegral.integral_congr (fun z _ => hp z)
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg.intervalIntegrable 0 c) (hg.intervalIntegrable c (c + P))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg.intervalIntegrable 0 P) (hg.intervalIntegrable P (c + P))
  rw [hshift] at h₂
  exact add_left_cancel (h₁.trans (h₂.symm.trans (add_comm _ _)))

/-- Pulling an angular slice back along a Burgers characteristic and weighting
by its angular Jacobian preserves its integral over a full finite cover. -/
theorem integral_burgCharacteristic_angle_mul_jacobian
    {b n a₀ s : ℝ} {v y₀ : ℝ × ℝ} {g : ℝ → ℝ} {m : ℕ}
    (hg : Continuous g) (hp : Function.Periodic g (2 * Real.pi * (m : ℝ))) :
    (∫ θ in (0 : ℝ)..2 * Real.pi * (m : ℝ),
      g (burgCharacteristic b n a₀ v y₀ θ s).2.2 * burgJacobian b n a₀ θ s) =
      ∫ z in (0 : ℝ)..2 * Real.pi * (m : ℝ), g z := by
  let P := 2 * Real.pi * (m : ℝ)
  let A := n * a₀ * burgIntegral b s
  have hcos : Real.cos P = 1 := by
    simpa only [P, mul_comm, Real.cos_zero] using Real.cos_periodic.nat_mul_eq m
  have hJ : Continuous (fun θ => burgJacobian b n a₀ θ s) := by
    change Continuous (fun θ => 1 - A * Real.sin θ)
    exact continuous_const.sub (continuous_const.mul Real.continuous_sin)
  calc
    _ = ∫ z in (burgCharacteristic b n a₀ v y₀ 0 s).2.2..
        (burgCharacteristic b n a₀ v y₀ P s).2.2, g z :=
      intervalIntegral.integral_comp_mul_deriv
        (fun θ _ => hasDerivAt_burgCharacteristic_angle b n a₀ v y₀ θ s) hJ.continuousOn hg
    _ = ∫ z in (0 : ℝ)..P, g z := by
      change (∫ z in (0 + A * Real.cos 0)..(P + A * Real.cos P), g z) = _
      rw [Real.cos_zero, hcos, mul_one, zero_add, add_comm P A]
      exact integral_period_translate hg hp A

private theorem interval_integral_swap_of_continuous {H : ℝ × ℝ → ℝ} (hH : Continuous H)
    {l r P : ℝ} (hlr : l ≤ r) (hP : 0 ≤ P) :
    (∫ θ in (0 : ℝ)..P, ∫ s in l..r, H (θ, s)) =
      ∫ s in l..r, ∫ θ in (0 : ℝ)..P, H (θ, s) := by
  simp only [intervalIntegral.integral_of_le hlr, intervalIntegral.integral_of_le hP]
  apply integral_integral_swap (f := fun θ s => H (θ, s))
  rw [Measure.prod_restrict]
  exact (hH.continuousOn.integrableOn_compact
    (isCompact_Icc.prod (isCompact_Icc (a := l) (b := r)))).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

/-- The angular integral of the Eulerian forced wave equals the damped
time integral of the source's angular integral along the spatial trajectory. -/
theorem integral_forcedBurgWave_eq_dampedIntegral {b n κ₀ κ : ℝ} {v y : ℝ × ℝ}
    {a : ℝ × ℝ → ℝ} {F : ℝ × (ℝ × ℝ) × ℝ → ℝ} {m : ℕ}
    (hκ : κ₀ ≤ κ) (hF : Continuous F)
    (hnc : ∀ s ∈ Icc κ₀ κ, |n * a (y - (κ - 1) • v) * burgIntegral b s| < 1)
    (hp : ∀ s z, Function.Periodic (fun θ => F (s, z, θ)) (2 * Real.pi * (m : ℝ))) :
    (∫ θ in (0 : ℝ)..2 * Real.pi * (m : ℝ), forcedBurgWave b n κ₀ v a F (κ, y, θ)) =
      dampedIntegral b κ₀ (fun s =>
        ∫ θ in (0 : ℝ)..2 * Real.pi * (m : ℝ), F (s, y - (κ - 1) • v + (s - 1) • v, θ)) κ := by
  let P := 2 * Real.pi * (m : ℝ)
  let y₀ := y - (κ - 1) • v
  let A := n * a y₀ * burgIntegral b κ
  let U (θ : ℝ) := forcedBurgWave b n κ₀ v a F (κ, y, θ)
  let H (p : ℝ × ℝ) := Real.exp (-b * (κ - p.2)) *
    (burgJacobian b n (a y₀) p.1 p.2 * F (burgCharacteristic b n (a y₀) v y₀ p.1 p.2))
  have hA : |A| < 1 := hnc κ ⟨hκ, le_rfl⟩
  have hP : 0 ≤ P :=
    mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (Nat.cast_nonneg m)
  have hI := continuous_burgIntegral b
  have hH : Continuous H := by
    simp only [H, burgJacobian, burgCharacteristic]
    fun_prop
  have hparam : Continuous (fun θ => ∫ s in κ₀..κ, H (θ, s)) := by
    simpa only [intervalIntegral.integral_of_le hκ, integral_Icc_eq_integral_Ioc] using
      continuous_parametric_integral_of_continuous (μ := volume) (f := fun θ s => H (θ, s))
        hH (isCompact_Icc (a := κ₀) (b := κ))
  have hInv : Continuous (fun θ : ℝ => burgInverse (A, θ)) := by
    refine continuous_iff_continuousAt.mpr fun θ => ?_
    exact (has_fderiv_at_burg_inverse (p := (A, θ)) hA).continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt
  have hJ : Continuous (fun θ => burgJacobian b n (a y₀) θ κ) := by
    change Continuous (fun θ => 1 - A * Real.sin θ)
    exact continuous_const.sub (continuous_const.mul Real.continuous_sin)
  have hU : Continuous U := by
    change Continuous (fun θ => (∫ s in κ₀..κ, H (burgInverse (A, θ), s)) /
      burgJacobian b n (a y₀) (burgInverse (A, θ)) κ)
    exact (hparam.comp hInv).div (hJ.comp hInv) (fun θ => (burgJacobian_pos hA _).ne')
  have hper : Function.Periodic U P := by
    simpa only [U, P, Int.cast_natCast] using
      (periodic_forcedBurgWave (κ₀ := κ₀) (v := v) (a := a) (m := (m : ℤ)) hA
        (fun s z => by simpa only [Int.cast_natCast] using hp s z))
  have hy : y₀ + (κ - 1) • v = y := sub_add_cancel _ _
  change (∫ θ in (0 : ℝ)..P, U θ) = _
  calc
    _ = ∫ θ in (0 : ℝ)..P, U (burgCharacteristic b n (a y₀) v y₀ θ κ).2.2 *
        burgJacobian b n (a y₀) θ κ :=
      (integral_burgCharacteristic_angle_mul_jacobian
        (b := b) (n := n) (a₀ := a y₀) (s := κ) (v := v) (y₀ := y₀) hU hper).symm
    _ = ∫ θ in (0 : ℝ)..P, ∫ s in κ₀..κ, H (θ, s) := by
      apply intervalIntegral.integral_congr
      intro θ _
      have hpath : burgCharacteristic b n (a y₀) v y₀ θ κ =
          (κ, y, (burgCharacteristic b n (a y₀) v y₀ θ κ).2.2) := by
        simp only [burgCharacteristic, hy]
      have heval := forcedBurgWave_burgCharacteristic (κ₀ := κ₀) (v := v) (a := a) hA F θ
      rw [hpath] at heval
      change forcedBurgWave b n κ₀ v a F
        (κ, y, (burgCharacteristic b n (a y₀) v y₀ θ κ).2.2) *
          burgJacobian b n (a y₀) θ κ = _
      rw [heval, forcedBurgCharacteristic, div_mul_cancel₀ _ (burgJacobian_pos hA θ).ne']
      rfl
    _ = ∫ s in κ₀..κ, ∫ θ in (0 : ℝ)..P, H (θ, s) :=
      interval_integral_swap_of_continuous hH hκ hP
    _ = _ := by
      unfold dampedIntegral
      apply intervalIntegral.integral_congr
      intro s _
      let g (θ : ℝ) := F (s, y₀ + (s - 1) • v, θ)
      have hg : Continuous g := hF.comp (continuous_const.prodMk
        (continuous_const.prodMk continuous_id))
      have hs := integral_burgCharacteristic_angle_mul_jacobian
        (b := b) (n := n) (a₀ := a y₀) (s := s) (v := v) (y₀ := y₀) hg (hp s _)
      simp only [H, intervalIntegral.integral_const_mul]
      rw [← hs]
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      exact mul_comm _ _

/-- Continuous forcing with zero angular mean along the spatial trajectory
produces a forced Burgers wave with zero angular mean on the same cover. -/
theorem integral_forcedBurgWave_eq_zero {b n κ₀ κ : ℝ} {v y : ℝ × ℝ}
    {a : ℝ × ℝ → ℝ} {F : ℝ × (ℝ × ℝ) × ℝ → ℝ} {m : ℕ}
    (hκ : κ₀ ≤ κ) (hF : Continuous F)
    (hnc : ∀ s ∈ Icc κ₀ κ, |n * a (y - (κ - 1) • v) * burgIntegral b s| < 1)
    (hp : ∀ s z, Function.Periodic (fun θ => F (s, z, θ)) (2 * Real.pi * (m : ℝ)))
    (hmean : ∀ s ∈ Icc κ₀ κ,
      (∫ θ in (0 : ℝ)..2 * Real.pi * (m : ℝ), F (s, y - (κ - 1) • v + (s - 1) • v, θ)) = 0) :
    (∫ θ in (0 : ℝ)..2 * Real.pi * (m : ℝ), forcedBurgWave b n κ₀ v a F (κ, y, θ)) = 0 := by
  rw [integral_forcedBurgWave_eq_dampedIntegral hκ hF hnc hp, dampedIntegral]
  calc
    _ = ∫ _ in κ₀..κ, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp only
      rw [hmean s (by simpa only [uIcc_of_le hκ] using hs), mul_zero]
    _ = 0 := intervalIntegral.integral_zero

end NLW
