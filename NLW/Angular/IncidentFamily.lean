module

public import NLW.Angular.BurgersTheorem
public import NLW.Angular.Weights

import Mathlib.Data.Fintype.Lattice
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum

/-! # A common slab for the incoming angular modes -/

public section

open Set
open scoped ContDiff Interval

namespace NLW

/-- The initial amplitude on the slow spatial chart. -/
@[expose] noncomputable def incidentAmplitude (N : ℕ) (Λ : ℝ) (lam : ℝ × ℝ → ℝ)
    (y : ℝ × ℝ) : ℝ :=
  245760 * lam y / (Λ ^ 2 * (N : ℝ))

/-- The slow velocity of one incoming angular mode. -/
@[expose] noncomputable def incidentVelocity (N : ℕ) (Λ : ℝ) (i : AngularIndex N) : ℝ × ℝ :=
  (1 / (2 * angularTemporal N i)) • angularWaveVector N Λ i

/-- The incoming mode with its prescribed frequency, velocity, and envelope. -/
@[expose] noncomputable def incidentWave (N : ℕ) (Λ : ℝ) (lam : ℝ × ℝ → ℝ)
    (i : AngularIndex N) : ℝ × (ℝ × ℝ) × ℝ → ℝ :=
  burgWave (angularDamping N Λ i) (angularTemporal N i) (incidentVelocity N Λ i)
    (incidentAmplitude N Λ lam)

/-- The smooth characteristic equation, cosine initial data, angular
periodicity, zero mean, and damping required of an incoming mode. -/
@[expose] def IsIncidentWave (N : ℕ) (Λ δ : ℝ) (lam : ℝ × ℝ → ℝ) (i : AngularIndex N)
    (Q : ℝ × (ℝ × ℝ) × ℝ → ℝ) : Prop :=
  let b := angularDamping N Λ i
  let n := angularTemporal N i
  let v := incidentVelocity N Λ i
  ContDiffOn ℝ ∞ Q {p | 1 - δ ≤ p.1} ∧
    (∀ p, 1 - δ ≤ p.1 →
      fderiv ℝ Q p (1, v, n * b ^ 2 * p.1 ^ 2 * Q p) = -b * Q p) ∧
    (∀ y z, Q (1, y, z) = incidentAmplitude N Λ lam y * Real.cos z) ∧
    (∀ κ, 1 - δ ≤ κ → ∀ y, Function.Periodic (fun z => Q (κ, y, z)) (2 * Real.pi) ∧
      (∫ z in (0 : ℝ)..(2 * Real.pi), Q (κ, y, z)) = 0) ∧
    ∀ κ, 1 ≤ κ → ∀ y z,
      |Q (κ, y, z)| + |deriv (fun w => Q (κ, y, w)) z| ≤
        (573440 / (Λ ^ 2 * (N : ℝ))) * Real.exp (-(Λ ^ 2 / 256) * (κ - 1))

/-- One positive left extension of the slab controls the characteristic
parameters for all angular modes and all admissible amplitudes. -/
theorem exists_incident_common_slab {N : ℕ} {Λ : ℝ}
    (hΛ : 4 ≤ Λ) (hN : 56033280 ≤ N) :
    ∃ δ > (0 : ℝ), ∀ i : AngularIndex N, ∀ {A κ : ℝ},
      |A| ≤ 245760 / (Λ ^ 2 * (N : ℝ)) → 1 - δ ≤ κ →
      |angularTemporal N i * A * burgIntegral (angularDamping N Λ i) κ| ≤ 1 / 4 := by
  have hN₁ : 1 ≤ N := (by decide : 1 ≤ (56033280 : ℕ)).trans hN
  have hex (i : AngularIndex N) :=
    exists_pos_abs_mul_burgIntegral_le_quarter hΛ hN
      (angular_damping_bounds hN₁ Λ i).1 (angular_damping_bounds hN₁ Λ i).2
  choose δ hδ hquarter using hex
  let : Nonempty (AngularIndex N) := ⟨.inl ⟨0, hN₁⟩⟩
  obtain ⟨i₀, hmin⟩ := Finite.exists_min δ
  refine ⟨δ i₀, hδ i₀, ?_⟩
  intro i A κ hA hκ
  exact hquarter i (angular_temporal_bounds hN₁ i).1 (angular_temporal_bounds hN₁ i).2 hA
    ((sub_le_sub_left (hmin i) 1).trans hκ)

/-- The whole incoming family solves the characteristic equations on one
common slab, with its left endpoint fixed before choosing the smooth envelope. -/
theorem exists_incident_wave_family {N : ℕ} {Λ : ℝ}
    (hΛ : 4 ≤ Λ) (hN : 56033280 ≤ N) :
    ∃ δ > (0 : ℝ), ∀ lam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ lam →
      (∀ y, lam y ∈ Icc (0 : ℝ) 1) →
      ∀ i : AngularIndex N, IsIncidentWave N Λ δ lam i (incidentWave N Λ lam i) := by
  obtain ⟨δ, hδ, hquarter⟩ := exists_incident_common_slab hΛ hN
  have hN₁ : 1 ≤ N := (by decide : 1 ≤ (56033280 : ℕ)).trans hN
  have hΛpos := (by norm_num : (0 : ℝ) < 4).trans_le hΛ
  have hden := mul_pos (pow_pos hΛpos 2) (Nat.cast_pos.mpr hN₁)
  refine ⟨δ, hδ, fun lam hlam hlamrange i => ?_⟩
  let a := incidentAmplitude N Λ lam
  let b := angularDamping N Λ i
  let n := angularTemporal N i
  let v := incidentVelocity N Λ i
  obtain ⟨hb₁, hb₂⟩ := angular_damping_bounds hN₁ Λ i
  obtain ⟨hn₁, hn₈⟩ := angular_temporal_bounds hN₁ i
  have hb : 0 < b := (div_pos (pow_pos hΛpos 2) (by norm_num)).trans_le hb₁
  have ha : ContDiff ℝ ∞ a := (contDiff_const.mul hlam).div_const _
  have hamp (y : ℝ × ℝ) : |a y| ≤ 245760 / (Λ ^ 2 * (N : ℝ)) := by
    dsimp only [a, incidentAmplitude]
    rw [abs_div, abs_of_pos hden, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 245760),
      abs_of_nonneg (hlamrange y).1]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num) (hlamrange y).2) hden.le
  have hsmall {κ : ℝ} (hκ : 1 - δ ≤ κ) (y : ℝ × ℝ) :
      |n * a (y - (κ - 1) • v) * burgIntegral b κ| < 1 :=
    (hquarter i (hamp (y - (κ - 1) • v)) hκ).trans_lt (by norm_num)
  obtain ⟨_, _, _, _, _, _, hdamp⟩ :=
    exists_incoming_burgWave v hΛ hN hn₁ hn₈ hb₁ hb₂ ha hamp
  unfold IsIncidentWave incidentWave
  dsimp only
  refine ⟨?_, ?_, burgWave_one b n v a, ?_, hdamp⟩
  · intro p hp
    exact (contDiffAt_burgWave ha (hsmall hp p.2.1)).contDiffWithinAt
  · intro p hp
    exact fderiv_burgWave_apply_characteristic ha hb (hsmall hp p.2.1)
  · intro κ hκ y
    exact ⟨periodic_burgWave (hsmall hκ y), integral_burgWave_eq_zero (hsmall hκ y)⟩

end NLW
