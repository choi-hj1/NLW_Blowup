module

public import NLW.Angular.Generators
public import NLW.Angular.IncidentFamily
public import NLW.Angular.LatticeOperators

import Mathlib.Tactic.NormNum

/-! # Resonant lattice labels for the incident family -/

public section

namespace NLW

/-- A single lattice realization of all the incident modes, with the angular labels of
`angularPotential` and a common denominator for the radial frequencies. -/
structure IncidentLabels (N Λ : ℕ) where
  /-- The common angular denominator. -/
  P : ℕ
  /-- The common radial denominator. -/
  d : ℕ
  /-- The lattice generator of each incident line. -/
  q : AngularIndex N → WaveLattice
  P_eq : P = 10 * N
  P_pos : 0 < P
  d_pos : 0 < d
  angular_eq (i : AngularIndex N) : (q i).1 = angularLabel N i
  radial_eq (i : AngularIndex N) : quadValue (q i).2 / (d : ℝ) = angularRadial N Λ i
  temporal_eq (i : AngularIndex N) : quadValue (q i).1 / (P : ℝ) = angularTemporal N i
  wave_vector_eq (i : AngularIndex N) :
    ((Λ : ℝ) * (q i).1.1 / P, (Λ : ℝ) * (q i).1.2 / P) = angularWaveVector N Λ i
  inward_symbol_eq_zero (i : AngularIndex N) : latticeInwardSymbol P d Λ (q i) = 0
  angular_ne_zero (i : AngularIndex N) : (q i).1 ≠ 0
  radial_ne_zero (i : AngularIndex N) : (q i).2 ≠ 0

/-- Choose the incident generators simultaneously by clearing the radial denominators while
keeping the angular denominator `10 * N`. -/
@[expose] noncomputable def incidentLabels {N Λ : ℕ} (hN : 0 < N) (hΛ : 4 ≤ Λ) :
    IncidentLabels N Λ := by
  let common := angular_radial_common_denominator N Λ
  let d := common.choose
  let z := common.choose_spec.choose
  have hd : 0 < d := common.choose_spec.choose_spec.1
  have hz (i : AngularIndex N) : quadValue (z i) / (d : ℝ) = angularRadial N Λ i :=
    (common.choose_spec.choose_spec.2.1 i).symm
  have htemporal (i : AngularIndex N) :
      quadValue (angularLabel N i) / ((10 * N : ℕ) : ℝ) = angularTemporal N i := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (angular_temporal_eq_quad_value_div N i).symm
  have hwave (i : AngularIndex N) :
      ((Λ : ℝ) * (angularLabel N i).1 / ((10 * N : ℕ) : ℝ),
        (Λ : ℝ) * (angularLabel N i).2 / ((10 * N : ℕ) : ℝ)) = angularWaveVector N Λ i := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (angular_wave_vector_eq_label_div N Λ i).symm
  have hn (i : AngularIndex N) : 0 < angularTemporal N i :=
    zero_lt_one.trans_le (angular_temporal_bounds hN i).1
  have hΛpos : (0 : ℝ) < Λ :=
    Nat.cast_pos.mpr ((by decide : 0 < (4 : ℕ)).trans_le hΛ)
  have hs (i : AngularIndex N) : 0 < angularRadial N Λ i :=
    (div_pos (pow_pos hΛpos 2) (by norm_num : (0 : ℝ) < 32)).trans_le
      (angular_radial_bounds hN Λ i).1
  have hzero : quadValue (0 : ℤ × ℤ) = 0 := by norm_num [quadValue]
  refine
    { P := 10 * N
      d := d
      q := fun i ↦ (angularLabel N i, z i)
      P_eq := rfl
      P_pos := Nat.mul_pos (by decide) hN
      d_pos := hd
      angular_eq := fun _ ↦ rfl
      radial_eq := hz
      temporal_eq := htemporal
      wave_vector_eq := hwave
      inward_symbol_eq_zero := ?_
      angular_ne_zero := ?_
      radial_ne_zero := ?_ }
  · intro i
    unfold latticeInwardSymbol
    dsimp only
    rw [htemporal i, hz i, hwave i, angularRadial,
      two_mul_mul_radial_frequency _ _ (hn i).ne', sub_self]
  · intro i hi
    change angularLabel N i = 0 at hi
    have h := htemporal i
    rw [hi, hzero, zero_div] at h
    exact (hn i).ne' h.symm
  · intro i hi
    change z i = 0 at hi
    have h := hz i
    rw [hi, hzero, zero_div] at h
    exact (hs i).ne' h.symm

/-- The lattice frequency ratio is the slow velocity of the incident wave. -/
theorem IncidentLabels.velocity_eq {N Λ : ℕ} (labels : IncidentLabels N Λ) (i : AngularIndex N) :
    (1 / (2 * (quadValue (labels.q i).1 / (labels.P : ℝ)))) •
      ((Λ : ℝ) * (labels.q i).1.1 / labels.P, (Λ : ℝ) * (labels.q i).1.2 / labels.P) =
      incidentVelocity N Λ i := by
  rw [labels.temporal_eq i, labels.wave_vector_eq i, incidentVelocity]

/-- The resonant generators also have zero quadratic integer symbol numerator. -/
theorem IncidentLabels.quadratic_symbol_numerator_eq_zero {N Λ : ℕ}
    (labels : IncidentLabels N Λ) (i : AngularIndex N) :
    quadraticSymbolNumerator (labels.q i).1 (labels.q i).2 labels.P labels.d Λ = 0 := by
  have h := labels.inward_symbol_eq_zero i
  rw [latticeInwardSymbol,
    quadratic_symbol_eq_quad_value_div _ _ _ _ _ labels.P_pos labels.d_pos] at h
  have hden : (2 * (labels.d : ℝ) * (labels.P : ℝ) ^ 2) ≠ 0 :=
    (mul_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr labels.d_pos))
      (pow_pos (Nat.cast_pos.mpr labels.P_pos) 2)).ne'
  apply quad_value_injective
  simpa only [zero_mul, show quadValue (0 : ℤ × ℤ) = 0 by norm_num [quadValue]] using
    (div_eq_iff hden).mp h

end NLW
