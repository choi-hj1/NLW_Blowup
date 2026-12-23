module

public import NLW.Angular.ResonantLine
public import NLW.Angular.LatticeVelocity
public import NLW.Angular.LatticeCharacter

import NLW.Angular.QuadraticField
import Mathlib.Algebra.Group.Torsion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common circle cover for the nonzero angular resonances on one line -/

public section

namespace NLW

/-- Select the first nonzero incident angular coordinate and read that coordinate in the second mode. -/
@[expose] def cyclicLineCoordinate (q r : WaveLattice) : ℤ :=
  if q.1.1 = 0 then r.1.2 else r.1.1

private theorem line_coordinate_zsmul (q r : WaveLattice) (a : ℤ) :
    cyclicLineCoordinate q (a • r) = a * cyclicLineCoordinate q r := by
  unfold cyclicLineCoordinate
  split <;> rfl

private theorem line_coordinate_ne_zero {q : WaveLattice} (hq : q.1 ≠ 0) :
    cyclicLineCoordinate q q ≠ 0 := by
  by_cases h : q.1.1 = 0
  · simpa only [cyclicLineCoordinate, h, ite_true] using (fun h₂ ↦ hq (Prod.ext h h₂) : q.1.2 ≠ 0)
  · rw [cyclicLineCoordinate, ite_eq_right h]
    exact h

/-- The cover degree is the absolute value of the first nonzero angular coordinate of `q`. -/
@[expose] def cyclicLineDenominator (q : WaveLattice) : ℕ :=
  (cyclicLineCoordinate q q).natAbs

/-- The chosen angular coordinate of `r`, oriented by the corresponding coordinate of `q`. -/
@[expose] def cyclicLineIndex (q r : WaveLattice) : ℤ :=
  (cyclicLineCoordinate q q).sign * cyclicLineCoordinate q r

/-- An incident mode with nonzero angular label has a positive cover degree. -/
theorem cyclic_line_denominator_pos {q : WaveLattice} (hq : q.1 ≠ 0) :
    0 < cyclicLineDenominator q :=
  Int.natAbs_pos.mpr (line_coordinate_ne_zero hq)

/-- A single cover degree, chosen from the incident angular label, works for every
resonant mode on its angular line with nonzero angular label. -/
theorem cyclic_line_nsmul_eq_zsmul {P d Λ : ℕ} (hP : 0 < P) (hd : 0 < d)
    {q r : WaveLattice} (hq : q.1 ≠ 0) (hr : r.1 ≠ 0)
    (hqRes : latticeInwardSymbol P d Λ q = 0) (hrRes : latticeInwardSymbol P d Λ r = 0)
    (hdet : angularLabelDet q.1 r.1 = 0) :
    cyclicLineDenominator q • r = cyclicLineIndex q r • q := by
  obtain ⟨a, b, ha, _, hab⟩ :=
    exists_zsmul_eq_zsmul_of_resonance_of_angular_label_det_eq_zero hP hd hr hq hrRes hqRes hdet
  have hcoord := congrArg (cyclicLineCoordinate q) hab
  simp only [line_coordinate_zsmul] at hcoord
  have hscaled : cyclicLineCoordinate q q • r = cyclicLineCoordinate q r • q := by
    apply zsmul_right_injective ha
    change a • (cyclicLineCoordinate q q • r) = a • (cyclicLineCoordinate q r • q)
    calc
      _ = cyclicLineCoordinate q q • (a • r) := by rw [smul_comm a]
      _ = cyclicLineCoordinate q q • (b • q) := by rw [hab]
      _ = _ := by rw [← mul_smul, ← mul_smul, mul_comm (cyclicLineCoordinate q q), ← hcoord]
  simpa only [cyclicLineDenominator, cyclicLineIndex, ← mul_smul,
    Int.sign_mul_self_eq_natAbs, natCast_zsmul] using
    congrArg ((cyclicLineCoordinate q q).sign • ·) hscaled

/-- A nonzero mode on a positive-degree cover has a nonzero harmonic number. -/
theorem harmonic_ne_zero_of_nsmul_eq_zsmul {q r : WaveLattice} {M : ℕ} {k : ℤ}
    (hM : 0 < M) (hr : r ≠ 0) (h : M • r = k • q) : k ≠ 0 := by
  intro hk
  apply hr (nsmul_right_injective hM.ne' _)
  simpa only [hk, zero_smul, smul_zero] using h

/-- The integer harmonic is uniquely determined by the cover relation. -/
theorem cyclic_line_index_eq_of_nsmul_eq_zsmul {q r : WaveLattice} (hq : q.1 ≠ 0)
    {k : ℤ} (h : cyclicLineDenominator q • r = k • q) :
    cyclicLineIndex q r = k := by
  have hcoord := congrArg (cyclicLineCoordinate q) h
  rw [← natCast_zsmul, line_coordinate_zsmul, line_coordinate_zsmul] at hcoord
  apply mul_right_cancel₀ (line_coordinate_ne_zero hq)
  calc
    _ = (cyclicLineDenominator q : ℤ) * cyclicLineCoordinate q r := by
      rw [cyclicLineIndex, cyclicLineDenominator, ← Int.sign_mul_self_eq_natAbs, mul_right_comm]
    _ = _ := hcoord

/-- Integer scaling multiplies the part of the lattice weight above one by the
absolute value of the scalar. -/
theorem lattice_weight_sub_one_zsmul (k : ℤ) (q : WaveLattice) :
    latticeWeight (k • q) - 1 = |(k : ℝ)| * (latticeWeight q - 1) := by
  change 1 + quadHeight (k • q.1) + quadHeight (k • q.2) - 1 = _
  simp only [quad_height_zsmul, latticeWeight]
  ring

/-- The cover relation gives an exact scaling identity for the lattice weight above one. -/
theorem lattice_weight_sub_one_eq_of_nsmul_eq_zsmul {q r : WaveLattice} {M : ℕ} {k : ℤ}
    (h : M • r = k • q) :
    (M : ℝ) * (latticeWeight r - 1) = |(k : ℝ)| * (latticeWeight q - 1) := by
  rw [← natCast_zsmul] at h
  simpa only [lattice_weight_sub_one_zsmul, Int.cast_natCast, Nat.abs_cast] using
    congrArg (fun s ↦ latticeWeight s - 1) h

/-- The lattice weight is at most the incident weight times one plus the absolute
harmonic number. -/
theorem lattice_weight_le_of_nsmul_eq_zsmul {q r : WaveLattice} {M : ℕ} {k : ℤ}
    (hM : 0 < M) (h : M • r = k • q) :
    latticeWeight r ≤ latticeWeight q * (1 + |(k : ℝ)|) := by
  have hscale := lattice_weight_sub_one_eq_of_nsmul_eq_zsmul h
  have hM' : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have hle := mul_le_mul_of_nonneg_right hM' (sub_nonneg.mpr (one_le_lattice_weight r))
  nlinarith only [hscale, hle, one_le_lattice_weight q, abs_nonneg (k : ℝ)]

/-- One plus the absolute harmonic number for the chosen cover is at most the
lattice weight. -/
theorem one_add_abs_cyclic_line_index_le_lattice_weight {q : WaveLattice} (hq : q.1 ≠ 0)
    (r : WaveLattice) : 1 + |(cyclicLineIndex q r : ℝ)| ≤ latticeWeight r := by
  have hsign : |((cyclicLineCoordinate q q).sign : ℝ)| = 1 := by
    rw [← Int.cast_abs, Int.abs_sign_of_ne_zero (line_coordinate_ne_zero hq), Int.cast_one]
  rw [cyclicLineIndex, Int.cast_mul, abs_mul, hsign, one_mul]
  have hr₂ : 0 ≤ quadHeight r.2 :=
    add_nonneg (abs_nonneg _) (mul_nonneg zero_le_two (abs_nonneg _))
  by_cases h : q.1.1 = 0
  · simp only [cyclicLineCoordinate, h, ite_true, latticeWeight, quadHeight] at hr₂ ⊢
    linarith only [hr₂, abs_nonneg (r.1.1 : ℝ), abs_nonneg (r.1.2 : ℝ)]
  · simp only [cyclicLineCoordinate, h, ite_false, latticeWeight, quadHeight] at hr₂ ⊢
    linarith only [hr₂, abs_nonneg (r.1.2 : ℝ)]

/-- The cover harmonic and the full lattice weight obey two-sided bounds with
constants determined by the incident mode. -/
theorem lattice_weight_bounds_of_cyclic_line_relation {q r : WaveLattice} (hq : q.1 ≠ 0)
    {k : ℤ} (h : cyclicLineDenominator q • r = k • q) :
    1 + |(k : ℝ)| ≤ latticeWeight r ∧
      latticeWeight r ≤ latticeWeight q * (1 + |(k : ℝ)|) := by
  refine ⟨?_, lattice_weight_le_of_nsmul_eq_zsmul (cyclic_line_denominator_pos hq) h⟩
  rw [← cyclic_line_index_eq_of_nsmul_eq_zsmul hq h]
  exact one_add_abs_cyclic_line_index_le_lattice_weight hq r

/-- Nonzero integer rescaling leaves the angular transport velocity invariant. -/
theorem lattice_velocity_zsmul (Λ : ℕ) (m : ℤ × ℤ) {a : ℤ} (ha : a ≠ 0) :
    latticeVelocity Λ (a • m) = latticeVelocity Λ m := by
  have hcoord (x : ℝ) : (2 * ((a : ℝ) * quadValue m))⁻¹ * ((a : ℝ) * x) =
      (2 * quadValue m)⁻¹ * x := by
    rw [mul_left_comm 2 (a : ℝ), mul_inv, mul_assoc,
      mul_left_comm ((a : ℝ)⁻¹) ((2 * quadValue m)⁻¹),
      inv_mul_cancel_left₀ (Int.cast_ne_zero.mpr ha)]
  unfold latticeVelocity
  congr 1
  rw [quad_value_zsmul]
  exact Prod.ext
    (show (2 * ((a : ℝ) * quadValue m))⁻¹ * ((a * m.1 : ℤ) : ℝ) = _ by
      rw [Int.cast_mul]; exact hcoord m.1)
    (show (2 * ((a : ℝ) * quadValue m))⁻¹ * ((a * m.2 : ℤ) : ℝ) = _ by
      rw [Int.cast_mul]; exact hcoord m.2)

/-- Modes related by nonzero cover scalars have the same transport velocity. -/
theorem lattice_velocity_eq_of_nsmul_eq_zsmul (Λ : ℕ) {q r : WaveLattice} {M : ℕ} {k : ℤ}
    (hM : 0 < M) (hk : k ≠ 0) (h : M • r = k • q) :
    latticeVelocity Λ r.1 = latticeVelocity Λ q.1 := by
  rw [← natCast_zsmul] at h
  have hm := congrArg (fun s : WaveLattice ↦ latticeVelocity Λ s.1) h
  change latticeVelocity Λ ((M : ℤ) • r.1) = latticeVelocity Λ (k • q.1) at hm
  rwa [lattice_velocity_zsmul Λ r.1 (Int.natCast_ne_zero.mpr hM.ne'),
    lattice_velocity_zsmul Λ q.1 hk] at hm

/-- The real angular-axial phase in the wave lattice character. -/
@[expose] noncomputable def waveLatticePhase (d : ℕ) (θ : ℝ × ℝ) (x : ℝ) (q : WaveLattice) : ℝ :=
  (q.1.1 : ℝ) * θ.1 + (q.1.2 : ℝ) * θ.2 - (quadValue q.2 / (d : ℝ)) * x

private theorem wave_phase_zsmul (d : ℕ) (θ : ℝ × ℝ) (x : ℝ) (k : ℤ) (q : WaveLattice) :
    waveLatticePhase d θ x (k • q) = (k : ℝ) * waveLatticePhase d θ x q := by
  change ((k * q.1.1 : ℤ) : ℝ) * θ.1 + ((k * q.1.2 : ℤ) : ℝ) * θ.2 -
    (quadValue (k • q.2) / (d : ℝ)) * x = _
  simp only [waveLatticePhase, Int.cast_mul, quad_value_zsmul, mul_div_assoc]
  ring

/-- The incident angular-axial phase divided by the degree of the circle cover. -/
@[expose] noncomputable def cyclicLinePhase (d M : ℕ) (θ : ℝ × ℝ) (x : ℝ)
    (q : WaveLattice) : ℝ :=
  waveLatticePhase d θ x q / (M : ℝ)

/-- On the cover, the lattice character is the integer harmonic at the lifted
incident phase, including its radial contribution. -/
theorem lattice_char_eq_exp_cyclic_line_phase {d M : ℕ} {q r : WaveLattice} {k : ℤ}
    (hM : 0 < M) (h : M • r = k • q) (θ : ℝ × ℝ) (x : ℝ) :
    latticeChar d θ x r =
      Complex.exp ((↑((k : ℝ) * cyclicLinePhase d M θ x q) : ℂ) * Complex.I) := by
  rw [← natCast_zsmul] at h
  have hphase := congrArg (waveLatticePhase d θ x) h
  simp only [wave_phase_zsmul, Int.cast_natCast] at hphase
  have hr : waveLatticePhase d θ x r = (k : ℝ) * cyclicLinePhase d M θ x q := by
    rw [cyclicLinePhase, ← mul_div_assoc]
    exact (eq_div_iff (Nat.cast_ne_zero.mpr hM.ne')).mpr (by simpa only [mul_comm] using hphase)
  change Complex.exp ((↑(waveLatticePhase d θ x r) : ℂ) * Complex.I) = _
  rw [hr]

/-- Each integer harmonic in the lifted phase is periodic with period `2π`. -/
theorem periodic_cyclic_line_harmonic (k : ℤ) :
    Function.Periodic (fun t : ℝ ↦ Complex.exp ((↑((k : ℝ) * t) : ℂ) * Complex.I))
      (2 * Real.pi) := by
  intro t
  simp only [mul_add, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast,
    Complex.ofReal_ofNat, add_mul, mul_assoc (k : ℂ), Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

end NLW
