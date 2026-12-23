module

public import NLW.Angular.LatticeOperators
public import NLW.Angular.Detuning
import NLW.Angular.Generators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Resonant sums on the wave lattice

A nonzero angular label determines its resonant radial frequency. Opposite
angular labels cancel on resonance, and a resonant sum with nonzero angular
label forces the two integer angular labels to be collinear.
-/

public section

namespace NLW

private noncomputable def latticeWaveVector (P Λ : ℕ) (m : ℤ × ℤ) : ℝ × ℝ :=
  ((Λ : ℝ) * m.1 / P, (Λ : ℝ) * m.2 / P)

private theorem lattice_wave_vector_add (P Λ : ℕ) (m n : ℤ × ℤ) :
    latticeWaveVector P Λ (m + n) = latticeWaveVector P Λ m + latticeWaveVector P Λ n := by
  apply Prod.ext <;>
    simp only [latticeWaveVector, Prod.fst_add, Prod.snd_add, Int.cast_add, mul_add, add_div]

private theorem lattice_wave_vector_neg (P Λ : ℕ) (m : ℤ × ℤ) :
    latticeWaveVector P Λ (-m) = -latticeWaveVector P Λ m := by
  apply Prod.ext <;>
    simp only [latticeWaveVector, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, mul_neg, neg_div]

private theorem lattice_temporal_ne_zero {P : ℕ} (hP : 0 < P) {m : ℤ × ℤ}
    (hm : m ≠ 0) : quadValue m / (P : ℝ) ≠ 0 := by
  have hzero : quadValue (0 : ℤ × ℤ) = 0 := by norm_num [quadValue]
  apply div_ne_zero _ (Nat.cast_ne_zero.mpr hP.ne')
  intro heval
  exact hm (quad_value_injective (heval.trans hzero.symm))

/-- At a nonzero angular resonance, the evaluated radial label equals the radial frequency
of the scaled planar wave vector and its temporal frequency. -/
theorem quad_value_div_eq_radial_frequency_of_lattice_resonance {P d Λ : ℕ}
    (hP : 0 < P) {r : WaveLattice} (hr : r.1 ≠ 0)
    (hres : latticeInwardSymbol P d Λ r = 0) :
    quadValue r.2 / (d : ℝ) =
      radialFrequency ((Λ : ℝ) * r.1.1 / P, (Λ : ℝ) * r.1.2 / P)
        (quadValue r.1 / (P : ℝ)) := by
  change 2 * (quadValue r.1 / (P : ℝ)) * (quadValue r.2 / (d : ℝ)) -
    planarNormSq (latticeWaveVector P Λ r.1) / 2 = 0 at hres
  change quadValue r.2 / (d : ℝ) =
    planarNormSq (latticeWaveVector P Λ r.1) / (4 * (quadValue r.1 / (P : ℝ)))
  apply (eq_div_iff (mul_ne_zero (by norm_num) (lattice_temporal_ne_zero hP hr))).2
  calc
    _ = 2 * (2 * (quadValue r.1 / (P : ℝ)) * (quadValue r.2 / (d : ℝ))) := by ring
    _ = _ := by rw [sub_eq_zero.mp hres]; ring

/-- Two resonant modes with nonzero angular labels sum to the zero mode if their angular
labels sum to zero. -/
theorem lattice_resonant_add_eq_zero_of_fst_add_eq_zero {P d Λ : ℕ}
    (hP : 0 < P) (hd : 0 < d) {r s : WaveLattice} (hr : r.1 ≠ 0) (hs : s.1 ≠ 0)
    (hrres : latticeInwardSymbol P d Λ r = 0) (hsres : latticeInwardSymbol P d Λ s = 0)
    (hfst : (r + s).1 = 0) : r + s = 0 := by
  have hsopp : s.1 = -r.1 := eq_neg_of_add_eq_zero_right hfst
  have hrFreq := quad_value_div_eq_radial_frequency_of_lattice_resonance hP hr hrres
  have hsFreq := quad_value_div_eq_radial_frequency_of_lattice_resonance hP hs hsres
  change quadValue r.2 / (d : ℝ) =
    radialFrequency (latticeWaveVector P Λ r.1) (quadValue r.1 / (P : ℝ)) at hrFreq
  change quadValue s.2 / (d : ℝ) =
    radialFrequency (latticeWaveVector P Λ s.1) (quadValue s.1 / (P : ℝ)) at hsFreq
  rw [hsopp, lattice_wave_vector_neg, quad_value_neg, neg_div, radial_frequency_neg_neg,
    ← hrFreq, ← neg_div, ← quad_value_neg] at hsFreq
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hradial : s.2 = -r.2 := quad_value_injective
    (mul_right_cancel₀ hd' ((div_eq_div_iff hd' hd').mp hsFreq))
  refine Prod.ext hfst ?_
  change r.2 + s.2 = 0
  rw [hradial, add_neg_cancel]

/-- If two resonant modes and their sum all have nonzero angular labels and the sum is
resonant, the determinant of the two integer angular labels vanishes. -/
theorem lattice_angular_det_eq_zero_of_resonant_add {P d Λ : ℕ}
    (hP : 0 < P) (hΛ : 0 < Λ) {r s : WaveLattice} (hr : r.1 ≠ 0) (hs : s.1 ≠ 0)
    (hrres : latticeInwardSymbol P d Λ r = 0) (hsres : latticeInwardSymbol P d Λ s = 0)
    (hsum : (r + s).1 ≠ 0) (hsumres : latticeInwardSymbol P d Λ (r + s) = 0) :
    r.1.1 * s.1.2 - r.1.2 * s.1.1 = 0 := by
  have htemporal : quadValue (r + s).1 / (P : ℝ) =
      quadValue r.1 / (P : ℝ) + quadValue s.1 / (P : ℝ) := by
    rw [Prod.fst_add, quad_value_add, add_div]
  have hsumTemporal := lattice_temporal_ne_zero hP hsum
  rw [htemporal] at hsumTemporal
  have hradial : quadValue (r + s).2 / (d : ℝ) =
      quadValue r.2 / (d : ℝ) + quadValue s.2 / (d : ℝ) := by
    rw [Prod.snd_add, quad_value_add, add_div]
  have hrFreq := quad_value_div_eq_radial_frequency_of_lattice_resonance hP hr hrres
  have hsFreq := quad_value_div_eq_radial_frequency_of_lattice_resonance hP hs hsres
  have hsumFreq := quad_value_div_eq_radial_frequency_of_lattice_resonance hP hsum hsumres
  change quadValue (r + s).2 / (d : ℝ) = radialFrequency (latticeWaveVector P Λ (r + s).1)
    (quadValue (r + s).1 / (P : ℝ)) at hsumFreq
  rw [htemporal, Prod.fst_add, lattice_wave_vector_add, hradial, hrFreq, hsFreq] at hsumFreq
  have hdet := planar_det_eq_zero_of_radial_frequency_add
    (latticeWaveVector P Λ r.1) (latticeWaveVector P Λ s.1) _ _
    (lattice_temporal_ne_zero hP hr) (lattice_temporal_ne_zero hP hs) hsumTemporal hsumFreq
  have hscaled : planarDet (latticeWaveVector P Λ r.1) (latticeWaveVector P Λ s.1) =
      ((Λ : ℝ) / (P : ℝ)) ^ 2 * (↑(r.1.1 * s.1.2 - r.1.2 * s.1.1 : ℤ) : ℝ) := by
    simp only [planarDet, latticeWaveVector, Int.cast_sub, Int.cast_mul]
    ring
  rw [hscaled] at hdet
  have hscale : (Λ : ℝ) / (P : ℝ) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr hΛ.ne') (Nat.cast_ne_zero.mpr hP.ne')
  exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hdet).resolve_left (pow_ne_zero _ hscale))

end NLW
