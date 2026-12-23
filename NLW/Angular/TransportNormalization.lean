module

public import NLW.Angular.InwardProfileOperators
public import NLW.Angular.LatticeVelocity

import NLW.Angular.Generators
import NLW.Angular.LatticeResonance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Transport normalization at nonzero angular resonances -/

public section

namespace NLW

open SlowProfile

private theorem temporal_frequency_ne_zero {P : ℕ} (hP : 0 < P) {q : WaveLattice}
    (hq : q.1 ≠ 0) : quadValue q.1 / (P : ℝ) ≠ 0 := by
  apply div_ne_zero _ (Nat.cast_ne_zero.mpr hP.ne')
  intro hz
  exact hq (quad_value_injective (hz.trans (by norm_num [quadValue])))

/-- At a nonzero angular resonance, the ratio of radial to temporal frequency
is the squared Euclidean length of the characteristic velocity. -/
theorem radial_temporal_ratio_eq_planar_norm_sq_lattice_velocity {P d Λ : ℕ}
    (hP : 0 < P) {q : WaveLattice} (hq : q.1 ≠ 0)
    (hres : latticeInwardSymbol P d Λ q = 0) :
    (quadValue q.2 / (d : ℝ)) / (quadValue q.1 / (P : ℝ)) =
      planarNormSq (latticeVelocity Λ q.1) := by
  rw [quad_value_div_eq_radial_frequency_of_lattice_resonance hP hq hres,
    lattice_velocity_eq_frequency_ratio Λ hP hq, radialFrequency, planar_norm_sq_smul]
  field_simp [temporal_frequency_ne_zero hP hq]
  ring

private theorem neg_damping_mul_profile_mixed {a : ℝ} {P d Λ : ℕ} (hP : 0 < P)
    (V : SlowProfile a) (z : profileDomain a) {q : WaveLattice} (hq : q.1 ≠ 0)
    (hres : latticeInwardSymbol P d Λ q = 0) :
    -(planarNormSq (latticeVelocity Λ q.1) : ℂ) *
        profileMixed (inwardProfileOperators a P d Λ) V z q =
      directionalDerivation (1, latticeVelocity Λ q.1) (2 * fastAxialDerivation d V) z q := by
  let n : ℝ := quadValue q.1 / P
  let k₁ : ℝ := (Λ : ℝ) * q.1.1 / P
  let k₂ : ℝ := (Λ : ℝ) * q.1.2 / P
  let b : ℝ := planarNormSq (latticeVelocity Λ q.1)
  let L := fderivWithin ℝ (fun w ↦ V.representative w q) (profileDomain a) z.val
  have hn : n ≠ 0 := temporal_frequency_ne_zero hP hq
  have hs : quadValue q.2 / (d : ℝ) = n * b := by
    have hb : (quadValue q.2 / (d : ℝ)) / n = b :=
      radial_temporal_ratio_eq_planar_norm_sq_lattice_velocity hP hq hres
    exact ((div_eq_iff hn).mp hb).trans (mul_comm b n)
  have hcomm (w : ProfilePoint) :
      directionalDerivation w (fastAxialDerivation d V) =
        fastAxialDerivation d (directionalDerivation w V) :=
    directionalDerivation_fastDirectionalDerivation w d 0 1 V
  have hdir (w : ProfilePoint) :
      directionalDerivation w (2 * fastAxialDerivation d V) z q =
        2 * (Complex.I * (-(n : ℂ) * (b : ℂ))) * L w := by
    simp only [two_mul, map_add, SlowProfile.add_apply, hcomm,
      fastAxialDerivation_apply, directionalDerivation_apply, hs, Complex.ofReal_mul]
    change Complex.I * (-((n : ℂ) * (b : ℂ))) * L w +
      Complex.I * (-((n : ℂ) * (b : ℂ))) * L w = _
    ring
  have hvel : ((1, latticeVelocity Λ q.1) : ProfilePoint) =
      (1, 0, 0) + (2 * n)⁻¹ • (k₁ • (0, 1, 0) + k₂ • (0, 0, 1)) := by
    rw [lattice_velocity_eq_frequency_ratio Λ hP hq]
    simp [n, k₁, k₂]
  rw [hdir, hvel, map_add, map_smul, map_add, map_smul, map_smul]
  simp only [profileMixed, inwardProfileOperators, Derivation.coeFn_coe, kappaDerivation,
    spatialDerivation₁, spatialDerivation₂, two_mul, SlowProfile.add_apply,
    fastTemporalDerivation_apply, fastSpatialDerivation₁_apply, fastSpatialDerivation₂_apply,
    directionalDerivation_apply]
  change -(b : ℂ) * (Complex.I * (n : ℂ) * L (1, 0, 0) +
    Complex.I * (n : ℂ) * L (1, 0, 0) + Complex.I * (k₁ : ℂ) * L (0, 1, 0) +
    Complex.I * (k₂ : ℂ) * L (0, 0, 1)) = _
  simp only [Complex.real_smul, Complex.ofReal_inv]
  field_simp [Complex.ofReal_ne_zero.mpr hn]
  push_cast
  ring

/-- Multiplying the velocity-dependent terms of the inward equation by the
negative resonant damping gives the damped characteristic derivative and the
normalized incident coupling. The product of slow profiles includes the
convolution of their Fourier coefficients. -/
theorem inward_profile_transport_normalization {a : ℝ} {P d Λ : ℕ} (hP : 0 < P)
    (V qIn : SlowProfile a) (z : profileDomain a) {q : WaveLattice} (hq : q.1 ≠ 0)
    (hres : latticeInwardSymbol P d Λ q = 0) :
    let U : SlowProfile a := 2 * fastAxialDerivation d V
    let b : ℂ := (planarNormSq (latticeVelocity Λ q.1) : ℂ)
    (-b) * (profileMixed (inwardProfileOperators a P d Λ) V z q - U z q +
      (z.val.1 : ℂ) ^ 2 * fastAxialDerivation d (qIn * U) z q) =
      directionalDerivation (1, latticeVelocity Λ q.1) U z q + b * U z q -
        b * (z.val.1 : ℂ) ^ 2 * fastAxialDerivation d (qIn * U) z q := by
  intro U b
  have hlinear :
      -b * profileMixed (inwardProfileOperators a P d Λ) V z q =
        directionalDerivation (1, latticeVelocity Λ q.1) U z q :=
    neg_damping_mul_profile_mixed hP V z hq hres
  rw [← hlinear]
  ring

end NLW
