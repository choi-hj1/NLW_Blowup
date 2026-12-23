module

public import NLW.Angular.LineEmbedding
public import NLW.Angular.RadialPrimitive
public import Mathlib.Analysis.Fourier.AddCircle

import NLW.Angular.CircleDecay
import NLW.Angular.CircleReconstruction
import NLW.Angular.LineCharacter

/-! # Resonant waves from periodic profiles

The circle coefficients of a smooth periodic profile give a wave lattice series on the
line of a resonant mode. The normalized radial primitive of a zero-mean profile stays
on the resonance set and lies in the kernel of the inward principal operator.
-/

public section

open scoped ComplexConjugate ContDiff

namespace NLW

/-- Extending a conjugate-symmetric sequence by zero on the lattice preserves the symmetry. -/
theorem lattice_conj_symmetric_line_embedding {q : WaveLattice} (hq : q.1 ≠ 0)
    {a : ℤ → ℂ} (ha : ∀ k, a (-k) = conj (a k)) :
    LatticeConjSymmetric (lineEmbedding q a) := by
  intro r
  by_cases hr : r ∈ Set.range (fun k : ℤ ↦ k • q)
  · obtain ⟨k, rfl⟩ := hr
    rw [← neg_zsmul, line_embedding_apply_zsmul hq, line_embedding_apply_zsmul hq, ha]
  · have hn : -r ∉ Set.range (fun k : ℤ ↦ k • q) := by
      rintro ⟨k, hk⟩
      change k • q = -r at hk
      exact hr ⟨-k, by
        change (-k) • q = r
        rw [neg_zsmul, hk, neg_neg]⟩
    rw [line_embedding_apply_of_not_mem_range a hn,
      line_embedding_apply_of_not_mem_range a hr, map_zero]

/-- A mode with zero radial label on the inward resonance set has zero angular label. -/
theorem angular_label_eq_zero_of_resonance_of_radial_label_eq_zero {P d Λ : ℕ}
    (hP : 0 < P) (hΛ : 0 < Λ) {r : WaveLattice}
    (hres : latticeInwardSymbol P d Λ r = 0) (hr : quadValue r.2 = 0) : r.1 = 0 := by
  have hP₀ : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  have hΛ₀ : (Λ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hΛ.ne'
  rw [latticeInwardSymbol, hr, zero_div, mul_zero, zero_sub, neg_eq_zero,
    div_eq_zero_iff] at hres
  have hnorm := hres.resolve_right two_ne_zero
  simp only [planarNormSq, pow_two] at hnorm
  obtain ⟨h₁, h₂⟩ := mul_self_add_mul_self_eq_zero.mp hnorm
  have hcast (n : ℤ) (hn : (Λ : ℝ) * n / P = 0) : n = 0 := by
    have hmul := (div_eq_zero_iff.mp hn).resolve_right hP₀
    exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hΛ₀)
  exact Prod.ext (hcast _ h₁) (hcast _ h₂)

/-- The actual circle Fourier coefficients of a profile, extended by zero off the
integer multiples of the wave lattice generator. -/
@[expose] noncomputable def lineWaveCoefficients (q : WaveLattice) (f : ℝ → ℂ) : WaveLattice → ℂ :=
  lineEmbedding q (AddCircle.fourierCoeffOn Real.two_pi_pos f)

/-- The coefficient at the `k`th multiple is the corresponding Fourier coefficient. -/
theorem line_wave_coefficients_apply_zsmul {q : WaveLattice} (hq : q.1 ≠ 0)
    (f : ℝ → ℂ) (k : ℤ) :
    lineWaveCoefficients q f (k • q) = AddCircle.fourierCoeffOn Real.two_pi_pos f k :=
  line_embedding_apply_zsmul hq _ k

/-- The embedded Fourier coefficients of a smooth periodic profile have rapid lattice decay. -/
theorem rapid_lattice_line_wave_coefficients {q : WaveLattice} (hq : q.1 ≠ 0)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f (2 * Real.pi)) :
    RapidLattice (lineWaveCoefficients q f) := by
  apply rapid_lattice_line_embedding hq
  intro j
  obtain ⟨C, _, hC⟩ := exists_one_add_abs_pow_mul_norm_fourierCoeffOn_le Real.two_pi_pos hp hf j
  exact ⟨C, hC⟩

/-- Real-valued profiles give conjugate-symmetric wave coefficients. -/
theorem lattice_conj_symmetric_line_wave_coefficients {q : WaveLattice} (hq : q.1 ≠ 0)
    {f : ℝ → ℂ} (hf : ∀ t, (f t).im = 0) :
    LatticeConjSymmetric (lineWaveCoefficients q f) :=
  lattice_conj_symmetric_line_embedding hq (fourierCoeffOn_neg_eq_conj Real.two_pi_pos
    (fun t _ ↦ hf t))

/-- For a zero-mean profile and a resonant generator with a nonzero angular label,
all nonzero coefficients have a nonzero angular label and are resonant. -/
theorem support_line_wave_coefficients_subset {P d Λ : ℕ} {q : WaveLattice}
    (hq : q.1 ≠ 0) (hres : latticeInwardSymbol P d Λ q = 0)
    {f : ℝ → ℂ} (hmean : (∫ t in (0 : ℝ)..(2 * Real.pi), f t) = 0) :
    Function.support (lineWaveCoefficients q f) ⊆
      {r | latticeInwardSymbol P d Λ r = 0 ∧ r.1 ≠ 0} := by
  intro r hr
  refine ⟨support_line_embedding_subset_resonances hres _ hr, fun hangular ↦ hr ?_⟩
  exact line_embedding_apply_of_angular_eq_zero hq
    ((fourierCoeffOn_zero_eq_zero_iff Real.two_pi_pos f).2 hmean) hangular

/-- A sequence supported on resonances with nonzero angular labels vanishes
at each zero radial label. -/
theorem apply_eq_zero_of_radial_label_eq_zero_of_support_subset_resonances
    {P d Λ : ℕ} (hP : 0 < P) (hΛ : 0 < Λ) {c : WaveLattice → ℂ}
    (hc : Function.support c ⊆ {r | latticeInwardSymbol P d Λ r = 0 ∧ r.1 ≠ 0})
    {r : WaveLattice} (hr : quadValue r.2 = 0) : c r = 0 := by
  by_contra hn
  obtain ⟨hres, hangular⟩ := hc (show r ∈ Function.support c from hn)
  exact hangular (angular_label_eq_zero_of_resonance_of_radial_label_eq_zero hP hΛ hres hr)

/-- The wave lattice series recovers the original profile at the phase of the generator. -/
theorem lattice_reconstruct_line_wave_coefficients {q : WaveLattice} (hq : q.1 ≠ 0)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f (2 * Real.pi))
    (d : ℕ) (θ : ℝ × ℝ) (x : ℝ) :
    latticeReconstruct d (lineWaveCoefficients q f) θ x = f (waveLatticePhase d θ x q) := by
  rw [lineWaveCoefficients, lattice_reconstruct_line_embedding hq]
  exact (hasSum_fourierCoeffOn_mul_lattice_char d θ x q hf hp).tsum_eq

/-- The normalized radial primitive of rapidly decaying resonant coefficients is
annihilated by the inward principal operator. -/
theorem lattice_principal_operator_reconstruct_radial_primitive_eq_zero
    {P d Λ : ℕ} {c : WaveLattice → ℂ} (hc : RapidLattice c)
    (hres : Function.support c ⊆ {r | latticeInwardSymbol P d Λ r = 0}) :
    latticePrincipalOperator P Λ (latticeReconstruct d (latticeRadialPrimitive d c)) = 0 := by
  rw [lattice_principal_operator_reconstruct (hc.radial_primitive d)]
  have hzero : (fun r ↦ (latticeInwardSymbol P d Λ r : ℂ) * latticeRadialPrimitive d c r) = 0 := by
    funext r
    by_cases hr : r ∈ Function.support c
    · have hs : latticeInwardSymbol P d Λ r = 0 := hres hr
      simp only [hs, Complex.ofReal_zero, zero_mul, Pi.zero_apply]
    · have hz : c r = 0 := not_ne_iff.mp hr
      simp only [latticeRadialPrimitive, hz, zero_div, mul_zero, Pi.zero_apply]
  rw [hzero]
  funext θ x
  exact lattice_series_zero _

/-- The Fourier lift of a smooth real-valued zero-mean profile gives rapid,
conjugate-symmetric resonant coefficients. Its normalized radial primitive solves
the homogeneous inward equation with twice its radial derivative equal to the profile. -/
theorem resonant_line_wave {P d Λ : ℕ} (hP : 0 < P) (hd : 0 < d) (hΛ : 0 < Λ)
    {q : WaveLattice} (hq : q.1 ≠ 0) (hres : latticeInwardSymbol P d Λ q = 0)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f (2 * Real.pi))
    (hreal : ∀ t, (f t).im = 0) (hmean : (∫ t in (0 : ℝ)..(2 * Real.pi), f t) = 0) :
    let c := lineWaveCoefficients q f
    let F := latticeReconstruct d (latticeRadialPrimitive d c)
    RapidLattice c ∧ LatticeConjSymmetric c ∧
      Function.support c ⊆ {r | latticeInwardSymbol P d Λ r = 0 ∧ r.1 ≠ 0} ∧
      (∀ r, quadValue r.2 = 0 → c r = 0) ∧
      (∀ θ x, latticeReconstruct d c θ x = f (waveLatticePhase d θ x q)) ∧
      latticePrincipalOperator P Λ F = 0 ∧
      (∀ θ x, 2 * deriv (F θ) x = f (waveLatticePhase d θ x q)) := by
  dsimp only
  have hrapid := rapid_lattice_line_wave_coefficients hq hf hp
  have hsupport := support_line_wave_coefficients_subset hq hres hmean
  have hzero := fun r hr ↦
    apply_eq_zero_of_radial_label_eq_zero_of_support_subset_resonances hP hΛ hsupport (r := r) hr
  have hreconstruct := lattice_reconstruct_line_wave_coefficients hq hf hp d
  exact ⟨hrapid, lattice_conj_symmetric_line_wave_coefficients hq hreal, hsupport, hzero,
    hreconstruct, lattice_principal_operator_reconstruct_radial_primitive_eq_zero hrapid
      (fun r hr ↦ (hsupport hr).1),
    fun θ x ↦ (two_mul_deriv_lattice_reconstruct_radial_primitive hd hrapid hzero θ x).trans
      (hreconstruct θ x)⟩

end NLW
