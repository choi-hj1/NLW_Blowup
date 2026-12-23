module

public import NLW.Angular.Mean
public import NLW.Angular.MeanReconstruction
public import NLW.Angular.LineWave
public import NLW.Angular.ResonantLine

import NLW.Angular.CircleReconstruction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Ring

/-! # Angular orthogonality of distinct line waves -/

public section

open scoped ContDiff Interval

namespace NLW

/-- For angular labels with nonzero determinant, two integer harmonics can cancel only
when both harmonic indices are zero. -/
theorem eq_zero_and_eq_zero_of_zsmul_add_eq_zero_of_angular_label_det_ne_zero
    {u v : ℤ × ℤ} (hdet : angularLabelDet u v ≠ 0) {k l : ℤ}
    (h : k • u + l • v = 0) : k = 0 ∧ l = 0 := by
  have h₁ : k * u.1 + l * v.1 = 0 := congrArg Prod.fst h
  have h₂ : k * u.2 + l * v.2 = 0 := congrArg Prod.snd h
  have hk : k * angularLabelDet u v = 0 := by
    calc
      _ = (k * u.1 + l * v.1) * v.2 - (k * u.2 + l * v.2) * v.1 := by
        unfold angularLabelDet
        ring
      _ = 0 := by rw [h₁, h₂, zero_mul, zero_mul, sub_self]
  have hl : l * angularLabelDet u v = 0 := by
    calc
      _ = u.1 * (k * u.2 + l * v.2) - u.2 * (k * u.1 + l * v.1) := by
        unfold angularLabelDet
        ring
      _ = 0 := by rw [h₁, h₂, mul_zero, mul_zero, sub_self]
  exact ⟨(mul_eq_zero.mp hk).resolve_right hdet, (mul_eq_zero.mp hl).resolve_right hdet⟩

private theorem angular_labels_ne_zero {u v : ℤ × ℤ} (hdet : angularLabelDet u v ≠ 0) :
    u ≠ 0 ∧ v ≠ 0 := by
  constructor
  · rintro rfl
    exact hdet (by simp [angularLabelDet])
  · rintro rfl
    exact hdet (by simp [angularLabelDet])

/-- At an angular-zero mode, convolution of embeddings on independent angular lines
vanishes except at the full zero mode, where it is the product of their constant coefficients. -/
theorem lattice_conv_line_embedding_of_angular_eq_zero {q r n : WaveLattice}
    (hdet : angularLabelDet q.1 r.1 ≠ 0) (hn : n.1 = 0) (a b : ℤ → ℂ) :
    latticeConv (lineEmbedding q a) (lineEmbedding r b) n =
      if n = 0 then a 0 * b 0 else 0 := by
  classical
  have hindices (m : WaveLattice) (ha : lineEmbedding q a m ≠ 0)
      (hb : lineEmbedding r b (n - m) ≠ 0) : n = 0 ∧ m = 0 := by
    obtain ⟨k, hk⟩ := support_line_embedding_subset q a ha
    obtain ⟨l, hl⟩ := support_line_embedding_subset r b hb
    change k • q = m at hk
    change l • r = n - m at hl
    have hsum : k • q + l • r = n := by rw [hk, hl, add_comm, sub_add_cancel]
    obtain ⟨hk₀, hl₀⟩ := eq_zero_and_eq_zero_of_zsmul_add_eq_zero_of_angular_label_det_ne_zero
      hdet ((congrArg Prod.fst hsum).trans hn)
    rw [hk₀, zero_smul] at hk
    rw [hk₀, hl₀, zero_smul, zero_smul, zero_add] at hsum
    exact ⟨hsum.symm, hk.symm⟩
  rw [latticeConv, tsum_eq_single (0 : WaveLattice)]
  · rw [sub_zero]
    by_cases h : n = 0
    · subst n
      obtain ⟨hq, hr⟩ := angular_labels_ne_zero hdet
      rw [ite_eq_left rfl]
      have hat := line_embedding_apply_zsmul hq a 0
      have hbt := line_embedding_apply_zsmul hr b 0
      rw [zero_smul] at hat hbt
      rw [hat, hbt]
    · rw [ite_eq_right h, mul_eq_zero]
      by_contra hz
      obtain ⟨ha, hb⟩ := not_or.mp hz
      exact h (hindices 0 ha (by rwa [sub_zero])).1
  · intro m hm
    rw [mul_eq_zero]
    by_contra hz
    obtain ⟨ha, hb⟩ := not_or.mp hz
    exact hm (hindices m ha hb).2

/-- The angular mean of a product reconstructed on independent angular lines is the
product of the constant coefficients, at every axial coordinate. -/
theorem angular_mean_complex_lattice_reconstruct_line_embedding_mul {q r : WaveLattice}
    (hdet : angularLabelDet q.1 r.1 ≠ 0) {a b : ℤ → ℂ}
    (ha : RapidLattice (lineEmbedding q a)) (hb : RapidLattice (lineEmbedding r b))
    (d : ℕ) (x : ℝ) :
    angularMeanComplex (fun θ ↦
      latticeReconstruct d (lineEmbedding q a) θ x *
      latticeReconstruct d (lineEmbedding r b) θ x) = a 0 * b 0 := by
  have hconv : RapidLattice (latticeConv (lineEmbedding q a) (lineEmbedding r b)) :=
    fun j ↦ summable_weighted_norm_lattice_conv (ha j) (hb j)
  have hprod (θ : ℝ × ℝ) :
      latticeReconstruct d (lineEmbedding q a) θ x *
          latticeReconstruct d (lineEmbedding r b) θ x =
        latticeReconstruct d (latticeConv (lineEmbedding q a) (lineEmbedding r b)) θ x :=
    (lattice_series_lattice_conv d θ x ha hb).symm
  simp_rw [hprod]
  rw [angular_mean_complex_lattice_reconstruct hconv d (0, 0) x, latticeReconstruct,
    latticeSeries, tsum_eq_single (0 : WaveLattice)]
  · rw [ite_eq_left (show (0 : WaveLattice).1 = 0 from rfl),
      lattice_conv_line_embedding_of_angular_eq_zero hdet rfl, ite_eq_left rfl,
      lattice_char_zero, mul_one]
  · intro n hn
    by_cases hn' : n.1 = 0
    · rw [ite_eq_left hn', lattice_conv_line_embedding_of_angular_eq_zero hdet hn',
        ite_eq_right hn, zero_mul]
    · rw [ite_eq_right hn', zero_mul]

private theorem shifted_line_profile {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2 * Real.pi))
    (hm : (∫ t in (0 : ℝ)..(2 * Real.pi), f t) = 0) (φ : ℝ) :
    let F : ℝ → ℂ := fun t ↦ (f (t + φ) : ℂ)
    ContDiff ℝ ∞ F ∧ Function.Periodic F (2 * Real.pi) ∧
      AddCircle.fourierCoeffOn Real.two_pi_pos F 0 = 0 := by
  dsimp only
  refine ⟨Complex.ofRealCLM.contDiff.comp (hf.comp (contDiff_id.add contDiff_const)), ?_, ?_⟩
  · intro t
    change (f ((t + 2 * Real.pi) + φ) : ℂ) = (f (t + φ) : ℂ)
    rw [add_right_comm t, hp]
  · apply (fourierCoeffOn_zero_eq_zero_iff Real.two_pi_pos _).2
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_comp_add_right,
      add_comm (2 * Real.pi)]
    simpa only [zero_add, hm, Complex.ofReal_zero] using
      congrArg Complex.ofReal (hp.intervalIntegral_add_eq φ 0)

/-- Smooth, real-valued, zero-mean periodic profiles on independent angular lines have
zero double angular mean of their product for arbitrary shifts. -/
theorem angular_mean_mul_angular_phase_eq_zero_of_angular_label_det_ne_zero
    {q r : WaveLattice} (hdet : angularLabelDet q.1 r.1 ≠ 0)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfp : Function.Periodic f (2 * Real.pi)) (hgp : Function.Periodic g (2 * Real.pi))
    (hfm : (∫ t in (0 : ℝ)..(2 * Real.pi), f t) = 0)
    (hgm : (∫ t in (0 : ℝ)..(2 * Real.pi), g t) = 0) (φ ψ : ℝ) :
    angularMean (fun θ ↦ f (angularPhase q.1 φ θ) * g (angularPhase r.1 ψ θ)) = 0 := by
  obtain ⟨hq, hr⟩ := angular_labels_ne_zero hdet
  obtain ⟨hF, hFp, hFm⟩ := shifted_line_profile hf hfp hfm φ
  obtain ⟨hG, hGp, hGm⟩ := shifted_line_profile hg hgp hgm ψ
  have hmean := angular_mean_complex_lattice_reconstruct_line_embedding_mul hdet
    (rapid_lattice_line_wave_coefficients hq hF hFp)
    (rapid_lattice_line_wave_coefficients hr hG hGp) 1 0
  change angularMeanComplex (fun θ ↦
      latticeReconstruct 1 (lineWaveCoefficients q _) θ 0 *
      latticeReconstruct 1 (lineWaveCoefficients r _) θ 0) = _ at hmean
  simp_rw [lattice_reconstruct_line_wave_coefficients hq hF hFp,
    lattice_reconstruct_line_wave_coefficients hr hG hGp] at hmean
  apply Complex.ofReal_eq_zero.mp
  simpa only [waveLatticePhase, mul_zero, sub_zero, angularPhase, ← Complex.ofReal_mul,
    angularMeanComplex, intervalIntegral.integral_ofReal, ← Complex.ofReal_pow,
    ← Complex.ofReal_div, angularMean, hFm, hGm, zero_mul] using hmean

end NLW
