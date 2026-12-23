module

public import NLW.Oscillator.CompactPotential

import NLW.Oscillator.TailRadius
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Compact comparison away from the upper pulse singularity -/

public section

open Metric Set

namespace NLW

/-- The compact part of the shifted time strip, with a disk about the upper pole removed. -/
@[expose] def compactPulseBox (ρ : ℝ) : Set ℂ :=
  {Z | |Z.re| ≤ 65 ∧ -(1 / 4 : ℝ) ≤ Z.im ∧ Z.im ≤ Real.pi / 2 ∧
    ρ / 4 ≤ ‖Z - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I‖}

private theorem one_lt_pi_div_two : 1 < Real.pi / 2 := by
  have h := Real.sin_lt Real.pi_div_two_pos
  rwa [Real.sin_pi_div_two] at h

/-- The box is compact for every exclusion parameter. -/
theorem isCompact_compactPulseBox (ρ : ℝ) : IsCompact (compactPulseBox ρ) := by
  have hclosed : IsClosed (compactPulseBox ρ) :=
    (isClosed_le Complex.continuous_re.abs continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
        ((isClosed_le Complex.continuous_im continuous_const).inter
          (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)))
  apply (isCompact_closedBall (0 : ℂ) (65 + Real.pi / 2)).of_isClosed_subset hclosed
  intro Z hZ
  obtain ⟨hre, hlo, hhi, _⟩ := hZ
  rw [mem_closedBall, dist_zero_right]
  have him : |Z.im| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨by linarith only [hlo, one_lt_pi_div_two], hhi⟩
  exact (Complex.norm_le_abs_re_add_abs_im Z).trans (add_le_add hre him)

/-- On the top edge, the removed disk excludes the only point on the slit. -/
theorem compactPulseBox_subset_slitPulseStrip {ρ : ℝ} (hρ : 0 < ρ) :
    compactPulseBox ρ ⊆ slitPulseStrip := by
  intro Z hZ
  obtain ⟨_, hlo, hhi, hdist⟩ := hZ
  have him : |Z.im| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨by linarith only [hlo, one_lt_pi_div_two], hhi⟩
  refine ⟨him.trans_lt (by linarith only [Real.pi_pos]), ?_⟩
  by_cases hre : Z.re = 0
  · left
    change |Z.im| < Real.pi / 2
    have hlo' : -(Real.pi / 2) < Z.im := by linarith only [hlo, one_lt_pi_div_two]
    refine abs_lt.mpr ⟨hlo', ?_⟩
    apply lt_of_le_of_ne hhi
    intro heq
    have hpoint : Z = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      rw [← Complex.re_add_im Z, hre, heq, Complex.ofReal_zero, zero_add]
    rw [hpoint, sub_self, norm_zero] at hdist
    linarith only [hρ, hdist]
  · exact Or.inr hre

/-- Real points in the horizontal range of the box belong to it without translation. -/
theorem ofReal_mem_compactPulseBox {ρ t : ℝ} (hρ : ρ ≤ 1 / 8) (ht : |t| ≤ 65) :
    (t : ℂ) ∈ compactPulseBox ρ := by
  refine ⟨ht, by norm_num [Complex.ofReal_im], Real.pi_div_two_pos.le, ?_⟩
  have h := Complex.abs_im_le_norm ((t : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_sub, abs_neg,
    abs_of_pos Real.pi_div_two_pos] at h
  exact (show ρ / 4 ≤ Real.pi / 2 by linarith only [hρ, one_lt_pi_div_two]).trans h

/-- For small parameters the excess width is between zero and six times the parameter.
Subtracting it in the imaginary direction puts the specified strip points in the box. -/
theorem sub_stripWidth_excess_mem_compactPulseBox {ρ s : ℝ} {T : ℂ}
    (hs : 0 ≤ s) (hsmall : s ≤ 1 / 24) (ht : |T.re| ≤ 65)
    (hy : T.im ∈ Icc 0 (stripWidth s))
    (hdist : ρ / 4 ≤ ‖T - (stripWidth s : ℂ) * Complex.I‖) :
    let Δ := stripWidth s - Real.pi / 2
    0 ≤ Δ ∧ Δ ≤ 6 * s ∧ T - (Δ : ℂ) * Complex.I ∈ compactPulseBox ρ := by
  dsimp only
  obtain ⟨hΔ₀, hΔ₁, _⟩ := stripWidth_tail_bounds hs (hsmall.trans (by norm_num))
  refine ⟨hΔ₀, hΔ₁, ?_⟩
  have hre (a : ℝ) : (T - (a : ℂ) * Complex.I).re = T.re := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, mul_zero, zero_mul, sub_zero]
  have him (a : ℝ) : (T - (a : ℂ) * Complex.I).im = T.im - a := by
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero]
  refine ⟨by simpa only [hre] using ht, ?_, ?_, ?_⟩
  · rw [him]
    linarith only [hy.1, hΔ₁, hsmall]
  · rw [him]
    linarith only [hy.2]
  · rw [Complex.ofReal_sub]
    convert hdist using 2
    ring

/-- The compact pulse branch has a holomorphic inverse and potential. Uniformly
on the indicated upper strip points, the inverse is close to the shifted time and
the potential is close to the limiting potential at that shifted time. For parameters
arising from a normalized odd-power oscillator the same branch agrees with its
truncated scaled potential on the unshifted real interval. -/
theorem exists_analyticOnNhd_complexPulsePotential_compactPulseBox
    {ρ : ℝ} (hρ : 0 < ρ) (hρmax : ρ ≤ 1 / 8) :
    ∃ (U : Set ℂ) (r C ε : ℝ), IsOpen U ∧ compactPulseBox ρ ⊆ U ∧
      U ⊆ slitPulseStrip ∧ 0 < r ∧ 0 < C ∧ 0 < ε ∧
      ∀ s ∈ Icc (0 : ℝ) ε, ∃ g W : ℂ → ℂ,
        AnalyticOnNhd ℂ g U ∧ AnalyticOnNhd ℂ W U ∧
        W = complexPulseProfilePotential s ∘ g ∧
        (∀ T ∈ U, g T ∈ closedBall T r ∧ g T ∈ slitPulseStrip ∧
          complexPulseMap s (g T) = T ∧
          (∀ z ∈ closedBall T r, complexPulseMap s z = T → z = g T)) ∧
        (∀ T : ℂ, |T.re| ≤ 65 → T.im ∈ Icc 0 (stripWidth s) →
          ρ / 4 ≤ ‖T - (stripWidth s : ℂ) * Complex.I‖ →
          let Z := T - ((stripWidth s - Real.pi / 2 : ℝ) : ℂ) * Complex.I
          T ∈ U ∧ ‖g T - Z‖ ≤ C * s ∧ ‖W T - 2 / Complex.cosh Z ^ 2‖ ≤ C * s) ∧
        (∀ t : ℝ, |t| ≤ 65 → ∃ x : ℝ, pulseMap s x = t ∧ g t = (x : ℂ)) ∧
        (∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}, Odd p → 1 < p → 0 < η →
          pulseExponent p = s →
          η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1) →
          (∀ t, HasDerivAt P (v t) t) → (∀ t, HasDerivAt v (-(P t ^ p)) t) →
          0 < P 0 → v 0 = 0 →
          IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi) →
          ∀ t : ℝ, |t| ≤ 65 → W (t : ℂ) = (truncatedScaledPotential p P η t : ℂ)) := by
  have hK := isCompact_compactPulseBox ρ
  have hKS := compactPulseBox_subset_slitPulseStrip hρ
  obtain ⟨U, r, B, εW, hU, hKU, hUS, hr, hB, hεW, hpotential⟩ :=
    exists_analyticOnNhd_complexPulsePotential_of_isCompact hK hKS
  obtain ⟨_, _, A, εg, _, _, _, _, hA, hεg, hinverse⟩ :=
    exists_analyticOnNhd_complexPulseMap_inverse_of_isCompact hK hKS
  let ε := min εW (min εg (min (1 / 24) (r / (A + 1))))
  have hden : 0 < A + 1 := by linarith only [hA]
  have hε : 0 < ε := lt_min hεW (lt_min hεg (lt_min (by norm_num) (div_pos hr hden)))
  refine ⟨U, r, max A B, ε, hU, hKU, hUS, hr, hB.trans_le (le_max_right _ _), hε, ?_⟩
  intro s hs
  have hsW := hs.2.trans (min_le_left _ _)
  have hsg := hs.2.trans (min_le_right _ _)
  have hsmall := hsg.trans (min_le_right _ _)
  have hAs : A * s ≤ r := by
    have h := (le_div_iff₀ hden).mp (hsmall.trans (min_le_right _ _))
    linarith only [h, hs.1]
  obtain ⟨g, W, hg, hW, hcomp, hroot, hshift, hreal⟩ := hpotential s ⟨hs.1, hsW⟩
  obtain ⟨f, _, hfroot, hfshift⟩ := hinverse s ⟨hs.1, hsg.trans (min_le_left _ _)⟩
  have hreal' (t : ℝ) (ht : |t| ≤ 65) : ∃ x : ℝ, pulseMap s x = t ∧ g t = (x : ℂ) :=
    hreal t (ofReal_mem_compactPulseBox hρmax ht)
  refine ⟨g, W, hg, hW, hcomp, hroot, ?_, hreal', ?_⟩
  · intro T ht hy hdist
    let d := ((stripWidth s - Real.pi / 2 : ℝ) : ℂ) * Complex.I
    have hZ : T - d ∈ compactPulseBox ρ :=
      (sub_stripWidth_excess_mem_compactPulseBox hs.1 (hsmall.trans (min_le_left _ _))
        ht hy hdist).2.2
    obtain ⟨hTU, hest⟩ := hshift (T - d) hZ
    obtain ⟨hTV, hfest⟩ := hfshift (T - d) hZ
    rw [sub_add_cancel] at hTU hest hTV hfest
    obtain ⟨_, _, hfmap, _, _, hfdev, _⟩ := hfroot T hTV
    have hfball : f T ∈ closedBall T r := by
      rw [mem_closedBall, dist_eq_norm]
      exact hfdev.trans hAs
    have heq : f T = g T := (hroot T hTU).2.2.2 _ hfball hfmap
    rw [heq] at hfest
    exact ⟨hTU, hfest.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.1),
      hest.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.1)⟩
  · intro p P v η hp hp₁ hη hparam hscale hP hv hP₀ hv₀ hleast t ht
    obtain ⟨x, hx, hgx⟩ := hreal' t ht
    rw [hcomp, Function.comp_apply, hgx, ← hparam,
      complexPulseProfilePotential_eq_truncatedScaledPotential_at_pulseMap
        hp hp₁ hη hscale hP hv hP₀ hv₀ hleast, hparam, hx]

end NLW
