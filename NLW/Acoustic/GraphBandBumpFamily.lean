module

public import NLW.Acoustic.GraphBandCompactness
public import NLW.Acoustic.TransverseBump

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A normalized transverse bump family for moving bands

Translate and dilate a single smooth profile with the weighted `L²`
normalization. The scale-weighted derivative is bounded by the derivative of
the fixed profile, and rescaling recovers that profile exactly.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace NLW

/-- Transport a unit-band profile to `[a, a + w]` with the `L²` amplitude factor. -/
@[expose] noncomputable def bandBump (a w : ℝ) (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Real.sqrt w)⁻¹ * p ((x - a) / w)

/-- Rescaling the dilated bump recovers its unit-band profile. -/
theorem bandRescale_bandBump {a w : ℝ} (hw : 0 < w) (p : ℝ → ℝ) :
    bandRescale a w (bandBump a w p) = p := by
  funext y
  rw [bandRescale, bandBump, add_sub_cancel_left, mul_div_cancel_left₀ _ hw.ne',
    ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hw).ne', one_mul]

private theorem contDiff_bandBump {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (a w : ℝ) :
    ContDiff ℝ ∞ (bandBump a w p) :=
  contDiff_const.mul (hp.comp ((contDiff_id.sub contDiff_const).div_const w))

private theorem tsupport_bandBump_subset {a w : ℝ} (hw : 0 < w) {p : ℝ → ℝ}
    (hp : tsupport p ⊆ Icc 0 1) :
    tsupport (bandBump a w p) ⊆ Icc a (a + w) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  rw [mem_support, bandBump] at hx
  have hx' : (x - a) / w ∈ support p := mem_support.mpr (right_ne_zero_of_mul hx)
  have h := hp (subset_tsupport p hx')
  have hlo := (le_div_iff₀ hw).mp h.1
  have hhi := (div_le_iff₀ hw).mp h.2
  rw [zero_mul] at hlo
  rw [one_mul] at hhi
  exact ⟨sub_nonneg.mp hlo, by linarith only [hhi]⟩

/-- The width factors in the derivative cancel exactly. -/
theorem mul_sqrt_mul_norm_deriv_bandBump {a w : ℝ} (hw : 0 < w) {p : ℝ → ℝ}
    (hp : Differentiable ℝ p) (x : ℝ) :
    w * Real.sqrt w * ‖deriv (bandBump a w p) x‖ = ‖deriv p ((x - a) / w)‖ := by
  have hi : HasDerivAt (fun y : ℝ => (y - a) / w) (1 / w) x :=
    ((hasDerivAt_id x).sub_const a).div_const w
  have hd : HasDerivAt (bandBump a w p)
      ((Real.sqrt w)⁻¹ * (deriv p ((x - a) / w) * (1 / w))) x :=
    (((hp _).hasDerivAt.comp x hi).const_mul (Real.sqrt w)⁻¹)
  have hscale : w * Real.sqrt w * (Real.sqrt w)⁻¹ * (1 / w) = 1 := by
    rw [mul_assoc w (Real.sqrt w) (Real.sqrt w)⁻¹,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hw).ne', mul_one, one_div, mul_inv_cancel₀ hw.ne']
  rw [hd.deriv, norm_mul, norm_mul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg w)),
    Real.norm_of_nonneg (div_nonneg zero_le_one hw.le)]
  calc
    _ = (w * Real.sqrt w * (Real.sqrt w)⁻¹ * (1 / w)) * ‖deriv p ((x - a) / w)‖ := by
      ring
    _ = _ := by rw [hscale, one_mul]

private theorem exists_normalized_unit_band_profile {J : ℝ} (hJ : 0 < J) :
    ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧ tsupport p ⊆ Icc 0 1 ∧
      eLpNorm p 2 (ENNReal.ofReal J • volume) = 1 := by
  obtain ⟨q, hq, hqc, hqs, hqn⟩ :=
    exists_normalized_transverse_bump (r := 1) hJ zero_lt_one
  let p : ℝ → ℝ := fun x => q (x - 1 / 2)
  have hp : ContDiff ℝ ∞ p := hq.comp (contDiff_id.sub contDiff_const)
  refine ⟨p, hp, ?_, ?_⟩
  · apply closure_minimal _ isClosed_Icc
    intro x hx
    change q (x - 1 / 2) ≠ 0 at hx
    have h := hqs (subset_tsupport q (mem_support.mpr hx))
    change |x - 1 / 2| < (1 : ℝ) / 2 at h
    obtain ⟨hlo, hhi⟩ := abs_lt.mp h
    exact ⟨by linarith only [hlo], by linarith only [hhi]⟩
  · have hshift : bandRescale (-(1 / 2)) 1 q = p := by
      funext x
      simp only [bandRescale, Real.sqrt_one, one_mul, p, sub_eq_add_neg]
      rw [add_comm (-(1 / 2 : ℝ)) x]
    rw [← hshift, eLpNorm_bandRescale (J := J) zero_lt_one hq.continuous.measurable]
    exact eLpNorm_two_transverse_bump hJ hq.continuous hqc hqn

/-- One normalized smooth profile gives a normalized bump on every positive-width
band, with a common scale-adapted derivative bound. -/
theorem exists_normalized_bandBump_family {J : ℝ} (hJ : 0 < J) :
    ∃ (p : ℝ → ℝ) (K : ℝ≥0), ContDiff ℝ ∞ p ∧ tsupport p ⊆ Icc 0 1 ∧
      eLpNorm p 2 (ENNReal.ofReal J • volume) = 1 ∧
      ∀ a w : ℝ, 0 < w →
        ContDiff ℝ ∞ (bandBump a w p) ∧ HasCompactSupport (bandBump a w p) ∧
        tsupport (bandBump a w p) ⊆ Icc a (a + w) ∧
        eLpNorm (bandBump a w p) 2 (ENNReal.ofReal J • volume) = 1 ∧
        ∀ x, w * Real.sqrt w * ‖deriv (bandBump a w p) x‖ ≤ K := by
  obtain ⟨p, hp, hs, hn⟩ := exists_normalized_unit_band_profile hJ
  have hc : HasCompactSupport p := isCompact_Icc.of_isClosed_subset isClosed_closure hs
  obtain ⟨M, hM⟩ := hc.deriv.exists_bound_of_continuous (hp.continuous_deriv (by simp))
  let K : ℝ≥0 := ⟨M, (norm_nonneg (deriv p 0)).trans (hM 0)⟩
  refine ⟨p, K, hp, hs, hn, ?_⟩
  intro a w hw
  have hb := contDiff_bandBump hp a w
  have hbs := tsupport_bandBump_subset hw hs (a := a)
  refine ⟨hb, isCompact_Icc.of_isClosed_subset isClosed_closure hbs, hbs, ?_, ?_⟩
  · have he := eLpNorm_bandRescale (a := a) (J := J) hw hb.continuous.measurable
    rw [bandRescale_bandBump hw p] at he
    exact he.symm.trans hn
  · intro x
    rw [mul_sqrt_mul_norm_deriv_bandBump hw (hp.differentiable (by simp))]
    exact hM ((x - a) / w)

/-- The normalized test functions for moving bands can be chosen by dilating one profile. For them
the compactness theorem for rescaled bands applies for arbitrary positive widths. -/
theorem exists_tendsto_bandRescale_bandBump {J : ℝ} (hJ : 0 < J) {a w : ℕ → ℝ}
    (hw : ∀ n, 0 < w n) :
    ∃ (p : ℝ → ℝ) (K : ℝ≥0) (l : Filter ℕ) (G : ℝ → ℝ),
      ContDiff ℝ ∞ p ∧ tsupport p ⊆ Icc 0 1 ∧
      eLpNorm p 2 (ENNReal.ofReal J • volume) = 1 ∧
      l.NeBot ∧ l ≤ atTop ∧ LipschitzWith K G ∧ support G ⊆ Icc 0 1 ∧
      TendstoUniformly (fun n => bandRescale (a n) (w n) (bandBump (a n) (w n) p)) G l ∧
      Tendsto (fun n => eLpNorm (bandRescale (a n) (w n) (bandBump (a n) (w n) p) - G) 2
        (ENNReal.ofReal J • volume)) l (𝓝 0) ∧
      eLpNorm G 2 (ENNReal.ofReal J • volume) = 1 := by
  obtain ⟨p, K, hp, hs, hn, hfamily⟩ := exists_normalized_bandBump_family hJ
  let χ : ℕ → ℝ → ℝ := fun n => bandBump (a n) (w n) p
  have hb (n : ℕ) := hfamily (a n) (w n) (hw n)
  obtain ⟨l, G, hl, hla, hGL, hGs, hU, hL₂, hGn⟩ :=
    exists_tendsto_bandRescale_of_deriv_bound (J := J) (χ := χ) hw
      (fun n => (hb n).1.differentiable (by simp))
      (fun n => (hb n).2.2.1)
      (fun n => (hb n).2.2.2.1)
      (fun n => (hb n).2.2.2.2)
  exact ⟨p, K, l, G, hp, hs, hn, hl, hla, hGL, hGs, hU, hL₂, hGn⟩

end NLW
