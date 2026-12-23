module

public import NLW.Oscillator.HighScatter
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Ring

/-!
# Wronskian comparison for complex oscillator potentials

The bilinear Wronskian compares two solutions at the same free frequency.
In forward transfer, identical incoming amplitudes give zero left boundary term.
If the reference wave has only a forward outgoing mode, the right boundary term
isolates the backward amplitude of the other wave.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace NLW

/-- The bilinear Wronskian `g f' - g' f` of two complex phase states. -/
@[expose] def shiftWronskian (g dg f df : ℝ → ℂ) (t : ℝ) : ℂ :=
  g t * df t - dg t * f t

variable {u a b t : ℝ} {V W g dg f df : ℝ → ℂ}

/-- For waves with potentials `V` and `W` in that order, the Wronskian derivative is
`(V - W) g f`. -/
theorem hasDerivAt_shiftWronskian
    (hg : HasDerivAt g (dg t) t) (hf : HasDerivAt f (df t) t)
    (hdg : HasDerivAt dg (-(((u : ℂ) ^ 2 + V t) * g t)) t)
    (hdf : HasDerivAt df (-(((u : ℂ) ^ 2 + W t) * f t)) t) :
    HasDerivAt (shiftWronskian g dg f df) ((V t - W t) * g t * f t) t := by
  unfold shiftWronskian
  convert (hg.mul hdf).sub (hdg.mul hf) using 1
  ring

/-- The integral of the potential difference weighted by the two waves equals the
Wronskian at the end minus the Wronskian at the start of the oriented interval. -/
theorem intervalIntegral_sub_potential_mul_eq_shiftWronskian_sub
    (hV : IntegrableOn V (uIcc a b)) (hW : IntegrableOn W (uIcc a b))
    (hg : ∀ t ∈ uIcc a b, HasDerivAt g (dg t) t)
    (hf : ∀ t ∈ uIcc a b, HasDerivAt f (df t) t)
    (hdg : ∀ t ∈ uIcc a b, HasDerivAt dg (-(((u : ℂ) ^ 2 + V t) * g t)) t)
    (hdf : ∀ t ∈ uIcc a b, HasDerivAt df (-(((u : ℂ) ^ 2 + W t) * f t)) t) :
    (∫ t in a..b, (V t - W t) * g t * f t) =
      shiftWronskian g dg f df b - shiftWronskian g dg f df a := by
  have hVsubW : IntegrableOn (fun t => V t - W t) (uIcc a b) := hV.sub hW
  have hint := (hVsubW.mul_continuousOn (HasDerivAt.continuousOn hg) isCompact_uIcc)
    |>.mul_continuousOn (HasDerivAt.continuousOn hf) isCompact_uIcc
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hasDerivAt_shiftWronskian (hg t ht) (hf t ht) (hdg t ht) (hdf t ht))
    hint.intervalIntegrable

/-- At any point and nonzero frequency, the Wronskian in free coordinates is
`2 i u` times the backward-forward product minus the forward-backward product. -/
theorem shiftWronskian_eq_freeCoeffPair (hu : u ≠ 0) (t : ℝ) :
    shiftWronskian g dg f df t = 2 * (u : ℂ) * Complex.I *
      ((freeCoeffPair u g dg t).2 * (freeCoeffPair u f df t).1 -
        (freeCoeffPair u g dg t).1 * (freeCoeffPair u f df t).2) := by
  obtain ⟨hg, hdg⟩ := freeCoeff_reconstruct hu g dg t
  obtain ⟨hf, hdf⟩ := freeCoeff_reconstruct hu f df t
  have hexp : Complex.exp ((u : ℂ) * Complex.I * t) *
      Complex.exp (-((u : ℂ) * Complex.I * t)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  unfold shiftWronskian
  rw [← hg, ← hdg, ← hf, ← hdf]
  change _ = 2 * (u : ℂ) * Complex.I *
    (freeCoeffB u g dg t * freeCoeffA u f df t - freeCoeffA u g dg t * freeCoeffB u f df t)
  calc
    _ = (2 * (u : ℂ) * Complex.I *
          (freeCoeffB u g dg t * freeCoeffA u f df t - freeCoeffA u g dg t * freeCoeffB u f df t)) *
        (Complex.exp ((u : ℂ) * Complex.I * t) * Complex.exp (-((u : ℂ) * Complex.I * t))) := by ring
    _ = _ := by rw [hexp, mul_one]

/-- Limits of the two free-amplitude pairs give the corresponding Wronskian limit. -/
theorem tendsto_shiftWronskian_of_freeCoeffPair (hu : u ≠ 0) {l : Filter ℝ}
    {G F : ℂ × ℂ} (hg : Tendsto (freeCoeffPair u g dg) l (𝓝 G))
    (hf : Tendsto (freeCoeffPair u f df) l (𝓝 F)) :
    Tendsto (shiftWronskian g dg f df) l
      (𝓝 (2 * (u : ℂ) * Complex.I * (G.2 * F.1 - G.1 * F.2))) := by
  exact ((hg.snd_nhds.mul hf.fst_nhds).sub (hg.fst_nhds.mul hf.snd_nhds)).const_mul
    (2 * (u : ℂ) * Complex.I) |>.congr fun t =>
      (shiftWronskian_eq_freeCoeffPair hu t).symm

private theorem exists_norm_le_of_freeCoeffPair (hu : u ≠ 0)
    (hg : Continuous g) (hdg : Continuous dg) {Gₗ Gᵣ : ℂ × ℂ}
    (hleft : Tendsto (freeCoeffPair u g dg) atBot (𝓝 Gₗ))
    (hright : Tendsto (freeCoeffPair u g dg) atTop (𝓝 Gᵣ)) :
    ∃ C : ℝ, ∀ t, ‖g t‖ ≤ C := by
  have hcont : Continuous (freeCoeffPair u g dg) := continuousOn_univ.mp
    (continuousOn_freeCoeffPair hg.continuousOn hdg.continuousOn u)
  have hbounded := hcont.isBounded_range_iff_isBigO_atTop_atBot.mpr
    ⟨Asymptotics.isBigO_const_of_tendsto hright (one_ne_zero : (1 : ℝ) ≠ 0),
      Asymptotics.isBigO_const_of_tendsto hleft (one_ne_zero : (1 : ℝ) ≠ 0)⟩
  obtain ⟨C, hC⟩ := hbounded.exists_norm_le
  refine ⟨C + C, fun t => ?_⟩
  have hp : ‖Complex.exp ((u : ℂ) * Complex.I * t)‖ = 1 := by
    rw [show (u : ℂ) * Complex.I * t = ((u * t : ℝ) : ℂ) * Complex.I by
      rw [Complex.ofReal_mul]
      ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hm : ‖Complex.exp (-((u : ℂ) * Complex.I * t))‖ = 1 := by
    rw [Complex.exp_neg, norm_inv, hp, inv_one]
  have hbound := hC _ (mem_range_self t)
  rw [← (freeCoeff_reconstruct hu g dg t).1]
  refine (norm_add_le _ _).trans ?_
  simpa only [norm_mul, hp, hm, mul_one, freeCoeffPair] using
    add_le_add ((norm_fst_le (freeCoeffPair u g dg t)).trans hbound)
      ((norm_snd_le (freeCoeffPair u g dg t)).trans hbound)

/-- The full-line Wronskian comparison with arbitrary incoming and outgoing amplitude pairs.
Integrability of the weighted difference follows from the potential integrability and the
amplitude limits. -/
theorem integral_sub_potential_mul_eq_freeCoeffPair_boundary (hu : u ≠ 0)
    (hV : Integrable V) (hW : Integrable W)
    (hg : ∀ t, HasDerivAt g (dg t) t) (hf : ∀ t, HasDerivAt f (df t) t)
    (hdg : ∀ t, HasDerivAt dg (-(((u : ℂ) ^ 2 + V t) * g t)) t)
    (hdf : ∀ t, HasDerivAt df (-(((u : ℂ) ^ 2 + W t) * f t)) t)
    {Gₗ Fₗ Gᵣ Fᵣ : ℂ × ℂ}
    (hgl : Tendsto (freeCoeffPair u g dg) atBot (𝓝 Gₗ))
    (hfl : Tendsto (freeCoeffPair u f df) atBot (𝓝 Fₗ))
    (hgr : Tendsto (freeCoeffPair u g dg) atTop (𝓝 Gᵣ))
    (hfr : Tendsto (freeCoeffPair u f df) atTop (𝓝 Fᵣ)) :
    (∫ t, (V t - W t) * g t * f t) =
      2 * (u : ℂ) * Complex.I * (Gᵣ.2 * Fᵣ.1 - Gᵣ.1 * Fᵣ.2) -
        2 * (u : ℂ) * Complex.I * (Gₗ.2 * Fₗ.1 - Gₗ.1 * Fₗ.2) := by
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hdgc : Continuous dg := continuous_iff_continuousAt.mpr fun t => (hdg t).continuousAt
  have hdfc : Continuous df := continuous_iff_continuousAt.mpr fun t => (hdf t).continuousAt
  obtain ⟨_, hgC⟩ := exists_norm_le_of_freeCoeffPair hu hgc hdgc hgl hgr
  obtain ⟨_, hfC⟩ := exists_norm_le_of_freeCoeffPair hu hfc hdfc hfl hfr
  have hVsubW : Integrable (fun t => V t - W t) := hV.sub hW
  have hint := (hVsubW.mul_bdd hgc.aestronglyMeasurable (Eventually.of_forall hgC))
    |>.mul_bdd hfc.aestronglyMeasurable (Eventually.of_forall hfC)
  exact integral_of_hasDerivAt_of_tendsto
    (fun t => hasDerivAt_shiftWronskian (hg t) (hf t) (hdg t) (hdf t)) hint
    (tendsto_shiftWronskian_of_freeCoeffPair hu hgl hfl)
    (tendsto_shiftWronskian_of_freeCoeffPair hu hgr hfr)

/-- With both waves normalized on the left and the reference wave purely forward on the right,
the full-line integral equals `2 * u * I * B * τ`. -/
theorem integral_sub_potential_mul_eq_forward_reflection (hu : u ≠ 0)
    (hV : Integrable V) (hW : Integrable W)
    (hg : ∀ t, HasDerivAt g (dg t) t) (hf : ∀ t, HasDerivAt f (df t) t)
    (hdg : ∀ t, HasDerivAt dg (-(((u : ℂ) ^ 2 + V t) * g t)) t)
    (hdf : ∀ t, HasDerivAt df (-(((u : ℂ) ^ 2 + W t) * f t)) t)
    {A B τ : ℂ}
    (hgl : Tendsto (freeCoeffPair u g dg) atBot (𝓝 (1, 0)))
    (hfl : Tendsto (freeCoeffPair u f df) atBot (𝓝 (1, 0)))
    (hgr : Tendsto (freeCoeffPair u g dg) atTop (𝓝 (A, B)))
    (hfr : Tendsto (freeCoeffPair u f df) atTop (𝓝 (τ, 0))) :
    (∫ t, (V t - W t) * g t * f t) = 2 * (u : ℂ) * Complex.I * B * τ := by
  simpa only [mul_zero, zero_mul, sub_zero, mul_assoc] using
    integral_sub_potential_mul_eq_freeCoeffPair_boundary hu hV hW hg hf hdg hdf hgl hfl hgr hfr

end NLW
