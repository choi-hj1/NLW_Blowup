module

public import NLW.Oscillator.PulseVertical
public import NLW.Oscillator.PulseTheorem

import NLW.Oscillator.PulseCompare
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Tactic.Positivity

/-! # Upper bound on the holomorphic strip of the oscillator potential -/

public section

open Filter Set
open scoped Topology

namespace NLW

private noncomputable def pulsePullbackPotential (s : ℝ) (z : ℂ) : ℂ :=
  (2 * (1 - (s : ℂ))) *
    Complex.exp ((-2 + 4 * (s : ℂ)) * Complex.log (Complex.cosh z))

private theorem pulsePullbackPotential_ofReal (s x : ℝ) :
    pulsePullbackPotential s (x : ℂ) =
      (↑(2 * (1 - s) * Real.cosh x ^ (-2 + 4 * s)) : ℂ) := by
  rw [pulsePullbackPotential, ← Complex.ofReal_cosh,
    ← Complex.ofReal_log (Real.cosh_pos x).le, Real.rpow_def_of_pos (Real.cosh_pos x)]
  push_cast
  rw [mul_comm ((-2 + 4 * (s : ℂ)))]

/-- A holomorphic function on a centered strip with the pulse's real germ in
pulse coordinates has strip half-width at most `stripWidth s`. -/
theorem strip_halfWidth_le_of_pulseMap_real_trace {s R : ℝ} (hs : 0 ≤ s)
    (hs' : s < 1 / 2) {W : ℂ → ℂ}
    (hW : DifferentiableOn ℂ W {z : ℂ | |z.im| < R})
    (hreal : ∀ᶠ x : ℝ in 𝓝 0, W (pulseMap s x : ℂ) =
      (↑(2 * (1 - s) * Real.cosh x ^ (-2 + 4 * s)) : ℂ)) :
    R ≤ stripWidth s := by
  by_contra! hR
  let S : Set ℂ := {z | |z.im| < R}
  let U := pulseStrip ∩ complexPulseMap s ⁻¹' S
  let C := connectedComponentIn U 0
  have hS : IsOpen S := isOpen_lt Complex.continuous_im.abs continuous_const
  have hmap : DifferentiableOn ℂ (complexPulseMap s) pulseStrip :=
    (differentiableOn_complexPulseMap s).mono pulseStrip_subset_slitPulseStrip
  have hU : IsOpen U := hmap.continuousOn.isOpen_inter_preimage isOpen_pulseStrip hS
  have hCsub : C ⊆ U := connectedComponentIn_subset U 0
  let path : ℝ → ℂ := fun t => (t : ℂ) * Complex.I
  have hpath0 : path 0 = 0 := by simp [path]
  have hpath : MapsTo path (Ico 0 (Real.pi / 2)) U := by
    intro t ht
    have ht' := im_complexPulseMap_ofReal_mul_I_mem_Ico hs hs' ht
    refine ⟨?_, ?_⟩
    · change |((t : ℂ) * Complex.I).im| < Real.pi / 2
      simpa only [Complex.mul_I_im, Complex.ofReal_re, abs_of_nonneg ht.1] using ht.2
    · change |(complexPulseMap s ((t : ℂ) * Complex.I)).im| < R
      rw [abs_of_nonneg ht'.1]
      exact ht'.2.trans hR
  have hzero : (0 : ℂ) ∈ path '' Ico 0 (Real.pi / 2) :=
    ⟨0, ⟨le_rfl, Real.pi_div_two_pos⟩, hpath0⟩
  have hpathC : path '' Ico 0 (Real.pi / 2) ⊆ C :=
    (isPreconnected_Ico.image path
      (Complex.continuous_ofReal.mul continuous_const).continuousOn).subset_connectedComponentIn
        hzero (mapsTo_iff_image_subset.mp hpath)
  have hcomp : AnalyticOnNhd ℂ (W ∘ complexPulseMap s) C := by
    intro z hz
    obtain ⟨hzp, hzS⟩ := hCsub hz
    exact ((hW.analyticOnNhd hS) _ hzS).comp ((hmap.analyticOnNhd isOpen_pulseStrip) _ hzp)
  have hformula : AnalyticOnNhd ℂ (pulsePullbackPotential s) C := by
    apply DifferentiableOn.analyticOnNhd _ hU.connectedComponentIn
    intro z hz
    have hlog := (Complex.hasDerivAt_log
      (cosh_mem_slitPlane_of_mem_slitPulseStrip (pulseStrip_subset_slitPulseStrip (hCsub hz).1))).comp z
        (Complex.hasDerivAt_cosh z)
    exact ((hlog.const_mul (-2 + 4 * (s : ℂ))).cexp.const_mul _).differentiableAt.differentiableWithinAt
  have hpunctured : Tendsto ((↑) : ℝ → ℂ) (𝓝[>] 0) (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with x hx
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), (W ∘ complexPulseMap s) z = pulsePullbackPotential s z := by
    apply hpunctured.frequently
    apply Eventually.frequently
    filter_upwards [hreal.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)] with x hx
    simpa only [Function.comp_apply, complexPulseMap_ofReal, pulsePullbackPotential_ofReal] using hx
  have hEq := hcomp.eqOn_of_preconnected_of_frequently_eq hformula
    isPreconnected_connectedComponentIn (hpathC hzero) hfreq
  have hvertical (t : ℝ) (ht : t ∈ Ico 0 (Real.pi / 2)) :
      W (complexPulseMap s ((t : ℂ) * Complex.I)) =
        (↑(2 * (1 - s) * Real.cos t ^ (-2 + 4 * s)) : ℂ) :=
    (hEq (hpathC ⟨t, ht, rfl⟩)).trans (pulsePotential_trace_ofReal_mul_I s ht)
  have htrace : ∀ᶠ t : ℝ in 𝓝[<] (Real.pi / 2),
      W (complexPulseMap s ((t : ℂ) * Complex.I)) =
        (↑(2 * (1 - s) * Real.cos t ^ (-2 + 4 * s)) : ℂ) := by
    filter_upwards [Ico_mem_nhdsLT Real.pi_div_two_pos] with t ht
    exact hvertical t ht
  have hendpoint : Complex.I * (stripWidth s : ℂ) ∈ S := by
    change |(Complex.I * (stripWidth s : ℂ)).im| < R
    rw [mul_comm Complex.I, Complex.mul_I_im, Complex.ofReal_re,
      abs_of_nonneg (Real.pi_div_two_pos.le.trans (pi_div_two_le_stripWidth hs hs'))]
    exact hR
  exact not_continuousAt_of_pulsePotential_vertical_trace hs hs' htrace
    (hW.differentiableAt (hS.mem_nhds hendpoint)).continuousAt

/-- The actual scaled potential of the normalized oscillator has no holomorphic
extension from a real neighborhood of zero to a centered strip of half-width
greater than `stripWidth (pulseExponent p)`. -/
theorem scaled_oscillator_potential_strip_halfWidth_le {p : ℕ} {P v : ℝ → ℝ}
    {η R : ℝ} (hp : Odd p) (hp₁ : 1 < p) (hη : 0 < η)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
    (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi))
    {W : ℂ → ℂ} (hW : DifferentiableOn ℂ W {z : ℂ | |z.im| < R})
    (hreal : ∀ᶠ T : ℝ in 𝓝 0, W (T : ℂ) =
      (↑((p : ℝ) * P (T / η) ^ (p - 1) / η ^ 2) : ℂ)) :
    R ≤ stripWidth (pulseExponent p) := by
  have hs : 0 < pulseExponent p := by unfold pulseExponent; positivity
  have hs' : pulseExponent p < 1 / 2 := by
    have hp' : (1 : ℝ) < p := by exact_mod_cast hp₁
    unfold pulseExponent
    apply one_div_lt_one_div_of_lt zero_lt_two
    calc
      (2 : ℝ) = 1 + 1 := one_add_one_eq_two.symm
      _ < (p : ℝ) + 1 := add_lt_add_left hp' 1
  apply strip_halfWidth_le_of_pulseMap_real_trace hs.le hs' hW
  have hlim : Tendsto (pulseMap (pulseExponent p)) (𝓝 0) (𝓝 0) := by
    simpa only [pulseMap_zero] using (hasDerivAt_pulseMap (pulseExponent p) 0).continuousAt.tendsto
  filter_upwards [hlim.eventually hreal] with x hx
  have hxInterior := abs_pulseMap_lt_pulseEnd hs x
  rw [pulseEnd_eq_pi_mul_div_two hp hp₁ hη hscale hP hv hP₀ hv₀ hleast] at hxInterior
  rw [hx, ← truncatedScaledPotential_eq_of_abs_lt (p := p) (P := P) hxInterior,
    truncatedScaledPotential_at_pulseMap hp hp₁ hη hscale hP hv hP₀ hv₀ hleast]

end NLW
