module

public import NLW.Oscillator.PeriodicAnalytic
public import NLW.Oscillator.StripObstruction

import NLW.Oscillator.GapBasis
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FieldSimp

/-! # Maximal holomorphic strip of the angle potential

The dilation from angle to scaled time transports the continuation and the
obstruction. Analytic uniqueness lifts periodicity of the real trace to the strip.
-/

public section

open Filter Set
open scoped Topology

namespace NLW

/-- Positive real dilation takes the strip of half-width `H / a` into the strip
of half-width `H`, and hence pulls back holomorphic functions. -/
theorem differentiableOn_horizontalStrip_comp_dilation {a H : ℝ} (ha : 0 < a)
    {W : ℂ → ℂ} (hW : DifferentiableOn ℂ W (horizontalStrip H)) :
    DifferentiableOn ℂ (fun z : ℂ => W ((a : ℂ) * z)) (horizontalStrip (H / a)) := by
  apply hW.fun_comp (differentiable_id.const_mul (a : ℂ)).differentiableOn
  intro z hz
  change |((a : ℂ) * z).im| < H
  rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos ha, mul_comm a]
  exact (lt_div_iff₀ ha).mp hz

/-- A real period of the trace of a holomorphic function is a period throughout
the open horizontal strip. -/
theorem eqOn_horizontalStrip_translate_of_periodic_real_trace {H c : ℝ} (hH : 0 < H)
    {V : ℂ → ℂ} (hV : DifferentiableOn ℂ V (horizontalStrip H))
    (hper : Function.Periodic (fun x : ℝ => V (x : ℂ)) c) :
    EqOn (fun z : ℂ => V (z + (c : ℂ))) V (horizontalStrip H) := by
  have hopen : IsOpen (horizontalStrip H) :=
    isOpen_lt Complex.continuous_im.abs continuous_const
  have hstrip : horizontalStrip H = Complex.imLm ⁻¹' Ioo (-H) H := by
    ext z
    change |z.im| < H ↔ -H < z.im ∧ z.im < H
    exact abs_lt
  have hconn : IsPreconnected (horizontalStrip H) := by
    rw [hstrip]
    exact ((convex_Ioo (𝕜 := ℝ) (-H) H).linear_preimage Complex.imLm).isPreconnected
  have hshift : DifferentiableOn ℂ (fun z : ℂ => V (z + (c : ℂ))) (horizontalStrip H) := by
    apply hV.fun_comp (differentiable_id.add_const (c : ℂ)).differentiableOn
    intro z hz
    change |(z + (c : ℂ)).im| < H
    simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using (show |z.im| < H from hz)
  have hzero : (0 : ℂ) ∈ horizontalStrip H := by
    simpa only [horizontalStrip, mem_ofPred_eq, Complex.zero_im, abs_zero] using hH
  have hcast : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    rw [← Complex.ofReal_zero]
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun _ hx heq => hx (Complex.ofReal_injective heq)
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), V (z + (c : ℂ)) = V z := by
    exact hcast.frequently (Eventually.of_forall (fun x => by
      simpa only [Complex.ofReal_add] using hper x)).frequently
  exact (hshift.analyticOnNhd hopen).eqOn_of_preconnected_of_frequently_eq
    (hV.analyticOnNhd hopen) hconn hzero hfreq

/-- Every centered angle strip on which the actual oscillator potential has a
holomorphic continuation of its real germ has half-width at most `K_s / η`. -/
theorem oscillator_potential_strip_halfWidth_le {p : ℕ} {P v : ℝ → ℝ} {η R : ℝ}
    (hp : Odd p) (hp₁ : 1 < p) (hη : 0 < η)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
    (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi))
    {V : ℂ → ℂ} (hV : DifferentiableOn ℂ V (horizontalStrip R))
    (hreal : ∀ᶠ t : ℝ in 𝓝 0, V (t : ℂ) = (↑((p : ℝ) * P t ^ (p - 1)) : ℂ)) :
    R ≤ stripWidth (pulseExponent p) / η := by
  have hwidth : R / η⁻¹ = R * η := by rw [div_inv_eq_mul]
  have hcomp := differentiableOn_horizontalStrip_comp_dilation (inv_pos.mpr hη) hV
  rw [hwidth] at hcomp
  have hscaled : DifferentiableOn ℂ
      (fun z => V ((↑η⁻¹ : ℂ) * z) / (η : ℂ) ^ 2) (horizontalStrip (R * η)) :=
    hcomp.div_const _
  have hlim : Tendsto (fun T : ℝ => T / η) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq, zero_div] using
      (continuous_id.div_const η).continuousAt (x := (0 : ℝ)).tendsto
  apply (le_div_iff₀ hη).mpr
  apply scaled_oscillator_potential_strip_halfWidth_le hp hp₁ hη hscale hP hv hP₀ hv₀
    hleast hscaled
  filter_upwards [hlim.eventually hreal] with T hT
  rw [← Complex.ofReal_mul, ← div_eq_inv_mul, hT, Complex.ofReal_div, Complex.ofReal_pow]

/-- Given the actual scaled continuation on the strip of half-width `K_s`,
the angle potential continues holomorphically as `η² W(η z)` to the strip of
half-width `K_s / η`. It has the actual real trace and period `π` there.
Every centered strip carrying the real germ has half-width at most `K_s / η`. -/
theorem oscillator_potential_maximal_strip {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
    (hp : Odd p) (hp₁ : 1 < p) (hη : 0 < η)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
    (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi))
    {W : ℂ → ℂ} (hW : DifferentiableOn ℂ W (horizontalStrip (stripWidth (pulseExponent p))))
    (hreal : ∀ T : ℝ, W (T : ℂ) = (↑((p : ℝ) * P (T / η) ^ (p - 1) / η ^ 2) : ℂ)) :
    let a := stripWidth (pulseExponent p) / η
    let V := fun z : ℂ => (η : ℂ) ^ 2 * W ((η : ℂ) * z)
    0 < a ∧ DifferentiableOn ℂ V (horizontalStrip a) ∧
      (∀ t : ℝ, V (t : ℂ) = (↑((p : ℝ) * P t ^ (p - 1)) : ℂ)) ∧
      EqOn (fun z : ℂ => V (z + (Real.pi : ℂ))) V (horizontalStrip a) ∧
      ∀ ⦃R : ℝ⦄ ⦃U : ℂ → ℂ⦄, DifferentiableOn ℂ U (horizontalStrip R) →
        (∀ᶠ t : ℝ in 𝓝 0, U (t : ℂ) = (↑((p : ℝ) * P t ^ (p - 1)) : ℂ)) → R ≤ a := by
  dsimp only
  have hs : 0 ≤ pulseExponent p := by
    unfold pulseExponent
    exact one_div_nonneg.mpr (add_nonneg (Nat.cast_nonneg p) zero_le_one)
  have hs' : pulseExponent p < 1 / 2 := by
    have hp' : (1 : ℝ) < p := by exact_mod_cast hp₁
    unfold pulseExponent
    apply one_div_lt_one_div_of_lt zero_lt_two
    simpa only [one_add_one_eq_two] using add_lt_add_left hp' 1
  have ha := div_pos (Real.pi_div_two_pos.trans_le (pi_div_two_le_stripWidth hs hs')) hη
  have hV := (differentiableOn_horizontalStrip_comp_dilation hη hW).const_mul ((η : ℂ) ^ 2)
  have hVreal (t : ℝ) :
      (η : ℂ) ^ 2 * W ((η : ℂ) * (t : ℂ)) = (↑((p : ℝ) * P t ^ (p - 1)) : ℂ) := by
    rw [← Complex.ofReal_mul, hreal, mul_comm η t, mul_div_cancel_right₀ _ hη.ne',
      ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    field_simp
  have hquarter := (oscillator_first_zero_at_pulseEnd hp₁.le hη hscale hP hv hP₀ hv₀).2.1
  rw [pulseEnd_eq_pi_mul_div_two hp hp₁ hη hscale hP hv hP₀ hv₀ hleast,
    div_right_comm (Real.pi * η) 2 η, mul_div_cancel_right₀ _ hη.ne'] at hquarter
  have hper := oscillator_hill_potential_periodic hp hP hv hv₀ hquarter
  refine ⟨ha, hV, hVreal, eqOn_horizontalStrip_translate_of_periodic_real_trace ha hV ?_, ?_⟩
  · intro t
    exact (hVreal (t + Real.pi)).trans
      ((congrArg Complex.ofReal (hper t)).trans (hVreal t).symm)
  · intro R U hU hUreal
    exact oscillator_potential_strip_halfWidth_le hp hp₁ hη hscale hP hv hP₀ hv₀ hleast hU hUreal

end NLW
