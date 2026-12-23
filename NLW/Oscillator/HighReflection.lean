module

public import NLW.Oscillator.HighScatter
public import NLW.Oscillator.PulseContinuity

import NLW.Oscillator.HighPulseComparison
import NLW.Oscillator.ReflectionCoordinates
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/-!
# High-frequency reflection of the truncated oscillator pulse

Finite-time comparison with the reflectionless mode gives the outgoing
negative-frequency estimate after taking the two endpoints to infinity.
-/

public section

open Filter Set
open scoped Topology

namespace NLW

/-- On a convex set where the potential is zero, a solution's free amplitudes are constant. -/
theorem freeCoeffPair_eq_of_potential_eq_zero {W : ℝ → ℝ} {X V : ℝ → ℂ} {u : ℝ}
    {S : Set ℝ} (hu : 0 < u) (hS : Convex ℝ S) (hW : EqOn W (fun _ => 0) S)
    (hX : ∀ t ∈ S, HasDerivAt X (V t) t)
    (hV : ∀ t ∈ S, HasDerivAt V (-(((u : ℂ) ^ 2 + W t) * X t)) t)
    {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    freeCoeffPair u X V b = freeCoeffPair u X V a := by
  have hzero (t : ℝ) (ht : t ∈ S) : HasDerivAt (freeCoeffPair u X V) 0 t := by
    have h := hasDerivAt_freeCoeff_pair hu (hX t ht) (hV t ht)
    change HasDerivAt (fun q => (freeCoeffA u X V q, freeCoeffB u X V q)) (0, 0) t
    simpa only [freeCoeffGenerator_apply, hW ht, Complex.ofReal_zero, zero_div,
      zero_mul, neg_zero] using h
  have h := hS.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun t ht => (hzero t ht).hasDerivWithinAt) (fun _ _ => norm_zero.le) ha hb
  rw [zero_mul] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

/-- A global solution for the truncated pulse has constant free amplitudes on each
closed tail, with the endpoint values as the respective constants. -/
theorem freeCoeffPair_truncatedScaledPotential_eq_endpoints {p : ℕ} {P : ℝ → ℝ}
    {η u : ℝ} {X V : ℝ → ℂ} (hu : 0 < u)
    (hX : ∀ t, HasDerivAt X (V t) t)
    (hV : ∀ t, HasDerivAt V (-(((u : ℂ) ^ 2 + truncatedScaledPotential p P η t) * X t)) t) :
    let Tₛ := Real.pi * η / 2
    (∀ a ≤ -Tₛ, freeCoeffPair u X V a = freeCoeffPair u X V (-Tₛ)) ∧
      (∀ b ≥ Tₛ, freeCoeffPair u X V b = freeCoeffPair u X V Tₛ) := by
  intro Tₛ
  constructor
  · intro a ha
    exact freeCoeffPair_eq_of_potential_eq_zero hu (convex_Iic (-Tₛ))
      (fun t ht => truncatedScaledPotential_eq_zero
        ((show Tₛ ≤ -t by simpa only [neg_neg] using neg_le_neg (show t ≤ -Tₛ from ht)).trans
          (neg_le_abs t)))
      (fun t _ => hX t) (fun t _ => hV t) le_rfl ha
  · intro b hb
    exact freeCoeffPair_eq_of_potential_eq_zero hu (convex_Ici Tₛ)
      (fun t ht => truncatedScaledPotential_eq_zero (ht.trans (le_abs_self t)))
      (fun t _ => hX t) (fun t _ => hV t) le_rfl hb

private theorem freeCoeffPair_const_mul (c : ℂ) (u : ℝ) (X V : ℝ → ℂ) (t : ℝ) :
    freeCoeffPair u (fun q => c * X q) (fun q => c * V q) t = c • freeCoeffPair u X V t := by
  simp only [freeCoeffPair, freeCoeffA, freeCoeffB, Prod.smul_mk, smul_eq_mul,
    div_eq_mul_inv]
  exact Prod.ext (by ring) (by ring)

/-- At frequency u ≥ 1, the outgoing backward amplitude of any global
truncated-pulse solution with unit incoming forward amplitude and zero incoming
backward amplitude is at most C times pulseExponent p divided by u, with an absolute C.
The free amplitudes on both tails are determined by their endpoint values. -/
theorem exists_norm_freeCoeffB_truncatedScaledPotential_le :
    ∃ C > (0 : ℝ), ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ},
      Odd p → 3 ≤ p → 0 < η →
      η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1) →
      (∀ t, HasDerivAt P (v t) t) → (∀ t, HasDerivAt v (-(P t ^ p)) t) →
      0 < P 0 → v 0 = 0 →
      IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi) →
      let Tₛ := Real.pi * η / 2
      ∀ {u : ℝ} {X V : ℝ → ℂ}, 1 ≤ u →
        (∀ t, HasDerivAt X (V t) t) →
        (∀ t, HasDerivAt V (-(((u : ℂ) ^ 2 + truncatedScaledPotential p P η t) * X t)) t) →
        freeCoeffPair u X V (-Tₛ) = (1, 0) →
        ∀ {b : ℝ}, Tₛ ≤ b → ‖freeCoeffB u X V b‖ ≤ C * (pulseExponent p / u) := by
  obtain ⟨C, hC, hcompare⟩ := exists_norm_freeCoeffPair_sub_pulse_le_of_ordered
  refine ⟨C, hC, ?_⟩
  intro p P v η hp hp₃ hη hscale hP hv hP₀ hv₀ hleast Tₛ u X V hu hX hV hin b hb
  have hu₀ := zero_lt_one.trans_le hu
  have hTₛ : 0 ≤ Tₛ := (div_pos (mul_pos Real.pi_pos hη) zero_lt_two).le
  let c : ℂ := ((u : ℂ) * Complex.I + 1)⁻¹
  let X₀ : ℝ → ℂ := fun t => c * reflectionlessMode u t
  let V₀ : ℝ → ℂ := fun t => c * deriv (reflectionlessMode u) t
  let R := freeCoeffPair u X₀ V₀
  have hX₀ (t : ℝ) : HasDerivAt X₀ (V₀ t) t := by
    have h := hasDerivAt_reflectionlessMode u t
    exact (h.deriv.symm ▸ h).const_mul c
  have hV₀ (t : ℝ) : HasDerivAt V₀
      (-(((u : ℂ) ^ 2 + reflectionlessPotential t) * X₀ t)) t := by
    have h := (hasDerivAt_deriv_reflectionlessMode u t).const_mul c
    convert h using 1
    dsimp only [X₀]
    ring
  have hR (t : ℝ) : R t =
      c • freeCoeffPair u (reflectionlessMode u) (deriv (reflectionlessMode u)) t :=
    freeCoeffPair_const_mul c u _ _ t
  have hRin : Tendsto R atBot (𝓝 (1, 0)) :=
    (tendsto_normalized_freeCoeffPair_reflectionlessMode_atBot hu₀).congr fun t => (hR t).symm
  have hRout : Tendsto R atTop
      (𝓝 (((u : ℂ) * Complex.I - 1) / ((u : ℂ) * Complex.I + 1), 0)) :=
    (tendsto_normalized_freeCoeffPair_reflectionlessMode_atTop hu₀).congr fun t => (hR t).symm
  obtain ⟨hleft, hright⟩ := freeCoeffPair_truncatedScaledPotential_eq_endpoints hu₀ hX hV
  have hfinite (a d : ℝ) (ha : a ≤ -Tₛ) (hd : Tₛ ≤ d) :
      ‖freeCoeffB u X V b - (R d).2‖ ≤
        C * (‖(1, 0) - R a‖ + ‖R a‖ * (pulseExponent p / u)) := by
    have had : a ≤ d := ha.trans ((neg_nonpos.mpr hTₛ).trans (hTₛ.trans hd))
    have hcmp := hcompare hp hp₃ hη hscale hP hv hP₀ hv₀ hleast hu
      (fun t _ => (hX t).continuousAt.continuousWithinAt)
      (fun t _ => (hV t).continuousAt.continuousWithinAt)
      (fun t _ => (hX₀ t).continuousAt.continuousWithinAt)
      (fun t _ => (hV₀ t).continuousAt.continuousWithinAt)
      (fun t _ => hX t) (fun t _ => hV t) (fun t _ => hX₀ t) (fun t _ => hV₀ t)
      (show d ∈ Icc a d from ⟨had, le_rfl⟩)
    have heq : freeCoeffPair u X V d = freeCoeffPair u X V b :=
      (hright d hd).trans (hright b hb).symm
    change ‖freeCoeffPair u X V d - R d‖ ≤
      C * (‖freeCoeffPair u X V a - R a‖ + ‖R a‖ * (pulseExponent p / u)) at hcmp
    rw [hleft a ha, hin, heq] at hcmp
    exact (norm_snd_le (freeCoeffPair u X V b - R d)).trans hcmp
  have hbound (a : ℝ) (ha : a ≤ -Tₛ) :
      ‖freeCoeffB u X V b‖ ≤
        C * (‖(1, 0) - R a‖ + ‖R a‖ * (pulseExponent p / u)) := by
    have hout := (tendsto_const_nhds.sub hRout.snd_nhds :
      Tendsto (fun d => freeCoeffB u X V b - (R d).2) atTop
        (𝓝 (freeCoeffB u X V b - 0))).norm
    rw [sub_zero] at hout
    exact le_of_tendsto hout ((eventually_ge_atTop Tₛ).mono fun d hd => hfinite a d ha hd)
  have hinLimit :
      Tendsto (fun a => C * (‖(1, 0) - R a‖ + ‖R a‖ * (pulseExponent p / u)))
        atBot (𝓝 (C * (pulseExponent p / u))) := by
    have hnorm : ‖((1, 0) : ℂ × ℂ)‖ = 1 := by
      simp only [Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one]
    have hone : Tendsto (fun _ : ℝ => ((1, 0) : ℂ × ℂ)) atBot (𝓝 (1, 0)) :=
      tendsto_const_nhds
    simpa only [sub_self, norm_zero, hnorm, one_mul, zero_add] using
      (((hone.sub hRin).norm.add
        (hRin.norm.mul_const (pulseExponent p / u))).const_mul C)
  exact ge_of_tendsto hinLimit ((eventually_le_atBot (-Tₛ)).mono hbound)

end NLW
