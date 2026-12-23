module

public import NLW.Oscillator.GapLift
public import NLW.Oscillator.GapRetention
public import NLW.Oscillator.StripWidth

import NLW.Oscillator.TransferLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Reflected amplitudes at low retained oscillator centers -/

public section

namespace NLW

/-- Every retained label is at least two, so the secant bound from zero gives a
lower bound of two thirds for the unscaled frequency. -/
theorem two_div_three_le_retained_gap_center {F : ℝ → ℝ}
    (hF : Continuous F) (hzero : F 0 = 1)
    (hderiv : ∀ k > 0, 1 / 2 ≤ deriv F k ∧ deriv F k ≤ 3 / 2)
    {η u₀ u₁ : ℝ} (hη : 0 < η) (hu₀ : 0 < u₀) (h₀₁ : u₀ < u₁) (j : ℕ) :
    2 / 3 ≤ retainedGapCenter hF hzero hderiv hη hu₀ h₀₁ j := by
  obtain ⟨hk, hphase⟩ := retained_gap_center_spec hF hzero hderiv hη hu₀ h₀₁ j
  have hlabel := (retained_gap_label_spec hF hzero hderiv hη hu₀.le h₀₁).2.1 j
  have hlabel' : (2 : ℝ) ≤
      (retainedGapLabel (Nat.floor (F (η * u₀))) (Nat.ceil (F (η * u₁))) j : ℝ) := by
    exact_mod_cast hlabel
  have hstep := (gap_phase_sub_bounds hF hderiv le_rfl hk.le).2
  rw [hphase, hzero, sub_zero] at hstep
  linarith only [hstep, hlabel']

/-- For the actual normalized pulse, the reflected modulus has the global transfer
bound and is at most one tenth when the pulse exponent is at most `1 / (10 * C)`.
At a low retained center its linear lower bound gives an exponential lower bound
with rate `2 * stripWidth s / η` and prefactor `c * s * (2 / (3 * η))`.
The cutoff above the omitted band is only used to index the retained centers. -/
theorem exists_pulse_retained_low_gap_width_bounds :
    ∃ (C c u₀ η₀ : ℝ) (_hC : 0 < C) (_hc : 0 < c)
      (hu₀ : u₀ ∈ Set.Ioc (0 : ℝ) 1) (_hη₀ : 0 < η₀),
      ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
        (hp : Odd p) (hp₃ : 3 ≤ p) (hη : 0 < η) (_hlarge : η₀ ≤ η)
        (_hsmall : pulseExponent p ≤ 1 / (10 * C))
        (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
        (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
        (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
        (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi)),
        let hp₁ : 1 < p := (by decide : 1 < (3 : ℕ)).trans_le hp₃
        let hends := oscillator_zero_at_quarter_period_endpoints hp hp₁ hη hscale
          hP hv hP₀ hv₀ hleast
        let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
        let M := fun u => pulseHillTransfer u hp₁ hη hPc hends.1 hends.2
        let F := fun k => k + phaseArgument (fun u => transferA u (M u)) (k / η) / Real.pi
        let B := fun u => transferB u (M u)
        let s := pulseExponent p
        (∀ u > 0, ‖B u‖ ≤ C * s * min u (1 / u) ∧ ‖B u‖ ≤ 1 / 10) ∧
        (∀ u > 0, u ≤ u₀ → c * s * u ≤ ‖B u‖) ∧
        ∃ (hF : Continuous F) (hzero : F 0 = 1)
          (hderiv : ∀ k > 0, 1 / 2 ≤ deriv F k ∧ deriv F k ≤ 3 / 2),
          ∀ {u₁ : ℝ} (h₀₁ : u₀ < u₁) (j : ℕ),
            let k := retainedGapCenter hF hzero hderiv hη hu₀.1 h₀₁ j
            let u := k / η
            let h := ‖B u‖
            u ≤ u₀ →
              2 / 3 ≤ k ∧ 0 < h ∧ h ≤ 1 / 10 ∧
              c * s * (2 / (3 * η)) * Real.exp (-2 * (stripWidth s / η) * k) ≤ h := by
  obtain ⟨C, c, u₀, hC, hc, hu₀, htransfer⟩ := exists_pulse_hill_transfer_bounds
  obtain ⟨_, _, η₀, hη₀, hlift⟩ := exists_pulse_gap_lift
  refine ⟨C, c, u₀, η₀, hC, hc, hu₀, hη₀, ?_⟩
  intro p P v η hp hp₃ hη hlarge hsmall hscale hP hv hP₀ hv₀ hleast hp₁ hends hPc M F B s
  obtain ⟨_, _, _, _, _, hupper, hlower, _⟩ :=
    htransfer hp hp₃ hη hscale hP hv hP₀ hv₀ hleast
  obtain ⟨_, _, _, hF, hzero, _, hderiv, _, _, _⟩ :=
    hlift hp hp₃ hη hlarge hscale hP hv hP₀ hv₀ hleast
  have hs : 0 < s := by
    dsimp only [s, pulseExponent]
    positivity
  have hsquarter : s ≤ 1 / 4 := by
    have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp₃
    change 1 / ((p : ℝ) + 1) ≤ 1 / 4
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hp'])
  have hCs : C * s ≤ 1 / 10 := by
    have hsmall' := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 10) hC)).mp hsmall
    change s * (10 * C) ≤ 1 at hsmall'
    linarith only [hsmall']
  have hcap (u : ℝ) (hu : 0 < u) : ‖B u‖ ≤ 1 / 10 := by
    have hmin : min u (1 / u) ≤ 1 := by
      by_cases hu₁ : u ≤ 1
      · exact (min_le_left _ _).trans hu₁
      · exact (min_le_right _ _).trans (div_le_self zero_le_one (le_of_not_ge hu₁))
    calc
      ‖B u‖ ≤ C * s * min u (1 / u) := hupper u hu
      _ ≤ C * s * 1 := mul_le_mul_of_nonneg_left hmin (mul_nonneg hC.le hs.le)
      _ ≤ 1 / 10 := by rwa [mul_one]
  have hderiv' : ∀ k > 0, 1 / 2 ≤ deriv F k ∧ deriv F k ≤ 3 / 2 :=
    fun k hk => hderiv k hk.le
  refine ⟨fun u hu => ⟨hupper u hu, hcap u hu⟩, hlower, hF, hzero, hderiv', ?_⟩
  intro u₁ h₀₁ j k u h hlow
  have hk : 2 / 3 ≤ k := two_div_three_le_retained_gap_center hF hzero hderiv' hη hu₀.1 h₀₁ j
  have hkpos : 0 < k := (by norm_num : (0 : ℝ) < 2 / 3).trans_le hk
  have hu : 0 < u := div_pos hkpos hη
  have hlin : c * s * u ≤ h := hlower u hu hlow
  refine ⟨hk, (mul_pos (mul_pos hc hs) hu).trans_le hlin, hcap u hu, ?_⟩
  have hrate : 0 ≤ stripWidth s / η :=
    div_nonneg (Real.pi_div_two_pos.le.trans
      (pi_div_two_le_stripWidth hs.le (hsquarter.trans_lt (by norm_num)))) hη.le
  have hexp : Real.exp (-2 * (stripWidth s / η) * k) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hrate)
        hkpos.le)
  have hu_min : 2 / (3 * η) ≤ u := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right hk hη.le
  calc
    c * s * (2 / (3 * η)) * Real.exp (-2 * (stripWidth s / η) * k) ≤
        c * s * (2 / (3 * η)) * 1 :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = c * s * (2 / (3 * η)) := mul_one _
    _ ≤ c * s * u := mul_le_mul_of_nonneg_left hu_min (mul_nonneg hc.le hs.le)
    _ ≤ h := hlin

end NLW
