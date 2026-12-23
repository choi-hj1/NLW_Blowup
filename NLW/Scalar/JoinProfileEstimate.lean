module

public import NLW.Scalar.AbsoluteConvolution
public import NLW.Scalar.JoinSymbol
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

import NLW.Scalar.JoinBracketJets
import NLW.Scalar.JoinMoments
import NLW.Scalar.JoinTaylor
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity

/-! # Fourier cutoff error for logarithmic join profiles

The Fourier kernel of a cutoff equal to one near the origin preserves constants
and cancels the positive-degree Taylor terms. The flat low-frequency part of
the join gives a gain of arbitrarily many powers of the small scale.
-/

public section

namespace NLW

open Filter MeasureTheory FourierTransform
open scoped ContDiff FourierTransform Nat SchwartzMap Topology

/-- The frequency convolution error for a smooth logarithmic join has arbitrary
joint decay in the small scale and output frequency. For fixed profile, cutoff,
and orders, the constant is uniform over all scales and frequencies. -/
theorem exists_join_profile_estimate {P : ℝ → ℂ} (hP : ContDiff ℝ ∞ P)
    (hleft : ∀ s ≤ 0, P s = P 0) (hright : ∀ s ≥ 1, P s = P 1)
    (χ : 𝓢(Space, ℂ)) (hχ : (χ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ => 1)
    (n R : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 0 < H → 1 ≤ Real.log H⁻¹ → ∀ x : Space,
      let p : Space → ℂ := fun y => P (Real.log (japaneseBracket y) / Real.log H⁻¹ - 4)
      ‖complexConvolution (↑(𝓕 χ : 𝓢(Space, ℂ))) p x - p x‖ ≤ C * H ^ R * (japaneseBracket x ^ n)⁻¹ := by
  let K : Space → ℂ := ↑(𝓕 χ : 𝓢(Space, ℂ))
  have hK : Integrable K := (𝓕 χ : 𝓢(Space, ℂ)).integrable
  have hKm (m : ℕ) : Integrable (fun η => ‖K η‖ * ‖η‖ ^ m) := by
    simpa only [K, mul_comm] using integrable_norm_pow_mul_norm_fourier χ m
  obtain ⟨D, hD, hdecay⟩ := exists_join_bracket_jet_constants hP hleft hright
  have hmoment : 0 ≤ ∫ η, ‖K η‖ * japaneseBracket η ^ (n + (n + R + 1)) :=
    integral_nonneg fun η => mul_nonneg (norm_nonneg _) (pow_nonneg (japaneseBracket_pos η).le _)
  refine ⟨D (n + R + 1) * 2 ^ n / (↑(n + R)! : ℝ) *
    (∫ η, ‖K η‖ * japaneseBracket η ^ (n + (n + R + 1))),
    mul_nonneg (div_nonneg (mul_nonneg (hD _) (by positivity)) (Nat.cast_nonneg _)) hmoment, ?_⟩
  intro H hH hL x
  have hH₁ : H < 1 := (one_lt_inv₀ hH).1
    ((Real.log_pos_iff (inv_nonneg.mpr hH.le)).1 (zero_lt_one.trans_le hL))
  exact norm_complexConvolution_sub_le_of_vanishing_moments hH hH₁.le hD hK
    (integral_schwartz_fourier_eq_one χ hχ) hKm
    (fun m hm A => integral_fourier_smul_multilinear_diagonal_eq_zero χ hχ hm A)
    (contDiff_join_bracket hP _) (hdecay _ hL)
    (fun _ hj _ hy => iteratedFDeriv_join_bracket_eq_zero_of_lt_inv_pow hleft hright hj hH hH₁ hy)
    n R x

/-- The actual joining multiplier, viewed as complex-valued, has the same
cutoff error estimate with a constant uniform in the schedule and time. -/
theorem exists_joinSymbol_estimate (χ : 𝓢(Space, ℂ))
    (hχ : (χ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ => 1) (n R : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h δ a : ℝ), 0 < h →
      1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹ → ∀ x : Space,
        let p : Space → ℂ := fun y => (joinSymbol h δ (a, y) : ℂ)
        ‖complexConvolution (↑(𝓕 χ : 𝓢(Space, ℂ))) p x - p x‖ ≤
          C * sourceScheduleScale h δ a ^ R * (japaneseBracket x ^ n)⁻¹ := by
  let P : ℝ → ℂ := fun s => (joinCutoff s : ℂ)
  have hP : ContDiff ℝ ∞ P :=
    Complex.ofRealCLM.contDiff.comp contDiff_joinCutoff
  have hleft (s : ℝ) (hs : s ≤ 0) : P s = P 0 := by
    simp only [P, joinCutoff_eq_one hs, joinCutoff_eq_one le_rfl]
  have hright (s : ℝ) (hs : 1 ≤ s) : P s = P 1 := by
    simp only [P, joinCutoff_eq_zero hs, joinCutoff_eq_zero le_rfl]
  obtain ⟨C, hC, hbound⟩ := exists_join_profile_estimate hP hleft hright χ hχ n R
  refine ⟨C, hC, fun h δ a hh hL x => ?_⟩
  exact hbound (sourceScheduleScale h δ a) (mul_pos hh (Real.exp_pos _)) hL x

end NLW
