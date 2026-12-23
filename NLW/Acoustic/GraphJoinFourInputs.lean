module

public import NLW.Acoustic.GraphJoinGapFreeEndpoint

/-! # Finite-time blowup from four inputs

This module derives finite-time blowup from four hypotheses on a family of bases
`base δ`, `δ ≥ 0`. Other files cite them by the following numbers.

* Input 1: the base family. It converges in `C⁴⁸` to `base 0` for `δ → 0`
  (`GraphJoinBaseFamilyC48Limit`, hypothesis `hlim`), and for all small `δ > 0` the
  function `base δ` satisfies `GraphJoinBaseInputs` (first part of `hsmall`): regularity,
  periods, a positive margin, slope at least `1 / 2` and the acoustic equation.
* Input 2: the shifted acoustic equations of `base δ` of the orders `3 ≤ n ≤ 200` are solvable
  for all small `δ > 0` (`GraphJoinShiftedSolves`, second part of `hsmall`).
* Input 3: right inverses on the time line, from order 40 to order 41, for the linearizations with
  small damping and small shift at all profiles which are close to `base 0` in `C⁴⁸`, with one
  constant (`GraphCarrierTimeLineRightInverse`, hypothesis `hinv`).
* Input 4: the limit measures vanish for all small `δ > 0`
  (`GraphJoinPlateauLimitMeasuresVanish`, third part of `hsmall`).

All four are proved in the library. For every large odd `p`, `FinalAssemblyMain` proves them for
one family, which depends on `p`, from the hypothesis `FinalAssemblyStatement`. `FinalAssemblyHistory`,
`FinalAssemblyStage` and `FinalComposeMain` prove what this hypothesis asks for, and
`FinalComposeTheorem` contains the result.

The theorem follows from `exists_finite_time_blowup_of_limit_measures_family_gap_free`. The
comparison metric there is the identity on `Space`, with ellipticity constant `1`, and
`εwidth = 1`.
-/

public section

noncomputable section

open Set
open scoped ContDiff

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

/-- **Finite-time blowup from four inputs** (Theorem 3; Theorem 5; Lemma 9.4; Section 9.4). The
hypotheses are Input 1 (`hlim` and the first part of `hsmall`), Input 2 (the second part of
`hsmall`), Input 3 (`hinv`) and Input 4 (the third part of `hsmall`), as listed at the beginning of
this file. The conclusion is the statement of `exists_finite_time_blowup`: some odd exponent exists.
`FinalAssemblyMain` proves the same result for the given exponent `p` and uses it for the main
theorem. -/
theorem exists_finite_time_blowup_of_four_inputs {p : ℕ} (ho : Odd p)
    (hp : gapFreeEllipticPlateauBlowupThreshold ≤ p) (rate : Angles)
    {L₁ L₂ R ε η : ℝ} (base : ℝ → Slow → ℝ) (hR : 1 < R) (hη : 0 < η)
    (hlim : GraphJoinBaseFamilyC48Limit rate (conditionalBlowupRadius R) base)
    (hinv : GraphCarrierTimeLineRightInverse (2 / ((p : ℝ) - 1)) (conditionalBlowupRadius R)
      (fun _ z ↦ base 0 (z.1 • rate, z.2)))
    (hsmall : ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁,
      GraphJoinBaseInputs p rate L₁ L₂ δ R ε (base δ) ∧
      GraphJoinShiftedSolves p rate L₁ L₂ δ R (base δ) ∧
      GraphJoinPlateauLimitMeasuresVanish p rate conditionalBlowupSlowEquiv
        conditionalBlowupWaveEquiv L₁ L₂ δ (one_lt_conditionalBlowupRadius hR) R ε (base δ)
        η (fun _ ↦ ContinuousLinearMap.id ℝ Space)) :
    ∃ (p : ℕ) (u₀ u₁ : Space → ℝ) (T : ℝ) (u : ℝ → Space → ℝ),
      Odd p ∧ 5 < p ∧
      ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
      ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧
      0 < T ∧ IsForwardSolution p u₀ u₁ T u ∧
      (¬ ∃ (S : ℝ) (v : ℝ → Space → ℝ),
        T < S ∧ IsForwardSolution p u₀ u₁ S v ∧
        ∀ t ∈ Set.Ico 0 T, ∀ x, v t x = u t x) ∧
      (∀ M δ : ℝ, 0 < δ →
        ∃ t ∈ Set.Ico 0 T, T - δ < t ∧ ∃ x, M < |u t x|) :=
  exists_finite_time_blowup_of_limit_measures_family_gap_free (κcomp := 1) (εwidth := 1)
    (Bcomp := fun _ ↦ ContinuousLinearMap.id ℝ Space)
    ho hp rate base hR hη zero_lt_one zero_lt_one contDiff_const
    (fun _ _ _ x ↦ by
      rw [one_mul, ContinuousLinearMap.id_apply]
      exact (real_inner_self_eq_norm_sq x).ge)
    hlim hinv hsmall

end NLW
