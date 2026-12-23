module

public import NLW.Acoustic.FinalAssemblyLow

import NLW.Acoustic.VanishCloseLowActualFailureTrial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The low system for the failure sequences, in the form of the assembly

Lemmas 8.7 and 8.11. The limits of the low system for the failure sequences of the realized trial
are a theorem of the library, so the hypothesis `FinalAssemblyFailureStatement` of the assembly
holds.

* `finalAssemblyFailureStatement`: the statement.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

/-- The lower bound of the shifts is nonnegative for `p ≥ 3` and positive damping. -/
private theorem densityRate_nonneg {p : ℕ} (hp : 3 ≤ p) {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ graphTrialDensityRate p δ + 100 * δ := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h₁ : 2 / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith only [hp'])).mpr (by linarith only [hp'])
  have h₂ := mul_le_mul_of_nonneg_right h₁ hδ.le
  unfold graphTrialDensityRate
  linarith only [h₁, h₂, hδ]

/-- Lemmas 8.7 and 8.11, for the failure sequences: the limits of the low system exist for all odd
exponents above a numerical bound and all damping `0 < δ ≤ 1`, with the identity as comparison
metric. The path constants and the path geometry, which the statement offers as premises, are not
used. -/
theorem finalAssemblyFailureStatement : FinalAssemblyFailureStatement := by
  obtain ⟨p₀, -, hlow⟩ := exists_finalAssemblyFailureLow_trial
  refine ⟨0, 0, max p₀ 3, fun {M C₀ Cβ} _ _ _ p hodd hp rate _ {R εb} hR _ base _ _ ↦ ⟨1, one_pos, ?_⟩⟩
  intro δ hδ base_inputs M' P g corr wave t₀ h₀ b μ hPc hgc hData ψ Φ q hq hqr B d W V F gm a outer ho c L _ i S
  exact hlow ho ((le_max_left _ _).trans hp) hodd hPc hgc hq hqr
    (conditionalBlowupRadius_lt hR).le base_inputs hData one_half_pos
    (densityRate_nonneg ((le_max_right _ _).trans hp) hδ.1) (κ := 1) one_pos contDiff_const
    (fun _ _ _ x ↦ by
      rw [one_mul, ContinuousLinearMap.id_apply]
      exact (real_inner_self_eq_norm_sq x).ge) one_pos S

end NLW
