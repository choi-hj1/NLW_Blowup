module

public import NLW.Angular.CosInverse

import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum

/-! # Uniform derivative bounds for the incoming cosine profile -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- The cosine evaluated at the inverse angle of the characteristic map. -/
@[expose] noncomputable def burgCosProfile (p : ℝ × ℝ) : ℝ :=
  Real.cos (burgInverse p)

theorem contDiffAt_burgCosProfile {p : ℝ × ℝ} (hp : |p.1| < 1) :
    ContDiffAt ℝ ∞ burgCosProfile p :=
  (cont_diff_at_burg_inverse hp).cos

theorem periodic_burgCosProfile {t : ℝ} (ht : |t| < 1) :
    Function.Periodic (fun z => burgCosProfile (t, z)) (2 * Real.pi) := by
  intro z
  simp only [burgCosProfile, burg_inverse_add_two_pi ht, Real.cos_add_two_pi]

/-- The angular period acts on the whole open strip, so a fixed integer
angular translation preserves the profile in a neighborhood of each point. -/
theorem burgCosProfile_eventuallyEq_add_int_mul {p : ℝ × ℝ} (hp : |p.1| < 1) (k : ℤ) :
    (fun q => burgCosProfile (q + (0, (k : ℝ) * (2 * Real.pi)))) =ᶠ[𝓝 p] burgCosProfile := by
  have hstrip : ∀ᶠ q : ℝ × ℝ in 𝓝 p, |q.1| < 1 :=
    continuous_fst.continuousAt.abs.eventually_lt continuousAt_const hp
  filter_upwards [hstrip] with q hq
  have hperiod := (periodic_burgCosProfile hq).int_mul k q.2
  rcases q with ⟨t, z⟩
  simpa only [Prod.mk_add_mk, add_zero] using hperiod

/-- Every Fréchet derivative has the same angular period on the open strip. -/
theorem iteratedFDeriv_burgCosProfile_add_int_mul (m : ℕ) {p : ℝ × ℝ} (hp : |p.1| < 1) (k : ℤ) :
    iteratedFDeriv ℝ m burgCosProfile (p + (0, (k : ℝ) * (2 * Real.pi))) =
      iteratedFDeriv ℝ m burgCosProfile p := by
  have heq := ((burgCosProfile_eventuallyEq_add_int_mul hp k).iteratedFDeriv ℝ m).eq_of_nhds
  rwa [iteratedFDeriv_comp_add_right] at heq

/-- On the quarter-width parameter strip all mixed parameter and angle
derivatives of any fixed order are bounded uniformly in the angle. -/
theorem exists_bound_iteratedFDeriv_burgCosProfile :
    ∃ B : ℕ → ℝ, (∀ m, 0 ≤ B m) ∧
      ∀ (m : ℕ) (t z : ℝ), |t| ≤ 1 / 4 → ‖iteratedFDeriv ℝ m burgCosProfile (t, z)‖ ≤ B m := by
  let K := Icc (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Icc 0 (2 * Real.pi)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hcont (m : ℕ) : ContinuousOn (iteratedFDeriv ℝ m burgCosProfile) K := by
    intro p hp
    have ht : |p.1| ≤ 1 / 4 := abs_le.mpr hp.1
    have hp' := contDiffAt_burgCosProfile (p := p) (ht.trans_lt (by norm_num))
    exact (hp'.differentiableAt_iteratedFDeriv (by simp)).continuousAt.continuousWithinAt
  choose C hC using fun m => hK.exists_bound_of_continuousOn (hcont m)
  refine ⟨fun m => max 0 (C m), fun m => le_max_left _ _, ?_⟩
  intro m t z ht
  have hperiod : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  let k := toIcoDiv hperiod 0 z
  let z₀ := z - k • (2 * Real.pi)
  have hz₀ : z₀ ∈ Icc 0 (2 * Real.pi) := by
    have hz : z₀ ∈ Ico 0 (2 * Real.pi) := by
      simpa only [zero_add] using sub_toIcoDiv_zsmul_mem_Ico hperiod 0 z
    exact Ico_subset_Icc_self hz
  have hshift := iteratedFDeriv_burgCosProfile_add_int_mul m (p := (t, z₀))
    (ht.trans_lt (by norm_num)) k
  have hsum : (t, z₀) + (0, (k : ℝ) * (2 * Real.pi)) = (t, z) := by
    simp only [Prod.mk_add_mk, add_zero, z₀, zsmul_eq_mul, sub_add_cancel]
  rw [hsum] at hshift
  rw [hshift]
  exact (hC m (t, z₀) ⟨abs_le.mp ht, hz₀⟩).trans (le_max_right _ _)

end NLW
