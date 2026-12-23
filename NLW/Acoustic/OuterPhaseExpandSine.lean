module

public import NLW.Angular.BurgersMean
import NLW.Angular.IncidentJets
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The angular primitive of the Burgers cosine profile

Section 3.5, (3.37). Along the characteristics `z = w + t cos w` the incident wave is a cosine. Its
primitive in the angle `z` with zero mean over a period is `sin w - (t / 2) sin² w + 3 t / 4`. For
`|t| ≤ 1 / 4` all derivatives in `(t, z)` are bounded.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- The primitive in `z` with zero mean of the cosine of the inverse characteristic angle, as a
function of the displacement `t` and of the angle `z`. -/
@[expose] def outerPhaseExpandSine (p : ℝ × ℝ) : ℝ :=
  Real.sin (burgInverse p) - p.1 / 2 * Real.sin (burgInverse p) ^ 2 + 3 * p.1 / 4

theorem contDiffAt_outerPhaseExpandSine {p : ℝ × ℝ} (hp : |p.1| < 1) :
    ContDiffAt ℝ ∞ outerPhaseExpandSine p := by
  have h := (cont_diff_at_burg_inverse hp).sin
  exact (h.sub ((contDiffAt_fst.div_const 2).mul (h.pow 2))).add
    ((contDiffAt_const.mul contDiffAt_fst).div_const 4)

/-- The derivative in the angle is the cosine profile. -/
theorem hasDerivAt_outerPhaseExpandSine {t : ℝ} (ht : |t| < 1) (z : ℝ) :
    HasDerivAt (fun z ↦ outerPhaseExpandSine (t, z)) (Real.cos (burgInverse (t, z))) z :=
  (hasDerivAt_burg_cos_primitive ht z).add_const (3 * t / 4)

theorem periodic_outerPhaseExpandSine {t : ℝ} (ht : |t| < 1) :
    Function.Periodic (fun z ↦ outerPhaseExpandSine (t, z)) (2 * Real.pi) := by
  intro z
  simp only [outerPhaseExpandSine, burg_inverse_add_two_pi ht, Real.sin_add_two_pi]

/-- The primitive has zero mean over a period. -/
theorem integral_outerPhaseExpandSine {t : ℝ} (ht : |t| < 1) :
    (∫ z in (0 : ℝ)..2 * Real.pi, outerPhaseExpandSine (t, z)) = 0 := by
  let W (z : ℝ) := burgInverse (t, z)
  have hW (z : ℝ) : HasDerivAt W (1 / (1 - t * Real.sin (W z))) z :=
    hasDerivAt_burg_inverse_angle ht z
  let P (z : ℝ) := -((1 - 3 * t ^ 2 / 4) * Real.cos (W z)) +
    3 * t / 4 * (Real.sin (W z) * Real.cos (W z)) +
      t ^ 2 / 2 * (-Real.cos (W z) + Real.cos (W z) ^ 3 / 3)
  have hP (z : ℝ) : HasDerivAt P (outerPhaseExpandSine (t, z)) z := by
    have hc := (hW z).cos
    have hs := (hW z).sin
    have hJ : (1 - t * Real.sin (W z)) ≠ 0 := (burg_jacobian_pos ht (W z)).ne'
    have h := (((hc.const_mul (1 - 3 * t ^ 2 / 4)).neg).add
      ((hs.mul hc).const_mul (3 * t / 4))).add ((hc.neg.add ((hc.fun_pow 3).div_const 3)).const_mul
        (t ^ 2 / 2))
    refine h.congr_deriv ?_
    have hsq : Real.cos (W z) ^ 2 = 1 - Real.sin (W z) ^ 2 := by
      have := Real.sin_sq_add_cos_sq (W z)
      linarith only [this]
    change _ = Real.sin (W z) - t / 2 * Real.sin (W z) ^ 2 + 3 * t / 4
    field_simp
    simp only [Nat.cast_ofNat, Nat.reduceSub, hsq]
    ring
  have hcont : Continuous fun z : ℝ ↦ outerPhaseExpandSine (t, z) :=
    continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_outerPhaseExpandSine ht z).continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hP z)
    (hcont.intervalIntegrable 0 (2 * Real.pi))]
  have hturn := burg_inverse_add_two_pi ht 0
  rw [zero_add] at hturn
  simp only [P, W, hturn, Real.sin_add_two_pi, Real.cos_add_two_pi, sub_self]

/-- On the strip `|t| ≤ 1 / 4` all derivatives of a fixed order are bounded, uniformly in the
angle. -/
theorem exists_bound_iteratedFDeriv_outerPhaseExpandSine :
    ∃ B : ℕ → ℝ, (∀ m, 0 ≤ B m) ∧ ∀ (m : ℕ) (t z : ℝ), |t| ≤ 1 / 4 →
      ‖iteratedFDeriv ℝ m outerPhaseExpandSine (t, z)‖ ≤ B m := by
  let K := Icc (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Icc 0 (2 * Real.pi)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hcont (m : ℕ) : ContinuousOn (iteratedFDeriv ℝ m outerPhaseExpandSine) K := by
    intro p hp
    have ht : |p.1| ≤ 1 / 4 := abs_le.mpr hp.1
    have hp' := contDiffAt_outerPhaseExpandSine (p := p) (ht.trans_lt (by norm_num))
    exact (hp'.differentiableAt_iteratedFDeriv (by simp)).continuousAt.continuousWithinAt
  choose C hC using fun m ↦ hK.exists_bound_of_continuousOn (hcont m)
  refine ⟨fun m ↦ max 0 (C m), fun m ↦ le_max_left _ _, fun m t z ht ↦ ?_⟩
  have hperiod : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  let k := toIcoDiv hperiod 0 z
  let z₀ := z - k • (2 * Real.pi)
  have hz₀ : z₀ ∈ Icc 0 (2 * Real.pi) := by
    have hz : z₀ ∈ Ico 0 (2 * Real.pi) := by
      simpa only [zero_add] using sub_toIcoDiv_zsmul_mem_Ico hperiod 0 z
    exact Ico_subset_Icc_self hz
  have hshift : iteratedFDeriv ℝ m outerPhaseExpandSine ((t, z₀) + (0, (k : ℝ) * (2 * Real.pi))) =
      iteratedFDeriv ℝ m outerPhaseExpandSine (t, z₀) := by
    have hstrip : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, z₀), |q.1| < 1 :=
      continuous_fst.continuousAt.abs.eventually_lt continuousAt_const (ht.trans_lt (by norm_num))
    have he : (fun q ↦ outerPhaseExpandSine (q + (0, (k : ℝ) * (2 * Real.pi)))) =ᶠ[𝓝 (t, z₀)]
        outerPhaseExpandSine := by
      filter_upwards [hstrip] with q hq
      have h₁ := (periodic_outerPhaseExpandSine hq).int_mul k q.2
      rcases q with ⟨s, y⟩
      simpa only [Prod.mk_add_mk, add_zero] using h₁
    have h₂ := (he.iteratedFDeriv ℝ m).eq_of_nhds
    rwa [iteratedFDeriv_comp_add_right] at h₂
  have hsum : (t, z₀) + (0, (k : ℝ) * (2 * Real.pi)) = (t, z) := by
    simp only [Prod.mk_add_mk, add_zero, z₀, zsmul_eq_mul, sub_add_cancel]
  rw [hsum] at hshift
  rw [hshift]
  exact (hC m (t, z₀) ⟨abs_le.mp ht, hz₀⟩).trans (le_max_right _ _)

end NLW
