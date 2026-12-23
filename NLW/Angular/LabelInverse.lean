module

public import NLW.Angular.CosInverse

import NLW.Angular.ForcedPeriod
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum

/-! # Uniform mixed derivative bounds for the Burgers inverse label

The angle displacement and the reciprocal angular Jacobian are smooth and periodic
in the target angle on the open strip. A compact period rectangle gives bounds on
the closed quarter strip. Adding the linear angle coordinate back preserves bounds
at all positive derivative orders.
-/

public section

open Set
open scoped ContDiff Topology

namespace NLW

private theorem exists_bound_iteratedFDeriv_of_periodic_on_strip
    {f : ℝ × ℝ → ℝ}
    (hsmooth : ∀ p : ℝ × ℝ, |p.1| < 1 → ContDiffAt ℝ ∞ f p)
    (hperiodic : ∀ c : ℝ, |c| < 1 →
      Function.Periodic (fun θ => f (c, θ)) (2 * Real.pi))
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ × ℝ, |p.1| ≤ 1 / 4 →
      ‖iteratedFDeriv ℝ m f p‖ ≤ C := by
  let K := Icc (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Icc 0 (2 * Real.pi)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hcont : ContinuousOn (iteratedFDeriv ℝ m f) K := by
    intro p hp
    have hc : |p.1| ≤ 1 / 4 := abs_le.mpr hp.1
    exact ((hsmooth p (hc.trans_lt (by norm_num))).continuousAt_iteratedFDeriv
      (by simp)).continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  rintro ⟨c, θ⟩ hc
  have hP : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  let θ₀ := toIcoMod hP 0 θ
  let k := toIcoDiv hP 0 θ
  have hθ₀ : θ₀ ∈ Icc 0 (2 * Real.pi) :=
    Ico_subset_Icc_self (toIcoMod_mem_Ico' hP θ)
  have hsum : (c, θ₀) + (0, (k : ℝ) * (2 * Real.pi)) = (c, θ) := by
    simp only [Prod.mk_add_mk, add_zero]
    exact congrArg (fun z : ℝ => (c, z))
      (by simpa only [zsmul_eq_mul] using toIcoMod_add_toIcoDiv_zsmul hP 0 θ)
  have hstrip : ∀ᶠ q : ℝ × ℝ in 𝓝 (c, θ₀), |q.1| < 1 :=
    continuous_fst.continuousAt.abs.eventually_lt continuousAt_const
      (hc.trans_lt (by norm_num))
  have heq : (fun q => f (q + (0, (k : ℝ) * (2 * Real.pi)))) =ᶠ[𝓝 (c, θ₀)] f := by
    filter_upwards [hstrip] with q hq
    rcases q with ⟨d, φ⟩
    simpa only [Prod.mk_add_mk, add_zero] using (hperiodic d hq).int_mul k φ
  have hshift := (heq.iteratedFDeriv ℝ m).eq_of_nhds
  rw [iteratedFDeriv_comp_add_right, hsum] at hshift
  rw [hshift]
  exact (hC (c, θ₀) ⟨abs_le.mp hc, hθ₀⟩).trans (le_max_right _ _)

/-- Every mixed derivative of the periodic angle displacement is uniformly
bounded on the quarter strip, including the displacement itself. -/
theorem exists_bound_iteratedFDeriv_burg_inverse_sub_snd (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ × ℝ, |p.1| ≤ 1 / 4 →
      ‖iteratedFDeriv ℝ m (fun q => burgInverse q - q.2) p‖ ≤ C := by
  apply exists_bound_iteratedFDeriv_of_periodic_on_strip _ _ m
  · intro p hp
    exact (cont_diff_at_burg_inverse hp).sub contDiff_snd.contDiffAt
  · intro c hc θ
    change burgInverse (c, θ + 2 * Real.pi) - (θ + 2 * Real.pi) = burgInverse (c, θ) - θ
    rw [burg_inverse_add_two_pi hc, add_sub_add_right_eq_sub]

/-- Every positive-order joint Fréchet derivative of the inverse label is
uniformly bounded in both coordinates on the quarter strip. -/
theorem exists_bound_iteratedFDeriv_burg_inverse (m : ℕ) (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ × ℝ, |p.1| ≤ 1 / 4 →
      ‖iteratedFDeriv ℝ m burgInverse p‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := exists_bound_iteratedFDeriv_burg_inverse_sub_snd m
  let L := ContinuousLinearMap.snd ℝ ℝ ℝ
  refine ⟨C + ‖L‖, add_nonneg hC (norm_nonneg _), ?_⟩
  intro p hp
  have hL : ‖iteratedFDeriv ℝ m (fun q => L q) p‖ ≤ ‖L‖ := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    rw [← norm_iteratedFDeriv_fderiv]
    have hderiv : fderiv ℝ (fun q => L q) = fun _ => L := funext fun _ => L.fderiv
    rw [hderiv]
    cases n with
    | zero => rw [norm_iteratedFDeriv_zero]
    | succ n => rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]; exact norm_nonneg _
  have heq : burgInverse = (fun q => burgInverse q - q.2) + (fun q => L q) := by
    funext q
    exact (sub_add_cancel (burgInverse q) q.2).symm
  have hsmooth : ContDiffAt ℝ (m : ℕ∞ω) (fun q => burgInverse q - q.2) p :=
    ((cont_diff_at_burg_inverse (hp.trans_lt (by norm_num))).sub
      contDiff_snd.contDiffAt).of_le (by simp)
  calc
    ‖iteratedFDeriv ℝ m burgInverse p‖ =
        ‖iteratedFDeriv ℝ m (fun q => burgInverse q - q.2) p +
          iteratedFDeriv ℝ m (fun q => L q) p‖ := by
      nth_rw 1 [heq]
      rw [iteratedFDeriv_add_apply hsmooth L.contDiff.contDiffAt]
    _ ≤ C + ‖L‖ := (norm_add_le _ _).trans (add_le_add (hbound p hp) hL)

/-- The reciprocal angular Jacobian evaluated at the inverse label is jointly
smooth on the open strip of invertibility. -/
theorem cont_diff_at_burg_inverse_reciprocal_jacobian {p : ℝ × ℝ} (hp : |p.1| < 1) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (1 - q.1 * Real.sin (burgInverse q))⁻¹) p := by
  have hsin := (cont_diff_at_burg_inverse hp).sin
  have hJ : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => 1 - q.1 * Real.sin (burgInverse q)) p :=
    contDiffAt_const.sub (contDiff_fst.contDiffAt.mul hsin)
  exact hJ.inv (burg_jacobian_pos hp (burgInverse p)).ne'

/-- Every mixed derivative of the reciprocal angular Jacobian at the inverse
label, including order zero, is uniformly bounded on the quarter strip. -/
theorem exists_bound_iteratedFDeriv_burg_inverse_reciprocal_jacobian (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ × ℝ, |p.1| ≤ 1 / 4 →
      ‖iteratedFDeriv ℝ m (fun q : ℝ × ℝ => (1 - q.1 * Real.sin (burgInverse q))⁻¹) p‖ ≤ C := by
  apply exists_bound_iteratedFDeriv_of_periodic_on_strip _ _ m
  · exact fun _ hp => cont_diff_at_burg_inverse_reciprocal_jacobian hp
  · intro c hc θ
    change (1 - c * Real.sin (burgInverse (c, θ + 2 * Real.pi)))⁻¹ =
      (1 - c * Real.sin (burgInverse (c, θ)))⁻¹
    have hshift : burgInverse (c, θ + 2 * Real.pi) = burgInverse (c, θ) + 2 * Real.pi := by
      simpa only [Int.cast_one, mul_one] using burg_inverse_add_int_mul_two_pi hc 1 θ
    rw [hshift, Real.sin_add_two_pi]

end NLW
