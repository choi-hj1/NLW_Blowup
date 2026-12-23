module

public import NLW.Radial.PrincipalSmallBallTest

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The radial coefficient of the ball test on the overlap

(5.29). The coefficient `4 P_b a₁ / (ε ^ 2 ρ_c)` of `F_x` (`a₁` is `φ₁` in the paper) does not
depend on the angular variable. Assume `SmallBallData` and let `K = radialCut ε`. The coefficient
equals one at the interface, is at most `2 K / (a₀ ε ^ 2)` on `smallCollar ε`, and is Lipschitz
there with the constant `(ε + K (5 + D) / (a₀ ε)) / (a₀ ε ^ 2)`, where `D` is an assumed bound of
the derivative of `ballRadialCutoff ε`. The constant depends on `a₀` and `D`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

variable {ε ℓ α a₀ Cρ rc : ℝ} {v ξ q ψ : ℝ → ℝ}

local notation "c" => radialOuterCoefficients ε ℓ α v
local notation "clock" => physicalJoinedClockOfShell ε ℓ α v

/-- The radial profile of the multiplier `a₁`. -/
private noncomputable def cutProfile (ε rc r : ℝ) : ℝ :=
  Real.exp (3 * (r - rc)) * ballRadialCutoff ε (r - rc)

private theorem cutProfile_mem {ε rc r : ℝ} (hr : r ≤ rc) : cutProfile ε rc r ∈ Icc 0 1 := by
  have h₁ := ballRadialCutoff_mem_Icc ε (r - rc)
  have h₂ : Real.exp (3 * (r - rc)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [hr])
  exact ⟨mul_nonneg (Real.exp_pos _).le h₁.1,
    (mul_le_mul h₂ h₁.2 h₁.1 zero_le_one).trans_eq (one_mul 1)⟩

private theorem exists_hasDerivAt_cutProfile {D : ℝ}
    (hD : ∀ s, |deriv (ballRadialCutoff ε) s| ≤ D) {r : ℝ} (hr : r ≤ rc) :
    ∃ E', HasDerivAt (cutProfile ε rc) E' r ∧ |E'| ≤ 3 + D := by
  have h₀ := (hasDerivAt_id r).sub_const rc
  have h₁ := (h₀.const_mul 3).exp
  have h₂ := (((contDiff_ballRadialCutoff ε (n := 1)).differentiable one_ne_zero
    (r - rc)).hasDerivAt).comp r h₀
  refine ⟨_, h₁.mul h₂, ?_⟩
  have h₃ := ballRadialCutoff_mem_Icc ε (r - rc)
  have h₄ : Real.exp (3 * (r - rc)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [hr])
  have h₅ := (Real.exp_pos (3 * (r - rc))).le
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · change |Real.exp (3 * (r - rc)) * (3 * 1) * ballRadialCutoff ε (r - rc)| ≤ 3
    rw [abs_of_nonneg (by have := h₃.1; positivity)]
    have h₆ := mul_le_mul h₄ h₃.2 h₃.1 zero_le_one
    linarith only [h₆]
  · change |Real.exp (3 * (r - rc)) * (deriv (ballRadialCutoff ε) (r - rc) * 1)| ≤ D
    rw [mul_one, abs_mul, abs_of_nonneg h₅]
    exact (mul_le_of_le_one_left (abs_nonneg _) h₄).trans (hD _)

namespace SmallBallData

variable (h : SmallBallData ε ℓ α a₀ Cρ rc v ξ q ψ)
include h

private theorem principal_eq {x : ℝ} (hx : x ∈ smallCollar ε) :
    (c).P x = (1 + ε * x) * radialA α (v (ξ (clock x))) := by
  rw [(h.isClock.principal_ofShell h.isSlope h.eps_pos h.one_le_cut h.scale_pos
    h.alpha_pos hx).1, (h.isClock.clock_ofShell h.isSlope.smooth h.eps_pos h.scale_pos
      h.alpha_pos hx).2.1]

/-- The principal coefficient on the overlap is positive and polynomially bounded. -/
theorem principal_mem {x : ℝ} (hx : x ∈ smallCollar ε) :
    0 < (c).P x ∧ a₀ * ε ^ 2 ≤ (c).P x ∧ (c).P x ≤ 2 * radialCut ε := by
  have h₁ := h.isClock.principal_ofShell h.isSlope h.eps_pos h.one_le_cut h.scale_pos
    h.alpha_pos hx
  have h₂ : 0 < a₀ * ε ^ 2 := mul_pos h.lower_pos (pow_pos h.eps_pos 2)
  exact ⟨h₂.trans_le h₁.2.1, h₁.2.1, h₁.2.2⟩

private theorem radial_eq {ρ : ℝ} (hρ : ρ ≠ 0) (x : ℝ) : smallBallRadial ε ℓ α rc v ρ x =
    (c).P x * cutProfile ε rc (clock x) / (c).P (c).xc := by
  have hP := (h.principal_mem h.mem_collar_seam).1.ne'
  have hε := h.eps_pos.ne'
  rw [smallBallRadial, ballRadialMultiplier, ballRadialEnvelope, cutProfile]
  field_simp

/-- The coefficient of `F_x` equals one at the interface. -/
theorem radial_seam {ρ : ℝ} (hρ : ρ ≠ 0) : smallBallRadial ε ℓ α rc v ρ (c).xc = 1 := by
  have hP := (h.principal_mem h.mem_collar_seam).1.ne'
  have hlog : 0 < Real.log ε⁻¹ ^ 2 :=
    sq_pos_of_pos (Real.log_pos ((one_lt_inv₀ h.eps_pos).2 h.eps_lt))
  rw [h.radial_eq hρ, h.isClock.clock_ofShell_seam h.isSlope.smooth h.eps_pos, cutProfile,
    sub_self, mul_zero, Real.exp_zero, one_mul,
    ballRadialCutoff_eq_one hlog (neg_nonpos.2 hlog.le), mul_one, div_self hP]

/-- The size of the coefficient of `F_x`. -/
theorem abs_radial_le {ρ : ℝ} (hρ : ρ ≠ 0) {x : ℝ} (hx : x ∈ smallCollar ε) :
    |smallBallRadial ε ℓ α rc v ρ x| ≤ 2 * radialCut ε / (a₀ * ε ^ 2) := by
  have hP := h.principal_mem hx
  have hc := h.principal_mem h.mem_collar_seam
  have hE := cutProfile_mem (ε := ε) (h.clock_facts hx).1.2
  have hK := h.one_le_cut
  have h₂ : 0 < a₀ * ε ^ 2 := mul_pos h.lower_pos (pow_pos h.eps_pos 2)
  rw [h.radial_eq hρ, abs_of_nonneg (div_nonneg (mul_nonneg hP.1.le hE.1) hc.1.le)]
  exact div_le_div₀ (by linarith only [hK]) ((mul_le_of_le_one_right hP.1.le hE.2).trans hP.2.2)
    h₂ hc.2.1

private theorem contDiff_coefficient : ContDiff ℝ 1 fun r => radialA α (v (ξ r)) := by
  unfold radialA
  have hvξ : ContDiff ℝ 1 fun r => v (ξ r) :=
    (h.isSlope.smooth.comp h.isClock.smooth).of_le (by exact_mod_cast le_top)
  exact (contDiff_const.sub (contDiff_const.mul (hvξ.pow 2))).div
    (contDiff_const.sub (hvξ.pow 2)) fun s => (h.isClock.coefficient (ξ s)).1.ne'

private theorem exists_hasDerivAt_profile {D : ℝ} (hD : ∀ s, |deriv (ballRadialCutoff ε) s| ≤ D)
    {x : ℝ} (hx : x ∈ smallCollar ε) : ∃ f',
      HasDerivAt (fun x => (1 + ε * x) * radialA α (v (ξ (clock x))) *
        cutProfile ε rc (clock x)) f' x ∧
      |f'| ≤ ε + radialCut ε * (5 + D) / (a₀ * ε) := by
  have hε := h.eps_pos
  have ha := h.lower_pos
  have hD₀ : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  obtain ⟨hr, -, -⟩ := h.clock_facts hx
  obtain ⟨hc, hc'⟩ := h.hasDerivAt_clock hx
  obtain ⟨E', hE', hEb⟩ := exists_hasDerivAt_cutProfile (ε := ε) hD hr.2
  have hA := (h.contDiff_coefficient.differentiable one_ne_zero (clock x)).hasDerivAt
  have hAb := (h.isClock.deriv_coefficient _ hr.1).2
  have hA₀ := h.isClock.coefficient (ξ (clock x))
  have hκ := kappa_mem_of_mem_smallCollar hε hx
  have hK := radialCut_pos hε
  have hκ₀ : 0 < 1 + ε * x := hK.trans_le hκ.1
  have hE := cutProfile_mem (ε := ε) hr.2
  have h₁ : HasDerivAt (fun x => 1 + ε * x) ε x :=
    (((hasDerivAt_id' x).const_mul ε).const_add 1).congr_deriv (mul_one ε)
  refine ⟨_, (h₁.mul (hA.comp x hc)).mul (hE'.comp x hc), ?_⟩
  let r' := -(ε / (2 * (c).P x))
  let A := radialA α (v (ξ (clock x)))
  let A' := deriv (fun r => radialA α (v (ξ r))) (clock x)
  let E := cutProfile ε rc (clock x)
  change |(ε * A + (1 + ε * x) * (A' * r')) * E + (1 + ε * x) * A * (E' * r')| ≤ _
  have hR : 0 ≤ 1 / (2 * a₀ * ε) := by positivity
  have h₂ : |ε * A| ≤ ε := by
    rw [abs_of_nonneg (mul_nonneg hε.le hA₀.2.1.le)]
    exact mul_le_of_le_one_right hε.le hA₀.2.2
  have h₃ : |(1 + ε * x) * (A' * r')| ≤ (2 * radialCut ε) * (2 * (1 / (2 * a₀ * ε))) := by
    rw [abs_mul, abs_mul, abs_of_pos hκ₀]
    exact mul_le_mul hκ.2 (mul_le_mul hAb hc' (abs_nonneg _) two_pos.le) (by positivity)
      (by positivity)
  have h₄ : |(1 + ε * x) * A * (E' * r')| ≤
      (2 * radialCut ε) * ((3 + D) * (1 / (2 * a₀ * ε))) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hκ₀, abs_of_pos hA₀.2.1]
    exact mul_le_mul ((mul_le_of_le_one_right hκ₀.le hA₀.2.2).trans hκ.2)
      (mul_le_mul hEb hc' (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
  have h₅ : |(ε * A + (1 + ε * x) * (A' * r')) * E| ≤
      ε + (2 * radialCut ε) * (2 * (1 / (2 * a₀ * ε))) := by
    rw [abs_mul, abs_of_nonneg hE.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hE.2).trans
      ((abs_add_le _ _).trans (add_le_add h₂ h₃))
  refine (abs_add_le _ _).trans ((add_le_add h₅ h₄).trans_eq ?_)
  field_simp
  ring

/-- On `smallCollar ε` the coefficient of `F_x` is Lipschitz in the outer variable with the constant
`(ε + K (5 + D) / (a₀ ε)) / (a₀ ε ^ 2)`, where `K = radialCut ε` and `D` bounds the derivative of
`ballRadialCutoff ε`. -/
theorem abs_radial_sub_le {D : ℝ} (hD : ∀ s, |deriv (ballRadialCutoff ε) s| ≤ D) {ρ : ℝ}
    (hρ : ρ ≠ 0) {x x' : ℝ} (hx : x ∈ smallCollar ε) (hx' : x' ∈ smallCollar ε) :
    |smallBallRadial ε ℓ α rc v ρ x' - smallBallRadial ε ℓ α rc v ρ x| ≤
      (ε + radialCut ε * (5 + D) / (a₀ * ε)) / (a₀ * ε ^ 2) * |x' - x| := by
  have hc := h.principal_mem h.mem_collar_seam
  have h₂ : 0 < a₀ * ε ^ 2 := mul_pos h.lower_pos (pow_pos h.eps_pos 2)
  have hD₀ : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hR : 0 ≤ ε + radialCut ε * (5 + D) / (a₀ * ε) := by
    have := radialCut_pos h.eps_pos
    have := h.eps_pos
    have := h.lower_pos
    positivity
  choose! f' hf hf' using fun x (hx : x ∈ smallCollar ε) => h.exists_hasDerivAt_profile hD hx
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hf x hx).hasDerivWithinAt) hf' (convex_Icc _ _) hx hx'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← h.principal_eq hx, ← h.principal_eq hx'] at hm
  rw [h.radial_eq hρ, h.radial_eq hρ, ← sub_div, abs_div, abs_of_pos hc.1, div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) hm h₂ hc.2.1

theorem continuousOn_radial {D : ℝ} (hD : ∀ s, |deriv (ballRadialCutoff ε) s| ≤ D) :
    ContinuousOn (smallBallRadial ε ℓ α rc v 1) (smallCollar ε) := by
  have hf : ContinuousOn (fun x => (1 + ε * x) * radialA α (v (ξ (clock x))) *
      cutProfile ε rc (clock x)) (smallCollar ε) := fun x hx =>
    (h.exists_hasDerivAt_profile hD hx).choose_spec.1.continuousAt.continuousWithinAt
  refine (hf.div_const ((c).P (c).xc)).congr fun x hx => ?_
  rw [h.radial_eq one_ne_zero, h.principal_eq hx]

/-- The coefficient of `F_x` does not depend on the interface density. -/
theorem radial_eq_one {ρ : ℝ} (hρ : ρ ≠ 0) (x : ℝ) :
    smallBallRadial ε ℓ α rc v ρ x = smallBallRadial ε ℓ α rc v 1 x := by
  rw [h.radial_eq hρ, h.radial_eq one_ne_zero]

end SmallBallData

end NLW
