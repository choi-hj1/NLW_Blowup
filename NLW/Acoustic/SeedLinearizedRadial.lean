module

public import NLW.Acoustic.JoinedLinearShiftedMap
public import NLW.Acoustic.SeedTrialOpFar
import NLW.Acoustic.GraphTrialSeedBackground
import NLW.Radial.LogDerivative
import NLW.Radial.OuterCoefficientExtension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The phase, the amplitude and the ratio of the radial background

Section 5.1, (5.4), and Section 6.1. For `3 / 4 < κ < 1.5 K` the closed formulas in the principal
coefficient `P_b` are the ratio `R_b = (1 - v) / (α κ)`, the derivative of the phase and the
logarithmic derivative of the reciprocal amplitude of the change of representation.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

namespace SeedTrialOpFar

variable {m : ℕ} {q : JoinedParams} {x : ℝ} (h : SeedTrialOpFar m q x)

include h

private theorem slope_facts :
    let ξ := radialXi q.α q.L (seedTrialOpFarHeight q x)
    0 < ξ ∧ 0 < q.v ξ ∧ q.v ξ < 1 ∧ 0 < radialA q.α (q.v ξ) ∧
      joinedOuterP q.ε q.ℓ q.α q.v x = seedTrialOpFarHeight q x * radialA q.α (q.v ξ) := by
  intro ξ
  have hκ := h.height_pos
  have hξ : 0 < ξ := q.radialXi_pos hκ (by
    have h₁ := h.upper
    have h₂ := q.K_pos
    unfold seedTrialOpFarHeight
    linarith only [h₁, h₂])
  have hv := q.slope.bounds ξ hξ
  have hv₁ : q.v ξ < 1 := hv.2.trans (sub_lt_self _ q.alpha_pos)
  refine ⟨hξ, hv.1, hv₁, (q.coefficient_bounds ξ).2.1, ?_⟩
  have h₁ : 1 / 2 ≤ 1 + q.ε * x := by linarith only [h.lower]
  have h₂ : q.ε * x + 1 ≤ 2 * radialCut q.ε := by
    have h₃ := h.upper
    have h₄ := q.K_pos
    change q.ε * x + 1 ≤ 2 * q.K
    linarith only [h₃, h₄]
  have h₃ : joinedOuterP q.ε q.ℓ q.α q.v x = outerPrincipal q.α (q.ε ^ 2 * q.ℓ) q.v (1 + q.ε * x) := by
    rw [joinedOuterP, joinedOuterBlend_eq_outerBlend (K := radialCut q.ε) q.K_pos h₂, add_comm]
    exact (radialOuterCoefficients_eq_physical (ε := q.ε) (ℓ := q.ℓ) (α := q.α) (v := q.v) h₁).1
  exact h₃.trans (outerPrincipal_eq_mul_radialA (v := q.v) q.alpha_pos q.L_pos hκ hv.1 hv₁)

/-- The closed formula of `A_b`. -/
theorem linearized_A_eq :
    seedTrialOpFarA q x = radialA q.α (q.v (radialXi q.α q.L (seedTrialOpFarHeight q x))) := by
  obtain ⟨-, -, -, -, hP⟩ := h.slope_facts
  rw [seedTrialOpFarA, hP, mul_comm, inv_mul_cancel_left₀ h.height_pos.ne']

private theorem gap_eq :
    let v := q.v (radialXi q.α q.L (seedTrialOpFarHeight q x))
    1 + 2 * q.α - seedTrialOpFarA q x = 2 * q.α / (1 - v ^ 2) ∧ 0 < 1 - v ^ 2 := by
  intro v
  have h₁ := (q.coefficient_bounds (radialXi q.α q.L (seedTrialOpFarHeight q x))).1
  refine ⟨?_, h₁⟩
  rw [h.linearized_A_eq, radialA, eq_div_iff h₁.ne', sub_mul, div_mul_cancel₀ _ h₁.ne']
  ring

/-- The closed formula of the slope. -/
theorem linearized_slope_eq :
    seedTrialOpFarSlope q x = q.v (radialXi q.α q.L (seedTrialOpFarHeight q x)) := by
  obtain ⟨-, hv₀, hv₁, -, -⟩ := h.slope_facts
  obtain ⟨h₁, h₂⟩ := h.gap_eq
  have hα := q.alpha_pos
  rw [seedTrialOpFarSlope, h₁]
  have h₃ : 1 - seedTrialOpFarA q x = 2 * q.α / (1 -
      q.v (radialXi q.α q.L (seedTrialOpFarHeight q x)) ^ 2) - 2 * q.α := by linarith only [h₁]
  rw [h₃]
  have h₄ : (2 * q.α / (1 - q.v (radialXi q.α q.L (seedTrialOpFarHeight q x)) ^ 2) - 2 * q.α) *
      (2 * q.α / (1 - q.v (radialXi q.α q.L (seedTrialOpFarHeight q x)) ^ 2))⁻¹ =
        q.v (radialXi q.α q.L (seedTrialOpFarHeight q x)) ^ 2 := by
    have h₅ := h₂.ne'
    field_simp
    ring
  rw [h₄, Real.sqrt_sq hv₀.le]

/-- The closed formula of the ratio `R_b = (1 - v) / (α κ)`. -/
theorem linearized_ratio_eq : seedTrialOpFarRatio q x =
    radialRatio q.α q.L q.v (radialXi q.α q.L (seedTrialOpFarHeight q x)) := by
  obtain ⟨-, hv₀, hv₁, -, -⟩ := h.slope_facts
  obtain ⟨h₁, h₂⟩ := h.gap_eq
  have hα := q.alpha_pos.ne'
  have hκ := h.height_pos.ne'
  rw [seedTrialOpFarRatio, h₁, h.linearized_slope_eq, radialRatio,
    radialKappa_radialXi q.alpha_pos q.L_pos h.height_pos]
  set v := q.v (radialXi q.α q.L (seedTrialOpFarHeight q x))
  have h₃ : 1 + v ≠ 0 := by positivity
  have h₄ := h₂.ne'
  field_simp
  ring

/-- The derivative in `x` of the hyperbolic radius. -/
theorem linearized_hasDerivAt_xi :
    HasDerivAt (fun x => radialXi q.α q.L (seedTrialOpFarHeight q x))
      (-(q.ε / (2 * seedTrialOpFarHeight q x))) x := by
  have h₁ : HasDerivAt (seedTrialOpFarHeight q) q.ε x := by
    have h₂ := ((hasDerivAt_id' x).const_mul q.ε).const_add 1
    rwa [mul_one] at h₂
  have h₂ := (hasDerivAt_radial_xi q.alpha_pos q.L_pos h.height_pos).comp x h₁
  refine h₂.congr_deriv ?_
  ring

/-- The principal coefficient `P_b = κ A_b`. -/
theorem linearized_principal_eq : joinedOuterP q.ε q.ℓ q.α q.v x = seedTrialOpFarHeight q x *
    radialA q.α (q.v (radialXi q.α q.L (seedTrialOpFarHeight q x))) := h.slope_facts.2.2.2.2

private theorem blend_eq (a : ℝ) (f : ℝ → ℝ) : joinedOuterBlend (radialCut q.ε) a f (q.ε * x + 1) =
    outerBlend a f (1 + q.ε * x) := by
  have h₃ := h.upper
  have h₄ := q.K_pos
  rw [joinedOuterBlend_eq_outerBlend (K := radialCut q.ε) q.K_pos (by
    change q.ε * x + 1 ≤ 2 * q.K
    linarith only [h₃, h₄]), add_comm]

/-- The angular coefficient. -/
theorem linearized_angular_eq : joinedOuterB q.ε q.ℓ q.α x =
    (1 - q.α * q.L) ^ 2 / (1 - q.α * q.L * seedTrialOpFarHeight q x) ^ 2 :=
  (h.blend_eq _ _).trans (radialOuterCoefficients_eq_physical (ε := q.ε) (ℓ := q.ℓ) (α := q.α)
    (v := q.v) (by linarith only [h.lower] : 1 / 2 ≤ 1 + q.ε * x)).2.1

/-- The potential. -/
theorem linearized_potential_eq : joinedOuterQ q.ε q.ℓ q.α q.v x =
    q.ε ^ 2 * ((1 - radialA q.α (q.v (radialXi q.α q.L (seedTrialOpFarHeight q x)))) *
      (4 * (q.α * q.L * seedTrialOpFarHeight q x) /
        (1 - q.α * q.L * seedTrialOpFarHeight q x) ^ 2) + q.α ^ 2 * (3 - 2 * q.α)) /
          (4 * joinedOuterP q.ε q.ℓ q.α q.v x) := by
  obtain ⟨-, hv₀, hv₁, hA, hP⟩ := h.slope_facts
  have h₁ : joinedOuterQ q.ε q.ℓ q.α q.v x =
      outerPotential q.ε q.α q.L q.v (seedTrialOpFarHeight q x) :=
    (h.blend_eq _ _).trans (radialOuterCoefficients_eq_physical (ε := q.ε) (ℓ := q.ℓ) (α := q.α)
      (v := q.v) (by linarith only [h.lower] : 1 / 2 ≤ 1 + q.ε * x)).2.2
  have h₂ : outerPrincipal q.α q.L q.v (seedTrialOpFarHeight q x) = _ :=
    outerPrincipal_eq_mul_radialA (v := q.v) q.alpha_pos q.L_pos h.height_pos hv₀ hv₁
  have hκ := h.height_pos.ne'
  have hsc := h.small_scale
  have hd : 1 - q.α * q.L * seedTrialOpFarHeight q x ≠ 0 := by linarith only [hsc]
  have hA' := hA.ne'
  rw [h₁, outerPotential, h₂, hP]
  field_simp

/-- The definition of the ratio: `α κ R_b = 1 - v`. -/
theorem linearized_mul_ratio : q.α * (seedTrialOpFarHeight q x * seedTrialOpFarRatio q x) =
    1 - q.v (radialXi q.α q.L (seedTrialOpFarHeight q x)) := by
  rw [h.linearized_ratio_eq, radialRatio, radialKappa_radialXi q.alpha_pos q.L_pos h.height_pos]
  have := q.alpha_pos.ne'
  have := h.height_pos.ne'
  field_simp

/-- The derivative of the phase times twice the principal coefficient. -/
theorem linearized_principal_mul_turn :
    2 * joinedOuterP q.ε q.ℓ q.α q.v x * (q.α * seedTrialOpFarTurn q x) =
      (1 + 2 * q.α) * q.v (radialXi q.α q.L (seedTrialOpFarHeight q x)) - √(1 + 2 * q.α) := by
  obtain ⟨-, -, -, hA, hP⟩ := h.slope_facts
  have hr := h.linearized_mul_ratio
  have hs : √(1 + 2 * q.α) * √(1 + 2 * q.α) = 1 + 2 * q.α :=
    Real.mul_self_sqrt (by linarith only [q.alpha_pos])
  have hs₀ : 0 < 1 + √(1 + 2 * q.α) := by positivity
  have hT : q.α * (2 * √(1 + 2 * q.α) * (1 + √(1 + 2 * q.α))⁻¹) =
      1 + 2 * q.α - √(1 + 2 * q.α) := by
    rw [← div_eq_mul_inv, mul_div_assoc', div_eq_iff hs₀.ne']
    linear_combination hs
  have hP₀ : joinedOuterP q.ε q.ℓ q.α q.v x ≠ 0 := hP ▸ (mul_pos h.height_pos hA).ne'
  have hsum : q.α * (2 * √(1 + 2 * q.α) * (1 + √(1 + 2 * q.α))⁻¹ -
      (1 + 2 * q.α) * (seedTrialOpFarHeight q x * seedTrialOpFarRatio q x)) =
        (1 + 2 * q.α) * q.v (radialXi q.α q.L (seedTrialOpFarHeight q x)) - √(1 + 2 * q.α) := by
    linear_combination hT - (1 + 2 * q.α) * hr
  rw [← hsum, seedTrialOpFarTurn]
  generalize 2 * √(1 + 2 * q.α) * (1 + √(1 + 2 * q.α))⁻¹ -
    (1 + 2 * q.α) * (seedTrialOpFarHeight q x * seedTrialOpFarRatio q x) = t
  field_simp

/-- The hyperbolic cotangent of the radius in terms of `κ`. -/
theorem linearized_coth_eq :
    Real.cosh (radialXi q.α q.L (seedTrialOpFarHeight q x)) /
        Real.sinh (radialXi q.α q.L (seedTrialOpFarHeight q x)) =
      (1 + q.α * q.L * seedTrialOpFarHeight q x) / (1 - q.α * q.L * seedTrialOpFarHeight q x) := by
  obtain ⟨hξ, -⟩ := h.slope_facts
  have hsc := h.small_scale
  set ξ := radialXi q.α q.L (seedTrialOpFarHeight q x)
  have he : Real.exp (-2 * ξ) = q.α * q.L * seedTrialOpFarHeight q x := by
    rw [← mul_radial_kappa_eq_exp q.alpha_pos.ne' q.L_pos.ne',
      radialKappa_radialXi q.alpha_pos q.L_pos h.height_pos]
  have hs : Real.sinh ξ ≠ 0 := (Real.sinh_pos_iff.2 hξ).ne'
  have hd₁ : 1 - q.α * q.L * seedTrialOpFarHeight q x ≠ 0 := by linarith only [hsc]
  rw [div_eq_div_iff hs hd₁, ← he, Real.cosh_eq, Real.sinh_eq]
  have h₁ : Real.exp (-ξ) = Real.exp (-2 * ξ) * Real.exp ξ := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h₁]
  ring

/-- The logarithmic derivative of the reciprocal amplitude times twice the principal coefficient. -/
theorem linearized_principal_mul_growth :
    2 * joinedOuterP q.ε q.ℓ q.α q.v x * (q.α * seedTrialOpFarGrowth q x) =
      q.ε * ((1 + q.α * q.L * seedTrialOpFarHeight q x) /
        (1 - q.α * q.L * seedTrialOpFarHeight q x) - radialConjugationB q.α) := by
  obtain ⟨-, -, -, hA, hP⟩ := h.slope_facts
  have hsc := h.small_scale
  have hP₀ : joinedOuterP q.ε q.ℓ q.α q.v x ≠ 0 := hP ▸ (mul_pos h.height_pos hA).ne'
  have hB : 0 ≤ radialConjugationB q.α :=
    mul_nonneg (Real.sqrt_nonneg _) (by linarith only [q.alpha_lt])
  have hB₂ : radialConjugationB q.α ^ 2 = (1 + 2 * q.α) * (1 - q.α) ^ 2 := by
    rw [radialConjugationB, mul_pow, Real.sq_sqrt (by linarith only [q.alpha_pos])]
  have hB₁ : 1 + radialConjugationB q.α ≠ 0 := by positivity
  have hBα : q.α * (q.α * (3 - 2 * q.α) * (1 + radialConjugationB q.α)⁻¹) =
      1 - radialConjugationB q.α := by
    rw [← div_eq_mul_inv, mul_div_assoc', div_eq_iff hB₁]
    linear_combination hB₂
  have hd₁ : 1 - q.α * q.L * seedTrialOpFarHeight q x ≠ 0 := by linarith only [hsc]
  have hnum : q.α * (2 * q.L * (seedTrialOpFarHeight q x *
      (1 - q.α * q.L * seedTrialOpFarHeight q x)⁻¹) +
        q.α * (3 - 2 * q.α) * (1 + radialConjugationB q.α)⁻¹) =
          (1 + q.α * q.L * seedTrialOpFarHeight q x) /
            (1 - q.α * q.L * seedTrialOpFarHeight q x) - radialConjugationB q.α := by
    rw [mul_add, hBα]
    field_simp
    ring
  rw [← hnum, seedTrialOpFarGrowth]
  generalize 2 * q.L * (seedTrialOpFarHeight q x * (1 - q.α * q.L * seedTrialOpFarHeight q x)⁻¹) +
    q.α * (3 - 2 * q.α) * (1 + radialConjugationB q.α)⁻¹ = t
  field_simp

/-- The radial equation with the hyperbolic cotangent in terms of `κ`. -/
theorem linearized_ode :
    radialA q.α (q.v (radialXi q.α q.L (seedTrialOpFarHeight q x))) *
        deriv q.v (radialXi q.α q.L (seedTrialOpFarHeight q x)) =
      2 * (1 - q.α) - 2 * q.v (radialXi q.α q.L (seedTrialOpFarHeight q x)) *
        ((1 + q.α * q.L * seedTrialOpFarHeight q x) /
          (1 - q.α * q.L * seedTrialOpFarHeight q x)) := by
  rw [← h.linearized_coth_eq]
  exact (q.slope.equation _ h.slope_facts.1).2.2.2.2

/-- The derivative of the phase `-H_b / ε` in the variable `x`. -/
theorem linearized_hasDerivAt_phase :
    HasDerivAt (fun x => q.phaseAt (radialXi q.α q.L (seedTrialOpFarHeight q x)))
      (q.α * seedTrialOpFarTurn q x) x := by
  obtain ⟨-, -, -, hA, hP⟩ := h.slope_facts
  have hsum := h.linearized_principal_mul_turn
  rw [hP] at hsum
  set ξ := radialXi q.α q.L (seedTrialOpFarHeight q x) with hξ'
  have hκ := h.height_pos
  have hd : HasDerivAt q.phaseAt (-(1 / q.ε) *
      (((1 + 2 * q.α) * q.v ξ - √(1 + 2 * q.α)) / radialA q.α (q.v ξ))) ξ := by
    have hc : ContDiff ℝ ∞ fun u => ((1 + 2 * q.α) * q.v u - √(1 + 2 * q.α)) / radialA q.α (q.v u) :=
      ((contDiff_const.mul q.slope.smooth).sub contDiff_const).div q.contDiff_radialA
        fun u => (q.coefficient_bounds u).2.1.ne'
    exact (intervalIntegral.integral_hasDerivAt_right (hc.continuous.intervalIntegrable _ _)
      hc.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuous.continuousAt).const_mul _
  refine (hd.comp x h.linearized_hasDerivAt_xi).congr_deriv ?_
  rw [← hsum]
  have h₁ := hκ.ne'
  have h₂ := hA.ne'
  have h₃ := q.eps_pos.ne'
  field_simp

/-- The derivative of the reciprocal amplitude `d_b⁻¹` in the variable `x`. -/
theorem linearized_hasDerivAt_amplitude_inv :
    HasDerivAt (fun x => (q.amplitudeAt (radialXi q.α q.L (seedTrialOpFarHeight q x)))⁻¹)
      (q.α * seedTrialOpFarGrowth q x *
        (q.amplitudeAt (radialXi q.α q.L (seedTrialOpFarHeight q x)))⁻¹) x := by
  obtain ⟨hξ, -, -, hA, hP⟩ := h.slope_facts
  have hG := h.linearized_principal_mul_growth
  rw [hP, ← h.linearized_coth_eq] at hG
  set ξ := radialXi q.α q.L (seedTrialOpFarHeight q x) with hξ'
  have hκ := h.height_pos
  let f : ℝ → ℝ := fun u => (Real.cosh u / Real.sinh u - radialConjugationB q.α) / radialA q.α (q.v u)
  have hf : ContDiffOn ℝ ∞ f (Ioi 0) := by
    refine ContDiffOn.div (ContDiffOn.sub (ContDiffOn.div Real.contDiff_cosh.contDiffOn
      Real.contDiff_sinh.contDiffOn fun u hu => (Real.sinh_pos_iff.2 hu).ne') contDiffOn_const)
        q.contDiff_radialA.contDiffOn fun u _ => (q.coefficient_bounds u).2.1.ne'
  have hd : HasDerivAt q.amplitudeAt (q.amplitudeAt ξ * f ξ) ξ := by
    have hi : IntervalIntegrable f MeasureTheory.volume q.xiCut ξ :=
      (hf.continuousOn.mono fun u (hu : u ∈ uIcc q.xiCut ξ) =>
        (lt_min q.xiCut_pos hξ).trans_le hu.1).intervalIntegrable
    exact (intervalIntegral.integral_hasDerivAt_right hi
      (hf.continuousOn.stronglyMeasurableAtFilter isOpen_Ioi ξ hξ)
        (hf.continuousOn.continuousAt (Ioi_mem_nhds hξ))).exp
  have ha := (q.amplitudeAt_pos ξ).ne'
  have hcomp : HasDerivAt (fun x => q.amplitudeAt (radialXi q.α q.L (seedTrialOpFarHeight q x)))
      (q.amplitudeAt ξ * f ξ * -(q.ε / (2 * seedTrialOpFarHeight q x))) x :=
    HasDerivAt.comp (h₂ := q.amplitudeAt) x hd h.linearized_hasDerivAt_xi
  refine (hcomp.fun_inv ha).congr_deriv ?_
  have h₁ := hκ.ne'
  have h₂ := hA.ne'
  have hG' : q.α * seedTrialOpFarGrowth q x = q.ε * (Real.cosh ξ / Real.sinh ξ -
      radialConjugationB q.α) / (2 * (seedTrialOpFarHeight q x * radialA q.α (q.v ξ))) := by
    rw [eq_div_iff (by positivity)]
    linear_combination hG
  rw [hG']
  change -(q.amplitudeAt ξ * ((Real.cosh ξ / Real.sinh ξ - radialConjugationB q.α) /
    radialA q.α (q.v ξ)) * -(q.ε / (2 * seedTrialOpFarHeight q x))) / q.amplitudeAt ξ ^ 2 = _
  generalize Real.cosh ξ / Real.sinh ξ - radialConjugationB q.α = c
  field_simp

end SeedTrialOpFar

end NLW
