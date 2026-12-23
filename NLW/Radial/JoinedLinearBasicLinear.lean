module

public import NLW.Radial.JoinedLinearBasicAngular
public import NLW.Radial.JoinedLinearBasicExtra

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The unperturbed outer operator, cut off

Proposition 5.7, step 3 of the proof. The product of the cutoff with the unperturbed outer operator
`L_x F = ∂ₓ (P_b F_x) + (√k D₀ - ε B_b) F_x + (b_J / 4) Δ_* F - q_b F` (`D₀` is `∂_Ω` in the paper)
is written with the cut-off field: a divergence, a term with the derivative of the cutoff, the
leading terms `D₀ (χ F_x) + (1/4) Σ X_k² (χ F)`, and terms with the small numbers `√k - 1`, `ε B_b`,
`b_J - 1` and `q_b`. The coefficients are cut off to a neighborhood of the support of `χ`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

namespace JoinedParams

variable (q : JoinedParams)

/-- A cutoff which is one on the support of the cutoff of the fields. -/
noncomputable abbrev wide : Smooth := q.basicCut (-(21 / 10)) 1

/-- The coefficients `P_b`, `b_J - 1` and `q_b` near the support of the cutoff of the fields. -/
@[expose] noncomputable def wideP : Smooth := q.wide * (q.calculus 0 0).P

@[expose] noncomputable def wideB : Smooth := q.wide * ((q.calculus 0 0).b - 1)

@[expose] noncomputable def wideQ : Smooth := q.wide * (q.calculus 0 0).q

/-- The sum of the squares of the three scaled rotations. -/
@[expose] noncomputable def angularTerm (F : Smooth) : Smooth :=
  ∑ k : Fin 3, q.outerField (some (some k)) (q.outerField (some (some k)) F)

variable {q}

theorem calculus_lap_eq (P₁ : Smooth) (τ : ℝ) (F : Smooth) :
    (q.calculus P₁ τ).lap F = q.angularTerm F := by
  rw [JoinedOuterCalculus.lap_apply]
  simp [calculus, joinedSmoothCalculus, Fintype.sum_sum_type, angularTerm, outerField]

theorem calculus_time_eq (P₁ : Smooth) (τ : ℝ) (F : Smooth) :
    (q.calculus P₁ τ).D₀ F = q.outerField (some none) F :=
  congrArg (fun T : Smooth →ₗ[ℝ] Smooth => T F) (q.calculus_frame P₁ τ (some none))

theorem rotation_cut_mul (k : Fin 3) (G : Smooth) : q.outerField (some (some k)) (q.cut * G) =
    q.cut * q.outerField (some (some k)) G := by
  have h : q.outerField (some (some k)) q.cut = 0 := joinedSmoothLetter_radialFunction _ _ _ _
  rw [Derivation.leibniz, h, smul_zero, add_zero, smul_eq_mul]

theorem angularTerm_cut (F : Smooth) : q.angularTerm (q.cut * F) = q.cut * q.angularTerm F := by
  simp only [angularTerm, rotation_cut_mul, Finset.mul_sum]

private theorem wide_mul {g : Smooth} (hg : JoinedRadialSupport
    {x | -2 * q.K ≤ 1 + q.ε * x ∧ 1 + q.ε * x ≤ 9 / 10 * q.K} g) (a : Smooth) :
    g * a = q.wide * a * g := by
  refine Subtype.ext <| funext fun z => ?_
  change (g : Outer → ℝ) z * (a : Outer → ℝ) z = q.basicProfile _ _ z.1 * (a : Outer → ℝ) z * _
  by_cases h : z.1 ∈ {x | -2 * q.K ≤ 1 + q.ε * x ∧ 1 + q.ε * x ≤ 9 / 10 * q.K}
  · rw [q.basicProfile_eq_one (by linarith [h.1]) (by linarith [h.2]), one_mul, mul_comm]
  · rw [hg z h, zero_mul, mul_zero]

private theorem cut_support : JoinedRadialSupport
    {x | -2 * q.K ≤ 1 + q.ε * x ∧ 1 + q.ε * x ≤ 9 / 10 * q.K} q.cut := fun z hz => by
  refine q.basicProfile_eq_zero ?_
  by_contra! h
  exact hz ⟨h.1.le, h.2.le⟩

private theorem radial_cut_support : JoinedRadialSupport
    {x | -2 * q.K ≤ 1 + q.ε * x ∧ 1 + q.ε * x ≤ 9 / 10 * q.K} (joinedSmoothRadial q.cut) := by
  have hcont : Continuous fun x : ℝ => 1 + q.ε * x :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hc : IsClosed {x : ℝ | -2 * q.K ≤ 1 + q.ε * x ∧ 1 + q.ε * x ≤ 9 / 10 * q.K} :=
    (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
  exact cut_support.affineDerivation hc _ _

private theorem calculus_dx (q : JoinedParams) (P₁ : Smooth) (τ : ℝ) :
    (q.calculus P₁ τ).dx = joinedSmoothRadial := rfl

private theorem calculus_k (q : JoinedParams) (P₁ : Smooth) (τ : ℝ) :
    (q.calculus P₁ τ).k = Real.sqrt (1 + 2 * q.α) := rfl

private theorem calculus_e (q : JoinedParams) (P₁ : Smooth) (τ : ℝ) :
    (q.calculus P₁ τ).e = q.ε * radialConjugationB q.α := rfl

private theorem calculus_P (q : JoinedParams) (P₁ : Smooth) (τ : ℝ) :
    (q.calculus P₁ τ).P = joinedSmoothRadialFunction _ q.contDiff_outerP := rfl

private theorem calculus_b (q : JoinedParams) (P₁ : Smooth) (τ : ℝ) :
    (q.calculus P₁ τ).b = joinedSmoothRadialFunction _ q.contDiff_outerB := rfl

private theorem calculus_q (q : JoinedParams) (P₁ : Smooth) (τ : ℝ) :
    (q.calculus P₁ τ).q = joinedSmoothRadialFunction _ q.contDiff_outerQ := rfl

/-- Proposition 5.7, step 3 of the proof: the cut-off unperturbed operator in terms of the cut-off
field. -/
theorem cut_mul_operator (P₁ : Smooth) (τ : ℝ) (F : Smooth) :
    q.cut * (q.calculus P₁ τ).L F =
      joinedSmoothRadial (q.wideP * (q.cut * joinedSmoothRadial F)) -
        joinedSmoothRadial q.cut * (q.wideP * joinedSmoothRadial F) +
      (q.outerField (some none) (q.cut * joinedSmoothRadial F) +
        (1 / 4 : ℝ) • q.angularTerm (q.cut * F)) +
      ((q.calculus 0 0).k - 1) • q.outerField (some none) (q.cut * joinedSmoothRadial F) -
      (q.calculus 0 0).e • (q.cut * joinedSmoothRadial F) +
      (1 / 4 : ℝ) • (q.wideB * q.angularTerm (q.cut * F)) - q.wideQ * (q.cut * F) := by
  have h₁ (a : Smooth) : q.cut * a = q.wide * a * q.cut := wide_mul cut_support a
  have h₂ (a : Smooth) : joinedSmoothRadial q.cut * a = q.wide * a * joinedSmoothRadial q.cut :=
    wide_mul radial_cut_support a
  have hP : q.cut * joinedSmoothRadial ((q.calculus 0 0).P * joinedSmoothRadial F) =
      joinedSmoothRadial (q.wideP * (q.cut * joinedSmoothRadial F)) -
        joinedSmoothRadial q.cut * (q.wideP * joinedSmoothRadial F) := by
    have h₃ : q.wideP * (q.cut * joinedSmoothRadial F) =
        q.cut * ((q.calculus 0 0).P * joinedSmoothRadial F) := by
      rw [← mul_assoc, ← mul_assoc, wideP, ← h₁]
    have h₄ : joinedSmoothRadial q.cut * (q.wideP * joinedSmoothRadial F) =
        joinedSmoothRadial q.cut * ((q.calculus 0 0).P * joinedSmoothRadial F) := by
      rw [mul_left_comm, ← mul_assoc q.wideP, wideP, ← h₂, mul_assoc]
    rw [h₃, h₄, radial_cut_mul, add_sub_cancel_right]
  have hB : q.cut * ((q.calculus 0 0).b * q.angularTerm F) =
      q.angularTerm (q.cut * F) + q.wideB * q.angularTerm (q.cut * F) := by
    have h₃ : q.cut * ((q.calculus 0 0).b - 1) = q.wideB * q.cut := h₁ _
    rw [angularTerm_cut, ← mul_assoc q.wideB, ← h₃]
    ring
  have hQ : q.cut * ((q.calculus 0 0).q * F) = q.wideQ * (q.cut * F) := by
    have h₃ : q.cut * (q.calculus 0 0).q = q.wideQ * q.cut := h₁ _
    rw [← mul_assoc, h₃, mul_assoc]
  have hL : (q.calculus P₁ τ).L F = joinedSmoothRadial ((q.calculus 0 0).P * joinedSmoothRadial F) +
      (q.calculus 0 0).k • q.outerField (some none) (joinedSmoothRadial F) -
      (q.calculus 0 0).e • joinedSmoothRadial F +
      (1 / 4 : ℝ) • ((q.calculus 0 0).b * q.angularTerm F) - (q.calculus 0 0).q * F := by
    rw [JoinedOuterCalculus.L, calculus_time_eq, calculus_lap_eq, calculus_dx q P₁ τ,
      calculus_k q P₁ τ, calculus_k q 0 0, calculus_e q P₁ τ, calculus_e q 0 0, calculus_P q P₁ τ,
      calculus_P q 0 0, calculus_b q P₁ τ, calculus_b q 0 0, calculus_q q P₁ τ, calculus_q q 0 0]
  rw [hL, mul_sub, mul_add, mul_sub, mul_add, hP, hQ, mul_smul_comm, mul_smul_comm, mul_smul_comm, hB,
    ← time_cut_mul, smul_add, sub_smul, one_smul]
  abel

end JoinedParams

end NLW
