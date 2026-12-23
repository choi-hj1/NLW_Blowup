module

public import NLW.Radial.JoinedLinearBasicTerm

import NLW.Radial.PrincipalSmallLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Radial coefficients and the coefficient `η` of the outer multiplier

Section 5.4, (5.36), and the multiplier (5.16). A bounded radial coefficient with a bounded
derivative commutes with the average `Π_τ` up to an operator which absorbs one derivative `∂ₓ`,
uniformly in the width. The coefficient `η` of the outer multiplier is `-λ (2 - κ / K)`. Cut off to
`-5 K ≤ κ ≤ 3 K`, it is bounded together with its derivative by a numerical multiple of `λ`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

/-- The profile of the cut-off coefficient `η` in the variable `κ / K`. -/
@[expose] noncomputable def basicEtaProfile (t : ℝ) : ℝ := joinedLinearBand (-5) 3 t * (2 - t)

theorem contDiff_basicEtaProfile : ContDiff ℝ ∞ basicEtaProfile :=
  (contDiff_joinedLinearBand _ _).mul (contDiff_const.sub contDiff_id)

/-- The profiles of the cutoffs and their first derivatives are bounded by a numerical constant. -/
theorem exists_basicProfile_bound : ∃ D : ℝ, 1 ≤ D ∧ (∀ t, |basicEtaProfile t| ≤ D) ∧
    (∀ t, |deriv basicEtaProfile t| ≤ D) ∧ ∀ t, |deriv (joinedLinearBand (-2) (9 / 10)) t| ≤ D := by
  have h₁ : HasCompactSupport basicEtaProfile :=
    HasCompactSupport.intro (K := Icc (-5) 3) isCompact_Icc fun t ht => by
      rw [basicEtaProfile, joinedLinearBand_eq_zero, zero_mul]
      by_contra! h
      exact ht ⟨h.1.le, h.2.le⟩
  have h₂ : HasCompactSupport (joinedLinearBand (-2) (9 / 10)) :=
    HasCompactSupport.intro (K := Icc (-2) (9 / 10)) isCompact_Icc fun t ht => by
      rw [joinedLinearBand_eq_zero]
      by_contra! h
      exact ht ⟨h.1.le, h.2.le⟩
  obtain ⟨A, hA⟩ := h₁.exists_bound_of_continuous contDiff_basicEtaProfile.continuous
  obtain ⟨B, hB⟩ := h₁.deriv.exists_bound_of_continuous
    (contDiff_basicEtaProfile.continuous_deriv (by simp))
  obtain ⟨C, hC⟩ := h₂.deriv.exists_bound_of_continuous
    ((contDiff_joinedLinearBand (-2) (9 / 10)).continuous_deriv (by simp))
  refine ⟨max 1 (max A (max B C)), le_max_left _ _, fun t => (hA t).trans ?_,
    fun t => (hB t).trans ?_, fun t => (hC t).trans ?_⟩
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

namespace JoinedParams

variable (q : JoinedParams)

/-- A smooth function of `κ / K` as a smooth function of the outer variables. -/
@[expose] noncomputable def scaledRadial {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : Smooth :=
  joinedSmoothRadialFunction (fun x => g ((1 + q.ε * x) / q.K)) (hg.comp
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).div_const _))

theorem radial_scaledRadial_apply {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (z : Outer) :
    (joinedSmoothRadial (q.scaledRadial hg) : Outer → ℝ) z =
      deriv g ((1 + q.ε * z.1) / q.K) * (q.ε / q.K) := by
  have h₁ := hasDerivAt_joinedLinearRadial (q.scaledRadial hg) z.1 z.2
  have h₂ : HasDerivAt (fun x : ℝ => (1 + q.ε * x) / q.K) (q.ε / q.K) z.1 := by
    simpa using (((hasDerivAt_id' z.1).const_mul q.ε).const_add 1).div_const q.K
  exact h₁.unique (((hg.differentiable (by simp) _).hasDerivAt).comp z.1 h₂)

theorem abs_radial_scaledRadial_le {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {D : ℝ}
    (hD : ∀ t, |deriv g t| ≤ D) (z : Outer) :
    |(joinedSmoothRadial (q.scaledRadial hg) : Outer → ℝ) z| ≤ D * (q.ε / q.K) := by
  have h : 0 ≤ q.ε / q.K := div_nonneg q.eps_pos.le q.K_pos.le
  rw [radial_scaledRadial_apply, abs_mul, abs_of_nonneg h]
  exact mul_le_mul_of_nonneg_right (hD _) h

/-- The coefficient `η`, cut off to `-5 K ≤ κ ≤ 3 K`. -/
@[expose] noncomputable def cutEta : Smooth := (-q.lam) • q.scaledRadial contDiff_basicEtaProfile

theorem cutEta_apply (z : Outer) :
    (q.cutEta : Outer → ℝ) z = -q.lam * basicEtaProfile ((1 + q.ε * z.1) / q.K) := rfl

theorem cutEta_periodic : q.cutEta ∈ smallPeriodic :=
  smallPeriodic.smul_mem (radialFunction_mem_smallPeriodic _) _

theorem cutEta_inside : SmallInside q.cutEta := by
  have hK := q.K_pos
  refine ⟨q.cutEta_periodic, (5 * q.K + 1) / q.ε, fun z hz => ?_⟩
  rw [cutEta_apply, basicEtaProfile, joinedLinearBand_eq_zero, zero_mul, mul_zero]
  rw [div_lt_iff₀ q.eps_pos] at hz
  rcases le_total 0 z.1 with h | h
  · rw [abs_of_nonneg h] at hz
    exact Or.inr ((le_div_iff₀ hK).2 (by linarith))
  · rw [abs_of_nonpos h] at hz
    exact Or.inl ((div_le_iff₀ hK).2 (by linarith))

/-- On the support of the cutoff of the fields the coefficient is `η`. -/
theorem cut_mul_eta (g : Smooth) : q.cut * (joinedSmoothRadialFunction q.eta q.contDiff_eta * g) =
    q.cutEta * (q.cut * g) := by
  refine Subtype.ext <| funext fun z => ?_
  change (q.cut : Outer → ℝ) z * (q.eta z.1 * (g : Outer → ℝ) z) =
    (q.cutEta : Outer → ℝ) z * ((q.cut : Outer → ℝ) z * (g : Outer → ℝ) z)
  have hK := q.K_pos
  set t := (1 + q.ε * z.1) / q.K with ht
  have hη : q.eta z.1 = -q.lam * (2 - t) := by
    have h : q.ε * (q.right - z.1) = q.K - 1 - q.ε * z.1 := by
      rw [right, mul_sub, mul_div_cancel₀ _ q.eps_pos.ne']
    rw [eta, h, ht]
    field_simp
    ring
  by_cases h : t ≤ -2 ∨ 9 / 10 ≤ t
  · have h₀ : (q.cut : Outer → ℝ) z = 0 := joinedLinearBand_eq_zero h
    rw [h₀]
    ring
  · obtain ⟨h₁, h₂⟩ := not_or.1 h
    rw [cutEta_apply, ← ht, basicEtaProfile, joinedLinearBand_eq_one (by linarith [not_le.1 h₁])
      (by linarith [not_le.1 h₂]), hη]
    ring

theorem abs_cutEta_le {D : ℝ} (hD : ∀ t, |basicEtaProfile t| ≤ D) (z : Outer) :
    |(q.cutEta : Outer → ℝ) z| ≤ D * q.lam := by
  rw [cutEta_apply, abs_mul, abs_neg, abs_of_pos q.lam_pos, mul_comm]
  exact mul_le_mul_of_nonneg_right (hD _) q.lam_pos.le

theorem abs_radial_cutEta_le {D : ℝ} (hD₀ : 0 ≤ D) (hD : ∀ t, |deriv basicEtaProfile t| ≤ D)
    (z : Outer) : |(joinedSmoothRadial q.cutEta : Outer → ℝ) z| ≤ D * q.lam := by
  have h₁ := q.abs_radial_scaledRadial_le contDiff_basicEtaProfile hD z
  have h₂ : q.ε / q.K ≤ 1 := (div_le_one q.K_pos).2 (q.eps_lt_one.le.trans q.one_le_K)
  have h₃ : (joinedSmoothRadial q.cutEta : Outer → ℝ) z =
      -q.lam * (joinedSmoothRadial (q.scaledRadial contDiff_basicEtaProfile) : Outer → ℝ) z := by
    rw [cutEta, Derivation.map_smul]
    rfl
  rw [h₃, abs_mul, abs_neg, abs_of_pos q.lam_pos, mul_comm]
  exact mul_le_mul_of_nonneg_right (h₁.trans (mul_le_of_le_one_right hD₀ h₂)) q.lam_pos.le

variable {q}

/-- Section 5.4, (5.36): a radial coefficient of size `P`, with a derivative of size `P`, commutes
with the average up to an operator which absorbs one derivative `∂ₓ`. -/
theorem smallGain_radial_average {τ : ℝ} (hτ : |τ| ≤ 1) {a : ℝ → ℝ} {c : Smooth}
    (hc : ∀ z : Outer, (c : Outer → ℝ) z = a z.1) (hper : c ∈ smallPeriodic) {P : ℝ} (hP : 0 ≤ P)
    (hb : SmallBounded (smallLineFun c) P)
    (hd : ∀ z : Outer, |(joinedSmoothRadial c : Outer → ℝ) z| ≤ P) :
    haveI := (smallRotationLaw_cayley q.S_pos τ).mass
    SmallGain (flowDeriv (smallOuterFlow q.S q.Ω none).lpFlow 0) (smallMul (smallLineMeasure q.S) hb)
      (smallUnitAverage smallShellProfile q.S τ (smallCayleyLaw q.S_pos τ))
        (smallUnitConstant smallShellProfile q.Ω * P) := by
  have := (smallRotationLaw_cayley q.S_pos τ).mass
  have hconst (z w : SmallLine) (t : ℝ) (h : z.1 = w.1) :
      |smallLineFun c z - smallLineFun c w| ≤ P * |t| := by
    rw [smallLineFun_apply, smallLineFun_apply, hc, hc]
    change |a z.1 - a w.1| ≤ _
    rw [h, sub_self, abs_zero]
    positivity
  have hS : SmallTestOperator (joinedBasicGeometry q.S q.Ω).frame
      (fun j => (smallUnitFlow q.S j).lpFlow) (smallMul (smallLineMeasure q.S) hb) P := by
    refine smallTestOperator_smallMul (joinedBasicGeometry q.S q.Ω) (smallUnitFlow q.S) hP hb
      (fun l t z => ?_) fun l t z => ?_
    · rcases l with _ | _ | l
      · exact q.small_lipschitz hper none (fun w _ => hd w) t z
      · exact hconst _ _ t (by rfl)
      · exact hconst _ _ t (by rfl)
    · rcases l with l | v
      · exact hconst _ _ t (by rfl)
      · exact hconst _ _ t (by rfl)
  intro u u' hu
  have h := (smallRegularizer_unitAverage (S := q.S) smallShellProfile q.Ω
    (smallRotationLaw_cayley q.S_pos τ) hτ).gain hS none (by simp)
      ((joinedBasicGeometry_deriv q.Ω none u u').2 hu)
  rw [← norm_neg]
  refine (congrArg norm ?_).trans_le h
  exact neg_sub _ _

end JoinedParams

end NLW
