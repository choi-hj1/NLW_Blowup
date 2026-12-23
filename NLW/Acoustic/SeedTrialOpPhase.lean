module

public import NLW.Acoustic.SeedTrialOpFarField
public import NLW.Acoustic.JoinedLinearShiftedMap
import NLW.Acoustic.SeedLinearizedRadial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The translation of the angles between the two representations of the seed

(5.2), with (5.4). The angles of the two representations differ by the phase `-H_b / ε` times `Ω`.
This phase is zero at the interface. The function `seedTrialOpFarPhase`, with a cutoff in its
derivative, equals it for `0.85 ≤ κ ≤ K`. For `3/4 < κ ≤ K` this function and its derivatives in `x`
of every fixed order are bounded by `α` times a power of `ε⁻¹`, under the conditions
`SeedTrialOpFarIn`.
-/

public section

open MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

/-- The phase between the two representations, with a cutoff to `0.8 < κ < 1.2 K` in its derivative. -/
@[expose] noncomputable def seedTrialOpFarPhase (q : JoinedParams) (x : ℝ) : ℝ :=
  ∫ s in q.right..x, q.α * (seedTrialOpFarCut q s * seedTrialOpFarTurn q s)

section Phase

variable {M : ℕ} {q : JoinedParams} (hq : SeedTrialOpFarAll (M + 1) q)

include hq

private theorem continuous_rate : Continuous fun x => q.α * (seedTrialOpFarCut q x * seedTrialOpFarTurn q x) :=
  continuous_const.mul (contDiff_seedTrialOpFarTurn hq).continuous

theorem hasDerivAt_seedTrialOpFarPhase (x : ℝ) : HasDerivAt (seedTrialOpFarPhase q)
    (q.α * (seedTrialOpFarCut q x * seedTrialOpFarTurn q x)) x := by
  have hc := continuous_rate hq
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable q.right x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem deriv_seedTrialOpFarPhase : deriv (seedTrialOpFarPhase q) =
    fun x => q.α * (seedTrialOpFarCut q x * seedTrialOpFarTurn q x) :=
  funext fun x => (hasDerivAt_seedTrialOpFarPhase hq x).deriv

theorem contDiff_seedTrialOpFarPhase : ContDiff ℝ ∞ (seedTrialOpFarPhase q) := by
  refine contDiff_infty_iff_deriv.2 ⟨fun x => (hasDerivAt_seedTrialOpFarPhase hq x).differentiableAt, ?_⟩
  rw [deriv_seedTrialOpFarPhase hq]
  exact contDiff_const.mul (contDiff_seedTrialOpFarTurn hq)

/-- For `0.85 ≤ κ ≤ K` the function is the phase of the change of representation. -/
theorem seedTrialOpFarPhase_eq {x : ℝ} (h₁ : 17 / 20 ≤ 1 + q.ε * x) (h₂ : 1 + q.ε * x ≤ q.K) :
    seedTrialOpFarPhase q x = q.phaseAt (radialXi q.α q.L (1 + q.ε * x)) := by
  have hε := q.eps_pos
  have hK := q.K_pos
  have hright : 1 + q.ε * q.right = q.K := by
    rw [JoinedParams.right, mul_div_cancel₀ _ hε.ne', add_sub_cancel]
  have hx : x ≤ q.right := by
    rw [JoinedParams.right, le_div_iff₀ hε]
    linarith only [h₂]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := q.right) (b := x)
    (f := fun x => q.phaseAt (radialXi q.α q.L (seedTrialOpFarHeight q x)))
    (f' := fun x => q.α * (seedTrialOpFarCut q x * seedTrialOpFarTurn q x)) (fun t ht => ?_)
    ((continuous_rate hq).intervalIntegrable _ _)
  · have h₃ : q.phaseAt (radialXi q.α q.L (seedTrialOpFarHeight q q.right)) = 0 := by
      have h₄ : radialXi q.α q.L (seedTrialOpFarHeight q q.right) = q.xiCut := by
        rw [seedTrialOpFarHeight, hright]
        rfl
      rw [h₄, JoinedParams.phaseAt, intervalIntegral.integral_same, mul_zero]
    rw [seedTrialOpFarPhase, h, h₃, sub_zero]
    rfl
  · rw [uIcc_of_ge hx] at ht
    have h₃ := mul_le_mul_of_nonneg_left ht.1 hε.le
    have h₄ := mul_le_mul_of_nonneg_left ht.2 hε.le
    rw [seedTrialOpFarCut_eq_one (by linarith only [h₁, h₃]) (by linarith only [h₄, hright]), one_mul]
    exact (hq t (by linarith only [h₁, h₃]) (by linarith only [h₄, hright, hK])).linearized_hasDerivAt_phase

end Phase

/-- (5.2), with (5.4): the phase and its derivatives of order at most `n` are at most `α` times a
power of `ε⁻¹` for `3/4 < κ ≤ K`. The exponent depends only on `n`.
-/
theorem exists_seedTrialOpFarPhase_jetLe (n : ℕ) : ∃ c : ℕ, ∀ (q : JoinedParams) (x : ℝ),
    SeedTrialOpFarIn (n + 1) q x → JoinedJetLe n (seedTrialOpFarPhase q) x (q.α * q.ε⁻¹ ^ c) := by
  have two (q : JoinedParams) (x : ℝ) (h : SeedTrialOpFar (n + 1) q x) : 2 ≤ q.ε⁻¹ := h.two_le_inv
  obtain ⟨c, hc⟩ := (seedTrialOpFarPoly_cut n (n + 1)).mul two (seedTrialOpFarPoly_turn n)
  refine ⟨c + 2, fun q x h => ⟨(contDiff_seedTrialOpFarPhase h.all).contDiffAt, fun i hi => ?_⟩⟩
  have hε := q.eps_pos
  have hα := q.alpha_pos.le
  have hfar := h.far
  have h₁ : 1 ≤ q.ε⁻¹ := by linarith only [hfar.two_le_inv]
  have h₀ : 0 ≤ q.ε⁻¹ := by linarith only [h₁]
  rcases i with _ | i
  · have hright : 1 + q.ε * q.right = q.K := by
      rw [JoinedParams.right, mul_div_cancel₀ _ hε.ne', add_sub_cancel]
    have hx : x ≤ q.right := by
      rw [JoinedParams.right, le_div_iff₀ hε]
      linarith only [h.upper]
    rw [iteratedDeriv_zero]
    have h₂ := intervalIntegral.norm_integral_le_of_norm_le_const (a := q.right) (b := x)
      (C := q.α * q.ε⁻¹ ^ c) (f := fun s => q.α * (seedTrialOpFarCut q s * seedTrialOpFarTurn q s))
      fun t ht => by
        rw [uIoc_of_ge hx] at ht
        have h₃ := mul_le_mul_of_nonneg_left ht.1.le hε.le
        have h₄ := mul_le_mul_of_nonneg_left ht.2 hε.le
        have h₅ := (hc q t (h.all t (by linarith only [h.lower, h₃])
          (by linarith only [h₄, hright, q.K_pos]))).le 0 (Nat.zero_le _)
        rw [iteratedDeriv_zero] at h₅
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hα]
        exact mul_le_mul_of_nonneg_left h₅ hα
    refine h₂.trans ?_
    have h₃ : |x - q.right| ≤ q.ε⁻¹ ^ 2 := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hx)]
      have h₄ : q.ε * (q.right - x) ≤ q.ε⁻¹ := by
        have := hfar.two_K_le
        have := q.K_pos
        linarith only [h.lower, hright, this, hfar.two_K_le]
      have h₅ := mul_le_mul_of_nonneg_left h₄ h₀
      rwa [inv_mul_cancel_left₀ hε.ne', ← pow_two] at h₅
    calc q.α * q.ε⁻¹ ^ c * |x - q.right| ≤ q.α * q.ε⁻¹ ^ c * q.ε⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_left h₃ (by positivity)
      _ = _ := by rw [mul_assoc, ← pow_add]
  · have h₂ := hc q x hfar
    rw [iteratedDeriv_succ', deriv_seedTrialOpFarPhase h.all]
    have h₃ : iteratedDeriv i (fun x => q.α * (seedTrialOpFarCut q x * seedTrialOpFarTurn q x)) x =
        q.α * iteratedDeriv i (fun x => seedTrialOpFarCut q x * seedTrialOpFarTurn q x) x :=
      iteratedDeriv_const_mul_field _ _
    rw [h₃, abs_mul, abs_of_nonneg hα]
    exact mul_le_mul_of_nonneg_left ((h₂.le i (by omega)).trans (pow_le_pow_right₀ h₁ (by omega))) hα

end NLW
