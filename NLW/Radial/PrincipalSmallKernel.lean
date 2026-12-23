module

public import NLW.Radial.PrincipalSmallFlow

import all NLW.Acoustic.AcousticMultiplierAveraging
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Commutators of flow averages with Lipschitz operators

Section 5.4, (5.36), and Lemma B.1(ii). For the average `Q` of width `τ` along a flow and an
operator `B` whose commutators with the flow are at most `β |t|`, the commutator `[Q, B]` costs `β
|τ|`, and `[Q, B]` composed with one derivative along the flow costs `β` times a constant of the
kernel, uniformly in `τ ≠ 0`. The same holds for `Q A` in place of `Q`, for a second factor `A` (for
example another average of the same width) with `‖A‖ ≤ 1` which commutes with the flow of `Q` and
satisfies `‖[A, B] u‖ ≤ M β |τ| ‖u‖`; the constant then depends also on `M`.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology Interval

namespace NLW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T : AcousticTranslationFlow H} (k : AcousticAverageProfile) {B : H →L[ℝ] H} {β τ : ℝ}

private theorem profile_at_left : k.toFun (-1) = 0 := by
  by_contra h
  exact (lt_irrefl (-1 : ℝ)) (k.support_subset h).1

private theorem profile_at_right : k.toFun 1 = 0 := by
  by_contra h
  exact (lt_irrefl (1 : ℝ)) (k.support_subset h).2

private theorem continuous_orbit (T : AcousticTranslationFlow H) (τ : ℝ) (u : H) :
    Continuous fun r => T.act (τ * r) u :=
  T.continuous_act.comp ((continuous_const.mul continuous_id).prodMk continuous_const)

private theorem hasDerivAt_orbit {u u' : H} (hu : HasDerivAt (fun t => T.act t u) u' 0)
    (τ r : ℝ) : HasDerivAt (fun s => T.act (τ * s) u) (τ • T.act (τ * r) u') r := by
  have hd (s : ℝ) : HasDerivAt (fun r => T.act r u) (T.act s u') s := by
    have h₀ : HasDerivAt (fun r => T.act r u) u' (s - s) := by rwa [sub_self]
    have h₁ := (T.act s).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      (h₀.comp_sub_const s s)
    refine h₁.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    change T.act r u = T.act s (T.act (r - s) u)
    rw [← T.act_add, add_sub_cancel]
  simpa only [Function.comp_def, id, mul_one] using
    (hd (τ * r)).scomp r ((hasDerivAt_id r).const_mul τ)

/-- The average commutes with every bounded operator that commutes with the flow. -/
theorem average_apply_comm [CompleteSpace H] {A : H →L[ℝ] H}
    (h : ∀ t u, T.act t (A u) = A (T.act t u)) (τ : ℝ) (u : H) :
    T.average k τ (A u) = A (T.average k τ u) := by
  have hi : IntervalIntegrable (fun r => k.toFun r • T.act (τ * r) u) volume (-1) 1 :=
    (k.contDiff.continuous.smul (continuous_orbit T τ u)).intervalIntegrable _ _
  rw [T.average_apply, T.average_apply, ← A.intervalIntegral_comp_comm hi]
  refine intervalIntegral.integral_congr fun r _ => ?_
  change k.toFun r • T.act (τ * r) (A u) = A (k.toFun r • T.act (τ * r) u)
  rw [map_smul, h]

/-- The average along a flow with an even kernel is symmetric. -/
theorem average_symm [CompleteSpace H] (T : AcousticTranslationFlow H) (τ : ℝ) (u v : H) :
    ⟪T.average k τ u, v⟫_ℝ = ⟪u, T.average k τ v⟫_ℝ := by
  have hi (w : H) (s : ℝ) : IntervalIntegrable (fun r => k.toFun r • T.act (s * r) w) volume (-1) 1 :=
    (k.contDiff.continuous.smul (continuous_orbit T s w)).intervalIntegrable _ _
  rw [real_inner_comm, T.average_apply, T.average_apply]
  change (innerSL ℝ v) _ = (innerSL ℝ u) _
  rw [← (innerSL ℝ v).intervalIntegral_comp_comm (hi u τ),
    ← (innerSL ℝ u).intervalIntegral_comp_comm (hi v τ)]
  have h := intervalIntegral.integral_comp_neg (a := -1) (b := 1)
    (fun r => (innerSL ℝ u) (k.toFun r • T.act (τ * r) v))
  rw [neg_neg] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun r _ => ?_
  change ⟪v, k.toFun r • T.act (τ * r) u⟫_ℝ = ⟪u, k.toFun (-r) • T.act (τ * -r) v⟫_ℝ
  have hT : T.act (τ * r) (T.act (τ * -r) v) = v := by
    rw [← T.act_add, ← mul_add, add_neg_cancel, mul_zero, T.act_zero]
  rw [k.even r, real_inner_smul_right, real_inner_smul_right, real_inner_comm,
    ← (T.act (τ * r)).inner_map_map u (T.act (τ * -r) v), hT]

variable [CompleteSpace H]

/-- The commutator with an average costs its width. -/
theorem norm_average_comm_le (hB : SmallLip T B β) (hβ : 0 ≤ β) (τ : ℝ) (u : H) :
    ‖T.average k τ (B u) - B (T.average k τ u)‖ ≤ β * |τ| * ‖u‖ := by
  rw [AcousticTranslationFlow.average_commutator_apply]
  refine norm_weighted_integral_le k fun r hr => (hB (τ * r) u).trans ?_
  rw [abs_mul]
  have h : |r| ≤ 1 := abs_le.2 hr
  gcongr
  exact mul_le_of_le_one_right (abs_nonneg τ) h

/-- The average of width `τ ≠ 0` absorbs one derivative along the flow at the cost `|τ|⁻¹`. -/
theorem norm_average_deriv_le (hτ : τ ≠ 0) {u u' : H}
    (hu : HasDerivAt (fun t => T.act t u) u' 0) :
    ‖T.average k τ u'‖ ≤ |τ|⁻¹ * k.radialDerivativeMass * ‖u‖ := by
  have hk := k.contDiff.continuous
  have hk' := k.contDiff.continuous_deriv (by norm_num)
  have h := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    (u := k.toFun) (v := fun r => T.act (τ * r) u) (u' := deriv k.toFun)
    (v' := fun r => τ • T.act (τ * r) u') (a := -1) (b := 1)
    hk.continuousOn (continuous_orbit T τ u).continuousOn
    (fun r _ => (k.contDiff.differentiable (by norm_num) r).hasDerivAt)
    (fun r _ => hasDerivAt_orbit hu τ r) (hk'.intervalIntegrable (-1) 1)
    ((continuous_const.smul (continuous_orbit T τ u')).intervalIntegrable (-1) 1)
  simp only [profile_at_left, profile_at_right, zero_smul, sub_self, zero_sub,
    smul_comm (k.toFun _) τ, intervalIntegral.integral_smul] at h
  have hb : ‖∫ r in (-1 : ℝ)..1, deriv k.toFun r • T.act (τ * r) u‖ ≤
      k.radialDerivativeMass * ‖u‖ := by
    unfold AcousticAverageProfile.radialDerivativeMass
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      (Eventually.of_forall fun r _ => by
        rw [norm_smul, Real.norm_eq_abs, (T.act (τ * r)).norm_map])
      ((hk'.abs.mul continuous_const).intervalIntegrable _ _)
  have hh := congrArg norm h
  rw [norm_smul, Real.norm_eq_abs, norm_neg] at hh
  rw [T.average_apply, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ (abs_pos.2 hτ), mul_comm, hh]
  exact hb

/-- Lemma B.1(ii), (B.2): the commutator of the average with an operator that is Lipschitz along the
flow, composed with a derivative along the flow, is bounded uniformly in the width `τ ≠ 0`. The
proof integrates by parts in the kernel variable, as in the paper. -/
theorem smallGain_average (hB : SmallLip T B β) (hτ : τ ≠ 0) :
    SmallGain (fun u u' => HasDerivAt (fun t => T.act t u) u' 0) (T.average k τ) B
      (k.radialCommutatorConstant * β) := by
  intro u u' hu
  obtain ⟨p, hp, hpn⟩ := hB.smallComm_zero hu
  have hk := k.contDiff.continuous
  have hk' := k.contDiff.continuous_deriv (by norm_num)
  let F : ℝ → H := fun r => T.act (τ * r) (B u) - B (T.act (τ * r) u)
  let G : ℝ → H := fun r => T.act (τ * r) (B u') - B (T.act (τ * r) u')
  let J : ℝ → H := fun r => T.act (τ * r) (p - B u')
  have hF : Continuous F :=
    (continuous_orbit T τ _).sub (B.continuous.comp (continuous_orbit T τ _))
  have hG : Continuous G :=
    (continuous_orbit T τ _).sub (B.continuous.comp (continuous_orbit T τ _))
  have hJ : Continuous J := continuous_orbit T τ _
  have hFd (r : ℝ) : HasDerivAt F (τ • (G r + J r)) r := by
    have h := (hasDerivAt_orbit hp τ r).sub
      (B.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_orbit hu τ r))
    refine h.congr_deriv ?_
    change τ • T.act (τ * r) p - B (τ • T.act (τ * r) u') =
      τ • ((T.act (τ * r) (B u') - B (T.act (τ * r) u')) + T.act (τ * r) (p - B u'))
    rw [map_sub, map_smul]
    module
  have h := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    (u := k.toFun) (v := F) (u' := deriv k.toFun) (v' := fun r => τ • (G r + J r))
    (a := -1) (b := 1) hk.continuousOn hF.continuousOn
    (fun r _ => (k.contDiff.differentiable (by norm_num) r).hasDerivAt) (fun r _ => hFd r)
    (hk'.intervalIntegrable (-1) 1)
    ((continuous_const.smul (hG.add hJ)).intervalIntegrable (-1) 1)
  have hadd : (∫ r in (-1 : ℝ)..1, k.toFun r • (G r + J r)) =
      (∫ r in (-1 : ℝ)..1, k.toFun r • G r) + ∫ r in (-1 : ℝ)..1, k.toFun r • J r := by
    simp only [smul_add]
    exact intervalIntegral.integral_add ((hk.smul hG).intervalIntegrable _ _)
      ((hk.smul hJ).intervalIntegrable _ _)
  simp only [profile_at_left, profile_at_right, zero_smul, sub_self, zero_sub,
    smul_comm (k.toFun _) τ, intervalIntegral.integral_smul, hadd] at h
  have hfirst : ‖∫ r in (-1 : ℝ)..1, deriv k.toFun r • F r‖ ≤
      (∫ r in (-1 : ℝ)..1, |deriv k.toFun r| * |r|) * (|τ| * (β * ‖u‖)) := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_
      (((hk'.abs.mul continuous_abs).mul continuous_const).intervalIntegrable _ _)
    filter_upwards with r
    intro _
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hB (τ * r) u).trans_eq ?_) (abs_nonneg _)
    rw [abs_mul]
    ring
  have hsecond : ‖∫ r in (-1 : ℝ)..1, k.toFun r • J r‖ ≤ β * ‖u‖ :=
    norm_weighted_integral_le k fun r _ => by
      rw [(T.act (τ * r)).norm_map]
      exact hpn
  have hh : |τ| * ‖(∫ r in (-1 : ℝ)..1, k.toFun r • G r) + ∫ r in (-1 : ℝ)..1, k.toFun r • J r‖ ≤
      |τ| * ((∫ r in (-1 : ℝ)..1, |deriv k.toFun r| * |r|) * (β * ‖u‖)) := by
    have h' := congrArg norm h
    rw [norm_smul, Real.norm_eq_abs, norm_neg] at h'
    rw [h']
    exact hfirst.trans_eq (by ring)
  have hh' := le_of_mul_le_mul_left hh (abs_pos.2 hτ)
  rw [AcousticTranslationFlow.average_commutator_apply]
  change ‖∫ r in (-1 : ℝ)..1, k.toFun r • G r‖ ≤ _
  calc
    _ = ‖((∫ r in (-1 : ℝ)..1, k.toFun r • G r) + ∫ r in (-1 : ℝ)..1, k.toFun r • J r) -
        ∫ r in (-1 : ℝ)..1, k.toFun r • J r‖ := by rw [add_sub_cancel_right]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hh' hsecond)
    _ = _ := by unfold AcousticAverageProfile.radialCommutatorConstant; ring

/-- Lemma B.1(ii), (B.2), for a product of averages: a second factor `A` that commutes with the flow
and whose commutator with `B` costs a multiple of the width `τ` only changes the constant. The width
pays for the derivative absorbed by the first average. -/
theorem smallGain_average_comp {A : H →L[ℝ] H} {M : ℝ} (hA : ‖A‖ ≤ 1)
    (hAT : ∀ t u, T.act t (A u) = A (T.act t u)) (hB : SmallLip T B β) (hβ : 0 ≤ β)
    (hτ : τ ≠ 0) (hAB : ∀ u, ‖A (B u) - B (A u)‖ ≤ M * β * |τ| * ‖u‖) :
    SmallGain (fun u u' => HasDerivAt (fun t => T.act t u) u' 0) ((T.average k τ).comp A) B
      ((k.radialCommutatorConstant + k.radialDerivativeMass * M + 2) * β) := by
  intro u u' hu
  have hAn (v : H) : ‖A v‖ ≤ ‖v‖ := by
    simpa only [one_mul] using A.le_of_opNorm_le hA v
  have hu₁ : HasDerivAt (fun t => T.act t (A u)) (A u') 0 := by
    simp only [hAT]
    exact A.hasFDerivAt.comp_hasDerivAt 0 hu
  obtain ⟨p, hp, hpn⟩ := hB.smallComm_zero hu
  obtain ⟨q, hq, hqn⟩ := hB.smallComm_zero hu₁
  have hp₁ : HasDerivAt (fun t => T.act t (A (B u))) (A p) 0 := by
    simp only [hAT]
    exact A.hasFDerivAt.comp_hasDerivAt 0 hp
  have hd : HasDerivAt (fun t => T.act t (A (B u) - B (A u))) (A p - q) 0 := by
    simp only [map_sub]
    exact hp₁.sub hq
  have hQ (v : H) : ‖T.average k τ v‖ ≤ ‖v‖ := T.norm_average_apply_le k τ v
  have h₁ := (norm_average_deriv_le k hτ hd).trans
    (mul_le_mul_of_nonneg_left (hAB u)
      (mul_nonneg (inv_nonneg.2 (abs_nonneg τ)) k.radialDerivativeMass_nonneg))
  have h₂ : ‖T.average k τ (A (B u') - A p)‖ ≤ β * ‖u‖ := by
    refine (hQ _).trans ?_
    rw [← map_sub]
    exact (hAn _).trans (by rwa [norm_sub_rev])
  have h₃ : ‖T.average k τ (q - B (A u'))‖ ≤ β * ‖u‖ :=
    (hQ _).trans (hqn.trans (mul_le_mul_of_nonneg_left (hAn u) hβ))
  have h₄ := (smallGain_average k hB hτ hu₁).trans
    (mul_le_mul_of_nonneg_left (hAn u)
      (mul_nonneg (zero_le_one.trans k.one_le_radialCommutatorConstant) hβ))
  have he : ((T.average k τ).comp A) (B u') - B (((T.average k τ).comp A) u') =
      T.average k τ (A p - q) + T.average k τ (A (B u') - A p) + T.average k τ (q - B (A u')) +
        (T.average k τ (B (A u')) - B (T.average k τ (A u'))) := by
    simp only [ContinuousLinearMap.comp_apply, map_sub]
    abel
  rw [he]
  calc
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄)
    _ = (|τ|⁻¹ * |τ|) * (k.radialDerivativeMass * M * β * ‖u‖) + β * ‖u‖ + β * ‖u‖ +
        k.radialCommutatorConstant * β * ‖u‖ := by ring
    _ = _ := by rw [inv_mul_cancel₀ (abs_pos.2 hτ).ne']; ring

end NLW
