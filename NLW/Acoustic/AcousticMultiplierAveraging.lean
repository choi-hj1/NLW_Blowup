module

public import NLW.Acoustic.AcousticDirectionalAverages
public import NLW.Angular.SmoothedExpansion

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Ring

/-!
# Directional averages of a bounded operator

The translation generators act on a common invariant subspace with its ambient norm.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A jointly continuous, isometric one-parameter translation action. -/
structure AcousticTranslationFlow (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Translation by the given parameter. -/
  act : ℝ → E →ₗᵢ[ℝ] E
  /-- Translation by zero is the identity. -/
  act_zero : ∀ u, act 0 u = u
  /-- Translation parameters add under composition. -/
  act_add : ∀ s t u, act (s + t) u = act s (act t u)
  /-- Strong joint continuity of translation. -/
  continuous_act : Continuous (fun a : ℝ × E ↦ act a.1 a.2)

/-- A generator acting on a common core preserved by translations. -/
structure AcousticTranslationGenerator (K : Submodule ℝ E) (T : AcousticTranslationFlow E) where
  /-- The generator on the core. -/
  deriv : Module.End ℝ K
  /-- The translated orbit stays on the core. -/
  mem : ∀ t (u : K), T.act t (u : E) ∈ K
  /-- Differentiation at zero recovers the generator. -/
  hasDerivAt_zero : ∀ u : K, HasDerivAt (fun t ↦ T.act t (u : E)) (deriv u : E) 0

namespace AcousticTranslationGenerator

variable {K : Submodule ℝ E} {T : AcousticTranslationFlow E}

/-- Differentiating the orbit at any time translates the generator at zero. -/
theorem hasDerivAt_act (G : AcousticTranslationGenerator K T) (u : K) (t : ℝ) :
    HasDerivAt (fun s ↦ T.act s (u : E)) (T.act t (G.deriv u : E)) t := by
  have h := (T.act t).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _
    (G.hasDerivAt_zero u)
  have h' : HasDerivAt (fun s ↦ T.act t (T.act s (u : E)))
      (T.act t (G.deriv u : E)) (t + -t) := by
    rw [add_neg_cancel]
    exact h
  convert h'.comp_add_const t (-t) using 1
  ext s
  rw [← T.act_add]
  rw [add_comm t, add_assoc, neg_add_cancel, add_zero]

/-- The generator commutes with its own translations on the core. -/
theorem deriv_act (G : AcousticTranslationGenerator K T) (u : K) (t : ℝ) :
    (G.deriv ⟨_, G.mem t u⟩ : E) = T.act t (G.deriv u : E) := by
  apply (G.hasDerivAt_zero ⟨_, G.mem t u⟩).unique
  have h : HasDerivAt (fun s ↦ T.act s (u : E)) (T.act t (G.deriv u : E)) (0 + t) := by
    rw [zero_add]
    exact G.hasDerivAt_act u t
  simpa only [T.act_add] using h.comp_add_const 0 t

end AcousticTranslationGenerator

namespace AcousticAverageProfile

private theorem at_left (k : AcousticAverageProfile) : k.toFun (-1) = 0 := by
  by_contra h
  exact (lt_irrefl (-1 : ℝ)) (k.support_subset h).1

private theorem at_right (k : AcousticAverageProfile) : k.toFun 1 = 0 := by
  by_contra h
  exact (lt_irrefl (1 : ℝ)) (k.support_subset h).2

private theorem interval_mass (k : AcousticAverageProfile) : ∫ r in (-1 : ℝ)..1, k.toFun r = 1 := by
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
  have he : (∫ r in (univ : Set ℝ), k.toFun r) = ∫ r in Icc (-1) 1, k.toFun r := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _) ?_
    intro x hx
    by_contra h
    exact hx.2 (Ioo_subset_Icc_self (k.support_subset h))
  rw [← he, setIntegral_univ, k.integral_eq_one]

/-- The radial integration by parts costs one kernel mass and one weighted derivative mass. -/
noncomputable def radialCommutatorConstant (k : AcousticAverageProfile) : ℝ :=
  1 + ∫ r in (-1 : ℝ)..1, |deriv k.toFun r| * |r|

/-- The derivative mass of the rescaled radial profile. -/
noncomputable def radialDerivativeMass (k : AcousticAverageProfile) : ℝ :=
  ∫ r in (-1 : ℝ)..1, |deriv k.toFun r|

/-- The derivative mass is nonnegative. -/
theorem radialDerivativeMass_nonneg (k : AcousticAverageProfile) : 0 ≤ k.radialDerivativeMass :=
  intervalIntegral.integral_nonneg (by norm_num) (fun r _ ↦ abs_nonneg _)

/-- The weighted derivative mass is nonnegative. -/
theorem one_le_radialCommutatorConstant (k : AcousticAverageProfile) :
    1 ≤ k.radialCommutatorConstant := by
  unfold radialCommutatorConstant
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg (by norm_num)
    (fun r _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)))

end AcousticAverageProfile

private theorem hasDerivAt_act_apply {T : AcousticTranslationFlow E} {f : ℝ → E} {b c : E}
    {t : ℝ} (hf : HasDerivAt f b t)
    (hT : HasDerivAt (fun s ↦ T.act s (f t)) c t) :
    HasDerivAt (fun s ↦ T.act s (f s)) (T.act t b + c) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have ht : Tendsto (fun s : ℝ ↦ s) (𝓝[≠] t) (𝓝 t) := nhdsWithin_le_nhds
  have h := ((T.continuous_act.tendsto (t, b)).comp
    (ht.prodMk_nhds hf.tendsto_slope)).add hT.tendsto_slope
  convert h using 1
  ext s
  simp only [slope, vsub_eq_sub, Function.comp_apply, map_sub, map_smul]
  rw [← smul_add]
  abel_nf

variable [CompleteSpace E]

omit [CompleteSpace E] in
private theorem norm_weighted_integral_le (k : AcousticAverageProfile) {f : ℝ → E} {B : ℝ}
    (h : ∀ r ∈ Icc (-1 : ℝ) 1, ‖f r‖ ≤ B) :
    ‖∫ r in (-1 : ℝ)..1, k.toFun r • f r‖ ≤ B := by
  have hi : IntervalIntegrable (fun r ↦ k.toFun r * B) volume (-1) 1 :=
    (k.contDiff.continuous.mul continuous_const).intervalIntegrable _ _
  calc
    _ ≤ ∫ r in (-1 : ℝ)..1, k.toFun r * B :=
      intervalIntegral.norm_integral_le_of_norm_le (by norm_num) (by
        filter_upwards with r
        intro hr
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (k.nonneg _)]
        exact mul_le_mul_of_nonneg_left (h r (Ioc_subset_Icc_self hr)) (k.nonneg _)) hi
    _ = B := by rw [intervalIntegral.integral_mul_const, k.interval_mass, one_mul]

namespace AcousticTranslationFlow

/-- The Bochner average of a one-parameter translation in rescaled kernel coordinates. -/
@[expose] noncomputable def average (T : AcousticTranslationFlow E) (k : AcousticAverageProfile) (a : ℝ) :
    E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∫ r in (-1 : ℝ)..1, k.toFun r • T.act (a * r) u
      map_add' := fun u v ↦ by
        simp only [map_add, smul_add]
        have hi (w : E) : IntervalIntegrable (fun r ↦ k.toFun r • T.act (a * r) w)
            volume (-1) 1 :=
          (k.contDiff.continuous.smul (T.continuous_act.comp
            ((continuous_const.mul continuous_id).prodMk continuous_const))).intervalIntegrable _ _
        exact intervalIntegral.integral_add (hi u) (hi v)
      map_smul' := fun c u ↦ by
        simp only [map_smul, RingHom.id_apply, smul_comm (k.toFun _) c]
        exact intervalIntegral.integral_smul c _ }
    1 (fun u ↦ by
      rw [one_mul]
      exact norm_weighted_integral_le k (fun r _ ↦ ((T.act (a * r)).norm_map u).le))

omit [CompleteSpace E] in
/-- Evaluate the flow average as an interval integral. -/
theorem average_apply (T : AcousticTranslationFlow E) (k : AcousticAverageProfile) (a : ℝ)
    (u : E) : T.average k a u = ∫ r in (-1 : ℝ)..1, k.toFun r • T.act (a * r) u := rfl

omit [CompleteSpace E] in
/-- The flow average is contractive. -/
theorem norm_average_apply_le (T : AcousticTranslationFlow E) (k : AcousticAverageProfile)
    (a : ℝ) (u : E) : ‖T.average k a u‖ ≤ ‖u‖ := by
  rw [average_apply]
  exact norm_weighted_integral_le k (fun r _ ↦ ((T.act (a * r)).norm_map u).le)

private theorem average_commutator_apply (T : AcousticTranslationFlow E) (k : AcousticAverageProfile)
    (a : ℝ) (S : E →L[ℝ] E) (u : E) :
    T.average k a (S u) - S (T.average k a u) =
      ∫ r in (-1 : ℝ)..1, k.toFun r • (T.act (a * r) (S u) - S (T.act (a * r) u)) := by
  simp only [average_apply, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hc (w : E) : Continuous (fun r ↦ k.toFun r • T.act (a * r) w) :=
    k.contDiff.continuous.smul (T.continuous_act.comp
      ((continuous_const.mul continuous_id).prodMk continuous_const))
  have hi (w : E) : IntegrableOn (fun r ↦ k.toFun r • T.act (a * r) w) (Ioc (-1) 1) :=
    (hc w).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← S.integral_comp_comm (hi u), ← integral_sub (hi (S u)) (S.integrable_comp (hi u))]
  simp only [smul_sub, map_smul]

end AcousticTranslationFlow

section Generator

variable {K : Submodule ℝ E} {T : AcousticTranslationFlow E}
    (G : AcousticTranslationGenerator K T) (S : E →L[ℝ] E)
    (hS : ∀ u : K, S u ∈ K)

omit [CompleteSpace E] in
private theorem hasDerivAt_conjugate (u : K) (t : ℝ) :
    HasDerivAt (fun s ↦ T.act s (S (T.act (-s) (u : E))))
      (T.act t ((G.deriv ⟨S (T.act (-t) (u : E)), hS ⟨_, G.mem (-t) u⟩⟩ : E) -
        S (G.deriv ⟨_, G.mem (-t) u⟩))) t := by
  let ut : K := ⟨_, G.mem (-t) u⟩
  have hn := (G.hasDerivAt_act u (-t)).scomp t (hasDerivAt_neg t)
  have hf := S.hasFDerivAt.comp_hasDerivAt t hn
  have hg := G.hasDerivAt_act ⟨S ut, hS ut⟩ t
  rw [G.deriv_act u (-t)]
  simpa only [ut, Function.comp_def, neg_smul, one_smul, map_neg, map_add, add_comm,
    sub_eq_add_neg] using (hasDerivAt_act_apply hf hg)

omit [CompleteSpace E] in
/-- A bounded generator commutator gives a linear modulus for conjugation by translation. -/
theorem norm_acoustic_conjugation_sub_le {L : ℝ}
    (hL : ∀ u : K, ‖(G.deriv ⟨S u, hS u⟩ : E) - S (G.deriv u)‖ ≤ L * ‖u‖)
    (u : K) (t : ℝ) :
    ‖T.act t (S (T.act (-t) (u : E))) - S u‖ ≤ L * |t| * ‖u‖ := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun s ↦ T.act s (S (T.act (-s) (u : E)))) (s := univ) (C := L * ‖u‖)
    (fun s _ ↦ (hasDerivAt_conjugate G S hS u s).differentiableAt)
    (fun s _ ↦ by
      rw [(hasDerivAt_conjugate G S hS u s).deriv, (T.act s).norm_map]
      have h := hL ⟨_, G.mem (-s) u⟩
      change _ ≤ L * ‖T.act (-s) (u : E)‖ at h
      rwa [(T.act (-s)).norm_map] at h)
    (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ 0) (mem_univ t)
  simpa only [neg_zero, T.act_zero, sub_zero, Real.norm_eq_abs, mul_right_comm L] using h

omit [CompleteSpace E] in
private theorem norm_translation_commutator_le {L : ℝ}
    (hL : ∀ u : K, ‖(G.deriv ⟨S u, hS u⟩ : E) - S (G.deriv u)‖ ≤ L * ‖u‖)
    (u : K) (t : ℝ) :
    ‖T.act t (S u) - S (T.act t (u : E))‖ ≤ L * |t| * ‖u‖ := by
  have h := norm_acoustic_conjugation_sub_le G S hS hL ⟨_, G.mem t u⟩ t
  change _ ≤ L * |t| * ‖T.act t (u : E)‖ at h
  change _ ≤ L * |t| * ‖(u : E)‖
  simpa only [← T.act_add, neg_add_cancel, T.act_zero, (T.act t).norm_map] using h

/-- Angular averaging gains one factor of the averaging width in a bounded commutator. -/
theorem norm_acoustic_average_commutator_le {L : ℝ} (hL₀ : 0 ≤ L)
    (hL : ∀ u : K, ‖(G.deriv ⟨S u, hS u⟩ : E) - S (G.deriv u)‖ ≤ L * ‖u‖)
    (hK : Dense (K : Set E)) (k : AcousticAverageProfile) (a : ℝ) (u : E) :
    ‖T.average k a (S u) - S (T.average k a u)‖ ≤ (L * |a|) * ‖u‖ := by
  have hc : IsClosed {u : E | ‖T.average k a (S u) - S (T.average k a u)‖ ≤
      (L * |a|) * ‖u‖} := isClosed_le (by fun_prop) (by fun_prop)
  apply hc.closure_subset_iff.mpr _ (hK u)
  intro z hz
  change ‖T.average k a (S z) - S (T.average k a z)‖ ≤ (L * |a|) * ‖z‖
  rw [T.average_commutator_apply]
  apply norm_weighted_integral_le k
  intro r hr
  refine (norm_translation_commutator_le G S hS hL ⟨z, hz⟩ (a * r)).trans ?_
  rw [abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (mul_nonneg hL₀ (abs_nonneg a)) (abs_le.mpr hr)) (norm_nonneg z)

/-- The radial average absorbs a radial derivative at cost inversely proportional to its width. -/
theorem norm_acoustic_radial_average_deriv_le (k : AcousticAverageProfile)
    {a : ℝ} (ha : 0 < a) (u : K) :
    ‖T.average k a (G.deriv u : E)‖ ≤
      (a⁻¹ * k.radialDerivativeMass) * ‖u‖ := by
  let V (r : ℝ) := T.act (a * r) (u : E)
  have hV (r : ℝ) : HasDerivAt V (a • T.act (a * r) (G.deriv u : E)) r := by
    simpa only [V, Function.comp_def, mul_one] using
      (G.hasDerivAt_act u (a * r)).scomp r ((hasDerivAt_id r).const_mul a)
  have hk := k.contDiff.continuous
  have hk' := k.contDiff.continuous_deriv (by norm_num)
  have hkd (r : ℝ) : HasDerivAt k.toFun (deriv k.toFun r) r :=
    (k.contDiff.differentiable (by norm_num) r).hasDerivAt
  have hv : Continuous V := T.continuous_act.comp
    ((continuous_const.mul continuous_id).prodMk continuous_const)
  have hv' : Continuous (fun r ↦ a • T.act (a * r) (G.deriv u : E)) :=
    continuous_const.smul (T.continuous_act.comp
      ((continuous_const.mul continuous_id).prodMk continuous_const))
  have h := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    hk.continuousOn hv.continuousOn (fun r _ ↦ hkd r) (fun r _ ↦ hV r)
    (hk'.intervalIntegrable (-1) 1) (hv'.intervalIntegrable (-1) 1)
  simp only [k.at_left, k.at_right, zero_smul, sub_self, zero_sub] at h
  have he (r : ℝ) : k.toFun r • (a • T.act (a * r) (G.deriv u : E)) =
      a • (k.toFun r • T.act (a * r) (G.deriv u : E)) := smul_comm _ _ _
  simp_rw [he, intervalIntegral.integral_smul, ← T.average_apply] at h
  have hb : ‖∫ r in (-1 : ℝ)..1, deriv k.toFun r • V r‖ ≤ k.radialDerivativeMass * ‖u‖ := by
    unfold AcousticAverageProfile.radialDerivativeMass
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      (Eventually.of_forall fun r _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, show ‖V r‖ = ‖u‖ from (T.act (a * r)).norm_map _])
      ((hk'.abs.mul continuous_const).intervalIntegrable _ _)
  have hh := congrArg norm h
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, norm_neg] at hh
  calc
    _ = a⁻¹ * (a * ‖T.average k a (G.deriv u : E)‖) := by rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    _ ≤ _ := by rw [hh, mul_assoc]; exact mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr ha.le)

/-- Radial integration by parts moves the core derivative onto the kernel and
the conjugated multiplier. The estimate is independent of the radial width. -/
theorem norm_acoustic_radial_average_commutator_deriv_le {L : ℝ}
    (hL : ∀ u : K, ‖(G.deriv ⟨S u, hS u⟩ : E) - S (G.deriv u)‖ ≤ L * ‖u‖)
    (k : AcousticAverageProfile) {a : ℝ} (ha : 0 < a) (u : K) :
    ‖T.average k a (S (G.deriv u)) - S (T.average k a (G.deriv u : E))‖ ≤
      (k.radialCommutatorConstant * L) * ‖u‖ := by
  let F (r : ℝ) := T.act (a * r) (S u) - S (T.act (a * r) (u : E))
  let H (r : ℝ) := T.act (a * r) (S (G.deriv u)) - S (T.act (a * r) (G.deriv u : E))
  let J (r : ℝ) := T.act (a * r) ((G.deriv ⟨S u, hS u⟩ : E) - S (G.deriv u))
  have hc (z : E) : Continuous (fun r ↦ T.act (a * r) z) :=
    T.continuous_act.comp ((continuous_const.mul continuous_id).prodMk continuous_const)
  have hF : Continuous F := (hc _).sub (S.continuous.comp (hc _))
  have hH : Continuous H := (hc _).sub (S.continuous.comp (hc _))
  have hJ : Continuous J := hc _
  have hD (z : K) (r : ℝ) :
      HasDerivAt (fun s ↦ T.act (a * s) (z : E)) (a • T.act (a * r) (G.deriv z : E)) r := by
    simpa only [Function.comp_def, mul_one] using
      (G.hasDerivAt_act z (a * r)).scomp r ((hasDerivAt_id r).const_mul a)
  have hFd (r : ℝ) : HasDerivAt F (a • (H r + J r)) r := by
    have hd : HasDerivAt F
        (a • T.act (a * r) (G.deriv ⟨S u, hS u⟩ : E) -
          S (a • T.act (a * r) (G.deriv u : E))) r :=
      (hD ⟨S u, hS u⟩ r).sub (S.hasFDerivAt.comp_hasDerivAt r (hD u r))
    convert hd using 1
    simp only [H, J, map_sub, map_smul, smul_add, smul_sub]
    abel_nf
  have hk := k.contDiff.continuous
  have hk' := k.contDiff.continuous_deriv (by norm_num)
  have hkd (r : ℝ) : HasDerivAt k.toFun (deriv k.toFun r) r :=
    (k.contDiff.differentiable (by norm_num) r).hasDerivAt
  have hibp := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    hk.continuousOn hF.continuousOn (fun r _ ↦ hkd r) (fun r _ ↦ hFd r)
    (hk'.intervalIntegrable (-1) 1)
    ((continuous_const.smul (hH.add hJ)).intervalIntegrable (-1) 1)
  have hsplit (r : ℝ) : k.toFun r • (a • (H r + J r)) =
      a • (k.toFun r • H r + k.toFun r • J r) := by rw [smul_comm, smul_add]
  simp only [k.at_left, k.at_right, zero_smul, sub_self, zero_sub, hsplit] at hibp
  have hadd : (∫ r in (-1 : ℝ)..1, k.toFun r • H r + k.toFun r • J r) =
      (∫ r in (-1 : ℝ)..1, k.toFun r • H r) + (∫ r in (-1 : ℝ)..1, k.toFun r • J r) :=
    intervalIntegral.integral_add ((hk.smul hH).intervalIntegrable _ _)
      ((hk.smul hJ).intervalIntegrable _ _)
  rw [intervalIntegral.integral_smul, hadd, smul_add] at hibp
  have hleft : a • (∫ r in (-1 : ℝ)..1, k.toFun r • H r) =
      -(∫ r in (-1 : ℝ)..1, deriv k.toFun r • F r) -
        a • ∫ r in (-1 : ℝ)..1, k.toFun r • J r := eq_sub_of_add_eq hibp
  have hfirst :
      ‖∫ r in (-1 : ℝ)..1, deriv k.toFun r • F r‖ ≤
        (∫ r in (-1 : ℝ)..1, |deriv k.toFun r| * |r|) * (a * (L * ‖u‖)) := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_
      (((hk'.abs.mul continuous_abs).mul continuous_const).intervalIntegrable _ _)
    filter_upwards with r
    intro _
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have h := norm_translation_commutator_le G S hS hL u (a * r)
    rw [abs_mul, abs_of_pos ha] at h
    exact h.trans_eq (by ring)
  have hsecond : ‖∫ r in (-1 : ℝ)..1, k.toFun r • J r‖ ≤ L * ‖u‖ :=
    norm_weighted_integral_le k (fun r _ ↦ by
      rw [show ‖J r‖ = ‖(G.deriv ⟨S u, hS u⟩ : E) - S (G.deriv u)‖ from
        (T.act (a * r)).norm_map _]
      exact hL u)
  rw [T.average_commutator_apply]
  change ‖∫ r in (-1 : ℝ)..1, k.toFun r • H r‖ ≤ _
  apply le_of_mul_le_mul_left _ ha
  have hnorm : ‖a • (∫ r in (-1 : ℝ)..1, k.toFun r • H r)‖ =
      a * ‖∫ r in (-1 : ℝ)..1, k.toFun r • H r‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  rw [← hnorm, hleft]
  calc
    _ ≤ ‖∫ r in (-1 : ℝ)..1, deriv k.toFun r • F r‖ +
        a * ‖∫ r in (-1 : ℝ)..1, k.toFun r • J r‖ := by
      simpa only [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ha] using
        (norm_sub_le (-(∫ r in (-1 : ℝ)..1, deriv k.toFun r • F r))
          (a • ∫ r in (-1 : ℝ)..1, k.toFun r • J r))
    _ ≤ _ := add_le_add hfirst (mul_le_mul_of_nonneg_left hsecond ha.le)
    _ = _ := by unfold AcousticAverageProfile.radialCommutatorConstant; ring

end Generator


/-- The anisotropic product applies the radial average before the two angular averages. -/
noncomputable def acousticOperatorAverage (k : AcousticAverageProfile)
    (X Y Z : AcousticTranslationFlow E) (τ η : ℝ) : E →L[ℝ] E :=
  (Y.average k τ).comp ((Z.average k (τ * η)).comp (X.average k τ))

/-- The product average has a derivative-weighted commutator bound uniform for
transverse relative widths at most one. Only the three generator bounds enter. -/
theorem norm_acoustic_operator_average_commutator_deriv_le
    {K : Submodule ℝ E} (hK : Dense (K : Set E))
    {X Y Z : AcousticTranslationFlow E} (DX : AcousticTranslationGenerator K X)
    (DY : AcousticTranslationGenerator K Y) (DZ : AcousticTranslationGenerator K Z)
    (S : E →L[ℝ] E) (hS : ∀ u : K, S u ∈ K)
    {Lx Ly Lz : ℝ} (hy : 0 ≤ Ly) (hz : 0 ≤ Lz)
    (hX : ∀ u : K, ‖(DX.deriv ⟨S u, hS u⟩ : E) - S (DX.deriv u)‖ ≤ Lx * ‖u‖)
    (hY : ∀ u : K, ‖(DY.deriv ⟨S u, hS u⟩ : E) - S (DY.deriv u)‖ ≤ Ly * ‖u‖)
    (hZ : ∀ u : K, ‖(DZ.deriv ⟨S u, hS u⟩ : E) - S (DZ.deriv u)‖ ≤ Lz * ‖u‖)
    (k : AcousticAverageProfile) {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η) (hη₁ : η ≤ 1)
    (u : K) :
    ‖acousticOperatorAverage k X Y Z τ η (S (DX.deriv u)) -
      S (acousticOperatorAverage k X Y Z τ η (DX.deriv u : E))‖ ≤
      (k.radialCommutatorConstant * Lx + k.radialDerivativeMass * (Ly + Lz)) * ‖u‖ := by
  let R := X.average k τ
  let A := Y.average k τ
  let B := Z.average k (τ * η)
  let d : E := DX.deriv u
  let q : E := R d
  have hR := norm_acoustic_radial_average_commutator_deriv_le DX S hS hX k hτ u
  have hq := norm_acoustic_radial_average_deriv_le DX k hτ u
  have hA := norm_acoustic_average_commutator_le DY S hS hy hY hK k τ (B q)
  have hB := norm_acoustic_average_commutator_le DZ S hS hz hZ hK k (τ * η) q
  have hAn : ∀ z : E, ‖A z‖ ≤ ‖z‖ := Y.norm_average_apply_le k τ
  have hBn : ∀ z : E, ‖B z‖ ≤ ‖z‖ := Z.norm_average_apply_le k (τ * η)
  have hA' : ‖A (S (B q)) - S (A (B q))‖ ≤ (Ly * τ) * ‖q‖ := by
    rw [abs_of_pos hτ] at hA
    exact hA.trans (mul_le_mul_of_nonneg_left (hBn q) (mul_nonneg hy hτ.le))
  have hB' : ‖B (S q) - S (B q)‖ ≤ (Lz * τ) * ‖q‖ := by
    rw [abs_of_pos (mul_pos hτ hη), ← mul_assoc] at hB
    exact hB.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (mul_nonneg hz hτ.le) hη₁) (norm_nonneg _))
  change ‖A (B (R (S d))) - S (A (B q))‖ ≤ _
  have he : A (B (R (S d))) - S (A (B q)) =
      A (B (R (S d) - S q)) + A (B (S q) - S (B q)) +
        (A (S (B q)) - S (A (B q))) := by simp only [map_sub]; abel_nf
  rw [he]
  calc
    _ ≤ (k.radialCommutatorConstant * Lx) * ‖u‖ + (Lz * τ) * ‖q‖ + (Ly * τ) * ‖q‖ := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) hA')
      exact add_le_add ((hAn _).trans ((hBn _).trans hR)) ((hAn _).trans hB')
    _ ≤ (k.radialCommutatorConstant * Lx) * ‖u‖ +
        (Lz * τ) * ((τ⁻¹ * k.radialDerivativeMass) * ‖u‖) +
        (Ly * τ) * ((τ⁻¹ * k.radialDerivativeMass) * ‖u‖) :=
      add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hq (mul_nonneg hz hτ.le)) _)
        (mul_le_mul_of_nonneg_left hq (mul_nonneg hy hτ.le))
    _ = _ := by
      have hcancel (l : ℝ) : (l * τ) * ((τ⁻¹ * k.radialDerivativeMass) * ‖u‖) =
          l * k.radialDerivativeMass * ‖u‖ := by
        calc
          _ = (τ * τ⁻¹) * (l * k.radialDerivativeMass * ‖u‖) := by ring
          _ = _ := by rw [mul_inv_cancel₀ hτ.ne', one_mul]
      rw [hcancel Lz, hcancel Ly]
      ring

/-- A strongly continuous isometric action of the radial line and the angular torus. -/
structure AcousticCylinderTranslations (p : ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Translation by a cylinder displacement. -/
  act : AcousticCylinder p → E →ₗᵢ[ℝ] E
  /-- Translation by zero is the identity. -/
  act_zero : ∀ u, act 0 u = u
  /-- Translation by a sum composes the two translations. -/
  act_add : ∀ z w u, act (z + w) u = act z (act w u)
  /-- The cylinder action is jointly continuous. -/
  continuous_act : Continuous (fun a : AcousticCylinder p × E ↦ act a.1 a.2)

namespace AcousticCylinderTranslations

variable {p : ℝ} (T : AcousticCylinderTranslations p E)

/-- Restrict cylinder translations to radial displacements. -/
@[expose] def radial : AcousticTranslationFlow E where
  act t := T.act (t, 0)
  act_zero := T.act_zero
  act_add s t u := by simpa only [Prod.add_def, zero_add] using T.act_add (s, 0) (t, 0) u
  continuous_act := T.continuous_act.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)

/-- Restrict cylinder translations to the angular direction given before periodization. -/
@[expose] noncomputable def angular (v : ℝ × ℝ) : AcousticTranslationFlow E where
  act t := T.act (0, acousticAngleStep p v t)
  act_zero := by
    have hzero : (0, acousticAngleStep p v 0) = (0 : AcousticCylinder p) := by
      change (0, acousticAngleStep p v 0) = (0, (0, 0))
      simp [acousticAngleStep]
    rw [hzero]
    exact T.act_zero
  act_add s t u := by
    simpa [acousticAngleStep, Prod.add_def, add_mul] using
      T.act_add (0, acousticAngleStep p v s) (0, acousticAngleStep p v t) u
  continuous_act := by
    have h : Continuous (acousticAngleStep p v) :=
      ((AddCircle.continuous_mk' p).comp (continuous_id.mul continuous_const)).prodMk
        ((AddCircle.continuous_mk' p).comp (continuous_id.mul continuous_const))
    exact T.continuous_act.comp ((continuous_const.prodMk (h.comp continuous_fst)).prodMk continuous_snd)

/-- On a scalar probe of any cylinder orbit, the Bochner product is exactly the
periodized directional average, using the radial and angular decomposition. -/
theorem acoustic_operator_average_eq_directional_average
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (τ η : ℝ)
    (ℓ : E →L[ℝ] ℝ) (u : E) (z : AcousticCylinder p) :
    ℓ (T.act z (acousticOperatorAverage k T.radial (T.angular v) (T.angular w) τ η u)) =
      acousticDirectionalAverage k v w τ η (fun y ↦ ℓ (T.act y u)) z := by
  have hcont : Continuous (fun y ↦ ℓ (T.act y u)) :=
    ℓ.continuous.comp (T.continuous_act.comp (continuous_id.prodMk continuous_const))
  rw [acoustic_directional_average_eq_radial_angular k v w τ η hcont]
  let m := (volume : Measure ℝ).restrict (Icc (-1) 1)
  let f (r : ℝ) (st : ℝ × ℝ) :=
    (k.toFun st.1 * k.toFun st.2) *
      ℓ (T.act (z.1 + τ * r, z.2 + (acousticAngleStep p v (τ * st.1) +
        acousticAngleStep p w (τ * η * st.2))) u)
  have hflow (F : AcousticTranslationFlow E) (a : ℝ) (U : E) :
      Integrable (fun r ↦ k.toFun r • F.act (a * r) U) m :=
    (k.contDiff.continuous.smul (F.continuous_act.comp
      ((continuous_const.mul continuous_id).prodMk continuous_const))).integrableOn_Icc
  have havg (F : AcousticTranslationFlow E) (a : ℝ) (U : E) :
      F.average k a U = ∫ r, k.toFun r • F.act (a * r) U ∂m := by
    rw [F.average_apply, intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]
  have hprobe (F : AcousticTranslationFlow E) (a : ℝ) (U : E) (L : E →L[ℝ] ℝ) :
      L (F.average k a U) = ∫ r, k.toFun r * L (F.act (a * r) U) ∂m := by
    rw [havg, ← L.integral_comp_comm (hflow F a U)]
    simp only [map_smul, smul_eq_mul]
  have hθ (v : ℝ × ℝ) : Continuous (acousticAngleStep p v) :=
    ((AddCircle.continuous_mk' p).comp (continuous_id.mul continuous_const)).prodMk
      ((AddCircle.continuous_mk' p).comp (continuous_id.mul continuous_const))
  have hf : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ k.toFun q.1 * f q.1 q.2) := by
    unfold f
    have hk := k.contDiff.continuous
    have ha := T.continuous_act
    fun_prop
  have hfi : Integrable (fun q : ℝ × (ℝ × ℝ) ↦ k.toFun q.1 * f q.1 q.2)
      (m.prod (m.prod m)) := by
    dsimp [m]
    rw [Measure.prod_restrict, Measure.prod_restrict]
    exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  change _ = ∫ r, k.toFun r * (∫ st, f r st ∂m.prod m) ∂m
  calc
    _ = ∫ s, k.toFun s * (∫ t, k.toFun t * (∫ r, k.toFun r * ℓ
          (T.act z (T.act (0, acousticAngleStep p v (τ * s))
            (T.act (0, acousticAngleStep p w (τ * η * t)) (T.act (τ * r, 0) u)))) ∂m) ∂m) ∂m := by
      change ((ℓ.comp (T.act z).toContinuousLinearMap)
        ((T.angular v).average k τ ((T.angular w).average k (τ * η) (T.radial.average k τ u)))) = _
      rw [hprobe]
      congr 1
      funext s
      congr 1
      change ((ℓ.comp (T.act z).toContinuousLinearMap).comp
        ((T.angular v).act (τ * s)).toContinuousLinearMap)
          ((T.angular w).average k (τ * η) (T.radial.average k τ u)) = _
      rw [hprobe]
      congr 1
      funext t
      congr 1
      change (((ℓ.comp (T.act z).toContinuousLinearMap).comp
          ((T.angular v).act (τ * s)).toContinuousLinearMap).comp
          ((T.angular w).act (τ * η * t)).toContinuousLinearMap) (T.radial.average k τ u) = _
      exact hprobe _ _ _ _
    _ = ∫ s, ∫ t, ∫ r, k.toFun r * f r (s, t) ∂m ∂m ∂m := by
      simp_rw [← integral_const_mul]
      congr 1
      funext s
      congr 1
      funext t
      congr 1
      funext r
      simp only [f, ← T.act_add, Prod.add_def, add_zero, zero_add]
      ring
    _ = ∫ st, ∫ r, k.toFun r * f r st ∂m ∂m.prod m := by
      exact (integral_prod _ hfi.swap.integral_prod_left).symm
    _ = _ := by
      rw [← integral_prod_symm _ hfi, integral_prod _ hfi]
      simp_rw [integral_const_mul]


/-- The derivative-weighted commutator on the smooth core, in the form required
by `norm_endCommutator_smoothed_mul_apply_le`. -/
theorem norm_endCommutator_acoustic_operator_average_mul_apply_le
    {K : Submodule ℝ E} (hK : Dense (K : Set E)) (v w : ℝ × ℝ)
    (DX : AcousticTranslationGenerator K T.radial)
    (DY : AcousticTranslationGenerator K (T.angular v))
    (DZ : AcousticTranslationGenerator K (T.angular w))
    (S : E →L[ℝ] E) (hS : ∀ u : K, S u ∈ K)
    {Lx Ly Lz : ℝ} (hy : 0 ≤ Ly) (hz : 0 ≤ Lz)
    (hX : ∀ u : K, ‖endCommutator DX.deriv (S.toLinearMap.restrict
      (fun z hz' ↦ hS ⟨z, hz'⟩)) u‖ ≤ Lx * ‖u‖)
    (hY : ∀ u : K, ‖endCommutator DY.deriv (S.toLinearMap.restrict
      (fun z hz' ↦ hS ⟨z, hz'⟩)) u‖ ≤ Ly * ‖u‖)
    (hZ : ∀ u : K, ‖endCommutator DZ.deriv (S.toLinearMap.restrict
      (fun z hz' ↦ hS ⟨z, hz'⟩)) u‖ ≤ Lz * ‖u‖)
    (k : AcousticAverageProfile) {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hQ : ∀ u : K, acousticOperatorAverage k T.radial (T.angular v) (T.angular w) τ η u ∈ K)
    (u : K) :
    ‖(endCommutator ((acousticOperatorAverage k T.radial (T.angular v) (T.angular w) τ η).toLinearMap.restrict
      (fun z hz' ↦ hQ ⟨z, hz'⟩))
      (S.toLinearMap.restrict (fun z hz' ↦ hS ⟨z, hz'⟩)) * DX.deriv) u‖ ≤
      (k.radialCommutatorConstant * Lx + k.radialDerivativeMass * (Ly + Lz)) * ‖u‖ := by
  change ‖endCommutator _ _ (DX.deriv u)‖ ≤ _
  simp only [endCommutator_apply] at hX hY hZ ⊢
  exact norm_acoustic_operator_average_commutator_deriv_le hK DX DY DZ S hS hy hz
    hX hY hZ k hτ hη hη₁ u

end AcousticCylinderTranslations

end NLW
