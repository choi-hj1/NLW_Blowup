module

public import NLW.Oscillator.TrialProjection
public import NLW.Oscillator.NeutralBounds

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! # Finite jets of the normalized periodic trial corrector -/

public section

open MeasureTheory Set
open scoped ContDiff

namespace NLW

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
variable {p : ℕ} {P v : ℝ → ℝ} {T : ℝ}

private theorem contDiff_oscillator_pair (n : ℕ)
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t) :
    ContDiff ℝ n P ∧ ContDiff ℝ n v := by
  induction n with
  | zero =>
    exact ⟨contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt),
      contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt)⟩
  | succ n ih =>
    have hPd : deriv P = v := funext fun t => (hP t).deriv
    have hvd : deriv v = fun t => -(P t ^ p) := funext fun t => (hv t).deriv
    push_cast
    exact ⟨contDiff_succ_iff_deriv.mpr ⟨fun t => (hP t).differentiableAt, by simp, hPd ▸ ih.2⟩,
      contDiff_succ_iff_deriv.mpr ⟨fun t => (hv t).differentiableAt, by simp,
        hvd ▸ (ih.1.pow p).neg⟩⟩

private noncomputable def trialCoefficientJet (v : ℝ → ℝ) (T : ℝ) (J : ℝ → G) : G :=
  (-(∫ t in 0..T, v t ^ 2)⁻¹) • ∫ t in 0..T, v t • J t

private theorem contDiff_trial_coefficient {n : ℕ} {S : E → ℝ → ℝ}
    (hv : ContDiff ℝ n v) (hS : ContDiff ℝ n (Function.uncurry S)) :
    ContDiff ℝ n (fun x => oscillatorTrialCoefficient v (S x) T) := by
  have h := contDiff_neutral_intervalIntegral
    (F := fun x t => v t * S x t) ((hv.comp contDiff_snd).mul hS)
  have hi : ContDiff ℝ n (fun x => ∫ t in 0..T, v t * S x t) := h.comp ((contDiff_id : ContDiff ℝ (n : ℕ∞) (id : E → E)).prodMk
    (contDiff_const (c := T)))
  simpa only [oscillatorTrialCoefficient, div_eq_mul_inv, smul_eq_mul, mul_comm (v _),
    mul_comm (Inv.inv _)] using hi.neg.const_smul (∫ t in 0..T, v t ^ 2)⁻¹

private theorem iteratedFDeriv_trial_coefficient {k : ℕ} {S : E → ℝ → ℝ}
    (hv : ContDiff ℝ k v) (hS : ContDiff ℝ k (Function.uncurry S)) (x : E) :
    iteratedFDeriv ℝ k (fun y => oscillatorTrialCoefficient v (S y) T) x =
      trialCoefficientJet v T (fun t => iteratedFDeriv ℝ k (fun y => S y t) x) := by
  have hVS : ContDiff ℝ k (Function.uncurry (fun y t => v t • S y t)) :=
    (hv.comp contDiff_snd).smul hS
  have hi : ContDiff ℝ k (fun y => ∫ t in 0..T, v t • S y t) :=
    (contDiff_neutral_intervalIntegral hVS).comp
    ((contDiff_id : ContDiff ℝ (k : ℕ∞) (id : E → E)).prodMk (contDiff_const (c := T)))
  have he : (fun y => oscillatorTrialCoefficient v (S y) T) =
      fun y => (-(∫ t in 0..T, v t ^ 2)⁻¹) • ∫ t in 0..T, v t • S y t := by
    funext y
    simp only [oscillatorTrialCoefficient, div_eq_mul_inv, smul_eq_mul, neg_mul,
      mul_comm (v _), mul_comm (Inv.inv _)]
  rw [he, iteratedFDeriv_const_smul_apply' hi.contDiffAt,
    iteratedFDeriv_neutral_intervalIntegral hVS]
  unfold trialCoefficientJet
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  have hs : ContDiff ℝ k (fun y => S y t) := hS.comp (contDiff_id.prodMk contDiff_const)
  exact iteratedFDeriv_const_smul_apply' hs.contDiffAt

private theorem trial_coefficient_jet_eval {k : ℕ} {J : ℝ → E [×k]→L[ℝ] ℝ}
    (hv : Continuous v) (hJ : Continuous J) (d : Fin k → E) :
    trialCoefficientJet v T J d = oscillatorTrialCoefficient v (fun t => J t d) T := by
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ d
  have h := L.intervalIntegral_comp_comm (μ := volume) (f := fun t => v t • J t)
    ((hv.smul hJ).intervalIntegrable 0 T)
  change (∫ t in 0..T, L (v t • J t)) = _ at h
  unfold trialCoefficientJet oscillatorTrialCoefficient
  change L ((-(∫ t in 0..T, v t ^ 2)⁻¹) • (∫ t in 0..T, v t • J t)) = _
  rw [L.map_smul, ← h]
  simp only [L, ContinuousMultilinearMap.apply_apply, smul_apply,
    smul_eq_mul, div_eq_mul_inv, neg_mul]
  rw [mul_comm]
  simp only [mul_comm (v _)]

private theorem norm_trial_coefficient_jet_le {k : ℕ} {J : ℝ → E [×k]→L[ℝ] ℝ} {B : ℝ}
    (hT : 0 ≤ T) (hv : Continuous v) (hJ : Continuous J) (hB : 0 ≤ B)
    (hJB : ∀ t ∈ Icc 0 T, ‖J t‖ ≤ B) :
    ‖trialCoefficientJet v T J‖ ≤
      ((∫ t in 0..T, ‖v t‖) / (∫ t in 0..T, v t ^ 2)) * B := by
  have hc : 0 ≤ ((∫ t in 0..T, ‖v t‖) / (∫ t in 0..T, v t ^ 2)) :=
    div_nonneg (intervalIntegral.integral_nonneg hT fun t _ => norm_nonneg _)
      (intervalIntegral.integral_nonneg hT fun t _ => sq_nonneg _)
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hc hB)
  intro d
  rw [trial_coefficient_jet_eval hv hJ]
  have hs := norm_oscillatorTrialCoefficient_le (v := v) (T := T)
    (B := B * ∏ i, ‖d i‖) hT hv
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ d).continuous.comp hJ)
    (fun t ht => ((J t).le_opNorm d).trans (mul_le_mul_of_nonneg_right (hJB t ht) (by positivity)))
  refine hs.trans_eq ?_
  ring

private theorem trial_profile_jet {k : ℕ} {S : E → ℝ → ℝ}
    (hP : ContDiff ℝ k P) (hv : ContDiff ℝ k v)
    (hS : ContDiff ℝ k (Function.uncurry S)) (x : E) :
    (fun t => iteratedFDeriv ℝ k (fun y => oscillatorTrialProfile p P v (S y) T t) x) =
      neutralNormalized v (oscillatorScalingMode p P v) (oscillatorNeutralWronskian p P v) T
        (fun t => -(v t • trialCoefficientJet v T
          (fun u => iteratedFDeriv ℝ k (fun y => S y u) x) +
          iteratedFDeriv ℝ k (fun y => S y t) x)) := by
  let b := fun y => oscillatorTrialCoefficient v (S y) T
  let F := fun y t => -(v t • b y + S y t)
  have hb : ContDiff ℝ k b := contDiff_trial_coefficient hv hS
  have hF : ContDiff ℝ k (Function.uncurry F) :=
    (((hv.comp contDiff_snd).smul (hb.comp contDiff_fst)).add hS).neg
  funext t
  have he : (fun y => oscillatorTrialProfile p P v (S y) T t) =
      fun y => neutralNormalized v (oscillatorScalingMode p P v)
        (oscillatorNeutralWronskian p P v) T (F y) t := by
    funext y
    rw [neutralNormalized_eq_oscillatorNeutralInverse]
    simp only [oscillatorTrialProfile, F, b, smul_eq_mul, mul_comm (v _)]
  rw [he, iteratedFDeriv_neutralNormalized hv (contDiff_oscillatorScalingMode hP hv) hF]
  congr 1
  funext u
  have hs : ContDiff ℝ k (fun y => S y u) :=
    hS.comp (contDiff_id.prodMk contDiff_const)
  change iteratedFDeriv ℝ k (-(fun y => v u • b y + S y u)) x = _
  rw [iteratedFDeriv_neg_apply,
    fun_iteratedFDeriv_add (hb.const_smul (v u)) hs]
  dsimp only
  rw [iteratedFDeriv_const_smul_apply' hb.contDiffAt, iteratedFDeriv_trial_coefficient hv hS]

private theorem trial_hasDerivAt_primitive {f : ℝ → G} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun y => ∫ u in 0..y, f u) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private theorem neutralNormalized_vector_ode
    (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0 ∨ v 0 ≠ 0) {F : ℝ → G} (hF : Continuous F) :
    let V := neutralNormalized v (oscillatorScalingMode p P v) (oscillatorNeutralWronskian p P v) T F
    ContDiff ℝ 2 V ∧
      deriv (deriv V) = fun t => F t - ((p : ℝ) * P t ^ (p - 1)) • V t := by
  let s := oscillatorScalingMode p P v
  let q := fun t => (p : ℝ) * P t ^ (p - 1)
  let u := fun t => -(P t ^ p)
  let w := fun t => (1 + oscillatorAlpha p) * v t - t * P t ^ p
  let W := oscillatorNeutralWronskian p P v
  let U := neutralMonodromyCorrected v s W T F
  let a := fun t => (∫ r in 0..t, v r • F r) + T⁻¹ • (∫ r in 0..T, s r • F r)
  let b := fun t => ∫ r in 0..t, s r • F r
  let c := (∫ r in 0..T, v r ^ 2)⁻¹ • (∫ r in 0..T, v r • U r)
  let V := neutralNormalized v s W T F
  have hs (t : ℝ) : HasDerivAt s (w t) t := hasDerivAt_oscillatorScalingMode (hP t) (hv t)
  have hu (t : ℝ) : HasDerivAt u (-(q t * v t)) t :=
    hasDerivAt_oscillator_translation_velocity (hP t)
  have hw (t : ℝ) : HasDerivAt w (-(q t * s t)) t :=
    hasDerivAt_oscillator_scaling_velocity hp (hP t) (hv t)
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
  have hsc : Continuous s := continuous_iff_continuousAt.mpr fun t => (hs t).continuousAt
  have ha (t : ℝ) : HasDerivAt a (v t • F t) t :=
    (trial_hasDerivAt_primitive (hvc.smul hF) t).add_const _
  have hb (t : ℝ) : HasDerivAt b (s t • F t) t :=
    trial_hasDerivAt_primitive (hsc.smul hF) t
  have hform : V = fun t => W⁻¹ • (s t • a t - v t • b t) - v t • c := by
    funext t
    change (s t / W) • _ - (v t / W) • _ + (s t / (T * W)) • _ -
      (v t / _) • _ = _
    simp only [a, b, c, div_eq_mul_inv, mul_inv_rev, smul_add, smul_sub, smul_smul]
    module
  have hd (t : ℝ) : HasDerivAt V (W⁻¹ • (w t • a t - u t • b t) - u t • c) t := by
    rw [hform]
    refine (((((hs t).smul (ha t)).sub ((hv t).smul (hb t))).const_smul W⁻¹).sub
      ((hv t).smul_const c)).congr_deriv ?_
    simp only [smul_add, smul_sub, smul_smul]
    module
  have hder : deriv V = fun t => W⁻¹ • (w t • a t - u t • b t) - u t • c :=
    funext fun t => (hd t).deriv
  have hdd (t : ℝ) : HasDerivAt (deriv V) (F t - q t • V t) t := by
    rw [hder]
    refine (((((hw t).smul (ha t)).sub ((hu t).smul (hb t))).const_smul W⁻¹).sub
      ((hu t).smul_const c)).congr_deriv ?_
    have hW : v t * w t - u t * s t = W := by
      simpa only [show deriv (oscillatorScalingMode p P v) t = w t from (hs t).deriv,
        (hv t).deriv] using oscillator_neutral_wronskian_eq hp hP hv t
    calc
      _ = W⁻¹ • ((v t * w t - u t * s t) • F t) -
          q t • (W⁻¹ • (s t • a t - v t • b t) - v t • c) := by
        simp only [smul_add, smul_sub, smul_smul]
        module
      _ = F t - q t • V t := by
        rw [hW, smul_smul, inv_mul_cancel₀
          (oscillator_neutral_wronskian_pos hp hodd hP hv h₀).ne', one_smul, hform]
  have he : deriv (deriv V) = fun t => F t - q t • V t := funext fun t => (hdd t).deriv
  have hVc : Continuous V := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
  change ContDiff ℝ (1 + 1) V ∧ _
  refine ⟨contDiff_succ_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, by simp,
    contDiff_one_iff_deriv.mpr ⟨fun t => (hdd t).differentiableAt, ?_⟩⟩, he⟩
  rw [he]
  exact hF.sub (((hPc.pow _).const_mul _).smul hVc)

omit [CompleteSpace G] in
private theorem contDiff_add_two_of_second_deriv {m : ℕ} {q : ℝ → ℝ} {F V : ℝ → G}
    (hq : ContDiff ℝ m q) (hF : ContDiff ℝ m F) (hV : ContDiff ℝ 2 V)
    (he : deriv (deriv V) = fun t => F t - q t • V t) :
    ContDiff ℝ (↑(m + 2) : ℕ∞) V := by
  induction m with
  | zero => exact hV
  | succ m ih =>
    have hm : (m : ℕ∞ω) ≤ (↑(m + 1) : ℕ∞ω) := by exact_mod_cast Nat.le_succ m
    have hprev := ih (hq.of_le hm) (hF.of_le hm)
    have hV' : ContDiff ℝ (↑(m + 1) : ℕ∞) V :=
      hprev.of_le (by exact_mod_cast Nat.le_succ (m + 1))
    have hdd : ContDiff ℝ (↑(m + 1) : ℕ∞) (deriv (deriv V)) :=
      he ▸ hF.sub (hq.smul hV')
    have hd : ContDiff ℝ (↑(m + 1) + 1 : ℕ∞) (deriv V) :=
      contDiff_succ_iff_deriv.mpr ⟨(contDiff_one_iff_deriv.mp
        (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) V from hV)).2.2).1, by simp, hdd⟩
    exact_mod_cast (contDiff_succ_iff_deriv.mpr ⟨
      (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) V from hV)).1, by simp, hd⟩ :
        ContDiff ℝ (↑(m + 1) + 1 + 1 : ℕ∞) V)

omit [CompleteSpace G] in
private theorem norm_angleJet_smul_le {m j : ℕ} {a : ℝ → ℝ} {f : ℝ → G}
    {A B t : ℝ} (ha : ContDiff ℝ m a) (hf : ContDiff ℝ m f)
    (hj : j ≤ m) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (haA : ∀ i ≤ m, ‖iteratedDeriv i a t‖ ≤ A)
    (hfB : ∀ i ≤ m, ‖iteratedDeriv i f t‖ ≤ B) :
    ‖iteratedDeriv j (fun u => a u • f u) t‖ ≤ 2 ^ m * A * B := by
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  apply (norm_iteratedFDeriv_smul_le ha hf t (by exact_mod_cast hj)).trans
  simp_rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (A * B) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (haA i (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hj))
          (hfB (j - i) ((Nat.sub_le j i).trans hj)) (norm_nonneg _) hA)
        (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ j * (A * B) := by
      rw [← Finset.sum_mul]
      exact congrArg (fun r : ℝ => r * (A * B)) (by exact_mod_cast Nat.sum_range_choose j)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (mul_nonneg hA hB)

private theorem exists_angleJet_bound {m : ℕ} {a : ℝ → ℝ} (ha : ContDiff ℝ m a) :
    ∃ A ≥ (0 : ℝ), ∀ j ≤ m, ∀ t ∈ Icc 0 T, ‖iteratedDeriv j a t‖ ≤ A := by
  have h j (hj : j ∈ Finset.range (m + 1)) : ∃ C : ℝ,
      ∀ t ∈ Icc 0 T, ‖iteratedDeriv j a t‖ ≤ C :=
    isCompact_Icc.exists_bound_of_continuousOn
      (ha.continuous_iteratedDeriv j (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).continuousOn
  classical
  let C (j : ℕ) := if hj : j ∈ Finset.range (m + 1) then max 0 (h j hj).choose else 0
  have hC (j : ℕ) : 0 ≤ C j := by unfold C; split <;> simp
  refine ⟨∑ j ∈ Finset.range (m + 1), C j, Finset.sum_nonneg fun j _ => hC j, ?_⟩
  intro j hj t ht
  have hj' := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  apply ((h j hj').choose_spec t ht).trans
  exact (show (h j hj').choose ≤ C j by dsimp only [C]; rw [dite_eq_left hj']; exact le_max_right _ _).trans
    (Finset.single_le_sum (fun i _ => hC i) hj')

private theorem norm_deriv_le_of_periodic {V : ℝ → G} {D : ℝ}
    (hT : 0 < T) (hV : ContDiff ℝ 2 V) (hVT : Function.Periodic V T)
    (hD : 0 ≤ D) (hdd : ∀ t ∈ Icc 0 T, ‖deriv (deriv V) t‖ ≤ D)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖deriv V t‖ ≤ T * D := by
  obtain ⟨hd, _, hd'⟩ := contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) V from hV)
  obtain ⟨hdd', hcont⟩ := contDiff_one_iff_deriv.mp hd'
  have hi : (∫ u in 0..T, deriv V u) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => (hd u).hasDerivAt)
      (hd'.continuous.intervalIntegrable _ _),
      show V T = V 0 by simpa only [zero_add] using hVT 0, sub_self]
  have hsub (u : ℝ) (hu : u ∈ uIoc 0 T) : ‖deriv V t - deriv V u‖ ≤ T * D := by
    have hu' : u ∈ Icc 0 T := by
      rw [uIoc_of_le hT.le] at hu
      exact ⟨hu.1.le, hu.2⟩
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := t)
      (fun z _ => (hdd' z).hasDerivAt) (hcont.intervalIntegrable _ _)]
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := deriv (deriv V)) (a := u) (b := t) (C := D) fun z hz =>
        hdd z ((uIcc_subset_Icc hu' ht) (uIoc_subset_uIcc hz))
    calc
      _ ≤ D * |t - u| := hn
      _ ≤ T * D := by
        rw [mul_comm T]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [ht.1, hu'.2],
          by linarith [ht.2, hu'.1]⟩) hD
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const hsub
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 T)
    (hd'.continuous.intervalIntegrable 0 T), hi, intervalIntegral.integral_const,
    sub_zero, sub_zero, norm_smul, Real.norm_of_nonneg hT.le, abs_of_nonneg hT.le] at hn
  exact le_of_mul_le_mul_right (by simpa only [mul_comm T] using hn) hT

private theorem norm_angleJet_le_of_ode {m : ℕ} {q : ℝ → ℝ} {F V : ℝ → G}
    {A B C D : ℝ} (hT : 0 < T) (hq : ContDiff ℝ m q) (hF : ContDiff ℝ m F)
    (hV : ContDiff ℝ (↑(m + 2) : ℕ∞) V) (hVT : Function.Periodic V T)
    (he : deriv (deriv V) = fun t => F t - q t • V t)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hqA : ∀ j ≤ m, ∀ t ∈ Icc 0 T, ‖iteratedDeriv j q t‖ ≤ A)
    (hFB : ∀ j ≤ m, ∀ t ∈ Icc 0 T, ‖iteratedDeriv j F t‖ ≤ D * B)
    (hVB : ∀ j ≤ m, ∀ t ∈ Icc 0 T, ‖iteratedDeriv j V t‖ ≤ C * B) :
    ∀ j ≤ m + 2, ∀ t ∈ Icc 0 T,
      ‖iteratedDeriv j V t‖ ≤ (C + (T + 1) * (D + 2 ^ m * A * C)) * B := by
  let K := D + 2 ^ m * A * C
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hVm : ContDiff ℝ m V := hV.of_le (by exact_mod_cast Nat.le_add_right m 2)
  have h2 j (hj : j ≤ m) t (ht : t ∈ Icc 0 T) : ‖iteratedDeriv (j + 2) V t‖ ≤ K * B := by
    have hj' : (j : ℕ∞ω) ≤ (m : ℕ∞ω) := by exact_mod_cast hj
    rw [iteratedDeriv_succ', iteratedDeriv_succ', he]
    have hprod : ContDiff ℝ m (fun u => q u • V u) := hq.smul hVm
    rw [iteratedDeriv_fun_sub (hF.of_le hj').contDiffAt (hprod.of_le hj').contDiffAt]
    have h := norm_angleJet_smul_le hq hVm hj hA (mul_nonneg hC hB)
      (fun i hi => hqA i hi t ht) (fun i hi => hVB i hi t ht)
    exact (norm_sub_le _ _).trans ((add_le_add (hFB j hj t ht) h).trans_eq
      (by dsimp [K]; ring))
  intro j hj t ht
  have hsum : K ≤ C + (T + 1) * K := by nlinarith only [hC, hT, hK]
  by_cases hjm : j ≤ m
  · exact (hVB j hjm t ht).trans (mul_le_mul_of_nonneg_right (by
      linarith only [show 0 ≤ (T + 1) * K by positivity]) hB)
  · cases j with
    | zero => exact (hjm (Nat.zero_le _)).elim
    | succ j =>
      cases j with
      | zero =>
        have hV2 : ContDiff ℝ 2 V := hV.of_le (by change (↑(2 : ℕ) : ℕ∞ω) ≤ ↑(m + 2); exact_mod_cast Nat.le_add_left 2 m)
        rw [iteratedDeriv_one]
        refine (norm_deriv_le_of_periodic hT hV2 hVT (mul_nonneg hK hB) (fun u hu => ?_) t ht).trans ?_
        · simpa only [iteratedDeriv_succ', iteratedDeriv_zero] using h2 0 (Nat.zero_le _) u hu
        · rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by nlinarith only [hC, hK]) hB
      | succ i => exact (h2 i (by omega) t ht).trans (mul_le_mul_of_nonneg_right hsum hB)

/-- At a fixed slow derivative order, the canonical periodic corrector gains two
angle derivatives. The estimate uses only source jets at the same slow order
and at angle orders up to the remaining source budget. -/
theorem oscillator_trial_solution_jet_bound (k r : ℕ)
    (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0 ∨ v 0 ≠ 0) (hPT : Function.Periodic P T) (hT : 0 < T) :
    ∃ C ≥ (0 : ℝ), ∀ (S : E → ℝ → ℝ),
      ContDiff ℝ (↑(r + k) : ℕ∞ω) (Function.uncurry S) →
      (∀ x, Function.Periodic (S x) T) →
      ∀ x (B : ℝ), 0 ≤ B →
        (∀ j ≤ r, ∀ t ∈ Icc 0 T,
          ‖iteratedDeriv j (fun u => iteratedFDeriv ℝ k (fun y => S y u) x) t‖ ≤ B) →
        ‖iteratedFDeriv ℝ k (fun y => oscillatorTrialCoefficient v (S y) T) x‖ ≤ C * B ∧
        ContDiff ℝ (↑(r + 2) : ℕ∞) (fun u => iteratedFDeriv ℝ k
          (fun y => oscillatorTrialProfile p P v (S y) T u) x) ∧
        ∀ j ≤ r + 2, ∀ t ∈ Icc 0 T,
          ‖iteratedDeriv j (fun u => iteratedFDeriv ℝ k
            (fun y => oscillatorTrialProfile p P v (S y) T u) x) t‖ ≤ C * B := by
  obtain ⟨hPk, hvk⟩ := contDiff_oscillator_pair k hP hv
  obtain ⟨hPr, hvr⟩ := contDiff_oscillator_pair r hP hv
  let s := oscillatorScalingMode p P v
  let W := oscillatorNeutralWronskian p P v
  let q := fun t => (p : ℝ) * P t ^ (p - 1)
  have hs : ContDiff ℝ r s := contDiff_oscillatorScalingMode hPr hvr
  have hq : ContDiff ℝ r q := contDiff_const.mul (hPr.pow (p - 1))
  obtain ⟨M₁, hM₁, hvM⟩ := exists_angleJet_bound (T := T) hvr
  obtain ⟨M₂, hM₂, hsM⟩ := exists_angleJet_bound (T := T) hs
  obtain ⟨A, hA, hqA⟩ := exists_angleJet_bound (T := T) hq
  obtain ⟨C₀, hC₀, hInv⟩ := exists_norm_iteratedDeriv_neutralNormalized_le
    (G := E [×k]→L[ℝ] ℝ) (W := W) hT (add_nonneg hM₁ hM₂) hvr hs
    (fun j hj t ht => (hvM j hj t ht).trans (le_add_of_nonneg_right hM₂))
    (fun j hj t ht => (hsM j hj t ht).trans (le_add_of_nonneg_left hM₁))
  let L := (∫ t in 0..T, ‖v t‖) / (∫ t in 0..T, v t ^ 2)
  have hL : 0 ≤ L :=
    div_nonneg (intervalIntegral.integral_nonneg hT.le fun t _ => norm_nonneg _)
      (intervalIntegral.integral_nonneg hT.le fun t _ => sq_nonneg _)
  let D := M₁ * L + 1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let C := C₀ * D + (T + 1) * (D + 2 ^ r * A * (C₀ * D))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨L + C, add_nonneg hL hC, ?_⟩
  intro S hS hST x B hB hSB
  let J := fun t => iteratedFDeriv ℝ k (fun y => S y t) x
  let b := trialCoefficientJet v T J
  let F := fun t => -(v t • b + J t)
  let V := neutralNormalized v s W T F
  have hSk : ContDiff ℝ k (Function.uncurry S) :=
    hS.of_le (by exact_mod_cast Nat.le_add_left k r)
  have hJ : ContDiff ℝ r J := contDiff_iteratedFDeriv_angle_section hS x
  have hb : ‖b‖ ≤ L * B := norm_trial_coefficient_jet_le hT.le hvr.continuous
    hJ.continuous hB (fun t ht => by simpa only [iteratedDeriv_zero] using hSB 0 (Nat.zero_le _) t ht)
  have hF : ContDiff ℝ r F := ((hvr.smul contDiff_const).add hJ).neg
  have hFB j (hj : j ≤ r) t (ht : t ∈ Icc 0 T) : ‖iteratedDeriv j F t‖ ≤ D * B := by
    have hj' : (j : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast hj
    dsimp only [F]
    have hvb : ContDiff ℝ j (fun u => v u • b) := (hvr.of_le hj').smul contDiff_const
    rw [iteratedDeriv_fun_neg, norm_neg, iteratedDeriv_fun_add
      hvb.contDiffAt (hJ.of_le hj').contDiffAt,
      iteratedDeriv_smul_const (hvr.of_le hj').contDiffAt]
    calc
      _ ≤ ‖iteratedDeriv j v t • b‖ + ‖iteratedDeriv j J t‖ := norm_add_le _ _
      _ ≤ M₁ * (L * B) + B := by
        rw [norm_smul]
        exact add_le_add (mul_le_mul (hvM j hj t ht) hb (norm_nonneg _) hM₁) (hSB j hj t ht)
      _ = D * B := by dsimp [D]; ring
  have hVB j (hj : j ≤ r) t (ht : t ∈ Icc 0 T) :
      ‖iteratedDeriv j V t‖ ≤ (C₀ * D) * B := by
    rw [mul_assoc]
    exact hInv F (D * B) (mul_nonneg hD hB) hF hFB j hj t ht
  have hVeq : (fun t => iteratedFDeriv ℝ k
      (fun y => oscillatorTrialProfile p P v (S y) T t) x) = V :=
    trial_profile_jet hPk hvk hSk x
  have hVT : Function.Periodic V T := by
    rw [← hVeq]
    intro t
    apply congrArg (fun f : E → ℝ => iteratedFDeriv ℝ k f x)
    funext y
    exact ((oscillator_trial_solution_iff hp hodd hP hv h₀ hPT hT
      (hS.continuous.comp (continuous_const.prodMk continuous_id)) (hST y) _ _).mpr
      ⟨rfl, rfl⟩).2.1 t
  obtain ⟨hV2, hODE⟩ := neutralNormalized_vector_ode (T := T) hp hodd hP hv h₀ hF.continuous
  have hV := contDiff_add_two_of_second_deriv hq hF hV2 hODE
  rw [iteratedFDeriv_trial_coefficient hvk hSk, hVeq]
  refine ⟨hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) hB), hV, ?_⟩
  intro j hj t ht
  exact (norm_angleJet_le_of_ode hT hq hF hV hVT hODE hA hB (mul_nonneg hC₀ hD)
      hD hqA hFB hVB j hj t ht).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hL) hB)

/-- The finite-jet version of the periodic trial solution theorem. One constant
works uniformly in the slow parameter for all jets allowed by the total source
budget. The scalar and profile retain every slow translation period of the
source, and the profile solves the angle equation with zero translation pairing. -/
theorem existsUnique_oscillator_trial_solution_family_jets (m : ℕ)
    (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0 ∨ v 0 ≠ 0) (hPT : Function.Periodic P T) (hT : 0 < T) :
    ∃ C ≥ (0 : ℝ), ∀ (S : E → ℝ → ℝ),
      ContDiff ℝ m (Function.uncurry S) → (∀ x, Function.Periodic (S x) T) →
      ∀ B : ℝ, 0 ≤ B →
        (∀ x k j, k + j ≤ m → ∀ t ∈ Icc 0 T,
          ‖iteratedDeriv j (fun u => iteratedFDeriv ℝ k (fun y => S y u) x) t‖ ≤ B) →
        ∃! z : (E → ℝ) × (E → ℝ → ℝ),
          ContDiff ℝ m z.1 ∧ ContDiff ℝ m (Function.uncurry z.2) ∧
          (∀ x, ContDiff ℝ 2 (z.2 x) ∧ Function.Periodic (z.2 x) T ∧
            (∫ t in 0..T, z.2 x t * v t) = 0 ∧
            ∀ t, deriv (deriv (z.2 x)) t + (p : ℝ) * P t ^ (p - 1) * z.2 x t +
              z.1 x * v t + S x t = 0) ∧
          (∀ a, Function.Periodic S a →
            Function.Periodic z.1 a ∧ Function.Periodic z.2 a) ∧
          ∀ x k, k ≤ m →
            ‖iteratedFDeriv ℝ k z.1 x‖ ≤ C * B ∧
            ContDiff ℝ (↑(m - k + 2) : ℕ∞)
              (fun t => iteratedFDeriv ℝ k (fun y => z.2 y t) x) ∧
            ∀ j ≤ m - k + 2, ∀ t ∈ Icc 0 T,
              ‖iteratedDeriv j (fun u => iteratedFDeriv ℝ k (fun y => z.2 y u) x) t‖ ≤ C * B := by
  classical
  choose c hc hjet using fun k : Fin (m + 1) =>
    oscillator_trial_solution_jet_bound (E := E) k (m - k) hp hodd hP hv h₀ hPT hT
  let C := ∑ k : Fin (m + 1), c k
  have hC : 0 ≤ C := Finset.sum_nonneg fun k _ => hc k
  refine ⟨C, hC, ?_⟩
  intro S hS hST B hB hSB
  let b := fun x => oscillatorTrialCoefficient v (S x) T
  let V := fun x => oscillatorTrialProfile p P v (S x) T
  obtain ⟨hPm, hvm⟩ := contDiff_oscillator_pair m hP hv
  have hb : ContDiff ℝ m b := contDiff_trial_coefficient hvm hS
  have hF : ContDiff ℝ m (Function.uncurry (fun x t => -(b x * v t + S x t))) :=
    (((hb.comp contDiff_fst).mul (hvm.comp contDiff_snd)).add hS).neg
  have hV : ContDiff ℝ m (Function.uncurry V) :=
    contDiff_uncurry_oscillatorNeutralInverse hPm hvm hF T
  have hsol (x : E) := oscillator_trial_solution_iff hp hodd hP hv h₀ hPT hT
    (hS.continuous.comp (continuous_const.prodMk continuous_id) : Continuous (S x)) (hST x)
  refine ⟨(b, V), ⟨hb, hV, fun x => (hsol x _ _).mpr ⟨rfl, rfl⟩, ?_, ?_⟩, ?_⟩
  · intro a ha
    exact ⟨fun x => congrArg (fun s => oscillatorTrialCoefficient v s T) (ha x),
      fun x => congrArg (fun s => oscillatorTrialProfile p P v s T) (ha x)⟩
  · intro x k hk
    let i : Fin (m + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    have hi : c i ≤ C := Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ i)
    have hSi : ContDiff ℝ (↑(m - k + k) : ℕ∞ω) (Function.uncurry S) := by
      rwa [Nat.sub_add_cancel hk]
    obtain ⟨hbk, hVk, hVkB⟩ := hjet i S hSi hST x B hB
      (fun j hj t ht => hSB x k j (by change j ≤ m - k at hj; omega) t ht)
    exact ⟨hbk.trans (mul_le_mul_of_nonneg_right hi hB), hVk,
      fun j hj t ht => (hVkB j hj t ht).trans (mul_le_mul_of_nonneg_right hi hB)⟩
  · intro z hz
    exact Prod.ext (funext fun x => ((hsol x _ _).mp (hz.2.2.1 x)).1)
      (funext fun x => ((hsol x _ _).mp (hz.2.2.1 x)).2)

end NLW
