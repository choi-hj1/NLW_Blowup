module

public import NLW.Oscillator.NeutralInverse

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! # Translation projection and the periodic trial equation -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace NLW

/-- The signed scalar correction that cancels the source's translation projection. -/
@[expose] noncomputable def oscillatorTrialCoefficient (v S : ℝ → ℝ) (T : ℝ) : ℝ :=
  -(∫ t in 0..T, S t * v t) / (∫ t in 0..T, v t ^ 2)

/-- The trial profile obtained by applying the normalized periodic inverse to
the negative of the corrected source. -/
@[expose] noncomputable def oscillatorTrialProfile (p : ℕ) (P v S : ℝ → ℝ)
    (T : ℝ) : ℝ → ℝ :=
  oscillatorNeutralInverse p P v (fun t => -(oscillatorTrialCoefficient v S T * v t + S t)) T

variable {p : ℕ} {P v S : ℝ → ℝ} {T : ℝ}

private theorem trial_forcing_projection (hv : Continuous v) (hS : Continuous S) (b : ℝ) :
    (∫ t in 0..T, -(b * v t + S t) * v t) =
      -(b * (∫ t in 0..T, v t ^ 2) + ∫ t in 0..T, S t * v t) := by
  simp_rw [neg_mul, add_mul, mul_assoc, ← pow_two]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_add
    (f := fun t => b * v t ^ 2) (g := fun t => S t * v t)
    (((hv.pow 2).const_mul b).intervalIntegrable _ _) ((hS.mul hv).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]

/-- The canonical scalar and profile are exactly the solutions of the trial equation
with periodicity and zero translation projection. -/
theorem oscillator_trial_solution_iff
    (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0 ∨ v 0 ≠ 0) (hPT : Function.Periodic P T) (hT : 0 < T)
    (hS : Continuous S) (hST : Function.Periodic S T) (b : ℝ) (V : ℝ → ℝ) :
    (ContDiff ℝ 2 V ∧ Function.Periodic V T ∧ (∫ t in 0..T, V t * v t) = 0 ∧
      ∀ t, deriv (deriv V) t + (p : ℝ) * P t ^ (p - 1) * V t + b * v t + S t = 0) ↔
    b = oscillatorTrialCoefficient v S T ∧ V = oscillatorTrialProfile p P v S T := by
  let b₀ := oscillatorTrialCoefficient v S T
  let F := fun t => -(b₀ * v t + S t)
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
  have hvT := periodic_of_hasDerivAt hP hPT
  have hm := (oscillator_neutral_mass_pos hodd hP hv h₀ hPT hT).ne'
  have hF : Continuous F := ((hvc.const_mul b₀).add hS).neg
  have hFT : Function.Periodic F T := fun t => by
    dsimp only [F]
    rw [hvT t, hST t]
  have horth : (∫ t in 0..T, F t * v t) = 0 := by
    change (∫ t in 0..T, -(b₀ * v t + S t) * v t) = 0
    rw [trial_forcing_projection hvc hS]
    dsimp only [b₀, oscillatorTrialCoefficient]
    rw [div_mul_cancel₀ _ hm, neg_add_cancel, neg_zero]
  obtain ⟨hperiodic, hzero, hode, huniq⟩ :=
    oscillator_neutral_inverse hp hodd hP hv h₀ hPT hT hF hFT horth
  constructor
  · rintro ⟨hVc, hVT, hVorth, hV⟩
    let G := fun t => -(b * v t + S t)
    have hG : Continuous G := ((hvc.const_mul b).add hS).neg
    have hVc' : ContDiff ℝ (1 + 1) V := hVc
    obtain ⟨hVd, _, hV'd⟩ := contDiff_succ_iff_deriv.mp hVc'
    have hVeq (t : ℝ) : DifferentiableAt ℝ V t ∧
        HasDerivAt (deriv V) (G t - (p : ℝ) * P t ^ (p - 1) * V t) t := by
      refine ⟨hVd t, ((contDiff_one_iff_deriv.mp hV'd).1 t).hasDerivAt.congr_deriv ?_⟩
      dsimp only [G]
      linear_combination hV t
    have hGorth := oscillator_neutral_forcing_orthogonal hP hv hPT hG hVT hVeq
    change (∫ t in 0..T, -(b * v t + S t) * v t) = 0 at hGorth
    rw [trial_forcing_projection hvc hS, neg_eq_zero] at hGorth
    have hb : b = b₀ := (eq_div_iff hm).mpr (eq_neg_of_add_eq_zero_left hGorth)
    refine ⟨hb, huniq V hVT hVorth fun t => ?_⟩
    simpa only [G, F, ← hb] using hVeq t
  · rintro ⟨rfl, rfl⟩
    refine ⟨contDiff_oscillatorNeutralInverse hp hodd hP hv h₀ hF,
      hperiodic, hzero, fun t => ?_⟩
    change deriv (deriv (oscillatorNeutralInverse p P v F T)) t +
      (p : ℝ) * P t ^ (p - 1) * oscillatorNeutralInverse p P v F T t + b₀ * v t + S t = 0
    rw [(hode t).2.deriv]
    change -(b₀ * v t + S t) - _ + _ + b₀ * v t + S t = 0
    ring

/-- A continuous periodic source has a unique scalar correction and a unique
normalized periodic profile, regarded as a pair. -/
theorem existsUnique_oscillator_trial_solution
    (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0 ∨ v 0 ≠ 0) (hPT : Function.Periodic P T) (hT : 0 < T)
    (hS : Continuous S) (hST : Function.Periodic S T) :
    ∃! z : ℝ × (ℝ → ℝ), ContDiff ℝ 2 z.2 ∧ Function.Periodic z.2 T ∧
      (∫ t in 0..T, z.2 t * v t) = 0 ∧
      ∀ t, deriv (deriv z.2) t + (p : ℝ) * P t ^ (p - 1) * z.2 t + z.1 * v t + S t = 0 := by
  have hsol := oscillator_trial_solution_iff hp hodd hP hv h₀ hPT hT hS hST
  refine ⟨(oscillatorTrialCoefficient v S T, oscillatorTrialProfile p P v S T),
    (hsol _ _).mpr ⟨rfl, rfl⟩, fun z hz => ?_⟩
  obtain ⟨hb, hV⟩ := (hsol z.1 z.2).mp hz
  exact Prod.ext hb hV

/-- Sources proportional to the profile have zero scalar correction because
their pairing with the translation mode is a periodic endpoint difference. -/
theorem oscillator_trial_coefficient_mul_profile_eq_zero
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : Continuous v)
    (hPT : Function.Periodic P T) (c : ℝ) :
    oscillatorTrialCoefficient v (fun t => c * P t) T = 0 := by
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
  have hsq (t : ℝ) : HasDerivAt (fun x => P x * P x / 2) (P t * v t) t := by
    refine (((hP t).mul (hP t)).div_const 2).congr_deriv ?_
    ring
  have hP_end : P T = P 0 := by simpa only [zero_add] using hPT 0
  have horth : (∫ t in 0..T, P t * v t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hsq t)
      ((hPc.mul hv).intervalIntegrable _ _), hP_end, sub_self]
  simp only [oscillatorTrialCoefficient, mul_assoc, intervalIntegral.integral_const_mul,
    horth, mul_zero, neg_zero, zero_div]

/-- The scalar projection is bounded by a uniform source bound times the
ratio of the translation mode's integral absolute value to its squared mass. -/
theorem norm_oscillatorTrialCoefficient_le
    (hT : 0 ≤ T) (hv : Continuous v) (hS : Continuous S) {B : ℝ}
    (hB : ∀ t ∈ Icc 0 T, ‖S t‖ ≤ B) :
    ‖oscillatorTrialCoefficient v S T‖ ≤
      B * (∫ t in 0..T, ‖v t‖) / (∫ t in 0..T, v t ^ 2) := by
  have hm : 0 ≤ ∫ t in 0..T, v t ^ 2 :=
    intervalIntegral.integral_nonneg hT fun t _ => sq_nonneg (v t)
  simp only [oscillatorTrialCoefficient, norm_div, norm_neg, Real.norm_of_nonneg hm]
  apply div_le_div_of_nonneg_right _ hm
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm hT).trans
    (intervalIntegral.integral_mono_on hT ((hS.mul hv).norm.intervalIntegrable _ _)
      ((hv.norm.const_mul B).intervalIntegrable _ _) fun t ht => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB t ht) (norm_nonneg _)

section Parameters

variable {X : Type*} [TopologicalSpace X]

private theorem continuous_trial_intervalIntegral {f : X → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (a b : ℝ) :
    Continuous (fun x => ∫ t in a..b, f x t) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff']
  intro ε hε
  let δ := ε / (|b - a| + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  let s : Set (X × ℝ) := {z | ‖f z.1 z.2 - f x z.2‖ < δ}
  have hc : Continuous (fun z : X × ℝ => ‖f z.1 z.2 - f x z.2‖) :=
    (hf.sub (hf.comp (continuous_const.prodMk continuous_snd))).norm
  have hs := (isCompact_uIcc (a := a) (b := b)).mem_prod_nhdsSet_of_forall
    (s := s) (l := 𝓝 x) fun t _ => by
      rw [← nhds_prod_eq]
      exact (isOpen_lt hc continuous_const).mem_nhds (by simpa [s] using hδ)
  obtain ⟨u, hu, w, hw, huw⟩ := Filter.mem_prod_iff.mp hs
  filter_upwards [hu] with y hy
  have hfiber (z : X) : Continuous (f z) :=
    hf.comp (continuous_const.prodMk continuous_id)
  rw [dist_eq_norm, ← intervalIntegral.integral_sub
    ((hfiber y).intervalIntegrable _ _) ((hfiber x).intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := δ) fun t ht => ?_).trans_lt ?_
  · have hmem : (y, t) ∈ s :=
      huw ⟨hy, subset_of_mem_nhdsSet hw (uIoc_subset_uIcc ht)⟩
    exact (show ‖f y t - f x t‖ < δ from hmem).le
  · calc
      δ * |b - a| < δ * (|b - a| + 1) :=
        mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) hδ
      _ = ε := div_mul_cancel₀ _ (by positivity)

private theorem continuous_trial_variable_integral {f : X → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    Continuous (fun z : X × ℝ => ∫ t in 0..z.2, f z.1 t) := by
  have hi : Continuous (Function.uncurry (fun (z : X × ℝ) (r : ℝ) =>
      f z.1 (z.2 * r))) :=
    hf.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).mul continuous_snd))
  convert continuous_snd.mul (continuous_trial_intervalIntegral hi 0 1) using 1
  ext z
  change (∫ t in 0..z.2, f z.1 t) = z.2 * ∫ t in 0..1, f z.1 (z.2 * t)
  simpa only [smul_eq_mul, mul_zero, mul_one] using
    (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (f z.1) z.2).symm

/-- The scalar correction is continuous in the slow parameter for a jointly
continuous family of sources. -/
theorem continuous_oscillatorTrialCoefficient {S : X → ℝ → ℝ}
    (hv : Continuous v) (hS : Continuous (Function.uncurry S)) :
    Continuous (fun x => oscillatorTrialCoefficient v (S x) T) :=
  ((continuous_trial_intervalIntegral (hS.mul (hv.comp continuous_snd)) 0 T).neg).div_const _

/-- The corrected trial profile is jointly continuous in the slow parameter
and the angle. -/
theorem continuous_oscillatorTrialProfile {S : X → ℝ → ℝ}
    (hP : Continuous P) (hv : Continuous v) (hS : Continuous (Function.uncurry S)) :
    Continuous (fun z : X × ℝ => oscillatorTrialProfile p P v (S z.1) T z.2) := by
  let s := oscillatorScalingMode p P v
  let F := fun (x : X) t => -(oscillatorTrialCoefficient v (S x) T * v t + S x t)
  let U := fun (x : X) => oscillatorNeutralPeriodicPart p P v (F x) T
  have hs : Continuous s := (hP.const_mul _).add (continuous_id.mul hv)
  have hF : Continuous (Function.uncurry F) :=
    ((((continuous_oscillatorTrialCoefficient (T := T) hv hS).comp continuous_fst).mul
      (hv.comp continuous_snd)).add hS).neg
  have hvs : Continuous (Function.uncurry (fun x t => v t * F x t)) :=
    (hv.comp continuous_snd).mul hF
  have hss : Continuous (Function.uncurry (fun x t => s t * F x t)) :=
    (hs.comp continuous_snd).mul hF
  have hU : Continuous (Function.uncurry U) := by
    unfold U oscillatorNeutralPeriodicPart
    exact (((hs.comp continuous_snd).mul
      ((continuous_trial_variable_integral hvs).add
        (((continuous_trial_intervalIntegral hss 0 T).div_const T).comp continuous_fst))).sub
      ((hv.comp continuous_snd).mul (continuous_trial_variable_integral hss))).div_const _
  have hUv : Continuous (Function.uncurry (fun x t => U x t * v t)) :=
    hU.mul (hv.comp continuous_snd)
  have hprojection := ((continuous_trial_intervalIntegral hUv 0 T).div_const
    (∫ t in 0..T, v t ^ 2)).comp (continuous_fst : Continuous (Prod.fst : X × ℝ → X))
  exact hU.sub (hprojection.mul (hv.comp continuous_snd))

/-- A jointly continuous family of periodic sources has unique continuous scalar
corrections and jointly continuous normalized profiles solving the equation in
each angle fiber. -/
theorem existsUnique_oscillator_trial_solution_family {S : X → ℝ → ℝ}
    (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0 ∨ v 0 ≠ 0) (hPT : Function.Periodic P T) (hT : 0 < T)
    (hS : Continuous (Function.uncurry S)) (hST : ∀ x, Function.Periodic (S x) T) :
    ∃! z : (X → ℝ) × (X → ℝ → ℝ), Continuous z.1 ∧ Continuous (Function.uncurry z.2) ∧
      ∀ x, ContDiff ℝ 2 (z.2 x) ∧ Function.Periodic (z.2 x) T ∧
        (∫ t in 0..T, z.2 x t * v t) = 0 ∧
        ∀ t, deriv (deriv (z.2 x)) t + (p : ℝ) * P t ^ (p - 1) * z.2 x t +
          z.1 x * v t + S x t = 0 := by
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
  have hsol (x : X) := oscillator_trial_solution_iff hp hodd hP hv h₀ hPT hT
    (hS.comp (continuous_const.prodMk continuous_id) : Continuous (S x)) (hST x)
  refine ⟨(fun x => oscillatorTrialCoefficient v (S x) T,
      fun x => oscillatorTrialProfile p P v (S x) T),
    ⟨continuous_oscillatorTrialCoefficient hvc hS, continuous_oscillatorTrialProfile hPc hvc hS,
      fun x => (hsol x _ _).mpr ⟨rfl, rfl⟩⟩, fun z hz => ?_⟩
  exact Prod.ext (funext fun x => ((hsol x _ _).mp (hz.2.2 x)).1)
    (funext fun x => ((hsol x _ _).mp (hz.2.2 x)).2)

end Parameters

end NLW
