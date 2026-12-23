module

public import NLW.Oscillator.TrialProjectionRecursion

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Ring

/-! # Angle differentiation and translation projection for trial corrections -/

public section

open MeasureTheory Set
open scoped ContDiff

namespace NLW

variable {E : Type*}

private def angleDifferentiableAt (t : ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | DifferentiableAt ℝ f t}
  zero_mem' := differentiableAt_const _
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.const_smul c

private noncomputable def angleDerivAt (t : ℝ) : angleDifferentiableAt t →ₗ[ℝ] ℝ where
  toFun f := deriv f.val t
  map_add' f g := deriv_add f.property g.property
  map_smul' c f := deriv_const_smul c f.property

private theorem exists_angleDerivAt_extension (t : ℝ) :
    ∃ L : (ℝ → ℝ) →ₗ[ℝ] ℝ, ∀ f, DifferentiableAt ℝ f t → L f = deriv f t := by
  obtain ⟨L, hL⟩ := (angleDerivAt t).exists_extend
  refine ⟨L, fun f hf => ?_⟩
  exact DFunLike.congr_fun hL (⟨f, hf⟩ : angleDifferentiableAt t)

/-- A rational-linear realization of angle differentiation on the formal coefficient
space. At each angle, a linear extension is chosen from the subspace of functions
differentiable there. Its values on differentiable fibers are independent of the choice. -/
noncomputable def trialAngleDerivative : (E → ℝ → ℝ) →ₗ[ℚ] (E → ℝ → ℝ) :=
  LinearMap.pi fun x => LinearMap.pi fun t =>
    ((exists_angleDerivAt_extension t).choose.restrictScalars ℚ).comp (LinearMap.proj x)

/-- The realized angle operator agrees pointwise with the analytic derivative
where the angle fiber is differentiable. -/
theorem trialAngleDerivative_apply {U : E → ℝ → ℝ} {x : E} {t : ℝ}
    (h : DifferentiableAt ℝ (U x) t) : trialAngleDerivative U x t = deriv (U x) t := by
  change (exists_angleDerivAt_extension t).choose (U x) = deriv (U x) t
  exact (exists_angleDerivAt_extension t).choose_spec (U x) h

namespace TrialFormalData

variable {J : Type*} [AddCommGroup J] [Module ℚ J]

/-- Equip the formal coefficient data with the realized angle operator. -/
@[expose] noncomputable def withTrialAngle (D : TrialFormalData (E → ℝ → ℝ) J) :
    TrialFormalData (E → ℝ → ℝ) J :=
  { D with angle := trialAngleDerivative }

/-- Supplies the angle realization input of the finite-jet recursion theorem. -/
theorem withTrialAngle_angle_eq_deriv (D : TrialFormalData (E → ℝ → ℝ) J)
    (U : E → ℝ → ℝ) (x : E) (hU : Differentiable ℝ (U x)) :
    D.withTrialAngle.angle U x = deriv (U x) :=
  funext fun t => trialAngleDerivative_apply (hU t)

end TrialFormalData

section Mixed

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

private theorem hasDerivAt_angleIntegral {f : ℝ → G} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun b => ∫ u in 0..b, f u) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

/-- Slow differentiation commutes with angular differentiation of a primitive of
a jointly differentiable family. The full slow order is retained. -/
theorem hasDerivAt_iteratedFDeriv_of_angle_primitive {k : ℕ} {F A : E → ℝ → G}
    (hF : ContDiff ℝ k (Function.uncurry F)) (hA₀ : ContDiff ℝ k (fun y => A y 0))
    (hA : ∀ y t, HasDerivAt (A y) (F y t) t) (x : E) (t : ℝ) :
    HasDerivAt (fun b => iteratedFDeriv ℝ k (fun y => A y b) x)
      (iteratedFDeriv ℝ k (fun y => F y t) x) t := by
  have hprim (b : ℝ) : (fun y => A y b) = fun y => A y 0 + ∫ u in 0..b, F y u := by
    funext y
    have hf : Continuous (F y) := hF.continuous.comp (continuous_const.prodMk continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hA y u)
      (hf.intervalIntegrable _ _), add_sub_cancel]
  have hdiff (b : ℝ) : ContDiff ℝ k (fun y => ∫ u in 0..b, F y u) :=
    (contDiff_neutral_intervalIntegral hF).comp (contDiff_id.prodMk contDiff_const)
  have hj : Continuous (fun u => iteratedFDeriv ℝ k (fun y => F y u) x) := by
    apply (contDiff_iteratedFDeriv_angle_section (m := 0) (k := k) _ x).continuous
    simpa only [zero_add] using hF
  have he (b : ℝ) : iteratedFDeriv ℝ k (fun y => A y b) x =
      iteratedFDeriv ℝ k (fun y => A y 0) x +
        ∫ u in 0..b, iteratedFDeriv ℝ k (fun y => F y u) x := by
    rw [hprim b]
    change iteratedFDeriv ℝ k ((fun y => A y 0) + (fun y => ∫ u in 0..b, F y u)) x = _
    rw [iteratedFDeriv_add_apply hA₀.contDiffAt (hdiff b).contDiffAt,
      iteratedFDeriv_neutral_intervalIntegral hF]
  rw [funext he]
  exact (hasDerivAt_angleIntegral hj t).const_add _

/-- The first angular derivative of a periodic profile has the full joint slow
regularity of its second angular derivative. -/
theorem contDiff_angle_deriv_of_periodic {k : ℕ} {T : ℝ} {W : E → ℝ → ℝ}
    (hT : T ≠ 0) (hPer : ∀ x, Function.Periodic (W x) T)
    (hW : ∀ x, ContDiff ℝ 2 (W x))
    (h₂ : ContDiff ℝ k (fun z : E × ℝ => deriv (deriv (W z.1)) z.2)) :
    ContDiff ℝ k (fun z : E × ℝ => deriv (W z.1) z.2) := by
  let F := fun x t => deriv (deriv (W x)) t
  let A := fun x t => ∫ u in 0..t, F x u
  have hF : ContDiff ℝ k (Function.uncurry F) := h₂
  have hA : ContDiff ℝ k (Function.uncurry A) := contDiff_neutral_intervalIntegral hF
  have hD (x : E) : ContDiff ℝ 1 (deriv (W x)) := (hW x).deriv'
  have hW' (x : E) (t : ℝ) : deriv (W x) t = deriv (W x) 0 + A x t := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => ((hD x).differentiable (by decide) u).hasDerivAt)
      (((hD x).deriv' : ContDiff ℝ 0 (deriv (deriv (W x)))).continuous.intervalIntegrable 0 t)
    change A x t = _ at h
    rw [h, add_sub_cancel]
  have hW'₀ (x : E) : deriv (W x) 0 = -(∫ t in 0..T, A x t) / T := by
    have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => ((hW x).differentiable (by decide) t).hasDerivAt)
      ((hD x).continuous.intervalIntegrable 0 T)
    have hend : W x T = W x 0 := by simpa only [zero_add] using hPer x 0
    rw [hend, sub_self, show deriv (W x) = _ from funext (hW' x)] at hd
    have ha : Continuous (A x) :=
      hA.continuous.comp (continuous_const.prodMk continuous_id)
    rw [intervalIntegral.integral_add (f := fun _ => deriv (W x) 0) (g := A x)
      (continuous_const.intervalIntegrable _ _) (ha.intervalIntegrable _ _), intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_comm T] at hd
    exact (eq_div_iff hT).mpr (eq_neg_of_add_eq_zero_left hd)
  have hproj : ContDiff ℝ k (fun x => ∫ t in 0..T, A x t) :=
    (contDiff_neutral_intervalIntegral hA).comp (contDiff_id.prodMk contDiff_const)
  have hrep : (fun z : E × ℝ => deriv (W z.1) z.2) =
      fun z => -(∫ t in 0..T, A z.1 t) / T + A z.1 z.2 := by
    funext z
    rw [hW', hW'₀]
  rw [hrep]
  exact ((hproj.comp contDiff_fst).neg.div_const T).add hA

end Mixed

section Corrector

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p : ℕ} {P v : ℝ → ℝ} {T : ℝ}

private theorem contDiff_trial_oscillator_pair (k : ℕ)
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t) :
    ContDiff ℝ k P ∧ ContDiff ℝ k v := by
  induction k with
  | zero =>
    exact ⟨contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt),
      contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt)⟩
  | succ k ih =>
    have hdP : deriv P = v := funext fun t => (hP t).deriv
    have hdv : deriv v = fun t => -(P t ^ p) := funext fun t => (hv t).deriv
    push_cast
    exact ⟨contDiff_succ_iff_deriv.mpr ⟨fun t => (hP t).differentiableAt, by simp, hdP ▸ ih.2⟩,
      contDiff_succ_iff_deriv.mpr ⟨fun t => (hv t).differentiableAt, by simp,
        hdv ▸ (ih.1.pow p).neg⟩⟩

private theorem contDiff_trial_deriv {k : ℕ} {U : E → ℝ → ℝ}
    (hU : ContDiff ℝ (↑(k + 1) : ℕ∞ω) (Function.uncurry U)) :
    ContDiff ℝ k (fun z : E × ℝ => deriv (U z.1) z.2) := by
  have hD : ContDiff ℝ k (fderiv ℝ (Function.uncurry U)) :=
    hU.fderiv_right (by push_cast; exact le_rfl)
  let L := ContinuousLinearMap.apply ℝ ℝ ((0, 1) : E × ℝ)
  have he (z : E × ℝ) : deriv (U z.1) z.2 = L (fderiv ℝ (Function.uncurry U) z) := by
    have ha : HasDerivAt (fun t : ℝ => (z.1, t)) ((0, 1) : E × ℝ) z.2 := by
      simpa using ((hasDerivAt_const z.2 z.1).hasFDerivAt.prodMk
        (hasDerivAt_id z.2).hasFDerivAt).hasDerivAt
    have h := (hU.differentiable (by simp)
      z).hasFDerivAt
    exact (h.comp_hasDerivAt z.2 ha).deriv
  simp_rw [he]
  exact L.contDiff.comp hD

/-- Joint regularity of the canonical trial profile includes its first two angle
derivatives at the full slow order of the source. -/
theorem contDiff_oscillatorTrialProfile_angle_derivs {k : ℕ} {S : E → ℝ → ℝ}
    (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0 ∨ v 0 ≠ 0) (hPT : Function.Periodic P T) (hT : 0 < T)
    (hS : ContDiff ℝ k (Function.uncurry S)) (hST : ∀ x, Function.Periodic (S x) T) :
    let W := fun x => oscillatorTrialProfile p P v (S x) T
    ContDiff ℝ k (Function.uncurry W) ∧
      ContDiff ℝ k (fun z : E × ℝ => deriv (W z.1) z.2) ∧
      ContDiff ℝ k (fun z : E × ℝ => deriv (deriv (W z.1)) z.2) ∧
      ∀ x, ContDiff ℝ 2 (W x) := by
  let W := fun x => oscillatorTrialProfile p P v (S x) T
  let b := fun x => oscillatorTrialCoefficient v (S x) T
  let F := fun x t => -(b x * v t + S x t)
  obtain ⟨hPk, hvk⟩ := contDiff_trial_oscillator_pair k hP hv
  have hweighted : ContDiff ℝ k (Function.uncurry (fun x t => S x t * v t)) :=
    hS.mul (hvk.comp contDiff_snd)
  have hi : ContDiff ℝ k (fun x => ∫ t in 0..T, S x t * v t) :=
    (contDiff_neutral_intervalIntegral hweighted).comp (contDiff_id.prodMk contDiff_const)
  have hb : ContDiff ℝ k b := hi.neg.div_const _
  have hF : ContDiff ℝ k (Function.uncurry F) :=
    (((hb.comp contDiff_fst).mul (hvk.comp contDiff_snd)).add hS).neg
  have hW : ContDiff ℝ k (Function.uncurry W) :=
    contDiff_uncurry_oscillatorNeutralInverse hPk hvk hF T
  have hsol (x : E) :=
    (oscillator_trial_solution_iff hp hodd hP hv h₀ hPT hT
      (hS.continuous.comp (continuous_const.prodMk continuous_id) : Continuous (S x))
      (hST x) (b x) (W x)).mpr ⟨rfl, rfl⟩
  have he : (fun z : E × ℝ => deriv (deriv (W z.1)) z.2) =
      fun z => F z.1 z.2 - ((p : ℝ) * P z.2 ^ (p - 1)) * W z.1 z.2 := by
    funext z
    have h := (hsol z.1).2.2.2 z.2
    change deriv (deriv (W z.1)) z.2 + (p : ℝ) * P z.2 ^ (p - 1) * W z.1 z.2 +
      b z.1 * v z.2 + S z.1 z.2 = 0 at h
    dsimp only [F]
    linear_combination h
  have h₂ : ContDiff ℝ k (fun z : E × ℝ => deriv (deriv (W z.1)) z.2) := by
    rw [he]
    exact hF.sub ((contDiff_const.mul ((hPk.comp contDiff_snd).pow _)).mul hW)
  exact ⟨hW, contDiff_angle_deriv_of_periodic hT.ne' (fun x => (hsol x).2.1)
    (fun x => (hsol x).1) h₂, h₂, fun x => (hsol x).1⟩

private theorem contDiff_angle_jet_of_two {j k : ℕ} {W : E → ℝ → ℝ}
    (hW₂ : ContDiff ℝ (↑(k + j) : ℕ∞ω)
      (fun z : E × ℝ => deriv (deriv (W z.1)) z.2)) :
    ContDiff ℝ k (fun z : E × ℝ => iteratedDeriv (j + 2) (W z.1) z.2) := by
  induction j generalizing k with
  | zero =>
    simpa only [Nat.zero_add, Nat.add_zero, iteratedDeriv_succ, iteratedDeriv_zero] using hW₂
  | succ j ih =>
    have h := ih (k := k + 1) (by
      rwa [show k + 1 + j = k + (j + 1) by omega])
    have hd := contDiff_trial_deriv (U := fun x => iteratedDeriv (j + 2) (W x)) h
    simpa only [show j + 1 + 2 = (j + 2) + 1 by omega, iteratedDeriv_succ] using hd

private theorem iteratedDeriv_iteratedFDeriv_of_two {m k j : ℕ} {W : E → ℝ → ℝ}
    (hk : k ≤ m) (hj : j ≤ m - k + 2)
    (hW : ContDiff ℝ m (Function.uncurry W))
    (hW₁ : ContDiff ℝ m (fun z : E × ℝ => deriv (W z.1) z.2))
    (hW₂ : ContDiff ℝ m (fun z : E × ℝ => deriv (deriv (W z.1)) z.2))
    (hfiber : ∀ x, ContDiff ℝ 2 (W x)) (x : E) (t : ℝ) :
    iteratedDeriv j (fun u => iteratedFDeriv ℝ k (fun y => W y u) x) t =
      iteratedFDeriv ℝ k (fun y => iteratedDeriv j (W y) t) x := by
  have hjoint (i : ℕ) (hi : i ≤ m - k + 2) :
      ContDiff ℝ k (fun z : E × ℝ => iteratedDeriv i (W z.1) z.2) := by
    rcases i with _ | _ | i
    · simp only [iteratedDeriv_zero]
      exact (hW.of_le (by exact_mod_cast hk) : ContDiff ℝ k (Function.uncurry W))
    · simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hW₁.of_le (by exact_mod_cast hk)
    · exact contDiff_angle_jet_of_two (hW₂.of_le
        (by exact_mod_cast (show k + i ≤ m by omega)))
  induction j generalizing t with
  | zero => simp only [iteratedDeriv_zero]
  | succ j ih =>
    have hle : j ≤ m - k + 2 := by omega
    have hA₀ : ContDiff ℝ k (fun y => iteratedDeriv j (W y) 0) :=
      (hjoint j hle).comp (contDiff_id.prodMk contDiff_const)
    have hA (y : E) (u : ℝ) : HasDerivAt (iteratedDeriv j (W y))
        (iteratedDeriv (j + 1) (W y) u) u := by
      rw [iteratedDeriv_succ]
      apply DifferentiableAt.hasDerivAt
      rcases j with _ | _ | j
      · simpa only [iteratedDeriv_zero] using (hfiber y).differentiable (by decide) u
      · simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
          (show ContDiff ℝ 1 (deriv (W y)) from (hfiber y).deriv').differentiable (by decide) u
      · have h := contDiff_angle_jet_of_two (k := 1) (j := j) (hW₂.of_le
          (by exact_mod_cast (show 1 + j ≤ m by omega)))
        exact (h.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide) u
    have hd := hasDerivAt_iteratedFDeriv_of_angle_primitive
      (F := fun y => iteratedDeriv (j + 1) (W y)) (A := fun y => iteratedDeriv j (W y))
      (hjoint (j + 1) hj) hA₀ hA x t
    rw [iteratedDeriv_succ, funext (ih hle)]
    exact hd.deriv

/-- Slow Fréchet derivatives commute with every angle derivative of the canonical
profile in the finite source budget, including the two extra angle orders. -/
theorem iteratedDeriv_iteratedFDeriv_oscillatorTrialProfile {m k j : ℕ}
    {S : E → ℝ → ℝ} (hk : k ≤ m) (hj : j ≤ m - k + 2)
    (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0 ∨ v 0 ≠ 0) (hPT : Function.Periodic P T) (hT : 0 < T)
    (hS : ContDiff ℝ m (Function.uncurry S)) (hST : ∀ x, Function.Periodic (S x) T)
    (x : E) (t : ℝ) :
    let W := fun y => oscillatorTrialProfile p P v (S y) T
    iteratedDeriv j (fun u => iteratedFDeriv ℝ k (fun y => W y u) x) t =
      iteratedFDeriv ℝ k (fun y => iteratedDeriv j (W y) t) x := by
  let W := fun y => oscillatorTrialProfile p P v (S y) T
  obtain ⟨hW, hW₁, hW₂, hfiber⟩ :=
    contDiff_oscillatorTrialProfile_angle_derivs hp hodd hP hv h₀ hPT hT hS hST
  exact iteratedDeriv_iteratedFDeriv_of_two (W := W) hk hj hW hW₁ hW₂ hfiber x t

end Corrector

section Pairing

variable {p : ℕ} {P v : ℝ → ℝ} {T : ℝ}

/-- The normalized mean over one angle period. -/
@[expose] noncomputable def trialAngleMean (T : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ t in 0..T, f t) / T

/-- The scalar trial correction is the negative ratio of the normalized source
pairing and the normalized squared mass of the translation mode. -/
theorem oscillatorTrialCoefficient_eq_neg_mean_div_mean {S : ℝ → ℝ} (hT : T ≠ 0) :
    oscillatorTrialCoefficient v S T =
      -trialAngleMean T (fun t => S t * v t) / trialAngleMean T (fun t => v t ^ 2) := by
  simp only [oscillatorTrialCoefficient, trialAngleMean, ← neg_div, div_div_div_cancel_right₀ hT]

/-- The normalized translation mass is positive for a nontrivial oscillator. -/
theorem oscillator_trial_translation_mean_pos
    (hodd : Odd p) (hP : ∀ t, HasDerivAt P (v t) t)
    (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0 ∨ v 0 ≠ 0) (hPT : Function.Periodic P T) (hT : 0 < T) :
    0 < trialAngleMean T (fun t => v t ^ 2) :=
  div_pos (oscillator_neutral_mass_pos hodd hP hv h₀ hPT hT) hT

/-- The corrected forcing has zero normalized translation pairing. -/
theorem oscillatorTrialCoefficient_translation_mean_eq_zero {S : ℝ → ℝ}
    (hodd : Odd p) (hP : ∀ t, HasDerivAt P (v t) t)
    (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0 ∨ v 0 ≠ 0) (hPT : Function.Periodic P T) (hT : 0 < T)
    (hS : Continuous S) :
    trialAngleMean T (fun t => (oscillatorTrialCoefficient v S T * v t + S t) * v t) = 0 := by
  have hvc := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
  have hM := (oscillator_neutral_mass_pos hodd hP hv h₀ hPT hT).ne'
  unfold trialAngleMean
  simp_rw [add_mul, mul_assoc, ← pow_two]
  rw [intervalIntegral.integral_add (f := fun t => oscillatorTrialCoefficient v S T * v t ^ 2)
    (g := fun t => S t * v t) (((hvc.pow 2).const_mul _).intervalIntegrable _ _)
    ((hS.mul hvc).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    oscillatorTrialCoefficient, div_mul_cancel₀ _ hM, neg_add_cancel, zero_div]

/-- The canonical periodic profile has zero normalized translation pairing. -/
theorem oscillatorTrialProfile_translation_mean_eq_zero {S : ℝ → ℝ}
    (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0 ∨ v 0 ≠ 0) (hPT : Function.Periodic P T) (hT : 0 < T)
    (hS : Continuous S) (hST : Function.Periodic S T) :
    trialAngleMean T (fun t => oscillatorTrialProfile p P v S T t * v t) = 0 := by
  have h := (oscillator_trial_solution_iff hp hodd hP hv h₀ hPT hT hS hST
    (oscillatorTrialCoefficient v S T) (oscillatorTrialProfile p P v S T)).mpr ⟨rfl, rfl⟩
  rw [trialAngleMean, h.2.2.1, zero_div]

/-- The formal angle linearization with the realized derivative has zero normalized
pairing with the translation mode on any twice differentiable periodic profile. -/
theorem TrialFormalData.withTrialAngle_linearization_translation_mean_eq_zero
    {J : Type*} [AddCommGroup J] [Module ℚ J]
    (D : TrialFormalData (E → ℝ → ℝ) J)
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (hPT : Function.Periodic P T) {W : E → ℝ → ℝ} (x : E)
    (hW : ContDiff ℝ 2 (W x)) (hWT : Function.Periodic (W x) T) :
    trialAngleMean T (fun t => D.withTrialAngle.angleLinearization p (fun _ => P) W x t
      * v t) = 0 := by
  let q := fun t => (p : ℝ) * P t ^ (p - 1)
  let F := fun t => deriv (deriv (W x)) t + q t * W x t
  have hPc := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
  have hD : ContDiff ℝ 1 (deriv (W x)) := hW.deriv'
  have hDD : ContDiff ℝ 0 (deriv (deriv (W x))) := hD.deriv'
  have hF : Continuous F :=
    hDD.continuous.add (((hPc.pow _).const_mul _).mul hW.continuous)
  have hW' := hW.differentiable (by decide)
  have hG := oscillator_neutral_forcing_orthogonal (T := T) hP hv hPT hF hWT
    (fun t => ⟨hW' t, ((hD.differentiable (by decide) t).hasDerivAt).congr_deriv
      (by simp only [F, q, add_sub_cancel_right])⟩)
  let D' := D.withTrialAngle
  have h₁ := D.withTrialAngle_angle_eq_deriv W x hW'
  have h₂ := D.withTrialAngle_angle_eq_deriv (D'.angle W) x
    (h₁ ▸ hD.differentiable (by decide))
  have he (t : ℝ) : D'.angleLinearization p (fun _ => P) W x t = F t := by
    change D'.angle (D'.angle W) x t + q t * W x t = F t
    rw [h₂, h₁]
  change (∫ t in 0..T, D'.angleLinearization p (fun _ => P) W x t * v t) / T = 0
  simp only [he, hG, zero_div]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every slow jet of the canonical periodic profile has zero normalized
translation pairing, obtained by differentiating its normalization. -/
theorem oscillatorTrialProfile_slowJet_translation_mean_eq_zero {k : ℕ}
    {S : E → ℝ → ℝ} (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0 ∨ v 0 ≠ 0) (hPT : Function.Periodic P T) (hT : 0 < T)
    (hS : ContDiff ℝ k (Function.uncurry S)) (hST : ∀ x, Function.Periodic (S x) T) (x : E) :
    let W := fun y => oscillatorTrialProfile p P v (S y) T
    T⁻¹ • (∫ t in 0..T, v t • iteratedFDeriv ℝ k (fun y => W y t) x) = 0 := by
  let W := fun y => oscillatorTrialProfile p P v (S y) T
  obtain ⟨hW, _, _, _⟩ :=
    contDiff_oscillatorTrialProfile_angle_derivs hp hodd hP hv h₀ hPT hT hS hST
  have hvk := (contDiff_trial_oscillator_pair k hP hv).2
  have hF : ContDiff ℝ k (Function.uncurry (fun y t => v t • W y t)) :=
    (hvk.comp contDiff_snd).smul hW
  have hI : ContDiff ℝ k (fun y => ∫ t in 0..T, v t • W y t) :=
    (contDiff_neutral_intervalIntegral hF).comp (contDiff_id.prodMk contDiff_const)
  have hzero : (fun y => T⁻¹ • (∫ t in 0..T, v t • W y t)) = 0 := by
    funext y
    have hnorm : trialAngleMean T (fun t => W y t * v t) = 0 :=
      oscillatorTrialProfile_translation_mean_eq_zero (S := S y) hp hodd hP hv h₀ hPT hT
        (hS.continuous.comp (continuous_const.prodMk continuous_id)) (hST y)
    simpa only [trialAngleMean, div_eq_mul_inv, smul_eq_mul, mul_comm (v _),
      mul_comm T⁻¹, Pi.zero_apply] using hnorm
  have he : (∫ t in 0..T, v t • iteratedFDeriv ℝ k (fun y => W y t) x) =
      ∫ t in 0..T, iteratedFDeriv ℝ k (fun y => v t • W y t) x := by
    apply intervalIntegral.integral_congr
    intro t _
    have hWt : ContDiff ℝ k (fun y => W y t) := hW.comp (contDiff_id.prodMk contDiff_const)
    exact (iteratedFDeriv_const_smul_apply' hWt.contDiffAt).symm
  change T⁻¹ • (∫ t in 0..T, v t • iteratedFDeriv ℝ k (fun y => W y t) x) = 0
  rw [he, ← iteratedFDeriv_neutral_intervalIntegral hF,
    ← iteratedFDeriv_const_smul_apply' hI.contDiffAt, hzero, iteratedFDeriv_zero, Pi.zero_apply]

end Pairing

end NLW
