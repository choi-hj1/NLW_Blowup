module

public import NLW.Acoustic.GraphTrialActualPhase
public import NLW.Acoustic.FullWave
public import NLW.Oscillator.TrialAngleRealization

/-! # Angle realization for the graph trial

Angle derivatives of the formal trial coefficients are realized on the
regular slices used in the finite expansion.
-/

public section

open Finset
open scoped ContDiff

namespace NLW

local notation "ST" => ℝ × Space
local notation "A" => ST → ℝ → ℝ

variable {α δ : ℝ} {ψ₀ : ST → ℝ}
variable {drift slowWave : (k : ℕ) → ℕ → (Fin k → A) → (A →ₗ[ℚ] A)}

local notation "D" => (graphTrialPhaseFormalData α δ ψ₀ trialAngleDerivative drift slowWave)
local notation "ev" => (fun t x => graphTrialPhaseEval x t)

/-- On a twice continuously differentiable angle slice, the formal angle
operator and its square represent the first two analytic derivatives. -/
theorem graphTrialPhaseEval_angle_deriv_eq {u : A} {x : ST}
    (hu : ContDiff ℝ 2 (u x)) :
    (fun t => ev t x ((D).angle u)) = deriv (u x) ∧
      (fun t => ev t x ((D).angle ((D).angle u))) = deriv (deriv (u x)) := by
  have h₁ : ((D).angle u) x = deriv (u x) :=
    funext fun t => trialAngleDerivative_apply (hu.differentiable (by decide) t)
  have h₂ : Differentiable ℝ (((D).angle u) x) := h₁ ▸ hu.differentiable_deriv_two
  have h₃ : ((D).angle ((D).angle u)) x = deriv (((D).angle u) x) :=
    funext fun t => trialAngleDerivative_apply (h₂ t)
  change ((D).angle u) x = _ ∧ ((D).angle ((D).angle u)) x = _
  exact ⟨h₁, h₃.trans (congrArg deriv h₁)⟩

/-- The realization of the two angle derivatives requires regularity only for
the coefficient slices up to the truncation order. -/
theorem hasDerivAt_graphTrialPhaseEval_angle_of_contDiff {N : ℕ} {U : ℕ → A}
    (hU : ∀ m ≤ N, ∀ x, ContDiff ℝ 2 (U m x)) :
    ∀ m ≤ N, ∀ t x,
      HasDerivAt (fun η => ev η x (U m)) (ev t x ((D).angle (U m))) t ∧
      HasDerivAt (fun η => ev η x ((D).angle (U m)))
        (ev t x ((D).angle ((D).angle (U m)))) t := by
  intro m hm t x
  obtain ⟨h₁, h₂⟩ := graphTrialPhaseEval_angle_deriv_eq (α := α) (δ := δ) (ψ₀ := ψ₀)
    (drift := drift) (slowWave := slowWave) (hU m hm x)
  rw [show ev t x ((D).angle (U m)) = deriv (U m x) t from congrFun h₁ t,
    h₁, show ev t x ((D).angle ((D).angle (U m))) = deriv (deriv (U m x)) t from congrFun h₂ t]
  exact ⟨((hU m hm x).differentiable (by decide) t).hasDerivAt,
    ((hU m hm x).differentiable_deriv_two t).hasDerivAt⟩

/-- The finite profile polynomial realizes both angle derivatives by applying
the formal angle map coefficientwise. -/
theorem hasDerivAt_trialProfilePolynomial_graphTrialPhaseEval {N : ℕ} {U : ℕ → A}
    (hU : ∀ m ≤ N, ∀ x, ContDiff ℝ 2 (U m x)) (t : ℝ) (q : ST × ℝ) :
    HasDerivAt (fun η => trialProfilePolynomial N (fun m η x => ev η x (U m)) η q)
      (trialProfilePolynomial N (fun m η x => ev η x ((D).angle (U m))) t q) t ∧
    HasDerivAt (fun η => trialProfilePolynomial N (fun m η x => ev η x ((D).angle (U m))) η q)
      (trialProfilePolynomial N (fun m η x => ev η x ((D).angle ((D).angle (U m)))) t q) t := by
  have h := hasDerivAt_graphTrialPhaseEval_angle_of_contDiff (α := α) (δ := δ) (ψ₀ := ψ₀)
    (drift := drift) (slowWave := slowWave) hU
  unfold trialProfilePolynomial
  exact ⟨HasDerivAt.fun_sum fun m hm =>
      (h m (Nat.lt_succ_iff.mp (mem_range.mp hm)) t q.1).1.const_mul _,
    HasDerivAt.fun_sum fun m hm =>
      (h m (Nat.lt_succ_iff.mp (mem_range.mp hm)) t q.1).2.const_mul _⟩

/-- At a translated slow point the finite profile can be restricted to the
physical scale and fast angle while taking its derivatives in the
independent angle variable. -/
theorem hasDerivAt_trialProfilePolynomial_graphTrialPhaseEval_clock
    {N : ℕ} {U : ℕ → A} (hU : ∀ m ≤ N, ∀ x, ContDiff ℝ 2 (U m x))
    (h b : ℝ) (x : ST) :
    let a := x.1 + b
    let q := ((a, x.2), acousticScale h δ a)
    let t := acousticFastPhase h δ a
    HasDerivAt (fun η => trialProfilePolynomial N (fun m η z => ev η z (U m)) η q)
      (trialProfilePolynomial N (fun m η z => ev η z ((D).angle (U m))) t q) t ∧
    HasDerivAt (fun η => trialProfilePolynomial N (fun m η z => ev η z ((D).angle (U m))) η q)
      (trialProfilePolynomial N (fun m η z => ev η z ((D).angle ((D).angle (U m)))) t q) t :=
  hasDerivAt_trialProfilePolynomial_graphTrialPhaseEval hU _ _

variable {p : ℕ} {P v : ℝ → ℝ} {L : ℝ} {S : A}

/-- Evaluation of the canonically projected oscillator profile and its first
two formal angle derivatives has joint regularity at the full source order. -/
theorem contDiff_graphTrialPhaseEval_oscillatorTrialProfile {k : ℕ}
    (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0 ∨ v 0 ≠ 0) (hPL : Function.Periodic P L) (hL : 0 < L)
    (hS : ContDiff ℝ k (Function.uncurry S)) (hSL : ∀ x, Function.Periodic (S x) L) :
    let W := fun x => oscillatorTrialProfile p P v (S x) L
    ContDiff ℝ k (fun z : ST × ℝ => ev z.2 z.1 W) ∧
      ContDiff ℝ k (fun z : ST × ℝ => ev z.2 z.1 ((D).angle W)) ∧
      ContDiff ℝ k (fun z : ST × ℝ => ev z.2 z.1 ((D).angle ((D).angle W))) ∧
      ∀ x, ContDiff ℝ 2 (W x) := by
  let W := fun x => oscillatorTrialProfile p P v (S x) L
  obtain ⟨hW, hW₁, hW₂, hFiber⟩ :=
    contDiff_oscillatorTrialProfile_angle_derivs hp hodd hP hv h₀ hPL hL hS hSL
  have hEq (x : ST) := graphTrialPhaseEval_angle_deriv_eq (α := α) (δ := δ) (ψ₀ := ψ₀)
    (drift := drift) (slowWave := slowWave) (u := W) (hFiber x)
  change ContDiff ℝ k (Function.uncurry W) ∧
    ContDiff ℝ k (fun z : ST × ℝ => ev z.2 z.1 ((D).angle W)) ∧
    ContDiff ℝ k (fun z : ST × ℝ => ev z.2 z.1 ((D).angle ((D).angle W))) ∧ _
  refine ⟨hW, ?_, ?_, hFiber⟩
  · rw [show (fun z : ST × ℝ => ev z.2 z.1 ((D).angle W)) =
        (fun z => deriv (W z.1) z.2) from funext fun z => congrFun (hEq z.1).1 z.2]
    exact hW₁
  · rw [show (fun z : ST × ℝ => ev z.2 z.1 ((D).angle ((D).angle W))) =
        (fun z => deriv (deriv (W z.1)) z.2) from funext fun z => congrFun (hEq z.1).2 z.2]
    exact hW₂

/-- Slow jets of the oscillator profile differentiate in the angle by taking
the same slow jets of the corresponding formal angle coefficients. -/
theorem hasDerivAt_iteratedFDeriv_graphTrialPhaseEval_oscillatorTrialProfile {k : ℕ}
    (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0 ∨ v 0 ≠ 0) (hPL : Function.Periodic P L) (hL : 0 < L)
    (hS : ContDiff ℝ k (Function.uncurry S)) (hSL : ∀ x, Function.Periodic (S x) L)
    (x : ST) (t : ℝ) :
    let W := fun y => oscillatorTrialProfile p P v (S y) L
    let W₁ := (D).angle W
    let W₂ := (D).angle W₁
    HasDerivAt (fun η => iteratedFDeriv ℝ k (fun y => ev η y W) x)
      (iteratedFDeriv ℝ k (fun y => ev t y W₁) x) t ∧
    HasDerivAt (fun η => iteratedFDeriv ℝ k (fun y => ev η y W₁) x)
      (iteratedFDeriv ℝ k (fun y => ev t y W₂) x) t := by
  let W := fun y => oscillatorTrialProfile p P v (S y) L
  obtain ⟨hW, hW₁, hW₂, hFiber⟩ :=
    contDiff_graphTrialPhaseEval_oscillatorTrialProfile (α := α) (δ := δ) (ψ₀ := ψ₀)
      (drift := drift) (slowWave := slowWave) hp hodd hP hv h₀ hPL hL hS hSL
  have hAngle := hasDerivAt_graphTrialPhaseEval_angle_of_contDiff
    (α := α) (δ := δ) (ψ₀ := ψ₀) (drift := drift) (slowWave := slowWave)
    (N := 0) (U := fun _ => W) (fun _ _ => hFiber) 0 le_rfl
  exact ⟨hasDerivAt_iteratedFDeriv_of_angle_primitive hW₁
      (hW.comp (contDiff_id.prodMk contDiff_const)) (fun y η => (hAngle η y).1) x t,
    hasDerivAt_iteratedFDeriv_of_angle_primitive hW₂
      (hW₁.comp (contDiff_id.prodMk contDiff_const)) (fun y η => (hAngle η y).2) x t⟩

/-- The oscillator profile and both formal angle derivatives retain the
source regularity after slow time translation and evaluation on the
physical clock. The degree factor is evaluated at the same slow time. -/
theorem contDiff_graphTrialPhaseEval_oscillatorTrialProfile_clock {k : ℕ}
    (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0 ∨ v 0 ≠ 0) (hPL : Function.Periodic P L) (hL : 0 < L)
    (hS : ContDiff ℝ k (Function.uncurry S)) (hSL : ∀ x, Function.Periodic (S x) L)
    (h b : ℝ) (m : ℕ) :
    let W := fun x => oscillatorTrialProfile p P v (S x) L
    let q := fun x : ST => ((x.1 + b, x.2), acousticFastPhase h δ (x.1 + b))
    let c := fun x : ST => acousticScale h δ (x.1 + b) ^ m
    ContDiff ℝ k (fun x => c x * ev (q x).2 (q x).1 W) ∧
      ContDiff ℝ k (fun x => c x * ev (q x).2 (q x).1 ((D).angle W)) ∧
      ContDiff ℝ k (fun x => c x * ev (q x).2 (q x).1 ((D).angle ((D).angle W))) := by
  obtain ⟨hW, hW₁, hW₂, _⟩ :=
    contDiff_graphTrialPhaseEval_oscillatorTrialProfile (α := α) (δ := δ) (ψ₀ := ψ₀)
      (drift := drift) (slowWave := slowWave) hp hodd hP hv h₀ hPL hL hS hSL
  have ha : ContDiff ℝ k (fun x : ST => x.1 + b) := contDiff_fst.add contDiff_const
  have hθ : ContDiff ℝ k (acousticFastPhase h δ) := by
    change ContDiff ℝ k (fun a : ℝ => acousticFastPhase h δ a)
    by_cases hd : δ = 0
    · simp only [acousticFastPhase, ite_eq_left hd]
      exact contDiff_id.div_const h
    · simp only [acousticFastPhase, ite_eq_right hd]
      exact (contDiff_const.mul contDiff_id).exp.div_const (δ * h)
  have hq := (ha.prodMk contDiff_snd).prodMk (hθ.comp ha)
  have hc : ContDiff ℝ k (fun x : ST => acousticScale h δ (x.1 + b) ^ m) :=
    (contDiff_const.mul ((contDiff_const.mul ha).exp)).pow m
  exact ⟨hc.mul (hW.comp hq), hc.mul (hW₁.comp hq), hc.mul (hW₂.comp hq)⟩

end NLW
