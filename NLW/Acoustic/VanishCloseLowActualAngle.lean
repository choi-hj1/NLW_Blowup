module

public import NLW.Acoustic.VanishCloseLowPreSymbol
public import NLW.Acoustic.VanishCloseLowCopyMass

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Tests of the low window which depend on the fast angle

(8.8) and Lemma 8.11. A smooth function of the fast angle and of the ray state, with period `2 π` in
the angle and support in the low window, gives a test of the extraction with all jets jointly
continuous. Its value on the finite face is the function.

* `VanishCloseLowAngleFunction`: the functions.
* `vanishCloseLowAngleTest`: the tests.
* `vanishCloseLowAngleTest_spec`, `vanishCloseLowAngleTest_state`, `vanishCloseLowAngleTest_scales`.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "𝕋" => AddCircle (2 * Real.pi)
local notation "Ray" => (Fin 11 → ℝ)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- The ray coordinates of a phase, a position, a covector and a magnitude. -/
@[expose] def vanishCloseLowRayPoint (p : WeylPhaseAmbient) (y d : Space) (r : ℝ) : Ray :=
  ![p.1.re, p.1.im, p.2.re, p.2.im, y 0, y 1, y 2, d 0, d 1, d 2, r]

/-- Smooth functions of the fast angle and of the ray state, with period `2 π` in the angle, which
vanish where the angular magnitude `2 π r 10` is at least the end `1 / 8` of the low window. -/
structure VanishCloseLowAngleFunction (f : ℝ × Ray → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  periodic : ∀ a r, f (a + 2 * Real.pi, r) = f (a, r)
  support : ∀ a r, 1 / 8 ≤ 2 * Real.pi * r 10 → f (a, r) = 0

/-- The test of the extraction with the fast angle. -/
@[expose] def vanishCloseLowAngleTest (f : ℝ × Ray → ℝ) (x : FastWeylTestAmbient) : ℝ :=
  vanishCloseLowTest (fun r ↦ f (Complex.arg x.1, r)) x.2

private def angleLift (f : ℝ × Ray → ℝ) (x : ℝ × WeylTestAmbient) : ℝ :=
  vanishCloseLowTest (fun r ↦ f (x.1, r)) x.2

theorem contDiff_vanishCloseLowRayPoint :
    ContDiff ℝ ∞ fun x : WeylPhaseAmbient × Space × Space × ℝ ↦
      vanishCloseLowRayPoint x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have hy (i : Fin 3) : ContDiff ℝ ∞ fun x : WeylPhaseAmbient × Space × Space × ℝ ↦ x.2.1 i :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp (contDiff_fst.comp contDiff_snd)
  have hd (i : Fin 3) : ContDiff ℝ ∞ fun x : WeylPhaseAmbient × Space × Space × ℝ ↦ x.2.2.1 i :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  have h₁ : ContDiff ℝ ∞ fun x : WeylPhaseAmbient × Space × Space × ℝ ↦ x.1.1 := by fun_prop
  have h₂ : ContDiff ℝ ∞ fun x : WeylPhaseAmbient × Space × Space × ℝ ↦ x.1.2 := by fun_prop
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact Complex.reCLM.contDiff.comp h₁
  · exact Complex.imCLM.contDiff.comp h₁
  · exact Complex.reCLM.contDiff.comp h₂
  · exact Complex.imCLM.contDiff.comp h₂
  · exact hy 0
  · exact hy 1
  · exact hy 2
  · exact hd 0
  · exact hd 1
  · exact hd 2
  · exact contDiff_snd.comp (contDiff_snd.comp contDiff_snd)

variable {f : ℝ × Ray → ℝ}

private theorem contDiff_angleLift (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (angleLift f) := by
  have hu : ContDiff ℝ ∞ fun x : ℝ × WeylTestAmbient ↦ x.2.2.2.2.1 := by fun_prop
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  by_cases hx : x.2.2.2.2.1 < 1
  · have hk : ContDiffAt ℝ ∞ (fun x : ℝ × WeylTestAmbient ↦ graphJoinCompactMagnitude x.2) x :=
      hu.contDiffAt.div (contDiffAt_const.sub hu.contDiffAt) (sub_pos.mpr hx).ne'
    have hp : ContDiffAt ℝ ∞ (fun x : ℝ × WeylTestAmbient ↦
        (x.2.1, x.2.2.1, x.2.2.2.1, graphJoinCompactMagnitude x.2)) x :=
      ContDiffAt.prodMk (by fun_prop) (ContDiffAt.prodMk (by fun_prop)
        (ContDiffAt.prodMk (by fun_prop) hk))
    have h := (contDiffAt_fst (𝕜 := ℝ) (n := ∞) (p := x)).prodMk
      (contDiff_vanishCloseLowRayPoint.contDiffAt.comp x hp)
    exact ((Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul hu))).contDiffAt).mul (hf.contDiffAt.comp x h)
  · have hx' : (3 / 4 : ℝ) < x.2.2.2.2.1 := by linarith only [not_lt.mp hx]
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const hu.continuous).mem_nhds hx'] with y hy
    exact vanishCloseLowTest_eq_zero _ (le_of_lt hy)

private theorem continuous_slice_jet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : ℝ × F → ℝ} (hQ : ContDiff ℝ ∞ Q) (k : ℕ) :
    Continuous fun w : ℝ × F ↦ iteratedFDeriv ℝ k (fun x ↦ Q (w.1, x)) w.2 := by
  have h (w : ℝ × F) : iteratedFDeriv ℝ k (fun x ↦ Q (w.1, x)) w.2 =
      ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ ↦ ContinuousLinearMap.inr ℝ ℝ F) (iteratedFDeriv ℝ k Q w) := by
    have h₁ : (fun x ↦ Q (w.1, x)) = (fun z ↦ Q ((w.1, 0) + z)) ∘ ContinuousLinearMap.inr ℝ ℝ F := by
      funext x
      simp
    have h₂ : ContDiff ℝ ∞ fun z ↦ Q ((w.1, 0) + z) := hQ.comp (contDiff_const.add contDiff_id)
    rw [h₁, ContinuousLinearMap.iteratedFDeriv_comp_right (n := ∞) _ h₂ _ (by simp),
      iteratedFDeriv_comp_add_left]
    simp only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
    rfl
  simp only [h]
  exact (ContinuousLinearMap.continuous _).comp (hQ.continuous_iteratedFDeriv (by simp))

private theorem isOpenQuotientMap_exp : IsOpenQuotientMap (Circle.exp : ℝ → Circle) :=
  ⟨fun z ↦ ⟨Complex.arg z, Circle.exp_arg z⟩, Circle.exp.continuous,
    isLocalHomeomorph_circleExp.isOpenMap⟩

/-- A function of the angle with period `2 π` does not depend on the representative. -/
theorem VanishCloseLowAngleFunction.eq_of_exp (hf : VanishCloseLowAngleFunction f) {a b : ℝ}
    (h : Circle.exp a = Circle.exp b) (r : Ray) : f (a, r) = f (b, r) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hp : Periodic (fun a ↦ f (a, r)) (2 * Real.pi) := fun a ↦ hf.periodic a r
  rw [hm]
  exact (hp.int_mul m) b

private theorem angleTest_exp (hf : VanishCloseLowAngleFunction f) (a : ℝ) (x : WeylTestAmbient) :
    vanishCloseLowAngleTest f (Circle.exp a, x) = angleLift f (a, x) :=
  congrArg (Real.smoothTransition (3 - 4 * x.2.2.2.1) * ·)
    (hf.eq_of_exp (Circle.exp_arg (Circle.exp a)) _)

/-- The tests are smooth for each angle, and their jets are jointly continuous. -/
theorem vanishCloseLowAngleTest_spec (hf : VanishCloseLowAngleFunction f) :
    Continuous (vanishCloseLowAngleTest f) ∧
      (∀ z, ContDiff ℝ ∞ fun x ↦ vanishCloseLowAngleTest f (z, x)) ∧
      ∀ k : ℕ, Continuous fun w : FastWeylTestAmbient ↦
        iteratedFDeriv ℝ k (fun x ↦ vanishCloseLowAngleTest f (w.1, x)) w.2 := by
  have hq := isOpenQuotientMap_exp.prodMap (IsOpenQuotientMap.id (X := WeylTestAmbient))
  have hL := contDiff_angleLift hf.smooth
  refine ⟨hq.isQuotientMap.continuous_iff.2 ?_, fun z ↦ ?_, fun k ↦
    hq.isQuotientMap.continuous_iff.2 ?_⟩
  · refine hL.continuous.congr fun x ↦ ?_
    exact (angleTest_exp hf x.1 x.2).symm
  · have h : ContDiff ℝ ∞ fun r : Ray ↦ f (Complex.arg z, r) :=
      hf.smooth.comp (contDiff_const.prodMk contDiff_id)
    exact contDiff_vanishCloseLowTest h
  · refine (continuous_slice_jet hL k).congr fun x ↦ ?_
    have h : (fun y ↦ vanishCloseLowAngleTest f (Circle.exp x.1, y)) =
      fun y ↦ angleLift f (x.1, y) := funext fun y ↦ angleTest_exp hf x.1 y
    change _ = iteratedFDeriv ℝ k (fun y ↦ vanishCloseLowAngleTest f (Circle.exp x.1, y)) x.2
    rw [h]

private theorem angleTest_value (hf : VanishCloseLowAngleFunction f) (a : ℝ)
    (p : WeylPhaseAmbient) (y d : Space) {u l : ℝ} (hu : u < 1) :
    vanishCloseLowAngleTest f (Circle.exp a, p, y, d, (u, l)) =
      f (a, vanishCloseLowRayPoint p y d (u / (1 - u))) := by
  rw [angleTest_exp hf]
  change Real.smoothTransition (3 - 4 * u) * f (a, vanishCloseLowRayPoint p y d (u / (1 - u))) = _
  rcases le_or_gt u (1 / 2) with h | h
  · rw [Real.smoothTransition.one_of_one_le (by linarith only [h]), one_mul]
  · rw [hf.support, mul_zero]
    change 1 / 8 ≤ 2 * Real.pi * (u / (1 - u))
    have h₁ : 1 ≤ u / (1 - u) := by
      rw [one_le_div (sub_pos.2 hu)]
      linarith only [h]
    nlinarith only [h₁, Real.two_le_pi]

/-- The value at the coordinates of a magnitude `r ≥ 0` and any second scale. -/
theorem vanishCloseLowAngleTest_scales (hf : VanishCloseLowAngleFunction f) (a : ℝ)
    (p : WeylPhaseAmbient) (y d : Space) {r : ℝ} (hr : 0 ≤ r) (N : ℝ) :
    vanishCloseLowAngleTest f (Circle.exp a, p, y, d, twoScaleCoordinates r N) =
      f (a, vanishCloseLowRayPoint p y d r) := by
  have h1 : 0 < 1 + r := by linarith only [hr]
  have hm : r / (1 + r) / (1 - r / (1 + r)) = r := by field_simp; ring
  have h := angleTest_value hf a p y d (u := r / (1 + r)) (l := r / N / (1 + r / N))
    ((div_lt_one h1).2 (by linarith only))
  rw [hm] at h
  exact h

/-- The value on the finite face is the function at the fast angle and the ray state. -/
theorem vanishCloseLowAngleTest_state {outer : ℝ} (hf : VanishCloseLowAngleFunction f)
    (z : Circle × Carrier outer) (hd : ‖z.2.val.2.2.1‖ = 1)
    (hz : z.2 ∈ graphJoinFiniteLogFace outer) :
    vanishCloseLowAngleTest f (z.1, z.2) =
      f (vanishCloseLowAngle (vanishCloseLowLimitState z).2, (vanishCloseLowLimitState z).1) := by
  obtain ⟨w, x, hx⟩ := z
  let a := vanishCloseLowAngle (vanishCloseLowLimitState (outer := outer) (w, ⟨x, hx⟩)).2
  have ha : Circle.exp a = w := by
    have h := coe_vanishCloseLowAngle (AddCircle.homeomorphCircle'.symm w)
    have h' : AddCircle.homeomorphCircle' ((a : ℝ) : 𝕋) = w := by
      change AddCircle.homeomorphCircle' ((vanishCloseLowAngle
        (AddCircle.homeomorphCircle'.symm w) : ℝ) : 𝕋) = w
      rw [h, Homeomorph.apply_symm_apply]
    exact h'
  have hd' : ‖x.2.2.1‖ = 1 := hd
  have h := angleTest_value hf a x.1 x.2.1 x.2.2.1 (u := x.2.2.2.1) (l := x.2.2.2.2) hz.2
  rw [ha] at h
  refine h.trans (congrArg (fun r ↦ f (a, r)) ?_)
  change _ = graphJoinRayCoordinates graphJoinCompactMagnitude x
  simp only [graphJoinRayCoordinates, hd', inv_one, one_mul]
  rfl

/-- The tests vanish at infinite frequency. -/
theorem vanishCloseLowAngleTest_infinite (f : ℝ × Ray → ℝ) {x : FastWeylTestAmbient}
    (hx : x.2.2.2.2.1 = 1) : vanishCloseLowAngleTest f x = 0 :=
  vanishCloseLowTest_eq_zero _ (by rw [hx]; norm_num)

end NLW
