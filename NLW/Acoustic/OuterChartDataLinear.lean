module

public import NLW.Acoustic.OuterChartDataIncident

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The linear part of the flat equation on the outgoing potential

Section 4.3, the proof of Lemma 4.5: the linear flat operator in the scaled radius commutes with
sums and constant factors, annihilates the affine term, reduces on the slowly varying mean to the
slow Laplacian, and is computed on the leading primitives. The two free traces are treated in
`OuterChartDataTrace`.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {J Λ N : ℕ} {ε : ℝ} {F G : OutgoingJetPoint → ℝ} {x : OutgoingJetPoint}

/-- Two flat derivatives as an entry of the second derivative. -/
theorem outerChart_outgoingFlatD_two (hF : ContDiffAt ℝ ∞ F x) (v w : OutgoingJetPoint) :
    outgoingFlatD v (outgoingFlatD w F) x = fderiv ℝ (fderiv ℝ F) x v w := by
  have hd := ((hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h := hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) w x)
  have h₁ := congrArg (fun L : OutgoingJetPoint →L[ℝ] ℝ ↦ L v) h.fderiv
  refine h₁.trans ?_
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]

private noncomputable def form (J Λ : ℕ) (ε r : ℝ)
    (H : OutgoingJetPoint →L[ℝ] OutgoingJetPoint →L[ℝ] ℝ) : ℝ :=
  2 * (1 + ε * r - 1) * H outgoingFlatRadial outgoingFlatRadial +
    2 * H (outgoingFlatTime J) outgoingFlatRadial +
    (∑ k : Fin 2, H (outgoingFlatSpatial J Λ ε k) (outgoingFlatSpatial J Λ ε k)) / 2

private theorem linear_eq_form (hF : ContDiffAt ℝ ∞ F x) :
    outgoingParticularLinear J Λ ε 1 F x = form J Λ ε x.1 (fderiv ℝ (fderiv ℝ F) x) := by
  unfold outgoingParticularLinear form
  simp only [outerChart_outgoingFlatD_two hF]

private theorem eventually_differentiable (hF : ContDiffAt ℝ ∞ F x) :
    ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ F z :=
  ((hF.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono fun _ h ↦
    h.differentiableAt (by simp)

private theorem second_differentiableAt (hF : ContDiffAt ℝ ∞ F x) :
    DifferentiableAt ℝ (fderiv ℝ F) x :=
  (hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)

theorem outerChartLinear_congr (h : F =ᶠ[𝓝 x] G) :
    outgoingParticularLinear J Λ ε 1 F x = outgoingParticularLinear J Λ ε 1 G x := by
  have h₁ (v : OutgoingJetPoint) : outgoingFlatD v F =ᶠ[𝓝 x] outgoingFlatD v G :=
    h.fderiv.mono fun z hz ↦ congrArg (fun L : OutgoingJetPoint →L[ℝ] ℝ ↦ L v) hz
  have h₂ (v w : OutgoingJetPoint) : outgoingFlatD v (outgoingFlatD w F) x =
      outgoingFlatD v (outgoingFlatD w G) x :=
    congrArg (fun L : OutgoingJetPoint →L[ℝ] ℝ ↦ L v) (h₁ w).fderiv_eq
  unfold outgoingParticularLinear
  simp only [h₂]

theorem outerChartLinear_add (hF : ContDiffAt ℝ ∞ F x) (hG : ContDiffAt ℝ ∞ G x) :
    outgoingParticularLinear J Λ ε 1 (fun z ↦ F z + G z) x =
      outgoingParticularLinear J Λ ε 1 F x + outgoingParticularLinear J Λ ε 1 G x := by
  have he : fderiv ℝ (fun z ↦ F z + G z) =ᶠ[𝓝 x] fun z ↦ fderiv ℝ F z + fderiv ℝ G z := by
    filter_upwards [eventually_differentiable hF, eventually_differentiable hG] with z h₁ h₂
    exact fderiv_fun_add h₁ h₂
  have h : fderiv ℝ (fderiv ℝ fun z ↦ F z + G z) x =
      fderiv ℝ (fderiv ℝ F) x + fderiv ℝ (fderiv ℝ G) x :=
    he.fderiv_eq.trans (fderiv_fun_add (second_differentiableAt hF) (second_differentiableAt hG))
  rw [linear_eq_form hF, linear_eq_form hG, linear_eq_form (hF.add hG), h]
  have ha (A B : OutgoingJetPoint →L[ℝ] OutgoingJetPoint →L[ℝ] ℝ) (v w : OutgoingJetPoint) :
      (A + B) v w = A v w + B v w := rfl
  unfold form
  simp only [ha, Fin.sum_univ_two]
  ring

theorem outerChartLinear_const_mul (hF : ContDiffAt ℝ ∞ F x) (c : ℝ) :
    outgoingParticularLinear J Λ ε 1 (fun z ↦ c * F z) x =
      c * outgoingParticularLinear J Λ ε 1 F x := by
  have he : fderiv ℝ (fun z ↦ c * F z) =ᶠ[𝓝 x] fun z ↦ c • fderiv ℝ F z := by
    filter_upwards [eventually_differentiable hF] with z h₁
    exact fderiv_const_mul h₁ c
  have h : fderiv ℝ (fderiv ℝ fun z ↦ c * F z) x = c • fderiv ℝ (fderiv ℝ F) x :=
    he.fderiv_eq.trans (fderiv_fun_const_smul (second_differentiableAt hF) c)
  rw [linear_eq_form hF, linear_eq_form (contDiffAt_const.mul hF), h]
  have ha (A : OutgoingJetPoint →L[ℝ] OutgoingJetPoint →L[ℝ] ℝ) (v w : OutgoingJetPoint) :
      (c • A) v w = c * A v w := rfl
  unfold form
  simp only [ha, Fin.sum_univ_two]
  ring

theorem outerChartLinear_zero : outgoingParticularLinear J Λ ε 1 (fun _ ↦ 0) x = 0 := by
  have h := outerChartLinear_const_mul (J := J) (Λ := Λ) (ε := ε) (x := x)
    (contDiffAt_const (c := (0 : ℝ))) 0
  simpa only [mul_zero, zero_mul] using h

theorem outerChartLinear_sum {κ : Type*} (s : Finset κ) {F : κ → OutgoingJetPoint → ℝ}
    (hF : ∀ k ∈ s, ContDiffAt ℝ ∞ (F k) x) :
    outgoingParticularLinear J Λ ε 1 (fun z ↦ ∑ k ∈ s, F k z) x =
      ∑ k ∈ s, outgoingParticularLinear J Λ ε 1 (F k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using outerChartLinear_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [outerChartLinear_add (hF a (Finset.mem_insert_self a s)) (ContDiffAt.sum fun k hk ↦
      hF k (Finset.mem_insert_of_mem hk)), ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)]

/-- The affine term of the potential does not contribute. -/
theorem outerChartLinear_affine (a b : ℝ) :
    outgoingParticularLinear J Λ ε 1 (fun z ↦ a * z.1 + b) x = 0 := by
  have h (w : OutgoingJetPoint) : outgoingFlatD w (fun z : OutgoingJetPoint ↦ a * z.1 + b) =
      fun _ ↦ a * w.1 := by
    funext z
    have h₁ := (((ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ))).hasFDerivAt
      (x := z)).const_mul a).add_const b
    exact congrArg (fun L : OutgoingJetPoint →L[ℝ] ℝ ↦ L w) h₁.fderiv
  have h₂ (v w : OutgoingJetPoint) :
      outgoingFlatD v (outgoingFlatD w fun z : OutgoingJetPoint ↦ a * z.1 + b) x = 0 := by
    rw [h w]
    unfold outgoingFlatD
    rw [(hasFDerivAt_const (𝕜 := ℝ) (a * w.1) x).fderiv]
    rfl
  unfold outgoingParticularLinear
  simp only [h₂, mul_zero, Finset.sum_const_zero, zero_div, add_zero]

/-- The Laplacian in the slow position. -/
@[expose] noncomputable def outerChartSlowLaplacian (g : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ :=
  ∑ k : Fin 2, fderiv ℝ (fderiv ℝ g) y (outgoingFlatSlow k).2.1 (outgoingFlatSlow k).2.1

/-- On a function of the slow position only the slow Laplacian remains. -/
theorem outerChartLinear_slow {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    outgoingParticularLinear J Λ ε 1 (fun z ↦ g z.2.1) x =
      ε ^ 2 * (outerChartSlowLaplacian g x.2.1 / 2) := by
  let π : OutgoingJetPoint →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _)
  have h₁ (w z : OutgoingJetPoint) :
      outgoingFlatD w (fun z : OutgoingJetPoint ↦ g z.2.1) z = fderiv ℝ g (π z) (π w) :=
    congrArg (fun L : OutgoingJetPoint →L[ℝ] ℝ ↦ L w)
      (((hg.differentiable (by simp) (π z)).hasFDerivAt).comp z π.hasFDerivAt).fderiv
  have hd : DifferentiableAt ℝ (fderiv ℝ g) (π x) :=
    ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) _
  have h₂ (v w : OutgoingJetPoint) :
      outgoingFlatD v (outgoingFlatD w fun z : OutgoingJetPoint ↦ g z.2.1) x =
        fderiv ℝ (fderiv ℝ g) (π x) (π v) (π w) := by
    rw [show outgoingFlatD w (fun z : OutgoingJetPoint ↦ g z.2.1) = _ from funext (h₁ w)]
    have h := (hd.hasFDerivAt.comp x π.hasFDerivAt).clm_apply
      (hasFDerivAt_const (𝕜 := ℝ) (π w) x)
    refine (congrArg (fun L : OutgoingJetPoint →L[ℝ] ℝ ↦ L v) h.fderiv).trans ?_
    simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
    rfl
  have hr : π outgoingFlatRadial = 0 := rfl
  have hs (k : Fin 2) : π (outgoingFlatSpatial J Λ ε k) = ε • (outgoingFlatSlow k).2.1 :=
    zero_add _
  have ha (φ : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ) : (ε • φ) v = ε * φ v := rfl
  unfold outgoingParticularLinear outerChartSlowLaplacian
  simp only [h₂, hr, hs, map_zero, map_smul, ha, smul_eq_mul, Fin.sum_univ_two]
  change _ = ε ^ 2 * ((fderiv ℝ (fderiv ℝ g) (π x) _ _ + fderiv ℝ (fderiv ℝ g) (π x) _ _) / 2)
  ring

/-- The flat operator on one leading primitive at its transported phase: the
principal part vanishes. -/
theorem outerChartLinear_primitive {lam : ℝ × ℝ → ℝ} (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
    (hlam : ContDiff ℝ ∞ lam) (hrange : ∀ y, lam y ∈ Icc (0 : ℝ) 1) (hε : ε ≠ 0)
    (hx : x ∈ outgoingJetDomain ε 1) (i : AngularIndex N) :
    outgoingParticularLinear (10 * N) Λ ε 1 (fun z ↦ outgoingAngularPrimitive N Λ lam i
        (1 + ε * z.1, z.2.1, outgoingAngularPhase N Λ ε i (1 + ε * z.1) z.2.2)) x =
      ε * outgoingIncidentOrderOneLinear (1 + ε * x.1) (angularTemporal N i)
          (angularWaveVector N Λ i) (incidentAmplitude N Λ lam) x.2.1
          (outgoingAngularPhase N Λ ε i (1 + ε * x.1) x.2.2) +
        ε ^ 2 * outgoingPairQuadraticCorrection (outerChartSingle (outgoingAngularPrimitive N Λ lam i))
          (outgoingPairChart N Λ ε 1 i i x) := by
  have hN₀ : 0 < N := (by decide : 0 < (2457600 : ℕ)).trans_le hN
  have hΛR : (0 : ℝ) < Λ := Nat.cast_pos.mpr ((by decide : 0 < (4 : ℕ)).trans_le hΛ)
  have hF : ContDiffAt ℝ ∞ (outerChartSingle (outgoingAngularPrimitive N Λ lam i))
      (outgoingPairChart N Λ ε 1 i i x) := contDiffAt_outerChartSingle
    (contDiffAt_outgoingAngularPrimitive hN hΛR hlam hrange i (le_of_lt hx))
  have h := outgoing_particular_linear_pair_expansion hN₀ hΛR hε i i hx hF
  dsimp only at h
  rw [principal_outerChartSingle, zero_add] at h
  refine (Eq.trans rfl h).trans ?_
  congr 2
  exact linearCorrection_outerChartPrimitive hN hΛ hlam hrange i hx

end NLW
