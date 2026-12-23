module

public import NLW.Acoustic.VanishCloseHighFaceIdentity

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The brackets of the signed equation in the compact chart

Section 8.7, (8.13) on the face `k = ∞`: the bracket of the root of the metric with the test of the
relative magnitude is the chart function `highChartRoot`. For the momentum `⟨B, ξ⟩`, needed in the
slow derivative, this file computes the gradients.

* `hasFDerivAt_highRootAt`: the derivative of the root of the metric.
* `highPoisson_root_test`: the bracket of the root.
* `highMomentumAt_gradients`: the gradients of the momentum.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "RayR" => ResolvedRayPhase Space
local notation "eb" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {b : Fin 3 → Fin 3 → FT → ℝ} {B : FT → Space} {θ : TorusPhase} {h R ν r t : ℝ}

/-- The derivative of the root of the metric at a fixed time, where `1 + quad` is positive. -/
theorem hasFDerivAt_highRootAt (hb : ∀ i j, Differentiable ℝ (b i j)) {w : Space × Space}
    (hw : 0 < 1 + HighChart.quad (fun i j ↦ b i j (t, w.1)) w.2) :
    ∃ D : Space × Space →L[ℝ] ℝ, HasFDerivAt (highRootAt b t) D w ∧
      ∀ v, D v = (HighChart.quad (fun i j ↦ fderiv ℝ (b i j) (t, w.1) (0, v.1)) w.2 +
        ∑ i, ∑ j, b i j (t, w.1) * (w.2 i * v.2 j + w.2 j * v.2 i)) / (2 * highRootAt b t w) := by
  let β (i j : Fin 3) : Space × Space →L[ℝ] ℝ := (fderiv ℝ (b i j) (t, w.1)).comp
    ((0 : Space × Space →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ Space Space))
  let p (i : Fin 3) : Space × Space →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ Space Space)
  have hβ (i j : Fin 3) : HasFDerivAt (fun w : Space × Space ↦ b i j (t, w.1)) (β i j) w :=
    ((hb i j) (t, w.1)).hasFDerivAt.comp w ((hasFDerivAt_const t w).prodMk hasFDerivAt_fst)
  have hp (i : Fin 3) : HasFDerivAt (fun w : Space × Space ↦ w.2 i) (p i) w := (p i).hasFDerivAt
  have hq : HasFDerivAt (fun w : Space × Space ↦ 1 + HighChart.quad (fun i j ↦ b i j (t, w.1)) w.2)
      (∑ i, ∑ j, (b i j (t, w.1) • (w.2 i • p j + w.2 j • p i) + (w.2 i * w.2 j) • β i j)) w := by
    refine HasFDerivAt.const_add _ ?_
    unfold HighChart.quad
    exact HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
      (hβ i j).mul ((hp i).mul (hp j))
  refine ⟨_, hq.sqrt hw.ne', fun v ↦ ?_⟩
  have hs : (∑ i, ∑ j, (b i j (t, w.1) • (w.2 i • p j + w.2 j • p i) + (w.2 i * w.2 j) • β i j)) v =
      ∑ i, ∑ j, (b i j (t, w.1) * (w.2 i * v.2 j + w.2 j * v.2 i) +
        w.2 i * w.2 j * fderiv ℝ (b i j) (t, w.1) (0, v.1)) := by
    simp only [Fin.sum_univ_three]
    rfl
  refine (congrArg (1 / (2 * highRootAt b t w) * ·) hs).trans ?_
  rw [one_div_mul_eq_div]
  congr 1
  simp only [HighChart.quad, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private theorem basis_apply (i j : Fin 3) : (eb i) j = if j = i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp

/-- The covector gradient of the root of the metric is the fibre vector of the chart. -/
theorem fiberVector_highRootAt (hr : 0 < r) {w : Space × Space} {D : Space × Space →L[ℝ] ℝ}
    (hD : ∀ v, D v = (HighChart.quad (fun i j ↦ fderiv ℝ (b i j) (t, w.1) (0, v.1)) (r • w.2) +
      ∑ i, ∑ j, b i j (t, w.1) * ((r • w.2) i * v.2 j + (r • w.2) j * v.2 i)) /
        (2 * highRootAt b t (w.1, r • w.2))) :
    vanishCloseFiberVector D = (highChartAt b B θ h R ν r t w).fiber := by
  unfold vanishCloseFiberVector HighChart.fiber
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [hD, highRootAt_eq (B := B) (θ := θ) (h := h) (R := R) (ν := ν) hr]
  have hz : HighChart.quad (fun i j ↦ fderiv ℝ (b i j) (t, w.1) (0, (0 : Space))) (r • w.2) = 0 := by
    have h0 (i j : Fin 3) : fderiv ℝ (b i j) (t, w.1) (0, (0 : Space)) = 0 := map_zero _
    simp only [HighChart.quad, h0, zero_mul, Finset.sum_const_zero]
  change (HighChart.quad (fun i j ↦ fderiv ℝ (b i j) (t, w.1) (0, (0 : Space))) (r • w.2) + _) / _ = _
  have hsum : (∑ k, ∑ j, b k j (t, w.1) * ((r • w.2) k * (eb i) j + (r • w.2) j * (eb i) k)) =
      r * ∑ j, (b i j (t, w.1) + b j i (t, w.1)) * w.2 j := by
    simp only [basis_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    fin_cases i <;> simp <;> ring
  rw [hz, zero_add]
  change (∑ k, ∑ j, b k j (t, w.1) * ((r • w.2) k * (eb i) j + (r • w.2) j * (eb i) k)) / _ = _
  rw [hsum, show 2 * (r * (highChartAt b B θ h R ν r t w).length) =
    r * (2 * (highChartAt b B θ h R ν r t w).length) by ring, mul_div_mul_left _ _ hr.ne']
  rfl

/-- The position gradient of the root of the metric is `r` times the base vector of the chart. -/
theorem baseVector_highRootAt (hr : 0 < r) {w : Space × Space} {D : Space × Space →L[ℝ] ℝ}
    (hD : ∀ v, D v = (HighChart.quad (fun i j ↦ fderiv ℝ (b i j) (t, w.1) (0, v.1)) (r • w.2) +
      ∑ i, ∑ j, b i j (t, w.1) * ((r • w.2) i * v.2 j + (r • w.2) j * v.2 i)) /
        (2 * highRootAt b t (w.1, r • w.2))) :
    vanishCloseBaseVector D = r • (highChartAt b B θ h R ν r t w).base := by
  unfold vanishCloseBaseVector HighChart.base
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul]
  congr 1
  rw [hD, highRootAt_eq (B := B) (θ := θ) (h := h) (R := R) (ν := ν) hr]
  have hz : (∑ i, ∑ j, b i j (t, w.1) * ((r • w.2) i * (0 : Space) j + (r • w.2) j *
      (0 : Space) i)) = 0 := by
    simp only [PiLp.zero_apply, mul_zero, add_zero, Finset.sum_const_zero]
  change (HighChart.quad (fun i j ↦ fderiv ℝ (b i j) (t, w.1) (0, eb k)) (r • w.2) +
    ∑ i, ∑ j, b i j (t, w.1) * ((r • w.2) i * (0 : Space) j + (r • w.2) j * (0 : Space) i)) / _ = _
  rw [hz, add_zero, quad_smul]
  change r ^ 2 * HighChart.quad (fun i j ↦ fderiv ℝ (b i j) (t, w.1) (0, eb k)) w.2 / _ =
    r * (HighChart.quad (fun i j ↦ fderiv ℝ (b i j) (t, w.1) (0, eb k)) w.2 / _)
  rw [show 2 * (r * (highChartAt b B θ h R ν r t w).length) =
    r * (2 * (highChartAt b B θ h R ν r t w).length) by ring, pow_two, mul_assoc,
    mul_div_mul_left _ _ hr.ne', mul_div_assoc]

private theorem coord_vector (a : Fin 3 → ℝ) (i : Fin 3) :
    (∑ k, a k • eb k : Space) i = a i := by
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basis_apply]
  fin_cases i <;> simp

private theorem inner_vector (a : Fin 3 → ℝ) (v : Space) :
    ⟪(∑ k, a k • eb k : Space), v⟫_ℝ = ∑ k, a k * v k := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coord_vector]
  exact mul_comm _ _

/-- The bracket of two symbols through their gradients. -/
theorem highPoisson_eq_inner (H Λ : Space × Space → ℝ) (w : Space × Space) :
    vanishCloseHighPoisson H Λ w =
      ⟪vanishCloseFiberVector (fderiv ℝ H w), vanishCloseBaseVector (fderiv ℝ Λ w)⟫_ℝ -
        ⟪vanishCloseBaseVector (fderiv ℝ H w), vanishCloseFiberVector (fderiv ℝ Λ w)⟫_ℝ := by
  unfold vanishCloseHighPoisson vanishCloseFiberVector vanishCloseBaseVector
  rw [inner_vector, inner_vector, ← Finset.sum_sub_distrib]
  simp only [coord_vector]

section Brackets

variable (hb : ∀ i j, Differentiable ℝ (b i j)) (hh : 0 < h) (hR : 0 < R) (hr : 0 < r) {c : ℝ}
  (hc : 0 < c) {f : RayR → ℝ} (hf : Differentiable ℝ f) {w : Space × Space} (hx : w.2 ≠ 0)
  (hw : 0 < 1 + HighChart.quad (fun i j ↦ b i j (t, w.1)) (r • w.2))

include hb hw in
/-- The root of the metric is differentiable, with the gradients of the chart. -/
theorem highRootAt_gradients (hr : 0 < r) :
    DifferentiableAt ℝ (highRootAt b t) (w.1, r • w.2) ∧
    vanishCloseFiberVector (fderiv ℝ (highRootAt b t) (w.1, r • w.2)) =
      (highChartAt b B θ h R ν r t w).fiber ∧
    vanishCloseBaseVector (fderiv ℝ (highRootAt b t) (w.1, r • w.2)) =
      r • (highChartAt b B θ h R ν r t w).base := by
  obtain ⟨D, hD, hDv⟩ := hasFDerivAt_highRootAt (w := (w.1, r • w.2)) hb hw
  refine ⟨hD.differentiableAt, ?_, ?_⟩
  · rw [hD.fderiv]
    exact fiberVector_highRootAt hr hDv
  · rw [hD.fderiv]
    exact baseVector_highRootAt hr hDv

include hb hh hR hr hc hf hx hw

/-- The bracket of a symbol with the test in the chart variables. -/
theorem highPoisson_test {H : Space × Space → ℝ} {φ β : Space}
    (hφ : vanishCloseFiberVector (fderiv ℝ H (w.1, r • w.2)) = φ)
    (hβ : vanishCloseBaseVector (fderiv ℝ H (w.1, r • w.2)) = r • β) :
    let g := highChartAt b B θ h R ν r t w
    vanishCloseHighPoisson H (vanishCloseHighProduct (vanishCloseFrequencyCutoff R) f θ (c * h)
        (highRootAt b t)) (w.1, r • w.2) =
      g.cutoff * fderiv ℝ f (g.point c) (0, φ, g.radius c * (1 - g.radius c) *
        ((⟪φ, g.base⟫_ℝ - ⟪β, g.fiber⟫_ℝ) / g.length), -g.turn β) -
          f (g.point c) * g.cutoffDeriv β := by
  intro g
  have hΛ₀ : 0 < highRootAt b t (w.1, r • w.2) := Real.sqrt_pos.mpr hw
  obtain ⟨hΛ, hΛf, hΛb⟩ := highRootAt_gradients (B := B) (θ := θ) (h := h) (R := R) (ν := ν) hb hw hr
  have hκ : DifferentiableAt ℝ (vanishCloseFrequencyCutoff R) (r • w.2) :=
    (contDiff_vanishCloseFrequencyCutoff hR).differentiable (by simp) _
  have h₁ := (highPoisson_highProduct (H := H) (θ := θ) (a := c * h) (w := (w.1, r • w.2)) hκ hf hΛ
    (smul_ne_zero hr.ne' hx) (mul_pos hc hh).le hΛ₀).2
  have hl : highRootAt b t (w.1, r • w.2) = r * g.length := highRootAt_eq hr w
  have hl₀ : 0 < g.length := pos_of_mul_pos_right (hl ▸ hΛ₀) hr.le
  have hp : (θ, (w.1, r • w.2).1, c * h * highRootAt b t (w.1, r • w.2) /
      (1 + c * h * highRootAt b t (w.1, r • w.2)), ‖(w.1, r • w.2).2‖⁻¹ • (w.1, r • w.2).2) =
        g.point c := by
    change (θ, w.1, _, ‖r • w.2‖⁻¹ • (r • w.2)) = (θ, w.1, g.radius c, ‖w.2‖⁻¹ • w.2)
    rw [highChartAt_direction hr, highChartAt_radius hh hr]
  have hrad : c * h / (1 + c * h * highRootAt b t (w.1, r • w.2)) ^ 2 *
      vanishCloseHighPoisson H (highRootAt b t) (w.1, r • w.2) = g.radius c * (1 - g.radius c) *
        ((⟪φ, g.base⟫_ℝ - ⟪β, g.fiber⟫_ℝ) / g.length) := by
    rw [highPoisson_eq_inner, hφ, hβ, hΛf, hΛb, real_inner_smul_right, real_inner_smul_left,
      ← mul_sub, highChartAt_radius hh hr, hl]
    have hd : 0 < 1 + c * h * (r * g.length) := by positivity
    field_simp
    ring
  rw [h₁, hp, hrad]
  change vanishCloseFrequencyCutoff R (r • w.2) * fderiv ℝ f (g.point c) (0,
    vanishCloseFiberVector (fderiv ℝ H (w.1, r • w.2)), _,
      -vanishCloseDirectionDeriv (r • w.2) (vanishCloseBaseVector (fderiv ℝ H (w.1, r • w.2)))) -
    f (g.point c) * fderiv ℝ (vanishCloseFrequencyCutoff R) (r • w.2)
      (vanishCloseBaseVector (fderiv ℝ H (w.1, r • w.2))) = _
  rw [hφ, hβ, highChartAt_turn (b := b) (B := B) (θ := θ) (h := h) (R := R) (ν := ν) (t := t) hr w,
    highChartAt_cutoffDeriv (b := b) (B := B) (θ := θ) (h := h) (ν := ν) (t := t) hR hr w,
    ← highChartAt_cutoff (b := b) (B := B) (θ := θ) (h := h) (ν := ν) (t := t) hR hr w]

/-- Section 8.7, (8.13) on the face `k = ∞`: the bracket of the root of the metric with the test is
the chart function `highChartRoot`. -/
theorem highPoisson_root_test : vanishCloseHighPoisson (highRootAt b t)
    (vanishCloseHighProduct (vanishCloseFrequencyCutoff R) f θ (c * h) (highRootAt b t))
      (w.1, r • w.2) = highChartRoot c f (highChartAt b B θ h R ν r t w) := by
  obtain ⟨-, hΛf, hΛb⟩ := highRootAt_gradients (B := B) (θ := θ) (h := h) (R := R) (ν := ν) hb hw hr
  rw [highPoisson_test hb hh hR hr hc hf hx hw hΛf hΛb, real_inner_comm, sub_self, zero_div, mul_zero]
  rfl

end Brackets

/-- The momentum symbol at a fixed time. -/
@[expose] def highMomentumAt (B : FT → Space) (t : ℝ) (w : Space × Space) : ℝ :=
  ∑ i : Fin 3, B (t, w.1) i * w.2 i

/-- The gradients of the momentum. -/
theorem highMomentumAt_gradients (hB : Differentiable ℝ B) (w : Space × Space) :
    DifferentiableAt ℝ (highMomentumAt B t) (w.1, r • w.2) ∧
    vanishCloseFiberVector (fderiv ℝ (highMomentumAt B t) (w.1, r • w.2)) = B (t, w.1) ∧
    vanishCloseBaseVector (fderiv ℝ (highMomentumAt B t) (w.1, r • w.2)) =
      r • (highChartAt b B θ h R ν r t w).momentum := by
  let i₂ : Space × Space →L[ℝ] FT :=
    (0 : Space × Space →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ Space Space)
  have h₁ : HasFDerivAt (fun v : Space × Space ↦ B (t, v.1)) ((fderiv ℝ B (t, w.1)).comp i₂)
      (w.1, r • w.2) :=
    (hB (t, w.1)).hasFDerivAt.comp (w.1, r • w.2)
      ((hasFDerivAt_const t (w.1, r • w.2)).prodMk hasFDerivAt_fst)
  have hi : highMomentumAt B t = fun v ↦ ⟪B (t, v.1), v.2⟫_ℝ := by
    funext v
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hD := h₁.inner ℝ (hasFDerivAt_snd (𝕜 := ℝ) (p := (w.1, r • w.2)))
  rw [← hi] at hD
  have hv (v : Space × Space) : fderiv ℝ (highMomentumAt B t) (w.1, r • w.2) v =
      ⟪B (t, w.1), v.2⟫_ℝ + ⟪fderiv ℝ B (t, w.1) (0, v.1), r • w.2⟫_ℝ := by
    rw [hD.fderiv]
    rfl
  refine ⟨hD.differentiableAt, ?_, ?_⟩
  · unfold vanishCloseFiberVector
    simp only [hv]
    have h0 : fderiv ℝ B (t, w.1) (0, (0 : Space)) = 0 := map_zero _
    simp only [h0, inner_zero_left, add_zero]
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) ((eb).sum_repr' (B (t, w.1)))
    rw [real_inner_comm]
  · unfold vanishCloseBaseVector HighChart.momentum
    simp only [hv, inner_zero_right, zero_add]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, real_inner_smul_right]
    rfl

end NLW
