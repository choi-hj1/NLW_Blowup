module

public import NLW.Acoustic.RayPhasePassageNear
public import NLW.Acoustic.FinitePhysicalTensorSolution

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Linarith

/-! # Closeness at unit directions in the order of variables of the outer solution

Corollary 6.4, the limit `δ → 0`. The outer solutions are functions of the height `κ`, the time
angles and the position, in this order, and the profiles of the base family are functions of the
angles, the height and the position. The closeness `RayPhaseNear` of two profiles is read here from
the outer solutions.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Seed" => Angles × ℝ × Space
local notation "P" => AcousticPhysicalSectionPoint

/-- The exchange of the height and the time angles. -/
private def swapPoint : Seed ≃ₗᵢ[ℝ] P where
  toFun q := (q.2.1, q.1, q.2.2)
  invFun q := (q.2.1, q.1, q.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := max_left_comm _ _ _

/-- Let the functions `U` and `U₀` of the height, the angles and the position agree, near every
point with `-1/4 ≤ κ ≤ K` and unit direction and at unit directions, with functions `F` and `F₀`
which are `C²` there, and let the derivatives of `F - F₀` of order one and two at the point be at
most `τ`. Then the profiles obtained by exchanging the height and the angles are `τ`-close in the
sense of `RayPhaseNear`. -/
theorem rayPhaseNear_of_slow {K τ : ℝ} {U U₀ : P → ℝ}
    (h : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ n : UnitSphere, ∃ F F₀ : P → ℝ,
      ContDiffAt ℝ 2 F (κ, θ, (n : Space)) ∧ ContDiffAt ℝ 2 F₀ (κ, θ, (n : Space)) ∧
        (∀ᶠ q in 𝓝 ((κ, θ, (n : Space)) : P), ‖q.2.2‖ = 1 → U q = F q ∧ U₀ q = F₀ q) ∧
        ∀ i ∈ Icc 1 2, ‖iteratedFDeriv ℝ i (fun q ↦ F q - F₀ q) (κ, θ, (n : Space))‖ ≤ τ) :
    RayPhaseNear K τ (fun q ↦ U (q.2.1, q.1, q.2.2)) (fun q ↦ U₀ (q.2.1, q.1, q.2.2)) := by
  intro θ κ hκ n
  obtain ⟨F, F₀, h₁, h₂, h₃, h₄⟩ := h θ κ hκ n
  refine ⟨F ∘ swapPoint, F₀ ∘ swapPoint, ?_⟩
  intro p
  have hs : swapPoint p = (κ, θ, (n : Space)) := rfl
  have hc : ContDiff ℝ 2 swapPoint := swapPoint.contDiff
  have c₁ : ContDiffAt ℝ 2 (F ∘ swapPoint) p := h₁.comp p hc.contDiffAt
  have c₂ : ContDiffAt ℝ 2 (F₀ ∘ swapPoint) p := h₂.comp p hc.contDiffAt
  have ht : Tendsto swapPoint (𝓝 p) (𝓝 (κ, θ, (n : Space))) := swapPoint.continuous.tendsto p
  have hD (i : ℕ) (hi : i ∈ Icc 1 2) :
      ‖iteratedFDeriv ℝ i (fun q ↦ (F ∘ swapPoint) q - (F₀ ∘ swapPoint) q) p‖ ≤ τ :=
    (swapPoint.norm_iteratedFDeriv_comp_right (𝕜 := ℝ) (fun q ↦ F q - F₀ q) p i).trans_le (h₄ i hi)
  refine ⟨c₁, c₂, (ht.eventually h₃).mono fun q hq hn ↦ hq hn, ?_, ?_⟩
  · have := hD 1 ⟨le_rfl, one_le_two⟩
    rwa [norm_iteratedFDeriv_one, fderiv_fun_sub (c₁.differentiableAt (by simp))
      (c₂.differentiableAt (by simp))] at this
  · have h₅ := hD 2 ⟨one_le_two, le_rfl⟩
    have he : fderiv ℝ (fun q ↦ (F ∘ swapPoint) q - (F₀ ∘ swapPoint) q) =ᶠ[𝓝 p]
        fun q ↦ fderiv ℝ (F ∘ swapPoint) q - fderiv ℝ (F₀ ∘ swapPoint) q := by
      filter_upwards [c₁.eventually (by simp), c₂.eventually (by simp)] with q q₁ q₂
      exact fderiv_fun_sub (q₁.differentiableAt (by simp)) (q₂.differentiableAt (by simp))
    have d₁ := (c₁.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have d₂ := (c₂.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, he.fderiv_eq,
      fderiv_fun_sub d₁ d₂] at h₅
    exact h₅

end NLW
