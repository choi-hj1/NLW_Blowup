module

public import NLW.Acoustic.VanishCloseRayGeomPhase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # First-order budgets of the phase

Theorem 2 (Section 6.4). The structure `RayPhaseBounds` gives, on `-1/4 ≤ κ ≤ K`, one two-sided
bound of the velocity `R` by multiples of `1 / max 1 κ`, and the bounds of the gradient of the
profile on the sphere of radius `J` and of its derivative along the time orbit, in the form of the
first-order budget of the approximate outer profile in the glued seed.
-/

public section

noncomputable section

open Set
open scoped Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Seed" => Angles × ℝ × Space

/-- The first-order budget with the constants `1 / C` and `2 C` of the velocity, for `C ≥ 1`, `Λ ≥ 1`,
`ε ≥ 0`, `α ≥ 0` and `α C ε ≤ 1 / 2`. It includes `α |G_a| ≤ 1 / 2`. -/
theorem outerPhase_budget {ι : Type*} {J K ε Λ d C c α : ℝ} {rate : Angles}
    {center : ι → Metric.sphere (0 : Space) J} {Gc : Seed → ℝ}
    (h : RayPhaseBounds J K ε Λ d C c rate center Gc) (hC : 1 ≤ C) (hΛ : 1 ≤ Λ) (hε : 0 ≤ ε)
    (hα : 0 ≤ α) (hαε : α * (C * ε) ≤ 1 / 2) (θ : Angles) {κ : ℝ} (hκ : κ ∈ Icc (-(1 / 4 : ℝ)) K)
    (n : UnitSphere) :
    let G := rayGeomSlice rate θ Gc
    let q : ℝ × ℝ × Space := (0, κ, (n : Space))
    1 / C / max 1 κ ≤ phaseGraphRadial G q ∧ phaseGraphRadial G q ≤ 2 * C / max 1 κ ∧
      ‖phaseGraphAngularGradient J G 0 κ n‖ ≤ C * ε ∧ |fderiv ℝ G q (1, 0, 0)| ≤ C * ε ∧
      α * |fderiv ℝ G q (1, 0, 0)| ≤ 1 / 2 := by
  intro G q
  have hC₀ : 0 < C := one_pos.trans_le hC
  have hCε : 0 ≤ C * ε := mul_nonneg hC₀.le hε
  obtain ⟨h₁, h₂, -⟩ := h.slow θ κ hκ n
  have hGa : |fderiv ℝ G q (1, 0, 0)| ≤ C * ε :=
    h₁.trans (div_le_self hCε (Real.one_le_rpow hΛ (by norm_num)))
  have hGy : ‖phaseGraphAngularGradient J G 0 κ n‖ ≤ C * ε :=
    h₂.trans (div_le_self hCε (Real.one_le_rpow hΛ (by norm_num)))
  have hR : 1 / C / max 1 κ ≤ phaseGraphRadial G q ∧ phaseGraphRadial G q ≤ 2 * C / max 1 κ := by
    rcases le_total κ 2 with hκ₂ | hκ₂
    · obtain ⟨r₁, r₂, -⟩ := h.near θ κ ⟨hκ.1, hκ₂⟩ n
      have hm : 1 ≤ max 1 κ := le_max_left _ _
      have hm₂ : max 1 κ ≤ 2 := max_le one_le_two hκ₂
      refine ⟨(div_le_self (by positivity) hm).trans r₁, r₂.trans ?_⟩
      rw [le_div_iff₀ (one_pos.trans_le hm), mul_comm 2 C]
      exact mul_le_mul_of_nonneg_left hm₂ hC₀.le
    · obtain ⟨r₁, r₂, -⟩ := h.far θ κ ⟨hκ₂, hκ.2⟩ n
      have hκ₀ : 0 < κ := two_pos.trans_le hκ₂
      rw [max_eq_right (one_le_two.trans hκ₂)]
      refine ⟨by rw [div_div]; exact r₁, r₂.trans ?_⟩
      exact div_le_div_of_nonneg_right (by linarith only [hC₀]) hκ₀.le
  exact ⟨hR.1, hR.2, hGy, hGa, (mul_le_mul_of_nonneg_left hGa hα).trans hαε⟩

end NLW
