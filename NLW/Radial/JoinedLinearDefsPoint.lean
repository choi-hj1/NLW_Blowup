module

public import NLW.Radial.JoinedLinearDefsCompare
public import NLW.Radial.JoinedLinearOrderTangent
import all NLW.Radial.JoinedLinearDefsMaps
import NLW.Radial.Asymptotic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The correspondence of the points and the change of a source to the ball

Proposition 5.8, step 2 of the proof (the two representations on the overlap). The points of the
ball with `0.9 K < κ < 1.5 K` correspond to the points of the outer interval with the same `κ` on
the unit sphere. The derivatives of the ball representation of an outer source at a point of the
ball are bounded by the derivatives of the source at the corresponding point of the outer interval.
-/

public section

open Filter Finset
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

variable (q : JoinedParams)

theorem one_add_eps_ballOuter (Y : Space) : 1 + q.ε * q.ballOuter Y = q.ballKappa Y := by
  rw [ballOuter, mul_div_cancel₀ _ q.eps_pos.ne', add_sub_cancel]

theorem ne_zero_of_ballKappa {Y : Space} (h : q.ballKappa Y < 3 * q.K) : Y ≠ 0 := by
  rintro rfl
  exact lt_asymm h q.three_mul_K_lt_ballKappa_zero

theorem ballOuter_mem_overlap {Y : Space} (h₁ : 9 / 10 * q.K < q.ballKappa Y)
    (h₂ : q.ballKappa Y < 3 / 2 * q.K) : q.ballOuter Y ∈ q.overlap := by
  rw [mem_overlap, one_add_eps_ballOuter]
  exact ⟨h₁, h₂⟩

theorem norm_ballPoint {y : Cell} (hy : y.2 ≠ 0) : ‖(q.ballPoint y).2.2‖ = 1 := by
  change ‖‖y.2‖⁻¹ • y.2‖ = 1
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]

/-- The point of the ball is recovered from the corresponding point of the outer interval. -/
theorem outerPoint_ballPoint {y : Cell} (h₁ : 9 / 10 * q.K < q.ballKappa y.2)
    (h₂ : q.ballKappa y.2 < 3 / 2 * q.K) : q.outerPoint (q.ballPoint y) = y := by
  have hy := q.ne_zero_of_ballKappa (h₂.trans (by linarith [q.K_pos]))
  have hκ : q.kappa (q.ballOuter y.2) = q.ballKappa y.2 := by
    rw [kappa_eq_of_mem (q.overlap_subset_clampInterval (q.ballOuter_mem_overlap h₁ h₂)),
      one_add_eps_ballOuter]
  have hr : q.radius (q.ballOuter y.2) = ‖y.2‖ := by
    rw [radius, xi, hκ, ballKappa, radialXi_radialKappa q.alpha_pos q.L_pos, Real.sinh_arsinh]
  refine Prod.ext ?_ ?_
  · change y.1 - q.phase (q.ballOuter y.2) • q.Ω + q.phase (q.ballOuter y.2) • q.Ω = y.1
    exact sub_add_cancel _ _
  · change q.radius (q.ballOuter y.2) • ‖y.2‖⁻¹ • y.2 = y.2
    rw [hr, smul_inv_smul₀ (norm_ne_zero_iff.2 hy)]

theorem continuousAt_ballPoint {y : Cell} (hy : y.2 ≠ 0) : ContinuousAt q.ballPoint y :=
  (q.contDiffAt_ballPoint hy).continuousAt

/-- The derivatives of the ball representation of a source are bounded by those of the source. -/
theorem exists_sourceToBall_jet_le {Q : Set Outer} (hQ : IsCompact Q)
    (hQ' : ∀ z ∈ Q, z.1 ∈ q.overlap ∧ ‖z.2.2‖ = 1) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Q,
      ∀ g : Smooth, smallJet (joinedLinearPoint (q.outerPoint z)) joinedLinearBallLetter k
        (q.sourceToBall g) ≤ C * smallJet (joinedLinearPoint z) q.outerLetter k g := by
  have hc : ContDiff ℝ ∞ fun x => 4 * q.kappa x / q.ε ^ 2 :=
    (contDiff_const.mul q.contDiff_kappa).div_const _
  let ρ : Smooth := joinedSmoothRadialFunction _ hc
  obtain ⟨C, hC, h⟩ := q.exists_ballJet_le hQ
    (fun z hz => q.overlap_subset_clampInterval (hQ' z hz).1)
    (fun z hz h₀ => zero_ne_one (norm_zero.symm.trans ((congrArg norm h₀).symm.trans (hQ' z hz).2))) k
  obtain ⟨C', hC', h'⟩ := (JoinedLinearTame.id (Q := Q) (D := q.outerLetter)).mul_left hQ ρ k
  refine ⟨C * C', mul_nonneg hC hC', fun z hz g => (h z hz _).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (h' z hz g)) hC
  have he : ∀ w ∈ joinedLinearOrderLocus q.overlap, (q.transition (q.sourceToBall g) : Outer → ℝ) w =
      ((ρ * g : Smooth) : Outer → ℝ) w := fun w hw => by
    have h₁ := q.sourceTransition_sourceToBall g hw.1 hw.2
    change _ = 4 * q.kappa w.1 / q.ε ^ 2 * (g : Outer → ℝ) w
    rw [← h₁, transition_eq]
    change _ = _ * (q.amplitude w.1 * (q.ε ^ 2 / (4 * q.kappa w.1)) * _)
    have h₂ := (q.kappa_pos w.1).ne'
    have h₃ := q.eps_pos.ne'
    change q.amplitude w.1 * (q.sourceToBall g : Cell → ℝ) (q.outerPoint w) =
      4 * q.kappa w.1 / q.ε ^ 2 * (q.amplitude w.1 * (q.ε ^ 2 / (4 * q.kappa w.1)) *
        (q.sourceToBall g : Cell → ℝ) (q.outerPoint w))
    field_simp
  rw [q.outerLetter_eq]
  exact joinedLinearOrder_jet_congr isOpen_Ioo (hQ' z hz) k he

end JoinedParams

end NLW
