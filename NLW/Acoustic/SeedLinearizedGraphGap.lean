module

public import NLW.Acoustic.SeedLinearizedHop
import all NLW.Acoustic.SeedLinearizedHop
import NLW.Acoustic.SeedLinearizedDenominator
import NLW.Acoustic.SeedLinearizedGlobal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Lower bounds for the denominators of the seed

Section 6.1 and Section 6.5. At a point with `κ > 1 - ε ^ (1/8) / 2` the absolute values of the
spacelike factor `W` and of the slope `w` of the seed `g_b + α A + (α ε / 2) u` are bounded below by
a positive number which does not depend on the field `u`, as long as `u` satisfies the conditions
`SeedLinearizedHopData`.
-/

public section

open Filter Finset Set
open scoped BigOperators ContDiff Topology

namespace NLW

open JoinedParams (hyperbolicRadius)

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The jets of the first order depend only on the germ of the function. -/
theorem seedLinearized_ballFirst_congr {ε : ℝ} {Ω : ℝ × ℝ} {b : OrthonormalBasis (Fin 3) ℝ Space} {f f' : Cell → ℝ}
    {y : Cell} (h : f =ᶠ[𝓝 y] f') : seedTrialOpBallFirst ε Ω b f y = seedTrialOpBallFirst ε Ω b f' y := by
  have hc : ContinuousAt (fun s : ℝ × Space => ((s.1 • (ε⁻¹ • Ω) + y.1, s.2) : Cell)) (0, y.2) := by fun_prop
  have h₀ : ((((0 : ℝ), y.2) : ℝ × Space).1 • (ε⁻¹ • Ω) + y.1, (((0 : ℝ), y.2) : ℝ × Space).2) = y := by
    rw [zero_smul, zero_add]
  have h₁ : seedInputsOrbit ε Ω f y.1 =ᶠ[𝓝 (0, y.2)] seedInputsOrbit ε Ω f' y.1 := by
    have h₃ : Tendsto (fun s : ℝ × Space => ((s.1 • (ε⁻¹ • Ω) + y.1, s.2) : Cell)) (𝓝 (0, y.2)) (𝓝 y) :=
      hc.tendsto.mono_right (le_of_eq (congrArg 𝓝 h₀))
    have h₂ : ∀ᶠ s : ℝ × Space in 𝓝 (0, y.2), f (s.1 • (ε⁻¹ • Ω) + y.1, s.2) = f' (s.1 • (ε⁻¹ • Ω) + y.1, s.2) :=
      h₃.eventually h
    exact h₂
  simp only [seedTrialOpBallFirst, acousticInteriorCartesianFirst, h₁.fderiv_eq]

/-- For `κ > 1 - ε ^ (1/8) / 2` the absolute values of the denominators of the seeds of all smooth
joined fields which satisfy `SeedLinearizedHopData` have a common positive lower bound at the point.
The correction `A`, the damping and the shift may vary also. -/
theorem exists_seedLinearized_denominator_le (m a M : ℕ) (q : JoinedParams) (g : ℝ → ℝ) {y : Cell}
    (h₁ : 1 - q.ε ^ (1 / 8 : ℝ) / 2 < q.ballKappa y.2) : ∃ d : ℝ, 0 < d ∧
      ∀ (A P₁ : Smooth) (δ γ : ℝ) (u : q.fieldSpace),
        SeedLinearizedHopData m a M q g A P₁ δ γ (u : Ball × Smooth) → ∀ graph : Cell → ℝ,
          (∀ᶠ y' in 𝓝 y, graph y' = hyperboloidReferenceHeight g y'.2 +
            q.α * (q.outerPull A : Cell → ℝ) y' + q.α * q.ε / 2 * q.readField (u : Ball × Smooth) y') →
            d ≤ |seedSpacelike (seedTrialOpBallFirst q.ε q.Ω stdBasis graph y)| ∧
              d ≤ |seedSlope (seedTrialOpBallFirst q.ε q.Ω stdBasis graph y)| := by
  have hK := q.K_pos
  rcases le_or_gt q.K (q.ballKappa y.2) with h | h
  · -- the ball
    have h₂ : 9 / 10 * q.K < q.ballKappa y.2 := by linarith only [h, hK]
    set W := seedSpacelike (seedTrialOpBallBase g stdBasis y) with hW
    by_cases hW₀ : W = 0
    · refine ⟨1, one_pos, fun A P₁ δ γ u H _ _ => ?_⟩
      have h₃ := (H.ball y h₂ 1 ⟨zero_le_one, le_rfl⟩).space
      rw [← hW, hW₀, div_zero, abs_zero] at h₃
      norm_num at h₃
    · refine ⟨min (|W| / 2) (1 / 2), lt_min (half_pos (abs_pos.2 hW₀)) one_half_pos,
        fun A P₁ δ γ u H graph hgraph => ?_⟩
      obtain ⟨h₃, h₄⟩ := H.ball y h₂ 1 ⟨zero_le_one, le_rfl⟩
      have hv := joinedSmoothAlgebra_contDiff (u : Ball × Smooth).1
      have h₅ := (seedLinearized_graph_jets (α := q.α) (ε := q.ε) (Ω := q.Ω) (b := stdBasis)
        H.profile.smooth H.profile.even (hv.of_le (by simp)) y).1
      rw [seedLinearized_ballFirst_congr (H.graph_ball h₂ hgraph), h₅]
      refine ⟨(min_le_left _ _).trans ?_, (min_le_right _ _).trans h₄⟩
      rw [← hW, abs_div, le_div_iff₀ (abs_pos.2 hW₀)] at h₃
      linarith only [h₃]
  · -- the outer interval
    have hκ : 0 < q.ballKappa y.2 := q.ballKappa_pos _
    have hα := q.alpha_pos
    have hε := q.eps_pos
    refine ⟨min (q.α * q.ballKappa y.2 * (q.ε ^ a / 2)) (1 / 2), lt_min (by positivity) one_half_pos,
      fun A P₁ δ γ u H graph hgraph => ?_⟩
    have hreg := region (q := q) (H.lower h₁) h
    have hN := H.numerator _ hreg
    rw [readPoint_height] at hN
    obtain ⟨e₁, e₂⟩ := seedLinearized_denominators H.profile H.far stdBasis (H.height h₁ h)
      (H.graph_outer h₁ h hgraph)
    rw [e₁, e₂]
    refine ⟨(min_le_left _ _).trans ?_, (min_le_right _ _).trans (H.slope _ hreg)⟩
    rw [abs_mul, abs_of_pos (mul_pos hα hκ)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos hα hκ).le
    have h₃ : q.ε ^ a * q.ε⁻¹ ^ a = 1 := by rw [← mul_pow, mul_inv_cancel₀ hε.ne', one_pow]
    have h₄ := mul_le_mul_of_nonneg_left hN (pow_nonneg hε.le a)
    rw [← mul_assoc, h₃, one_mul] at h₄
    rwa [div_eq_mul_one_div]

end NLW
