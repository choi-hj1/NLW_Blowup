module

public import NLW.Radial.JoinedLinearDefsSpace
import Mathlib.Tactic.Ring

/-! # The joined norms of smooth pairs as sums of weighted seminorms

Section 5.1. The norms `𝒳_j` and `ℋ_j` (`𝒴_j` in the paper) of a slot vector are read in the measure
of a center `i`, while the slots are stored in the measure of another center `i₀`. For the jet of a
pair of smooth functions the norm is the sum of the weighted `L²` seminorms, in the measure of `i`,
of the derivatives of the two components. At order zero the only word is the empty one, so the norms
are the sums over the components `f, ∂_τ f, E_i f` and `F, F_x, ∂_Ω F, ∇_* F`, and `ℋ_0` is the sum
of the two weighted `L²` norms.
-/

public section

open MeasureTheory
open scoped ContDiff

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The class of a smooth function read in a smaller measure. -/
private theorem lpToLp_joinedSmoothToLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {μ ν : Measure E} {c : ENNReal} (hc : c ≠ ⊤) (h : μ ≤ c • ν)
    (hμ : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 μ)
    (hν : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 ν) (f : joinedSmoothAlgebra E) :
    (Lp.LpToLpOfMeasureLeSMul hc h : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) (joinedSmoothToLp hν f) =
      joinedSmoothToLp hμ f := by
  refine Lp.ext ?_
  have h₁ : (joinedSmoothToLp hν f : E → ℝ) =ᵐ[μ] (f : E → ℝ) :=
    (Measure.absolutelyContinuous_of_le_smul h).ae_le (hν f).coeFn_toLp
  exact ((Lp.coeFn_LpToLpOfMeasureLeSMul hc h _).trans h₁).trans (hμ f).coeFn_toLp.symm

namespace JoinedParams

variable (q : JoinedParams) {A B : Type*} [Fintype A] [Fintype B]

/-- The norm with the weight of the center `i` of the slots of a pair of smooth functions. -/
theorem slotNorm_joinedLinearJet (i₀ i : Option UnitSphere) (D : A → Ball →ₗ[ℝ] Ball)
    (D' : B → Smooth →ₗ[ℝ] Smooth) (z : Ball × Smooth) :
    q.slotNorm i (joinedLinearJet (q.ballMeasure_memLp i₀) (q.outerMeasure_memLp i₀) D D' z) =
      ∑ a, joinedWeightedSeminorm (q.ballMeasure_memLp i) (D a z.1) +
        ∑ b, joinedWeightedSeminorm (q.outerMeasure_memLp i) (D' b z.2) := by
  rw [slotNorm, seedJoinedCenterNorm, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => ?_) (Finset.sum_congr rfl fun b _ => ?_)
  · exact congrArg norm (lpToLp_joinedSmoothToLp ENNReal.ofReal_ne_top (q.ballMeasure_le i i₀)
      (q.ballMeasure_memLp i) (q.ballMeasure_memLp i₀) (D a z.1))
  · exact congrArg norm (lpToLp_joinedSmoothToLp ENNReal.ofReal_ne_top (q.outerMeasure_le i i₀)
      (q.outerMeasure_memLp i) (q.outerMeasure_memLp i₀) (D' b z.2))

/-- A sum over the words of length zero has one term, the empty word. -/
private theorem sum_word_zero {J M : Type*} [Fintype J] [AddCommMonoid M]
    (g : JoinedLinearWord J 0 → M) : ∑ w, g w = g ⟨0, Fin.elim0⟩ := by
  rw [Fintype.sum_sigma, Fin.sum_univ_one]
  exact Fintype.sum_eq_single _ fun w hw => absurd (funext fun k => k.elim0) hw

/-- The norm `𝒳_0` of a smooth joined field, with the weight of the center `i`. -/
theorem fieldNorm_fieldJet_zero (i₀ i : Option UnitSphere) (z : q.fieldSpace) :
    q.fieldNorm i (q.fieldJet 0 i₀ z) =
      ∑ a, joinedWeightedSeminorm (q.ballMeasure_memLp i) (q.ballComponent a z.1.1) +
        ∑ b, joinedWeightedSeminorm (q.outerMeasure_memLp i) (q.outerComponent b z.1.2) := by
  refine (q.slotNorm_joinedLinearJet i₀ i _ _ z.1).trans ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_word_zero, sum_word_zero]
  rfl

/-- The norm `ℋ_0` of a pair of smooth functions, with the weight of the center `i`. -/
theorem sourceNorm_sourceJet_zero (i₀ i : Option UnitSphere) (h : Ball × Smooth) :
    q.sourceNorm i (q.sourceJet 0 i₀ h) =
      joinedWeightedSeminorm (q.ballMeasure_memLp i) h.1 +
        joinedWeightedSeminorm (q.outerMeasure_memLp i) h.2 := by
  refine (q.slotNorm_joinedLinearJet i₀ i _ _ h).trans ?_
  rw [sum_word_zero, sum_word_zero]
  rfl

end JoinedParams

end NLW
