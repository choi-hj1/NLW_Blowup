module

public import NLW.Acoustic.SeedTrialOpBallPart

/-! # The operator of a periodic trial field is periodic

Section 5.1. If the trial field on the ball has period one in both torus variables, then so have the
coefficients of its operator and of its damping term.
-/

public section

open Set
open scoped ContDiff

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Ball" => joinedSmoothAlgebra Slow
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- A periodic function defines a periodic element of the algebra. -/
theorem seedTrialOpSmooth_mem_periodic {f : Slow → ℝ}
    (h : ∀ i y, f (y + joinedLinearTorusUnit i) = f y) :
    seedTrialOpSmooth f ∈ joinedLinearBallPeriodic := by
  by_cases hf : ContDiff ℝ ∞ f
  · intro i y
    rw [coe_seedTrialOpSmooth hf]
    exact h i y
  · rw [seedTrialOpSmooth, dite_eq_right hf]
    exact zero_mem _

variable {q : JoinedParams} {g : ℝ → ℝ} {v : Slow → ℝ}

private theorem first_shift (h : ∀ i y, v (y + joinedLinearTorusUnit i) = v y) (ε : ℝ) (Ω : Angles)
    (b : OrthonormalBasis (Fin 3) ℝ Space) (i : Fin 2) (z : Slow) :
    seedTrialOpBallFirst ε Ω b v (z + joinedLinearTorusUnit i) = seedTrialOpBallFirst ε Ω b v z := by
  have h₂ : (z + joinedLinearTorusUnit i).2 = z.2 := add_zero _
  have h₁ : seedInputsOrbit ε Ω v (z + joinedLinearTorusUnit i).1 = seedInputsOrbit ε Ω v z.1 := by
    funext w
    refine Eq.trans ?_ (h i (w.1 • (ε⁻¹ • Ω) + z.1, w.2))
    refine congrArg v (Prod.ext ?_ (add_zero _).symm)
    exact (add_assoc _ _ _).symm
  rw [seedTrialOpBallFirst, seedTrialOpBallFirst, h₁, h₂]

private theorem cut_mem {f : Slow → ℝ} (h : ∀ i y, f (y + joinedLinearTorusUnit i) = f y) :
    seedTrialOpBallCut q f ∈ joinedLinearBallPeriodic :=
  seedTrialOpSmooth_mem_periodic fun i y => by
    have h₂ : (y + joinedLinearTorusUnit i).2 = y.2 := add_zero _
    rw [h i y, h₂]

private theorem base_shift (b : OrthonormalBasis (Fin 3) ℝ Space) (i : Fin 2) (z : Slow) :
    seedTrialOpBallBase g b (z + joinedLinearTorusUnit i) = seedTrialOpBallBase g b z ∧
      seedTrialOpBallHessian g b (z + joinedLinearTorusUnit i) = seedTrialOpBallHessian g b z := by
  have h₂ : (z + joinedLinearTorusUnit i).2 = z.2 := add_zero _
  exact ⟨by rw [seedTrialOpBallBase, seedTrialOpBallBase, h₂],
    by rw [seedTrialOpBallHessian, seedTrialOpBallHessian, h₂]⟩

variable (h : ∀ i y, v (y + joinedLinearTorusUnit i) = v y)
include h

theorem seedTrialOpBallE₂_mem_periodic (k l : Option (Fin 3)) :
    seedTrialOpBallE₂ q g v k l ∈ joinedLinearBallPeriodic := by
  refine cut_mem fun i z => ?_
  simp only [seedTrialOpBallCoeff₂, first_shift h, first_shift (v := 0) fun _ _ => rfl,
    (base_shift stdBasis i z).1, (base_shift stdBasis i z).2]

theorem seedTrialOpBallE₁_mem_periodic (k : Option (Fin 3)) :
    seedTrialOpBallE₁ q g v k ∈ joinedLinearBallPeriodic := by
  refine cut_mem fun i z => ?_
  have h₂ : (z + joinedLinearTorusUnit i).2 = z.2 := add_zero _
  simp only [seedTrialOpBallCoeff₁, first_shift h, first_shift (v := 0) fun _ _ => rfl,
    (base_shift stdBasis i z).1, (base_shift stdBasis i z).2, h₂]

theorem seedTrialOpBallD₁_mem_periodic (k : Option (Fin 3)) :
    seedTrialOpBallD₁ q g v k ∈ joinedLinearBallPeriodic := by
  refine cut_mem fun i z => ?_
  simp only [seedTrialOpBallDamping, first_shift h, (base_shift stdBasis i z).1]

end NLW
