module

public import NLW.Radial.JoinedLinearBaseModes
import Mathlib.Tactic.FinCases

/-! # Density of the modes on the ball and on the outer interval

Proposition 5.3, step 1 of the proof (density of the sources). Every smooth function on the ball, or
on the outer interval, of period one in both torus variables is a limit of finite sums of modes,
uniformly with all derivatives on compact sets. On the ball the coefficients of the modes are
constants; on the outer interval they are smooth functions of `x`.
-/

public section

open Set
open scoped ContDiff

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

section OnBall

/-- The torus variables on the ball. -/
@[expose] noncomputable def joinedLinearBaseBallTorus : Cell →L[ℝ] ℝ × ℝ := ContinuousLinearMap.fst
    ℝ (ℝ × ℝ) Space

/-- The space variable on the ball. -/
@[expose] noncomputable def joinedLinearBaseBallSpace : Cell →L[ℝ] Space := ContinuousLinearMap.snd
    ℝ (ℝ × ℝ) Space

/-- The finite sums of modes on the ball. -/
@[expose] noncomputable def joinedLinearBaseBallModes : Subalgebra ℝ Ball :=
  joinedLinearBaseModeAlgebra ⊥ joinedLinearBaseBallTorus joinedLinearBaseBallSpace

private noncomputable def ballCoordinate : Fin 2 ⊕ Fin 3 → Cell →L[ℝ] ℝ
  | Sum.inl i => (if i = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ) ∘L
      joinedLinearBaseBallTorus
  | Sum.inr i => (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space →L[ℝ] ℝ) ∘L joinedLinearBaseBallSpace

private noncomputable def ballVector : Fin 2 ⊕ Fin 3 → Cell
  | Sum.inl i => joinedLinearTorusUnit i
  | Sum.inr i => (0, EuclideanSpace.single i 1)

private theorem ballCoordinate_vector (i j : Fin 2 ⊕ Fin 3) :
    ballCoordinate i (ballVector j) = if i = j then 1 else 0 := by
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [ballCoordinate, ballVector, joinedLinearTorusUnit, joinedLinearBaseBallTorus,
      joinedLinearBaseBallSpace]

private theorem ball_total (z : Cell) : z = ∑ j, ballCoordinate j z • ballVector j := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp [ballCoordinate, ballVector, joinedLinearTorusUnit, joinedLinearBaseBallTorus,
      joinedLinearBaseBallSpace]
  · simp [ballCoordinate, ballVector, joinedLinearTorusUnit, joinedLinearBaseBallTorus,
      joinedLinearBaseBallSpace]
  · ext k
    fin_cases k <;> simp [ballCoordinate, ballVector, joinedLinearTorusUnit,
      joinedLinearBaseBallTorus, joinedLinearBaseBallSpace]

/-- Proposition 5.3, step 1 of the proof (density of the sources): density of the modes on the ball.
-/
theorem mem_closure_joinedLinearBaseBallModes {f : Ball} (hf : f ∈ joinedLinearBallPeriodic) :
    f ∈ joinedLinearBaseClosure (Subalgebra.toSubmodule joinedLinearBaseBallModes) := by
  refine mem_joinedLinearBaseClosure_of_periodic ballCoordinate ballVector ballCoordinate_vector
    ball_total (fun j => ∃ i, j = Sum.inl i) ?_ ?_ ?_
  · rintro _ ⟨i, rfl⟩
    refine exists_wave_mem_joinedLinearBaseModeAlgebra i fun z => ?_
    fin_cases i <;> rfl
  · intro j hj
    rcases j with i | i
    · exact absurd ⟨i, rfl⟩ hj
    · refine ⟨⟨fun z => ballCoordinate (Sum.inr i) z, mem_joinedSmoothAlgebra
        (ballCoordinate (Sum.inr i)).contDiff⟩, ?_, fun _ => rfl⟩
      exact coordinate_mem_joinedLinearBaseModeAlgebra i fun _ => rfl
  · rintro _ ⟨i, rfl⟩ z
    exact hf i z

end OnBall

section OnOuter

/-- The torus variables on the outer interval. -/
@[expose] noncomputable def joinedLinearBaseOuterTorus : Outer →L[ℝ] ℝ × ℝ :=
  joinedLinearBaseBallTorus ∘L ContinuousLinearMap.snd ℝ ℝ Cell

/-- The space variable on the outer interval. -/
@[expose] noncomputable def joinedLinearBaseOuterSpace : Outer →L[ℝ] Space :=
  joinedLinearBaseBallSpace ∘L ContinuousLinearMap.snd ℝ ℝ Cell

/-- The smooth functions of the radial variable `x`. -/
@[expose] def joinedLinearBaseRadial : Subalgebra ℝ Smooth where
  carrier := {f | ∀ x y y', (f : Outer → ℝ) (x, y) = (f : Outer → ℝ) (x, y')}
  mul_mem' {f g} hf hg x y y' := by
    change (f : Outer → ℝ) _ * (g : Outer → ℝ) _ = (f : Outer → ℝ) _ * (g : Outer → ℝ) _
    rw [hf x y y', hg x y y']
  add_mem' {f g} hf hg x y y' := by
    change (f : Outer → ℝ) _ + (g : Outer → ℝ) _ = (f : Outer → ℝ) _ + (g : Outer → ℝ) _
    rw [hf x y y', hg x y y']
  algebraMap_mem' _ _ _ _ := rfl

/-- The finite sums of modes on the outer interval. -/
@[expose] noncomputable def joinedLinearBaseOuterModes : Subalgebra ℝ Smooth :=
  joinedLinearBaseModeAlgebra joinedLinearBaseRadial joinedLinearBaseOuterTorus
    joinedLinearBaseOuterSpace

private noncomputable def outerCoordinate : Option (Fin 2 ⊕ Fin 3) → Outer →L[ℝ] ℝ
  | none => ContinuousLinearMap.fst ℝ ℝ Cell
  | some j => ballCoordinate j ∘L ContinuousLinearMap.snd ℝ ℝ Cell

private noncomputable def outerVector : Option (Fin 2 ⊕ Fin 3) → Outer
  | none => (1, 0)
  | some j => (0, ballVector j)

private theorem outerCoordinate_vector (i j : Option (Fin 2 ⊕ Fin 3)) :
    outerCoordinate i (outerVector j) = if i = j then 1 else 0 := by
  rcases i with _ | i <;> rcases j with _ | j
  · rfl
  · rfl
  · exact map_zero (ballCoordinate i)
  · simp only [Option.some.injEq]
    exact ballCoordinate_vector i j

private theorem outer_total (z : Outer) : z = ∑ j, outerCoordinate j z • outerVector j := by
  have h₁ : ∑ j, outerCoordinate j z • outerVector j = z.1 • ((1, 0) : Outer) +
      ∑ j, ballCoordinate j z.2 • ((0, ballVector j) : Outer) := by
    rw [Fintype.sum_option]
    rfl
  rw [h₁]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_add, Prod.fst_sum]
    simp
  · rw [Prod.snd_add, Prod.snd_sum]
    simpa using ball_total z.2

/-- Proposition 5.3, step 1 of the proof (density of the sources): density of the modes on the outer
interval. -/
theorem mem_closure_joinedLinearBaseOuterModes {f : Smooth} (hf : f ∈ smallPeriodic) :
    f ∈ joinedLinearBaseClosure (Subalgebra.toSubmodule joinedLinearBaseOuterModes) := by
  refine mem_joinedLinearBaseClosure_of_periodic outerCoordinate outerVector outerCoordinate_vector
    outer_total (fun j => ∃ i, j = some (Sum.inl i)) ?_ ?_ ?_
  · rintro _ ⟨i, rfl⟩
    refine exists_wave_mem_joinedLinearBaseModeAlgebra i fun z => ?_
    fin_cases i <;> rfl
  · intro j hj
    rcases j with _ | i | i
    · refine ⟨⟨fun z => z.1, mem_joinedSmoothAlgebra contDiff_fst⟩, ?_, fun _ => rfl⟩
      exact le_joinedLinearBaseModeAlgebra fun _ _ _ => rfl
    · exact absurd ⟨i, rfl⟩ hj
    · refine ⟨⟨fun z => outerCoordinate (some (Sum.inr i)) z, mem_joinedSmoothAlgebra
        (outerCoordinate (some (Sum.inr i))).contDiff⟩, ?_, fun _ => rfl⟩
      exact coordinate_mem_joinedLinearBaseModeAlgebra i fun _ => rfl
  · rintro _ ⟨i, rfl⟩ z
    exact hf i z

end OnOuter

end NLW
