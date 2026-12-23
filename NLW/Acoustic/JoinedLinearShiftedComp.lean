module

public import NLW.Acoustic.JoinedLinearShiftedPull
import all NLW.Radial.JoinedHighOrderCloseModel
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases

/-! # Derivatives of a function on the ball composed with a smooth map

Section 5.1. For a smooth map `φ` into the ball coordinates and derivations given by smooth vector
fields, the derivatives of order at most `k` of `g ∘ φ` on a compact set are bounded by the
Cartesian derivatives of order at most `k` of `g` at the image points. -/

public section

open Filter Finset
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The composition of the smooth functions on the ball with a smooth map. -/
@[expose] noncomputable def pullSmooth (φ : E → Cell) (hφ : ContDiff ℝ ∞ φ) :
    Ball →ₗ[ℝ] joinedSmoothAlgebra E where
  toFun g := ⟨fun w => (g : Cell → ℝ) (φ w),
    mem_joinedSmoothAlgebra ((joinedSmoothAlgebra_contDiff g).comp hφ)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coordinates of a vector of the cover in the directions of the Cartesian letters. -/
private noncomputable def coordinate : Letters → Cell →L[ℝ] ℝ
  | Sum.inl i => (if i = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ) ∘L
      ContinuousLinearMap.fst ℝ (ℝ × ℝ) Space
  | Sum.inr j => (PiLp.proj 2 (fun _ : Fin 3 => ℝ) j : Space →L[ℝ] ℝ) ∘L
      ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space

/-- The directions of the Cartesian letters. -/
private noncomputable def direction : Letters → Cell
  | Sum.inl i => joinedLinearTorusUnit i
  | Sum.inr j => (0, ballFrame j)

private theorem sum_coordinate (v : Cell) : ∑ l, coordinate l v • direction l = v := by
  have h : ∑ j, v.2 j • ballFrame j = v.2 := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v.2
  rw [Fintype.sum_sum_type, Fin.sum_univ_two]
  refine Prod.ext ?_ ?_
  · simp [coordinate, direction, joinedLinearTorusUnit, Prod.fst_sum]
  · simp only [Prod.snd_add, Prod.snd_sum]
    change v.1.1 • (0 : Space) + v.1.2 • (0 : Space) + ∑ j, v.2 j • ballFrame j = v.2
    rw [smul_zero, smul_zero, add_zero, zero_add, h]

private theorem cartesianLetter_apply (l : Letters) (g : Ball) (y : Cell) :
    (cartesianLetter l g : Cell → ℝ) y = fderiv ℝ (g : Cell → ℝ) y (direction l) := by
  match l with
  | Sum.inl i =>
    change fderiv ℝ (g : Cell → ℝ) y (joinedLinearTorusUnit i + 0) = _
    rw [add_zero]
    rfl
  | Sum.inr j =>
    change fderiv ℝ (g : Cell → ℝ) y ((0, ballFrame j) + 0) = _
    rw [add_zero]
    rfl

/-- The chain rule for a derivation given by a smooth vector field. -/
private theorem exists_derivation_pull
    {D : Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)}
    {X : E → E} (hX : ContDiff ℝ ∞ X)
    (hD : ∀ (f : joinedSmoothAlgebra E) w, (D f : E → ℝ) w = fderiv ℝ (f : E → ℝ) w (X w))
    {φ : E → Cell} (hφ : ContDiff ℝ ∞ φ) : ∃ c : Letters → joinedSmoothAlgebra E, ∀ g : Ball,
      D (pullSmooth φ hφ g) = ∑ l, c l * pullSmooth φ hφ (cartesianLetter l g) := by
  have hc (l : Letters) : ContDiff ℝ ∞ fun w => coordinate l (fderiv ℝ φ w (X w)) :=
    (coordinate l).contDiff.comp ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply hX)
  refine ⟨fun l => ⟨_, mem_joinedSmoothAlgebra (hc l)⟩, fun g => Subtype.ext <| funext fun w => ?_⟩
  have hg : DifferentiableAt ℝ (g : Cell → ℝ) (φ w) :=
    (joinedSmoothAlgebra_contDiff g).differentiable (by simp) _
  have h₁ : (D (pullSmooth φ hφ g) : E → ℝ) w =
      fderiv ℝ (g : Cell → ℝ) (φ w) (fderiv ℝ φ w (X w)) := by
    rw [hD]
    change fderiv ℝ ((g : Cell → ℝ) ∘ φ) w (X w) = _
    rw [fderiv_comp w hg (hφ.differentiable (by simp) w)]
    rfl
  rw [h₁, ← sum_coordinate (fderiv ℝ φ w (X w)), map_sum]
  simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  refine sum_congr rfl fun l _ => ?_
  rw [map_smul, smul_eq_mul, ← cartesianLetter_apply]
  rfl

/-- On a compact set the derivatives of order at most `k` of `g ∘ φ` along smooth vector fields are
bounded by the Cartesian derivatives of `g` at the image points. -/
theorem boundAt_pullSmooth {D : J → Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)}
    [Fintype J] (hD : ∀ i, ∃ X : E → E, ContDiff ℝ ∞ X ∧ ∀ (f : joinedSmoothAlgebra E) w,
      (D i f : E → ℝ) w = fderiv ℝ (f : E → ℝ) w (X w))
    {φ : E → Cell} (hφ : ContDiff ℝ ∞ φ) {Q : Set E} (hQ : IsCompact Q) (k : ℕ) :
    JoinedLinearBoundAt Q D k
      (fun w g => smallJet (joinedLinearPoint (φ w)) cartesianLetter k g) (pullSmooth φ hφ) := by
  have h₀ (k : ℕ) : JoinedLinearBoundAt Q D 0
      (fun w g => smallJet (joinedLinearPoint (φ w)) cartesianLetter k g) (pullSmooth φ hφ) :=
    ⟨1, zero_le_one, fun w _ g =>
      (le_smallJet (joinedLinearPoint (φ w)) cartesianLetter k g).trans_eq (one_mul _).symm⟩
  induction k with
  | zero => exact h₀ 0
  | succ k ih =>
    refine (h₀ _).succ fun i => ?_
    obtain ⟨X, hX, h⟩ := hD i
    obtain ⟨c, hc⟩ := exists_derivation_pull hX h hφ
    simp only [hc]
    refine JoinedLinearBoundAt.sum _ fun l _ => JoinedLinearBoundAt.mul_left hQ _ ?_
    obtain ⟨C, hC, ih⟩ := ih
    exact ⟨C, hC, fun w hw g => (ih w hw _).trans
      (mul_le_mul_of_nonneg_left (smallJet_field_le _ _ _ _ _) hC)⟩

/-- A derivation in an affine vector field is given by a smooth vector field. -/
theorem exists_field_affine (v : E) (L : E →L[ℝ] E) : ∃ X : E → E, ContDiff ℝ ∞ X ∧
    ∀ (f : joinedSmoothAlgebra E) w, (joinedAffineDerivation v L f : E → ℝ) w =
      fderiv ℝ (f : E → ℝ) w (X w) :=
  ⟨fun w => v + L w, contDiff_const.add L.contDiff, fun _ _ => rfl⟩

/-- The letters on the outer interval are given by smooth vector fields. -/
theorem JoinedParams.exists_field_outerLetter (q : JoinedParams) (l : Option Letters) :
    ∃ X : ℝ × Cell → ℝ × Cell, ContDiff ℝ ∞ X ∧ ∀ (f : joinedSmoothAlgebra (ℝ × Cell)) w,
      (q.outerLetter l f : ℝ × Cell → ℝ) w = fderiv ℝ (f : ℝ × Cell → ℝ) w (X w) := by
  match l with
  | none => exact exists_field_affine (1, 0, 0) 0
  | some (Sum.inl i) => exact exists_field_affine (0, (if i = 0 then (1, 0) else (0, 1)), 0) 0
  | some (Sum.inr i) => exact exists_field_affine 0 (joinedOuterRotation q.S i)

/-- The letters on the ball are given by smooth vector fields. -/
theorem exists_field_ballLetter (l : Letters) : ∃ X : Cell → Cell, ContDiff ℝ ∞ X ∧
    ∀ (f : Ball) w, (joinedLinearBallLetter l f : Cell → ℝ) w =
      fderiv ℝ (f : Cell → ℝ) w (X w) := by
  match l with
  | Sum.inl i => exact exists_field_affine (joinedLinearTorusUnit i) 0
  | Sum.inr i =>
    obtain ⟨X₁, h₁, h₁'⟩ := exists_field_affine ((0, ballFrame i) : Cell) 0
    obtain ⟨X₂, h₂, h₂'⟩ := exists_field_affine (0 : Cell)
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) Space ∘L ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space)
    refine ⟨fun w => X₁ w + (joinedLinearFrameCoefficient i : Cell → ℝ) w • X₂ w,
      h₁.add ((joinedSmoothAlgebra_contDiff _).smul h₂), fun f w => ?_⟩
    rw [map_add, map_smul, ← h₁', ← h₂']
    rfl

end NLW
