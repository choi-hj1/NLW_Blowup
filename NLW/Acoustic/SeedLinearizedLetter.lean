module

public import NLW.Acoustic.SeedLinearizedChart
public import NLW.Acoustic.SeedLinearizedRotation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring

/-! # The jets of a graph in the rotations of the sphere

Section 3.1, (3.5) and Section 6.1. The jet of a graph `G(a, κ, y)`, where `a` is the slow time, in
the scaled equation uses an orthonormal frame of the sphere at one point. This file computes the
angular contractions of two such jets with the derivatives along `∂_κ`, `∂_a` and the rotations of
the sphere divided by its radius.
-/

public section

open Finset
open scoped BigOperators ContDiff Topology

namespace NLW

open ScaledAcousticJet

local notation "Chart" => ℝ × ℝ × Space
local notation "Frame" => Option (Option (Fin 3))

section Jets

/-- The directions `∂_κ, ∂_a` and the rotations divided by the radius `J`, at the direction `y`. -/
@[expose] noncomputable def seedLinearizedDirection (J : ℝ) (y : Space) : Frame → Chart
  | none => (0, 1, 0)
  | some none => (1, 0, 0)
  | some (some i) => (0, 0, J⁻¹ • joinedRotation i y)

/-- The first derivatives along these directions at the point `(a, κ, y)`. -/
@[expose] noncomputable def seedLinearizedFirst (J : ℝ) (G : Chart → ℝ) (a κ : ℝ) (y : Space)
    (k : Frame) : ℝ := fderiv ℝ G (a, κ, y) (seedLinearizedDirection J y k)

/-- The iterated derivatives, first along the field `l` and then along the field `k`. The rotations
depend on the point. -/
@[expose] noncomputable def seedLinearizedIterated (J : ℝ) (G : Chart → ℝ) (a κ : ℝ) (y : Space)
    (k l : Frame) : ℝ :=
  fderiv ℝ (fderiv ℝ G) (a, κ, y) (seedLinearizedDirection J y k) (seedLinearizedDirection J y l) +
    match k, l with
    | some (some i), some (some j) =>
      fderiv ℝ G (a, κ, y) (0, 0, J⁻¹ • joinedRotation j (J⁻¹ • joinedRotation i y))
    | _, _ => 0

end Jets

section Contractions

variable {J a κ : ℝ} {y : UnitSphere} {e : OrthonormalBasis (Fin 3) ℝ Space} {G V : Chart → ℝ}

/-- The derivatives in the angular variable at a point, as a linear form. -/
private noncomputable def angular (G : Chart → ℝ) (p : Chart) : Space →L[ℝ] ℝ :=
  (fderiv ℝ G p).comp ((ContinuousLinearMap.inr ℝ ℝ (ℝ × Space)).comp
    (ContinuousLinearMap.inr ℝ ℝ Space))

private noncomputable def angular₂ (G : Chart → ℝ) (p : Chart) (u : Chart) : Space →L[ℝ] ℝ :=
  (fderiv ℝ (fderiv ℝ G) p u).comp ((ContinuousLinearMap.inr ℝ ℝ (ℝ × Space)).comp
    (ContinuousLinearMap.inr ℝ ℝ Space))

private noncomputable def angularForm (G : Chart → ℝ) (p : Chart) : Space →L[ℝ] Space →L[ℝ] ℝ :=
  let I := (ContinuousLinearMap.inr ℝ ℝ (ℝ × Space)).comp (ContinuousLinearMap.inr ℝ ℝ Space)
  ((ContinuousLinearMap.compL ℝ Space Chart ℝ).flip I).comp ((fderiv ℝ (fderiv ℝ G) p).comp I)

private theorem first_rotation (i : Fin 3) : seedLinearizedFirst J G a κ y (some (some i)) =
    J⁻¹ * angular G (a, κ, (y : Space)) (joinedRotation i y) := by
  change angular G (a, κ, (y : Space)) (J⁻¹ • joinedRotation i y) = _
  rw [map_smul, smul_eq_mul]

private theorem iterated_mixed (k : Option Unit) (i : Fin 3) :
    seedLinearizedIterated J G a κ y (k.elim none fun _ => some none) (some (some i)) =
      J⁻¹ * angular₂ G (a, κ, (y : Space)) (k.elim (0, 1, 0) fun _ => (1, 0, 0))
        (joinedRotation i y) := by
  have h : seedLinearizedIterated J G a κ y (k.elim none fun _ => some none) (some (some i)) =
      angular₂ G (a, κ, (y : Space)) (k.elim (0, 1, 0) fun _ => (1, 0, 0))
        (J⁻¹ • joinedRotation i y) := by
    cases k <;> exact add_zero _
  rw [h, map_smul, smul_eq_mul]

private theorem iterated_rotation (i j : Fin 3) :
    seedLinearizedIterated J G a κ y (some (some i)) (some (some j)) = J⁻¹ ^ 2 *
      (angularForm G (a, κ, (y : Space)) (joinedRotation i y) (joinedRotation j y) +
        angular G (a, κ, (y : Space)) (joinedRotation j (joinedRotation i y))) := by
  have h : seedLinearizedIterated J G a κ y (some (some i)) (some (some j)) =
      angularForm G (a, κ, (y : Space)) (J⁻¹ • joinedRotation i y) (J⁻¹ • joinedRotation j y) +
        angular G (a, κ, (y : Space)) (J⁻¹ • joinedRotation j (J⁻¹ • joinedRotation i y)) := rfl
  rw [h]
  simp only [map_smul, _root_.smul_apply, smul_eq_mul]
  ring

/-- The contractions of the jets of a graph and of an argument in the frame orthogonal to `y` are
those over the rotations. -/
theorem seedLinearized_contractions (he : e 0 = (y : Space)) :
    let j := scaledAcousticGraphJet J G a κ y e
    let j' := scaledAcousticGraphJet J V a κ y e
    let u := seedLinearizedFirst J G a κ y
    let v := seedLinearizedFirst J V a κ y
    let H := seedLinearizedIterated J G a κ y
    (∑ i, u (some (some i)) * v (some (some i)) = j.G₁ * j'.G₁ + j.G₂ * j'.G₂) ∧
      (∑ i, v (some (some i)) * H none (some (some i)) = j'.G₁ * j.Gκ₁ + j'.G₂ * j.Gκ₂) ∧
      (∑ i, v (some (some i)) * H (some none) (some (some i)) = j'.G₁ * j.Ga₁ + j'.G₂ * j.Ga₂) ∧
      ∑ i, H (some (some i)) (some (some i)) = j.G₁₁ + j.G₂₂ := by
  intro j j' u v H
  have hee (i k : Fin 3) : inner ℝ (e i) (e k) = if i = k then (1 : ℝ) else 0 := e.inner_eq_ite i k
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := seedLinearized_sum_rotation_mul he (angular G (a, κ, (y : Space)))
      (angular V (a, κ, (y : Space)))
    calc _ = J⁻¹ * J⁻¹ * ∑ i, angular G (a, κ, (y : Space)) (joinedRotation i y) *
          angular V (a, κ, (y : Space)) (joinedRotation i y) := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ => by
            rw [show u (some (some i)) = _ from first_rotation i,
              show v (some (some i)) = _ from first_rotation i]
            ring
      _ = _ := by
          rw [h]
          change _ = (J⁻¹ * angular G _ (e 1)) * (J⁻¹ * angular V _ (e 1)) +
            (J⁻¹ * angular G _ (e 2)) * (J⁻¹ * angular V _ (e 2))
          ring
  · have h := seedLinearized_sum_rotation_mul he (angular V (a, κ, (y : Space)))
      (angular₂ G (a, κ, (y : Space)) (0, 1, 0))
    calc _ = J⁻¹ * J⁻¹ * ∑ i, angular V (a, κ, (y : Space)) (joinedRotation i y) *
          angular₂ G (a, κ, (y : Space)) (0, 1, 0) (joinedRotation i y) := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ => by
            rw [show v (some (some i)) = _ from first_rotation i,
              show H none (some (some i)) = _ from iterated_mixed none i]
            change _ * (J⁻¹ * angular₂ G _ (0, 1, 0) _) = _
            ring
      _ = _ := by
          rw [h]
          change _ = (J⁻¹ * angular V _ (e 1)) * (J⁻¹ * angular₂ G _ (0, 1, 0) (e 1)) +
            (J⁻¹ * angular V _ (e 2)) * (J⁻¹ * angular₂ G _ (0, 1, 0) (e 2))
          ring
  · have h := seedLinearized_sum_rotation_mul he (angular V (a, κ, (y : Space)))
      (angular₂ G (a, κ, (y : Space)) (1, 0, 0))
    calc _ = J⁻¹ * J⁻¹ * ∑ i, angular V (a, κ, (y : Space)) (joinedRotation i y) *
          angular₂ G (a, κ, (y : Space)) (1, 0, 0) (joinedRotation i y) := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ => by
            rw [show v (some (some i)) = _ from first_rotation i,
              show H (some none) (some (some i)) = _ from iterated_mixed (some ()) i]
            change _ * (J⁻¹ * angular₂ G _ (1, 0, 0) _) = _
            ring
      _ = _ := by
          rw [h]
          change _ = (J⁻¹ * angular V _ (e 1)) * (J⁻¹ * angular₂ G _ (1, 0, 0) (e 1)) +
            (J⁻¹ * angular V _ (e 2)) * (J⁻¹ * angular₂ G _ (1, 0, 0) (e 2))
          ring
  · have h₁ := seedLinearized_sum_rotation_trace he (angularForm G (a, κ, (y : Space)))
    have h₂ := seedLinearized_sum_rotation_rotation (y := (y : Space))
      (angular G (a, κ, (y : Space)))
    calc _ = J⁻¹ ^ 2 * (∑ i, angularForm G (a, κ, (y : Space)) (joinedRotation i y)
            (joinedRotation i y) +
          ∑ i, angular G (a, κ, (y : Space)) (joinedRotation i (joinedRotation i y))) := by
          rw [← sum_add_distrib, mul_sum]
          exact sum_congr rfl fun i _ => iterated_rotation i i
      _ = _ := by
          rw [h₁, h₂]
          change _ = J⁻¹ ^ 2 * (angularForm G _ (e 1) (e 1) - inner ℝ (e 1) (e 1) * angular G _ y) +
            J⁻¹ ^ 2 * (angularForm G _ (e 2) (e 2) - inner ℝ (e 2) (e 2) * angular G _ y)
          rw [hee, hee, ite_eq_left rfl, ite_eq_left rfl]
          ring

/-- The contraction of the Hessian on the sphere with two gradients. -/
theorem seedLinearized_contraction_hessian {G₁ G₂ : Chart → ℝ} (he : e 0 = (y : Space)) :
    let j := scaledAcousticGraphJet J G a κ y e
    let j₁ := scaledAcousticGraphJet J G₁ a κ y e
    let j₂ := scaledAcousticGraphJet J G₂ a κ y e
    let H := seedLinearizedIterated J G a κ y
    ContDiffAt ℝ 2 G (a, κ, (y : Space)) →
    ∑ i, ∑ l, seedLinearizedFirst J G₁ a κ y (some (some i)) *
        (H (some (some i)) (some (some l)) * seedLinearizedFirst J G₂ a κ y (some (some l))) =
      j₁.G₁ * (j.G₁₁ * j₂.G₁ + j.G₁₂ * j₂.G₂) + j₁.G₂ * (j.G₁₂ * j₂.G₁ + j.G₂₂ * j₂.G₂) := by
  intro j j₁ j₂ H hG
  have hee (i k : Fin 3) : inner ℝ (e i) (e k) = if i = k then (1 : ℝ) else 0 := e.inner_eq_ite i k
  have h₁ := seedLinearized_sum_rotation_form he (angular G₁ (a, κ, (y : Space)))
    (angular G₂ (a, κ, (y : Space))) (angularForm G (a, κ, (y : Space)))
  have h₂ := seedLinearized_sum_rotation_second he (angular G₁ (a, κ, (y : Space)))
    (angular G₂ (a, κ, (y : Space))) (angular G (a, κ, (y : Space)))
  have hsymm : angularForm G (a, κ, (y : Space)) (e 2) (e 1) =
      angularForm G (a, κ, (y : Space)) (e 1) (e 2) := (hG.isSymmSndFDerivAt (by simp)).eq _ _
  calc _ = J⁻¹ ^ 4 * (∑ i, ∑ l, angular G₁ (a, κ, (y : Space)) (joinedRotation i y) *
          (angularForm G (a, κ, (y : Space)) (joinedRotation i y) (joinedRotation l y) *
            angular G₂ (a, κ, (y : Space)) (joinedRotation l y)) +
        ∑ i, ∑ l, angular G₁ (a, κ, (y : Space)) (joinedRotation i y) *
          (angular G (a, κ, (y : Space)) (joinedRotation l (joinedRotation i y)) *
            angular G₂ (a, κ, (y : Space)) (joinedRotation l y))) := by
        rw [← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun l _ => ?_
        rw [first_rotation, first_rotation,
          show H (some (some i)) (some (some l)) = _ from iterated_rotation i l]
        ring
    _ = _ := by
        rw [h₁, h₂, hsymm]
        change _ = (J⁻¹ * angular G₁ _ (e 1)) *
            ((J⁻¹ ^ 2 * (angularForm G _ (e 1) (e 1) - inner ℝ (e 1) (e 1) * angular G _ y)) *
              (J⁻¹ * angular G₂ _ (e 1)) +
            (J⁻¹ ^ 2 * (angularForm G _ (e 1) (e 2) - inner ℝ (e 1) (e 2) * angular G _ y)) *
              (J⁻¹ * angular G₂ _ (e 2))) +
          (J⁻¹ * angular G₁ _ (e 2)) *
            ((J⁻¹ ^ 2 * (angularForm G _ (e 1) (e 2) - inner ℝ (e 1) (e 2) * angular G _ y)) *
              (J⁻¹ * angular G₂ _ (e 1)) +
            (J⁻¹ ^ 2 * (angularForm G _ (e 2) (e 2) - inner ℝ (e 2) (e 2) * angular G _ y)) *
              (J⁻¹ * angular G₂ _ (e 2)))
        rw [hee, hee, hee, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by decide)]
        ring

end Contractions

end NLW
