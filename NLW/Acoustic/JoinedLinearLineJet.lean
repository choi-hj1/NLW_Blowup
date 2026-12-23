module

public import NLW.Acoustic.JoinedLinearLineChart
public import NLW.Radial.JoinedLinearDefsTame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Derivatives of pullbacks at a point

Proposition 5.3(ii): in the single physical representation the norms are equivalent, at fixed
parameters, to those of the two representations of Section 5.1. The derivatives of order at most `k`
of a pullback `g ∘ φ` at a point `z`, along a family of fields which is expressed through the
pullbacks of a second family, are bounded by the derivatives of `g` at `φ z` along the second
family. The converse holds when the second family is expressed through the first one, also when this
is true only modulo an ideal of functions which vanish at the points considered. The constants are
uniform on compact sets.
-/

public section

open Finset
open scoped ContDiff

namespace NLW

variable {E F I K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [Fintype I] [Fintype K] {φ : E → F} {hφ : ContDiff ℝ ∞ φ}
  {X : I → Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)}
  {Y : K → Derivation ℝ (joinedSmoothAlgebra F) (joinedSmoothAlgebra F)} {Q : Set E}

theorem joinedLinearPoint_linePullback (z : E) (g : joinedSmoothAlgebra F) :
    joinedLinearPoint z (linePullback φ hφ g) = joinedLinearPoint (φ z) g := rfl

/-- The derivatives of a pullback are bounded by those of the function at the image point. -/
theorem linePullback_boundAt {n : I → K → joinedSmoothAlgebra E}
    (h : ∀ i g, X i (linePullback φ hφ g) = ∑ k, n i k * linePullback φ hφ (Y k g))
    (hQ : IsCompact Q) (N : ℕ) : JoinedLinearBoundAt Q X N
      (fun z g => smallJet (joinedLinearPoint (φ z)) Y N g) fun g => linePullback φ hφ g := by
  induction N with
  | zero => exact ⟨1, zero_le_one, fun z _ g => (one_mul _).ge⟩
  | succ N ih =>
    refine JoinedLinearBoundAt.succ ⟨1, zero_le_one, fun z _ g => ?_⟩ fun i => ?_
    · rw [one_mul]
      exact le_smallJet (joinedLinearPoint (φ z)) Y (N + 1) g
    · simp only [h i]
      refine .sum _ fun k _ => JoinedLinearBoundAt.mul_left hQ _ ?_
      obtain ⟨C, hC, hb⟩ := ih
      exact ⟨C, hC, fun z hz g => (hb z hz (Y k g)).trans
        (mul_le_mul_of_nonneg_left (smallJet_field_le _ Y N k g) hC)⟩

omit [Fintype K] in
/-- The derivatives at a point depend only on the class modulo an ideal which the fields preserve
and whose elements vanish at the point. -/
theorem lineJet_congr {J : Ideal (joinedSmoothAlgebra E)} (hJ : ∀ i, ∀ a ∈ J, X i a ∈ J) {z : E}
    (hz : ∀ a ∈ J, (a : E → ℝ) z = 0) (N : ℕ) {f g : joinedSmoothAlgebra E} (h : f - g ∈ J) :
    smallJet (joinedLinearPoint z) X N f = smallJet (joinedLinearPoint z) X N g := by
  have h₀ : joinedLinearPoint z f = joinedLinearPoint z g := by
    have h₁ : (f : E → ℝ) z - (g : E → ℝ) z = 0 := hz _ h
    exact congrArg abs (sub_eq_zero.1 h₁)
  induction N generalizing f g with
  | zero => exact h₀
  | succ N ih =>
    have h₁ (i : I) : X i f - X i g ∈ J := by
      rw [← map_sub]
      exact hJ i _ h
    have h₂ (i : I) : joinedLinearPoint z (X i f) = joinedLinearPoint z (X i g) := by
      have h₃ : (X i f : E → ℝ) z - (X i g : E → ℝ) z = 0 := hz _ (h₁ i)
      exact congrArg abs (sub_eq_zero.1 h₃)
    exact congrArg₂ (· + ·) h₀ (sum_congr rfl fun i _ => ih (h₁ i) (h₂ i))

/-- The derivatives of a function at an image point are bounded by those of the pullback. -/
theorem exists_jet_le_linePullback {J : Ideal (joinedSmoothAlgebra E)}
    (hJ : ∀ i, ∀ a ∈ J, X i a ∈ J) (hz : ∀ z ∈ Q, ∀ a ∈ J, (a : E → ℝ) z = 0)
    {m : K → I → joinedSmoothAlgebra E}
    (h : ∀ k g, linePullback φ hφ (Y k g) -
      LineCoefficients.field m X k (linePullback φ hφ g) ∈ J)
    (hQ : IsCompact Q) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Q, ∀ g : joinedSmoothAlgebra F,
      smallJet (joinedLinearPoint (φ z)) Y N g ≤
        C * smallJet (joinedLinearPoint z) X N (linePullback φ hφ g) := by
  induction N with
  | zero => exact ⟨1, zero_le_one, fun z _ g => (one_mul _).ge⟩
  | succ N ih =>
    obtain ⟨C, hC, hb⟩ := ih
    have h₁ (k : K) : JoinedLinearBoundAt Q X N
        (fun z u => smallJet (joinedLinearPoint z) X (N + 1) u)
          fun u => LineCoefficients.field m X k u := by
      simp only [LineCoefficients.field_apply]
      refine .sum _ fun i _ => JoinedLinearBoundAt.mul_left hQ _ ?_
      exact ⟨1, zero_le_one, fun z _ u => by
        rw [one_mul]
        exact smallJet_field_le _ X N i u⟩
    choose C' hC' hb' using h₁
    refine ⟨1 + ∑ k, C * C' k, add_nonneg zero_le_one
      (sum_nonneg fun k _ => mul_nonneg hC (hC' k)), fun z hzQ g => ?_⟩
    rw [add_mul, one_mul, sum_mul]
    refine add_le_add ?_ (sum_le_sum fun k _ => ?_)
    · exact le_smallJet (joinedLinearPoint z) X (N + 1) (linePullback φ hφ g)
    · refine (hb z hzQ (Y k g)).trans ?_
      rw [lineJet_congr hJ (hz z hzQ) N (h k g), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb' k z hzQ _) hC

end NLW
