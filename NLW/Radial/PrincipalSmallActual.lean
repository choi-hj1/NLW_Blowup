module

public import NLW.Radial.PrincipalSmallRepresent
public import NLW.Radial.PrincipalSmallJoinedLocal
public import NLW.Radial.JoinedLinearDefsWave

import Mathlib.Tactic.Linarith

/-! # The averaged small operator of the joined problem on the extended outer interval

Lemma 5.6, (5.37) and (5.38). For a smooth periodic function `g` which vanishes for large `|x|`, the
function `Π_τ χ E Π_τ g`, multiplied by the square root of the weight, is the value on `g` of the
averaged operator for which the pairings are estimated. Here `χ` is the cutoff of the joined
operator on the outer interval (`χ₂` in the paper). This identifies the weighted averaged operator
used in the joined local-multiplier estimate (5.38). The estimate itself is not proved here. The
identity holds under the hypotheses of `JoinedParams.SmallOuterBound.averaged_ae`; in particular the
weight is smooth and positive with a bound of its logarithmic gradient.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

namespace JoinedParams

variable (q : JoinedParams)

/-- The coefficients of the small operator on the outer interval with the cutoff, and the first
derivatives of the principal ones along the fields, are at most `δ` at the points with
`|y| = 1`. -/
structure SmallOuterBound (E : JoinedSmallOperator) (δ : ℝ) : Prop where
  second : ∀ i j, ∀ z : Outer, ‖z.2.2‖ = 1 →
    |(q.innerCutoff * E.outer₂ i j : Outer → ℝ) z| ≤ δ
  deriv : ∀ k i j, ∀ z : Outer, ‖z.2.2‖ = 1 →
    |(q.outerField k (q.innerCutoff * E.outer₂ i j) : Outer → ℝ) z| ≤ δ
  first : ∀ i, ∀ z : Outer, ‖z.2.2‖ = 1 → |(q.innerCutoff * E.outer₁ i : Outer → ℝ) z| ≤ δ
  zeroth : ∀ z : Outer, ‖z.2.2‖ = 1 → |(q.innerCutoff * E.outer₀ : Outer → ℝ) z| ≤ δ

theorem small_innerCutoff_periodic : q.innerCutoff ∈ smallPeriodic :=
  radialFunction_mem_smallPeriodic _

variable {q} {ρ : Space → ℝ} {hρ : ContDiff ℝ ∞ ρ} {hpos : ∀ y, 0 < ρ y} {Λ : ℝ}
  {hΛ : ∀ y : UnitSphere, ‖outerLogWeightGradient q.S ρ y‖ ≤ Λ} {E : JoinedSmallOperator} {δ : ℝ}

/-- The coefficients of the small operator with the cutoff are the coefficients of a small
operator on the extended outer interval. -/
theorem SmallOuterBound.coefficientField (h : q.SmallOuterBound E δ)
    (hsymm : ∀ k n, E.outer₂ k n = E.outer₂ n k) (hper : E.OuterForall (· ∈ smallPeriodic)) :
    SmallCoefficientField (smallOuterGeometry q.S q.Ω hρ hpos hΛ)
      (fun i j => smallLineFun (q.innerCutoff * E.outer₂ i j))
      (fun i => smallLineFun (q.innerCutoff * E.outer₁ i))
      (smallLineFun (q.innerCutoff * E.outer₀)) δ :=
  q.smallCoefficientField_smooth hρ hpos hΛ (fun i j => by rw [hsymm])
    (fun i j => mul_mem q.small_innerCutoff_periodic (hper.1 i j))
    (fun i => mul_mem q.small_innerCutoff_periodic (hper.2.1 i))
    (mul_mem q.small_innerCutoff_periodic hper.2.2) h.second h.deriv h.first h.zeroth

theorem small_outerField_average (i : SmallDirection) (τ : ℝ) (g : Smooth) :
    q.outerField i (joinedLinearOuterAverage q.S τ g) =
      joinedLinearOuterAverage q.S τ (q.outerField i g) := by
  rcases i with _ | _ | k
  · exact joinedLinearOuterAverage_radial q.S_pos τ g
  · change q.Ω.1 • joinedSmoothLetter q.S (Sum.inl 0) (joinedLinearOuterAverage q.S τ g) +
      q.Ω.2 • joinedSmoothLetter q.S (Sum.inl 1) (joinedLinearOuterAverage q.S τ g) =
        joinedLinearOuterAverage q.S τ (q.Ω.1 • joinedSmoothLetter q.S (Sum.inl 0) g +
          q.Ω.2 • joinedSmoothLetter q.S (Sum.inl 1) g)
    rw [joinedLinearOuterAverage_letter q.S_pos, joinedLinearOuterAverage_letter q.S_pos, map_add,
      map_smul, map_smul]
  · exact joinedLinearOuterAverage_letter q.S_pos τ _ g

theorem principalSmall_outer_apply (E : JoinedSmallOperator) (g : Smooth) (z : Outer) :
    (q.smallOuter E g : Outer → ℝ) z =
      ∑ k, ∑ n, (E.outer₂ k n : Outer → ℝ) z *
          (q.outerField k (q.outerField n g) : Outer → ℝ) z +
        ∑ k, (E.outer₁ k : Outer → ℝ) z * (q.outerField k g : Outer → ℝ) z +
          (E.outer₀ : Outer → ℝ) z * (g : Outer → ℝ) z := by
  have h : q.smallOuter E g = ∑ k, ∑ n, E.outer₂ k n * q.outerField k (q.outerField n g) +
      ∑ k, E.outer₁ k * q.outerField k g + E.outer₀ * g := by
    simp only [smallOuter, LinearMap.add_apply, LinearMap.sum_apply]
    rfl
  have hs {ι : Type} (s : Finset ι) (u : ι → Smooth) :
      ((∑ i ∈ s, u i : Smooth) : Outer → ℝ) z = ∑ i ∈ s, (u i : Outer → ℝ) z := by
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  rw [h]
  change ((∑ k, ∑ n, E.outer₂ k n * q.outerField k (q.outerField n g) : Smooth) : Outer → ℝ) z +
    ((∑ k, E.outer₁ k * q.outerField k g : Smooth) : Outer → ℝ) z + _ = _
  simp only [hs]
  rfl

theorem small_inside_operator (hper : E.OuterForall (· ∈ smallPeriodic)) {g : Smooth}
    (hg : SmallInside g) : SmallInside (q.innerCutoff * q.smallOuter E g) := by
  have h : q.smallOuter E g = ∑ k, ∑ n, E.outer₂ k n * q.outerField k (q.outerField n g) +
      ∑ k, E.outer₁ k * q.outerField k g + E.outer₀ * g := by
    simp only [smallOuter, LinearMap.add_apply, LinearMap.sum_apply]
    rfl
  rw [h]
  refine SmallInside.mul_left q.small_innerCutoff_periodic (((SmallInside.sum _ fun k _ =>
    SmallInside.sum _ fun n _ => ?_).add (SmallInside.sum _ fun k _ => ?_)).add ?_)
  · exact (q.small_outerField_inside (q.small_outerField_inside hg n) k).mul_left (hper.1 k n)
  · exact (q.small_outerField_inside hg k).mul_left (hper.2.1 k)
  · exact hg.mul_left hper.2.2

/-- The averaged operator on a smooth function in the representation multiplied by `√ρ`. -/
theorem SmallOuterBound.averaged_ae (h : q.SmallOuterBound E δ)
    (hsymm : ∀ k n, E.outer₂ k n = E.outer₂ n k) (hper : E.OuterForall (· ∈ smallPeriodic))
    {τ : ℝ} (hτ : |τ| ≤ 1) {g : Smooth} (hg : SmallInside g) :
    haveI := (smallRotationLaw_cayley q.S_pos τ).mass
    (h.coefficientField (hρ := hρ) (hpos := hpos) (hΛ := hΛ) hsymm hper).averaged
        (smallUnitWeighted smallShellProfile q.S τ (smallCayleyLaw q.S_pos τ) hρ.continuous hpos)
        (q.smallField_smooth hρ hpos hΛ hg) =ᵐ[smallLineMeasure q.S]
      fun z => Real.sqrt (ρ z.2.2) * smallLineFun (q.averagedOuter E τ g) z := by
  have := (smallRotationLaw_cayley q.S_pos τ).mass
  let G := smallOuterGeometry q.S q.Ω hρ hpos hΛ
  let Q := smallUnitWeighted smallShellProfile q.S τ (smallCayleyLaw q.S_pos τ) hρ.continuous hpos
  let he := h.coefficientField (hρ := hρ) (hpos := hpos) (hΛ := hΛ) hsymm hper
  let g' := joinedLinearOuterAverage q.S τ g
  have hg' : SmallInside g' := hg.outerAverage q.S τ
  let hf := q.smallField_smooth hρ hpos hΛ hg
  let hf' := q.smallField_smooth hρ hpos hΛ hg'
  have hr : Continuous fun z : SmallLine => Real.sqrt (ρ z.2.2) := Real.continuous_sqrt.comp
    (hρ.continuous.comp (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)))
  have h₀ : Q (hf.memLp.toLp _) = hf'.memLp.toLp _ := smallUnitWeighted_toLp _ hpos q.S_pos hτ hg
  have h₁ (i : SmallDirection) : Q ((hf.memLp_first i).toLp _) = (hf'.memLp_first i).toLp _ := by
    have hi := q.small_outerField_inside hg i
    refine (smallUnitWeighted_toLp _ hpos q.S_pos hτ hi (h' := (hi.outerAverage q.S τ).memLp hr)).trans
      (MemLp.toLp_congr _ _ (Eventually.of_forall fun z => ?_))
    change _ = Real.sqrt (ρ z.2.2) * smallLineFun (q.outerField i g') z
    rw [small_outerField_average]
  have h₂ (i j : SmallDirection) :
      Q ((hf.memLp_second i j).toLp _) = (hf'.memLp_second i j).toLp _ := by
    have hi := q.small_outerField_inside (q.small_outerField_inside hg j) i
    refine (smallUnitWeighted_toLp _ hpos q.S_pos hτ hi (h' := (hi.outerAverage q.S τ).memLp hr)).trans
      (MemLp.toLp_congr _ _ (Eventually.of_forall fun z => ?_))
    change _ = Real.sqrt (ρ z.2.2) * smallLineFun (q.outerField i (q.outerField j g')) z
    rw [small_outerField_average, small_outerField_average]
  have hin := small_inside_operator (q := q) hper hg'
  have h₃ : he.averaged Q hf = Q ((hin.memLp hr).toLp _) := by
    have h₄ : he.averaged Q hf = Q (he.averaged (ContinuousLinearMap.id ℝ _) hf') := by
      unfold SmallCoefficientField.averaged
      simp only [h₀, h₁, h₂]
      rfl
    rw [h₄]
    refine congrArg Q (Lp.ext ?_)
    filter_upwards [he.averaged_id_ae hf', (hin.memLp hr).coeFn_toLp] with z h₅ h₆
    rw [h₅, h₆]
    refine congrArg (Real.sqrt (ρ z.2.2) * ·) ?_
    let y : Outer := (z.1, joinedLinearTorusRep z.2.1, z.2.2)
    change (∑ i, ∑ j, ((q.innerCutoff : Outer → ℝ) y * (E.outer₂ i j : Outer → ℝ) y) *
        (q.outerField i (q.outerField j g') : Outer → ℝ) y) +
      (∑ i, ((q.innerCutoff : Outer → ℝ) y * (E.outer₁ i : Outer → ℝ) y) *
        (q.outerField i g' : Outer → ℝ) y) +
      ((q.innerCutoff : Outer → ℝ) y * (E.outer₀ : Outer → ℝ) y) * (g' : Outer → ℝ) y =
        (q.innerCutoff : Outer → ℝ) y * (q.smallOuter E g' : Outer → ℝ) y
    rw [principalSmall_outer_apply, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    simp only [Finset.mul_sum, mul_assoc]
  change he.averaged Q hf =ᵐ[smallLineMeasure q.S] _
  rw [h₃, smallUnitWeighted_toLp _ hpos q.S_pos hτ hin (h' := (hin.outerAverage q.S τ).memLp hr)]
  exact ((hin.outerAverage q.S τ).memLp hr).coeFn_toLp

end JoinedParams

end NLW
