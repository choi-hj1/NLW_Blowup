module

public import NLW.Radial.DirectionalBasicRepresent
public import NLW.Radial.PrincipalSmallOuterHalf

import all NLW.Radial.PrincipalSmallOuterHalf
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The small operator with the directional averages against the local multipliers

Section 5.4, (5.38) for the multiplier `𝔪`, with the directional averages. For a joined field `(f,
F)` the function `h = Π_τ χ E Π_τ F` with the directional averages is a source on the outer
interval. Its pairing with `F_x + η ∂_Ω F + ε λ F` on the outer interval, minus the pairing of its
representation with the ball multiplier of `f`, is, under the hypotheses of the theorem, at most a
constant times `δ ε^(-4) N₁²`. The constant depends on `Ω`, on the clock constant `a₀` and on the
bound `D` of the radial cutoff, and `N₁` bounds the weighted norms of the components of `F`. Here
`δ` bounds the coefficients of `E` with the cutoff `χ` and the derivatives of the principal ones
along `∂ₓ`, `∂_Ω` and the scaled rotations. No derivative of a coefficient transverse to `Ω` enters.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

namespace JoinedParams

variable (q : JoinedParams)

variable {q} {ρ : Space → ℝ} {hρ : ContDiff ℝ ∞ ρ} {hpos : ∀ y, 0 < ρ y} {Λ : ℝ}
  {hΛ : ∀ y : UnitSphere, ‖outerLogWeightGradient q.S ρ y‖ ≤ Λ} {E : JoinedSmallOperator} {δ : ℝ}

/-- The operator with the directional averages on a smooth function in the representation multiplied
by `√ρ`. -/
theorem SmallOuterBound.directionalBasic_averaged_ae (h : q.SmallOuterBound E δ)
    (hsymm : ∀ k n, E.outer₂ k n = E.outer₂ n k) (hper : E.OuterForall (· ∈ smallPeriodic))
    {τ : ℝ} (hτ : |τ| ≤ 1) {g : Smooth} (hg : SmallInside g) :
    haveI := (smallRotationLaw_cayley q.S_pos τ).mass
    (h.coefficientField (hρ := hρ) (hpos := hpos) (hΛ := hΛ) hsymm hper).averaged
        (directionalLineWeighted smallShellProfile q.S q.Ω τ (smallCayleyLaw q.S_pos τ)
            hρ.continuous hpos)
        (q.smallField_smooth hρ hpos hΛ hg) =ᵐ[smallLineMeasure q.S]
      fun z => Real.sqrt (ρ z.2.2) * smallLineFun (q.directionalOuterPart E τ g) z := by
  have := (smallRotationLaw_cayley q.S_pos τ).mass
  let G := smallOuterGeometry q.S q.Ω hρ hpos hΛ
  let Q := directionalLineWeighted smallShellProfile q.S q.Ω τ (smallCayleyLaw q.S_pos τ)
      hρ.continuous hpos
  let he := h.coefficientField (hρ := hρ) (hpos := hpos) (hΛ := hΛ) hsymm hper
  let g' := directionalOuterAverage q.S q.Ω τ g
  have hg' : SmallInside g' := hg.directionalBasic q.S q.Ω τ
  let hf := q.smallField_smooth hρ hpos hΛ hg
  let hf' := q.smallField_smooth hρ hpos hΛ hg'
  have hr : Continuous fun z : SmallLine => Real.sqrt (ρ z.2.2) := Real.continuous_sqrt.comp
    (hρ.continuous.comp (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)))
  have h₀ : Q (hf.memLp.toLp _) = hf'.memLp.toLp _ := directionalLineWeighted_toLp _ hpos q.Ω
      q.S_pos hτ hg
  have h₁ (i : SmallDirection) : Q ((hf.memLp_first i).toLp _) = (hf'.memLp_first i).toLp _ := by
    have hi := q.small_outerField_inside hg i
    refine (directionalLineWeighted_toLp _ hpos q.Ω q.S_pos hτ hi (h' := (hi.directionalBasic q.S
        q.Ω τ).memLp hr)).trans
      (MemLp.toLp_congr _ _ (Eventually.of_forall fun z => ?_))
    change _ = Real.sqrt (ρ z.2.2) * smallLineFun (q.outerField i g') z
    rw [directionalBasic_average_outerField]
  have h₂ (i j : SmallDirection) :
      Q ((hf.memLp_second i j).toLp _) = (hf'.memLp_second i j).toLp _ := by
    have hi := q.small_outerField_inside (q.small_outerField_inside hg j) i
    refine (directionalLineWeighted_toLp _ hpos q.Ω q.S_pos hτ hi (h' := (hi.directionalBasic q.S
        q.Ω τ).memLp hr)).trans
      (MemLp.toLp_congr _ _ (Eventually.of_forall fun z => ?_))
    change _ = Real.sqrt (ρ z.2.2) * smallLineFun (q.outerField i (q.outerField j g')) z
    rw [directionalBasic_average_outerField, directionalBasic_average_outerField]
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
  rw [h₃, directionalLineWeighted_toLp _ hpos q.Ω q.S_pos hτ hin (h' := (hin.directionalBasic q.S
      q.Ω τ).memLp hr)]
  exact ((hin.directionalBasic q.S q.Ω τ).memLp hr).coeFn_toLp

end JoinedParams

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

variable {q : JoinedParams}

variable {E : JoinedSmallOperator} {τ : ℝ}

theorem directionalBasic_outerPart_inside (hper : E.OuterForall (· ∈ smallPeriodic)) (τ : ℝ) {g :
    Smooth}
    (hg : SmallInside g) : SmallInside (q.directionalOuterPart E τ g) :=
  (small_inside_operator hper (hg.directionalBasic q.S q.Ω τ)).directionalBasic q.S q.Ω τ

variable {a₀ Cρ rc : ℝ} {ξ ϱ : ℝ → ℝ} (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)

include H

/-- Section 5.4, (5.38) for the multiplier `𝔪` and the part `Π_τ χ E Π_τ` of the small operator with
the directional averages on the outer interval, for a joined field and every weight of the joined
norms, the weight one included.

Assumptions on the parameters: `ε ≤ 1/16`; the clock of the ball with `a₀ > 0` and hyperbolic radius
at least three at the interface; the bound `D` of the derivative of the radial cutoff; the
logarithmic gradients of the localized weights are at most `1/3`. The coefficients are symmetric in
the principal part, periodic, zero for `κ < 1/4`, and bounded by `δ` as in `SmallOuterBound`. The
width satisfies `|τ| ≤ 1`, with zero included. The density of the pairing on the ball is assumed to
be integrable. -/
theorem SmallOuterBound.directionalBasic_abs_pairing_le {δ D N₁ : ℝ} (h : q.SmallOuterBound E δ)
    (hδ : 0 ≤ δ)
    (hsymm : ∀ k n, E.outer₂ k n = E.outer₂ n k) (hper : E.OuterForall (· ∈ smallPeriodic))
    (hsupp : E.OuterForall fun e => ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e : Outer → ℝ) z = 0)
    (hε : q.ε ≤ 1 / 16) (hτ : |τ| ≤ 1) (ha₀ : 0 < a₀) (hξ : 3 ≤ ξ rc)
    (hD : ∀ s, |_root_.deriv (ballRadialCutoff q.ε) s| ≤ D)
    (hΛ : ∀ ystar y : UnitSphere,
      ‖outerLogWeightGradient q.S (radialOuterRho q.ε q.ℓ q.α q.N₀ ystar) y‖ ≤ 1 / 3)
    (i : Option UnitSphere) {z : Ball × Smooth} (hz : z ∈ q.fieldSpace) (hN : 0 ≤ N₁)
    (hF : ∀ a, ∫ w, q.smallWeight i w.2.2 *
      smallLineFun (q.smallComponent a (q.smallPlateau * z.2)) w ^ 2 ∂smallLineMeasure q.S ≤ N₁ ^ 2)
    (hb : Integrable (ballLoadDensity H i z.1
      (q.sourceToBall (q.directionalOuterPart E τ z.2) : Cell → ℝ)) (q.ballClockMeasure rc)) :
    |(∫ w, (q.outerMultiplier z.2 : Outer → ℝ) w * (q.directionalOuterPart E τ z.2 : Outer → ℝ) w
        ∂q.outerMeasure i) -
      ballLoad H i z.1 (q.sourceToBall (q.directionalOuterPart E τ z.2) : Cell → ℝ)| ≤
        smallHalfConstant q.Ω * (δ * smallTestBound a₀ D q.ε * N₁ ^ 2) := by
  have hK := q.one_le_K
  let g : Smooth := q.smallPlateau * z.2
  have hg : SmallInside g := q.smallPlateau_inside hz.2.1
  let A : Smooth := q.directionalOuterPart E τ z.2
  have hA : q.directionalOuterPart E τ g = A := directionalBasic_smallPlateau hε hτ hsupp z.2
  have hAin : SmallInside A := hA ▸ directionalBasic_outerPart_inside hper τ hg
  have hzero : ∀ w : Outer, 1 + q.ε * w.1 < 3 / 16 ∨ 7 / 5 * q.K ≤ 1 + q.ε * w.1 →
      (A : Outer → ℝ) w = 0 := fun w hw => directionalBasic_eq_zero_of_kappa hε hτ hsupp z.2 hw
  have hleft : ∀ w : Outer, w.1 ≤ q.left → (A : Outer → ℝ) w = 0 := fun w hw => by
    refine hzero w (Or.inl ?_)
    have h₁ := mul_le_mul_of_nonneg_left hw q.eps_pos.le
    rw [left, mul_div_cancel₀ _ q.eps_pos.ne'] at h₁
    linarith
  have hΛ₁ : ∀ ystar y : UnitSphere,
      ‖outerLogWeightGradient q.S (radialOuterRho q.ε q.ℓ q.α q.N₀ ystar) y‖ ≤ 1 :=
    fun ystar y => (hΛ ystar y).trans (by norm_num)
  have hint := integrable_smallPairDensity H ha₀ hξ hD hΛ₁ i hz.2.1 hAin
  rw [small_pairing_eq H hz i hAin.1 hleft (fun w hw => hzero w (Or.inr hw)) hint hb]
  -- the averaged operator in the weighted representation
  have hρ := q.contDiff_smallWeight i
  have hpos := q.smallWeight_pos i
  have hΛ' := q.norm_smallWeight_gradient_le (by norm_num) hΛ i
  have hν := smallRotationLaw_cayley q.S_pos τ
  have := hν.mass
  let Q := directionalLineWeighted smallShellProfile q.S q.Ω τ (smallCayleyLaw q.S_pos τ)
      hρ.continuous hpos
  let hf := q.smallField_smooth hρ hpos hΛ' hg
  let he := h.coefficientField (hρ := hρ) (hpos := hpos) (hΛ := hΛ') hsymm hper
  have hae := h.directionalBasic_averaged_ae (hρ := hρ) (hpos := hpos) (hΛ := hΛ') hsymm hper hτ hg
  have hl := q.left_lt_right.le
  have hr : q.right ≤ smallCollarEnd q.ε := by
    refine div_le_div_of_nonneg_right ?_ q.eps_pos.le
    change q.K - 1 ≤ 2 * q.K - 1
    linarith
  have hnorm (a : Option SmallDirection) (hm : MemLp (fun w : SmallLine =>
      Real.sqrt (q.smallWeight i w.2.2) * smallLineFun (q.smallComponent a g) w) 2
        (smallLineMeasure q.S)) : ‖hm.toLp _‖ ≤ N₁ := by
    refine norm_toLp_le hm hN (le_trans (le_of_eq ?_) (hF a))
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    change (_ * _) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (hpos _).le]
  have hmain := small_abs_integral_seam_le hl hr
    (smallTestBound_nonneg q.eps_pos ha₀ ((abs_nonneg _).trans (hD 0)))
    (smallPair_seam_radial H ha₀ hξ hD i) (smallPair_seam_phase H ha₀ hξ hD hΛ₁ i)
    (smallPair_seam_value H ha₀ hξ hD hΛ₁ i) (Z := smallAuxFlow q.S 0)
    (fun j => ⟨0, j, rfl⟩)
    (one_le_smallUnitConstant smallShellProfile q.Ω)
    (smallRegularizer_directional smallShellProfile q.Ω hρ.continuous hpos hρ hΛ' hν hτ) he hδ hf
    (hnorm none _) (fun k => hnorm (some k) _)
  refine le_trans (le_of_eq (congrArg _ (integral_congr_ae ?_))) hmain
  filter_upwards [hae] with w hw
  rw [hw, hA, ← small_pairDensity_plateau rc ξ i z.2 hzero w]
  change q.smallWeight i w.2.2 * q.smallPairTest rc ξ i (smallLineFun g)
    (fun k => smallLineFun (q.outerField k g)) w * smallLineFun A w =
      Real.sqrt (q.smallWeight i w.2.2) * smallLineFun A w *
        (Real.sqrt (q.smallWeight i w.2.2) * q.smallPairTest rc ξ i (smallLineFun g)
          (fun k => smallLineFun (q.outerField k g)) w)
  nth_rewrite 1 [← Real.mul_self_sqrt (hpos w.2.2).le]
  ring

end JoinedParams

end NLW
