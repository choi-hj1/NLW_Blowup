module

public import NLW.Radial.PrincipalSmallCutoff
public import NLW.Radial.PrincipalSmallPairIntegral

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The averaged small operator on the outer interval paired with the local multipliers

Lemma 5.6, (5.38), for the local multipliers. For a joined field `(f, F)` the function `h = Π_τ χ E
Π_τ F` is a source on the outer interval; its representation on the ball is a source on the ball.
The pairing of `h` with `F_x + η ∂_Ω F + ε λ F` on the outer interval, minus the pairing of its
representation with the ball multiplier of `f`, is at most a constant times `δ ε^(-4) N₁²`. Here `δ`
bounds the coefficients of `E` with the cutoff `χ` and the derivatives of the principal ones along
`∂ₓ`, `∂_Ω` and the scaled rotations, and `N₁` bounds the norms with the weight `ρ_c` of the field
and its first derivatives along the same fields, for the field cut off to `1/16 < κ < 1.45 K`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

private theorem norm_toLp_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : MemLp f 2 μ) {A : ℝ} (hA : 0 ≤ A) (h : ∫ x, f x ^ 2 ∂μ ≤ A ^ 2) : ‖hf.toLp f‖ ≤ A := by
  refine abs_le_of_sq_le_sq ?_ hA |> le_trans (le_abs_self _)
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]
  change f x * f x = _
  ring

namespace JoinedParams

variable {q : JoinedParams}

/-- The functions `F, F_x, ∂_Ω F` and the scaled rotations of `F`. -/
@[expose] noncomputable def smallComponent (q : JoinedParams) : Option SmallDirection → Smooth → Smooth
  | none, F => F
  | some k, F => q.outerField k F

/-- The constant of the pairing of the averaged small operator with the local multipliers. It
depends on the velocity of the torus only. -/
@[expose] noncomputable def smallHalfConstant (Ω : ℝ × ℝ) : ℝ :=
  3 * smallRegularConstant (Fintype.card SmallDirection) (1 / 3) 0
    (smallUnitConstant smallShellProfile Ω) 0

variable {E : JoinedSmallOperator} {τ : ℝ}

theorem small_averagedOuter_inside (hper : E.OuterForall (· ∈ smallPeriodic)) (τ : ℝ) {g : Smooth}
    (hg : SmallInside g) : SmallInside (q.averagedOuter E τ g) :=
  (small_inside_operator hper (hg.outerAverage q.S τ)).outerAverage q.S τ

/-- On the support of the averaged operator the field with the radial cutoff has the same local
multiplier as the field. -/
theorem small_pairDensity_plateau (rc : ℝ) (ξ : ℝ → ℝ) (i : Option UnitSphere) (F : Smooth)
    {h : Smooth} (hh : ∀ w : Outer, 1 + q.ε * w.1 < 3 / 16 ∨ 7 / 5 * q.K ≤ 1 + q.ε * w.1 →
      (h : Outer → ℝ) w = 0) (z : SmallLine) :
    q.smallPairDensity rc ξ i (q.smallPlateau * F) h z = q.smallPairDensity rc ξ i F h z := by
  by_cases hz : 1 + q.ε * z.1 < 3 / 16 ∨ 7 / 5 * q.K ≤ 1 + q.ε * z.1
  · have h₀ : smallLineFun h z = 0 := hh _ hz
    rw [smallPairDensity, smallPairDensity, h₀, mul_zero, mul_zero]
  obtain ⟨h₁, h₂⟩ := not_or.1 hz
  rw [not_lt] at h₁
  rw [not_le] at h₂
  let w : Outer := (z.1, joinedLinearTorusRep z.2.1, z.2.2)
  have hc : Continuous fun y : Outer => 1 + q.ε * y.1 := by fun_prop
  have hnear : (q.smallPlateau * F : Outer → ℝ) =ᶠ[𝓝 w] (F : Outer → ℝ) := by
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (show 1 / 8 < 1 + q.ε * w.1 by
      change 1 / 8 < 1 + q.ε * z.1
      linarith)), hc.continuousAt.eventually (gt_mem_nhds (show 1 + q.ε * w.1 < _ from h₂))]
      with y h₃ h₄
    change (q.smallPlateau : Outer → ℝ) y * (F : Outer → ℝ) y = _
    rw [q.smallPlateau_eq_one h₃.le h₄.le, one_mul]
  have hF : smallLineFun (q.smallPlateau * F) z = smallLineFun F z := hnear.self_of_nhds
  have hd (k : SmallDirection) : smallLineFun (q.outerField k (q.smallPlateau * F)) z =
      smallLineFun (q.outerField k F) z :=
    (joinedLinearDerivation_congr (q.outerField k) hnear).self_of_nhds
  simp only [smallPairDensity, smallPairTest, hF, hd]

variable {a₀ Cρ rc : ℝ} {ξ ϱ : ℝ → ℝ} (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)

include H

/-- Lemma 5.6, (5.38), for the local multipliers and the part `Π_τ χ E Π_τ` of the small operator on
the outer interval, for a joined field and every weight of the joined norms, the weight one
included.

Assumptions on the parameters: `ε ≤ 1/16`; the clock of the ball with `a₀ > 0` and hyperbolic
radius at least three at the interface; the bound `D` of the derivative of the radial cutoff;
the logarithmic gradients of the localized weights are at most `1/3`. The coefficients are
symmetric in the principal part, periodic, zero for `κ < 1/4`, and bounded by `δ` as in
`SmallOuterBound`. The width satisfies `|τ| ≤ 1`, with zero included. The density of the pairing
on the ball is assumed to be integrable. -/
theorem SmallOuterBound.abs_pairing_le {δ D N₁ : ℝ} (h : q.SmallOuterBound E δ) (hδ : 0 ≤ δ)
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
      (q.sourceToBall (q.averagedOuter E τ z.2) : Cell → ℝ)) (q.ballClockMeasure rc)) :
    |(∫ w, (q.outerMultiplier z.2 : Outer → ℝ) w * (q.averagedOuter E τ z.2 : Outer → ℝ) w
        ∂q.outerMeasure i) -
      ballLoad H i z.1 (q.sourceToBall (q.averagedOuter E τ z.2) : Cell → ℝ)| ≤
        smallHalfConstant q.Ω * (δ * smallTestBound a₀ D q.ε * N₁ ^ 2) := by
  have hK := q.one_le_K
  let g : Smooth := q.smallPlateau * z.2
  have hg : SmallInside g := q.smallPlateau_inside hz.2.1
  let A : Smooth := q.averagedOuter E τ z.2
  have hA : q.averagedOuter E τ g = A := averagedOuter_smallPlateau hε hτ hsupp z.2
  have hAin : SmallInside A := hA ▸ small_averagedOuter_inside hper τ hg
  have hzero : ∀ w : Outer, 1 + q.ε * w.1 < 3 / 16 ∨ 7 / 5 * q.K ≤ 1 + q.ε * w.1 →
      (A : Outer → ℝ) w = 0 := fun w hw => averagedOuter_eq_zero_of_kappa hε hτ hsupp z.2 hw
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
  let Q := smallUnitWeighted smallShellProfile q.S τ (smallCayleyLaw q.S_pos τ) hρ.continuous hpos
  let hf := q.smallField_smooth hρ hpos hΛ' hg
  let he := h.coefficientField (hρ := hρ) (hpos := hpos) (hΛ := hΛ') hsymm hper
  have hae := h.averaged_ae (hρ := hρ) (hpos := hpos) (hΛ := hΛ') hsymm hper hτ hg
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
    (smallPair_seam_value H ha₀ hξ hD hΛ₁ i) (Z := smallUnitFlow q.S)
    (fun j => by
      rcases j with j | v
      · exact ⟨smallTorusVelocity j, none, rfl⟩
      · exact ⟨0, some v, rfl⟩)
    (one_le_smallUnitConstant smallShellProfile q.Ω)
    (smallRegularizer_unit smallShellProfile q.Ω hρ.continuous hpos hρ hΛ' hν hτ) he hδ hf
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
