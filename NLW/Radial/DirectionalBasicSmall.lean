module

public import NLW.Radial.DirectionalBasicCoefficient
public import NLW.Radial.DirectionalBasicForm
public import NLW.Radial.DirectionalBasicHalf
public import NLW.Radial.DirectionalBasicTest
public import NLW.Radial.JoinedLinearBasicSmall

import all NLW.Radial.JoinedLinearBasicSmall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The small operator with the directional averages against the additional test

Section 5.4, (5.38), the additional test (5.41), with the directional averages. The small operator
`Π_τ χ E Π_τ F` with the directional averages, paired with the averaged test `S_τ (√ρ χ F_x)`, is
bounded by a constant times the size of the coefficients with their derivatives along `∂ₓ`, `∂_Ω`
and the rotations, times the size of `S₀`, times the square of the first-order norm of the field
near the support of the coefficients. The theorem assumes `ε ≤ 1/16`, `|τ| ≤ 1`, symmetric periodic
coefficients which vanish for `κ < 1/4`, and a weight with logarithmic gradient at most `1/3`. No
derivative transverse to `Ω` enters.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

namespace JoinedParams

variable {q : JoinedParams} {E : JoinedSmallOperator} {b s τ : ℝ}

variable {S₀ : Lp ℝ 2 (smallLineMeasure q.S) →L[ℝ] Lp ℝ 2 (smallLineMeasure q.S)}
  {i : Option UnitSphere}

/-- The small operator with the directional averages on a field which vanishes for large `|x|`,
against the averaged test of its derivative `∂ₓ`. -/
private theorem abs_directional_test_le (hτ : |τ| ≤ 1) (h : q.DirectionalBasicSmall E b)
    (hsymm : ∀ k n, E.outer₂ k n = E.outer₂ n k) (hper : E.OuterForall (· ∈ smallPeriodic))
    (hS : q.DirectionalWaveOperator s S₀)
    (hΛ : ∀ y : UnitSphere, ‖outerLogWeightGradient q.S (q.basicRho i) y‖ ≤ 1 / 3) {g : Smooth}
    (hg : SmallInside g) (hH : SmallInside (q.directionalOuterPart E τ g)) {N : ℝ}
    (hN : ‖q.lineVec i hg‖ ≤ N) (hN' : ∀ l, ‖q.lineVec i (q.small_outerField_inside hg l)‖ ≤ N) :
    |⟪q.lineVec i hH, q.directionalBasicTest τ S₀ (q.lineVec i (q.small_outerField_inside hg
        none))⟫_ℝ| ≤
      q.basicSmallConstant * (b * s * N ^ 2) := by
  have := (smallRotationLaw_cayley q.S_pos τ).mass
  have hν := smallRotationLaw_cayley q.S_pos τ
  have hs := hS.nonneg
  have hb := (h.2.2).nonneg
  have hM : 1 ≤ q.averageConstant := one_le_smallUnitConstant _ _
  have hm : 1 ≤ q.basicFlowSize := one_le_basicFlowSize
  let G := smallOuterGeometry q.S q.Ω (q.contDiff_basicRho i) (q.basicRho_pos i) hΛ
  let hf := q.smallField_smooth (q.contDiff_basicRho i) (q.basicRho_pos i) hΛ hg
  let hE := h.smallOuterBound
  let he := hE.coefficientField (hρ := q.contDiff_basicRho i) (hpos := q.basicRho_pos i) (hΛ := hΛ)
    hsymm hper
  let A := directionalLineWeighted smallShellProfile q.S q.Ω τ (smallCayleyLaw q.S_pos τ)
    (q.contDiff_basicRho i).continuous (q.basicRho_pos i)
  have hS' := hS.directionalBasic_testOperator (q.contDiff_basicRho i) (q.basicRho_pos i) hΛ hτ
  have hcentral : ∀ k ∈ ({none, some none} : Set SmallDirection), G.Central k := by
    rintro k (rfl | rfl)
    · exact smallOuterGeometry_central_radial
    · exact smallOuterGeometry_central_phase
  have hgain (k n : SmallDirection) := hS.directionalBasic_smallGain (q.contDiff_basicRho i)
    (q.basicRho_pos i) hΛ hτ (h.1 k n) (he.bounded k n)
  have h₁ := he.abs_inner_test_le hcentral (by change (0 : ℝ) ≤ 1 / 3; norm_num)
    (smallRegularizer_directional smallShellProfile q.Ω (q.contDiff_basicRho i).continuous
      (q.basicRho_pos i) (q.contDiff_basicRho i) hΛ hν hτ) hM (by positivity) hf hS'
        (k := none) (Or.inl rfl) (by positivity) hgain (N := N) hN hN'
  have h₂ : he.averaged A hf = q.lineVec i hH := by
    apply Lp.ext
    exact (hE.directionalBasic_averaged_ae hsymm hper hτ hg).trans (lineVec_ae hH).symm
  rw [h₂] at h₁
  refine h₁.trans_eq ?_
  rw [basicSmallConstant]
  change smallRegularConstant _ (1 / 3) 0 _ _ * _ = _
  ring

/-- The averaged test does not see the difference of two functions which agree near its support. -/
private theorem directionalTest_congr (hτ : |τ| ≤ 1)
    (hS : q.BasicWaveOperator s S₀) {g g' : Smooth} (hg : SmallInside g) (hg' : SmallInside g')
    (h : ∀ z : Outer, z.1 ∈ Icc (-(3 / 4) / q.ε - 1) ((3 / 4 * q.K - 1) / q.ε + 1) →
      (g : Outer → ℝ) z = (g' : Outer → ℝ) z) :
    q.directionalBasicTest τ S₀ (q.lineVec i hg) = q.directionalBasicTest τ S₀ (q.lineVec i hg') :=
        by
  have := (smallRotationLaw_cayley q.S_pos τ).mass
  let Q := directionalLineAverage smallShellProfile q.S q.Ω τ (smallCayleyLaw q.S_pos τ)
  have hd := smallInside_sub hg hg'
  have h₁ : S₀ (Q (q.lineVec i hd)) = 0 := hS.directionalBasic_off hτ hd fun z hz => sub_eq_zero.2
      (h z hz)
  have h₂ : q.lineVec i hg = q.lineVec i hd + q.lineVec i hg' := by
    rw [← lineVec_add hd hg']
    exact lineVec_congr _ _ (sub_add_cancel g g').symm
  change Q (S₀ (Q (q.lineVec i hg))) = Q (S₀ (Q (q.lineVec i hg')))
  rw [h₂, map_add, map_add, h₁, zero_add]

/-- Section 5.4, (5.38), the additional test: the small operator with the directional averages on
the outer interval against the averaged test. The number `N` bounds the weighted norms over the
extended line of the field with the radial cutoff `smallPlateau` and of its first derivatives. -/
theorem directionalBasic_abs_small_test_le (hq : JoinedLinearOrderRange q) (hε : q.ε ≤ 1 / 16) (hτ
    : |τ| ≤ 1)
    (h : q.DirectionalBasicSmall E b) (hsymm : ∀ k n, E.outer₂ k n = E.outer₂ n k)
    (hper : E.OuterForall (· ∈ smallPeriodic))
    (hsupp : E.OuterForall fun e => ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e : Outer → ℝ) z = 0)
    (hS : q.DirectionalWaveOperator s S₀)
    (hΛ : ∀ y : UnitSphere, ‖outerLogWeightGradient q.S (q.basicRho i) y‖ ≤ 1 / 3) {F : Smooth}
    (hF : F ∈ smallPeriodic) (hH : SmallInside (q.cut * q.directionalOuterPart E τ F)) {N : ℝ}
    (hN : ‖q.lineVec i (q.smallPlateau_inside hF)‖ ≤ N)
    (hN' : ∀ l, ‖q.lineVec i (q.small_outerField_inside (q.smallPlateau_inside hF) l)‖ ≤ N) :
    |⟪q.lineVec i hH, q.directionalBasicTest τ S₀ (q.cutRadial i hF)⟫_ℝ| ≤
      q.basicSmallConstant * (b * s * N ^ 2) := by
  let g := q.smallPlateau * F
  let hg : SmallInside g := q.smallPlateau_inside hF
  have hHg : SmallInside (q.directionalOuterPart E τ g) :=
    (small_inside_operator hper (hg.directionalBasic q.S q.Ω τ)).directionalBasic q.S q.Ω τ
  have hT := hS.directionalBasicTest hτ
  have e₁ : q.directionalBasicTest τ S₀ (q.cutRadial i hF) =
      q.directionalBasicTest τ S₀ (q.lineVec i (q.small_outerField_inside hg none)) :=
    directionalTest_congr hτ hS.toBasicWaveOperator _ _ fun z hz => radial_plateau_mul hq hε F hz
  have e₂ : q.directionalBasicTest τ S₀ (q.lineVec i hH) = q.directionalBasicTest τ S₀ (q.lineVec i
      hHg) := by
    refine directionalTest_congr hτ hS.toBasicWaveOperator _ _ fun z hz => ?_
    rw [directionalBasic_smallPlateau hε hτ hsupp F]
    have hε₀ := q.eps_pos
    have hK := hq.four_le_K
    have h₁ := mul_le_mul_of_nonneg_left hz.1 hε₀.le
    have h₂ := mul_le_mul_of_nonneg_left hz.2 hε₀.le
    have h₃ : q.ε * (-(3 / 4) / q.ε - 1) = -(3 / 4) - q.ε := by field_simp
    have h₄ : q.ε * ((3 / 4 * q.K - 1) / q.ε + 1) = 3 / 4 * q.K - 1 + q.ε := by field_simp
    rw [h₃] at h₁
    rw [h₄] at h₂
    have hc : (q.cut : Outer → ℝ) z = 1 := q.basicProfile_eq_one (by linarith) (by linarith)
    change (q.cut : Outer → ℝ) z * _ = _
    rw [hc, one_mul]
  rw [e₁, ← hT.symm, e₂, hT.symm]
  exact abs_directional_test_le hτ h hsymm hper hS hΛ hg hHg hN hN'

end JoinedParams

end NLW
