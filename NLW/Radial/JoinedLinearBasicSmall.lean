module

public import NLW.Radial.JoinedLinearBasicForm
public import NLW.Radial.PrincipalSmallActual
public import NLW.Radial.PrincipalSmallCutoff
public import NLW.Radial.PrincipalSmallWaveTest

import NLW.Radial.PrincipalSmallFull
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The small operator against the additional test

Lemma 5.6, (5.38), for the additional test of (5.41). The averaged small operator `Π_τ χ E Π_τ F` on
the outer interval, paired with the averaged test `S_τ (√ρ χ F_x)`, is bounded by the size of the
coefficients with their derivatives times the size of `S₀` times the square of the first-order norm
of the field near the support of the coefficients. No second derivative of the field enters, and the
bound is uniform in the width of the averages.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

namespace JoinedParams

/-- The coefficients of the small operator with the cutoff of the outer interval have derivatives of
order at most `20` bounded by `b`. -/
@[expose] def BasicSmall (q : JoinedParams) (E : JoinedSmallOperator) (b : ℝ) : Prop :=
  E.OuterForall fun e => q.BasicTame (q.innerCutoff * e) b

variable {q : JoinedParams} {E : JoinedSmallOperator} {b s τ : ℝ}

theorem BasicSmall.smallOuterBound (h : q.BasicSmall E b) :
    q.SmallOuterBound E (q.basicFlowSize * b) := by
  have hb := (h.2.2).nonneg
  have h₁ : b ≤ q.basicFlowSize * b := le_mul_of_one_le_left hb one_le_basicFlowSize
  refine ⟨fun i j z hz => ((h.1 i j).value hz).trans h₁, fun k i j z hz => ?_,
    fun i z hz => ((h.2.1 i).value hz).trans h₁, fun z hz => (h.2.2.value hz).trans h₁⟩
  rcases k with _ | _ | k
  · exact ((h.1 i j).radial hz).trans h₁
  · refine ((h.1 i j).time hz).trans (mul_le_mul_of_nonneg_right ?_ hb)
    unfold basicFlowSize
    linarith
  · exact ((h.1 i j).letter (Sum.inr k) hz).trans h₁

/-- The constant of the pairing of the small operator with the additional test. -/
@[expose] noncomputable def basicSmallConstant (q : JoinedParams) : ℝ :=
  smallRegularConstant (Fintype.card SmallDirection) (1 / 3) 0 q.averageConstant
    (2 * q.averageConstant + 3) * q.basicFlowSize

theorem smallInside_sub {g h : Smooth} (hg : SmallInside g) (hh : SmallInside h) :
    SmallInside (g - h) := by
  have h₁ := smallInside_smul (-1 : ℝ) hh
  rw [neg_one_smul] at h₁
  rw [sub_eq_add_neg]
  exact hg.add h₁

variable {S₀ : Lp ℝ 2 (smallLineMeasure q.S) →L[ℝ] Lp ℝ 2 (smallLineMeasure q.S)}
  {i : Option UnitSphere}

/-- The averaged small operator on a field which vanishes for large `|x|`, against the averaged test
of its derivative `∂ₓ`. -/
private theorem abs_averaged_test_le (hτ : |τ| ≤ 1) (h : q.BasicSmall E b)
    (hsymm : ∀ k n, E.outer₂ k n = E.outer₂ n k) (hper : E.OuterForall (· ∈ smallPeriodic))
    (hS : q.BasicWaveOperator s S₀)
    (hΛ : ∀ y : UnitSphere, ‖outerLogWeightGradient q.S (q.basicRho i) y‖ ≤ 1 / 3) {g : Smooth}
    (hg : SmallInside g) (hH : SmallInside (q.averagedOuter E τ g)) {N : ℝ}
    (hN : ‖q.lineVec i hg‖ ≤ N) (hN' : ∀ l, ‖q.lineVec i (q.small_outerField_inside hg l)‖ ≤ N) :
    |⟪q.lineVec i hH, q.averagedTest τ S₀ (q.lineVec i (q.small_outerField_inside hg none))⟫_ℝ| ≤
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
  let A := smallUnitWeighted smallShellProfile q.S τ (smallCayleyLaw q.S_pos τ)
    (q.contDiff_basicRho i).continuous (q.basicRho_pos i)
  have hS' := hS.averaged_smallTestOperator (q.contDiff_basicRho i) (q.basicRho_pos i) hΛ hτ
  have hcentral : ∀ k ∈ ({none, some none} : Set SmallDirection), G.Central k := by
    rintro k (rfl | rfl)
    · exact smallOuterGeometry_central_radial
    · exact smallOuterGeometry_central_phase
  have hgain (k n : SmallDirection) := hS.averaged_smallGain (q.contDiff_basicRho i)
    (q.basicRho_pos i) hΛ hτ (h.1 k n) (he.bounded k n)
  have h₁ := he.abs_inner_test_le hcentral (by change (0 : ℝ) ≤ 1 / 3; norm_num)
    (smallRegularizer_unit smallShellProfile q.Ω (q.contDiff_basicRho i).continuous
      (q.basicRho_pos i) (q.contDiff_basicRho i) hΛ hν hτ) hM (by positivity) hf hS'
        (k := none) (Or.inl rfl) (by positivity) hgain (N := N) hN hN'
  have h₂ : he.averaged A hf = q.lineVec i hH := by
    apply Lp.ext
    exact (hE.averaged_ae hsymm hper hτ hg).trans (lineVec_ae hH).symm
  rw [h₂] at h₁
  refine h₁.trans_eq ?_
  rw [basicSmallConstant]
  change smallRegularConstant _ (1 / 3) 0 _ _ * _ = _
  ring

/-- The radial cutoff of the small operator is constant near the support of `S₀`. -/
private theorem radial_plateau_mul (hq : JoinedLinearOrderRange q) (hε : q.ε ≤ 1 / 16) (F : Smooth)
    {z : Outer} (hz : z.1 ∈ Icc (-(3 / 4) / q.ε - 1) ((3 / 4 * q.K - 1) / q.ε + 1)) :
    (q.cut * joinedSmoothRadial F : Outer → ℝ) z =
      (joinedSmoothRadial (q.smallPlateau * F) : Outer → ℝ) z := by
  have hε₀ := q.eps_pos
  have hK := hq.four_le_K
  have h₁ := mul_le_mul_of_nonneg_left hz.1 hε₀.le
  have h₂ := mul_le_mul_of_nonneg_left hz.2 hε₀.le
  have h₃ : q.ε * (-(3 / 4) / q.ε - 1) = -(3 / 4) - q.ε := by field_simp
  have h₄ : q.ε * ((3 / 4 * q.K - 1) / q.ε + 1) = 3 / 4 * q.K - 1 + q.ε := by field_simp
  rw [h₃] at h₁
  rw [h₄] at h₂
  have hnear : (fun x => (q.smallPlateau : Outer → ℝ) (x, z.2)) =ᶠ[𝓝 z.1] fun _ => 1 := by
    filter_upwards [Ioo_mem_nhds (sub_one_lt z.1) (lt_add_one z.1)] with x hx
    have h₅ := mul_lt_mul_of_pos_left hx.1 hε₀
    have h₆ := mul_lt_mul_of_pos_left hx.2 hε₀
    exact q.smallPlateau_eq_one (z := (x, z.2)) (by change _ ≤ 1 + q.ε * x; linarith)
      (by change 1 + q.ε * x ≤ _; linarith)
  have hd : (joinedSmoothRadial q.smallPlateau : Outer → ℝ) z = 0 :=
    (hasDerivAt_joinedLinearRadial q.smallPlateau z.1 z.2).unique
      ((hasDerivAt_const z.1 (1 : ℝ)).congr_of_eventuallyEq hnear)
  have hc : (q.cut : Outer → ℝ) z = 1 := q.basicProfile_eq_one (by linarith) (by linarith)
  have hp : (q.smallPlateau : Outer → ℝ) z = 1 := hnear.self_of_nhds
  rw [Derivation.leibniz]
  change (q.cut : Outer → ℝ) z * _ = (q.smallPlateau : Outer → ℝ) z * _ +
    (F : Outer → ℝ) z * (joinedSmoothRadial q.smallPlateau : Outer → ℝ) z
  rw [hc, hd, hp, mul_zero, add_zero]

/-- The averaged test does not see the difference of two functions which agree near its support. -/
private theorem averagedTest_congr (hq : JoinedLinearOrderRange q) (hτ : |τ| ≤ 1)
    (hS : q.BasicWaveOperator s S₀) {g g' : Smooth} (hg : SmallInside g) (hg' : SmallInside g')
    (h : ∀ z : Outer, z.1 ∈ Icc (-(3 / 4) / q.ε - 1) ((3 / 4 * q.K - 1) / q.ε + 1) →
      (g : Outer → ℝ) z = (g' : Outer → ℝ) z) :
    q.averagedTest τ S₀ (q.lineVec i hg) = q.averagedTest τ S₀ (q.lineVec i hg') := by
  have := (smallRotationLaw_cayley q.S_pos τ).mass
  let Q := smallUnitAverage smallShellProfile q.S τ (smallCayleyLaw q.S_pos τ)
  have hd := smallInside_sub hg hg'
  have h₁ : S₀ (Q (q.lineVec i hd)) = 0 := hS.off_average hq hτ hd fun z hz => sub_eq_zero.2 (h z hz)
  have h₂ : q.lineVec i hg = q.lineVec i hd + q.lineVec i hg' := by
    rw [← lineVec_add hd hg']
    exact lineVec_congr _ _ (sub_add_cancel g g').symm
  change Q (S₀ (Q (q.lineVec i hg))) = Q (S₀ (Q (q.lineVec i hg')))
  rw [h₂, map_add, map_add, h₁, zero_add]

/-- Lemma 5.6, (5.38), for the additional test: the averaged small operator on the outer interval
against the averaged test. The number `N` bounds the weighted norms over the extended line of the
field with the radial cutoff `smallPlateau` and of its first derivatives. -/
theorem abs_small_averagedTest_le (hq : JoinedLinearOrderRange q) (hε : q.ε ≤ 1 / 16) (hτ : |τ| ≤ 1)
    (h : q.BasicSmall E b) (hsymm : ∀ k n, E.outer₂ k n = E.outer₂ n k)
    (hper : E.OuterForall (· ∈ smallPeriodic))
    (hsupp : E.OuterForall fun e => ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e : Outer → ℝ) z = 0)
    (hS : q.BasicWaveOperator s S₀)
    (hΛ : ∀ y : UnitSphere, ‖outerLogWeightGradient q.S (q.basicRho i) y‖ ≤ 1 / 3) {F : Smooth}
    (hF : F ∈ smallPeriodic) (hH : SmallInside (q.cut * q.averagedOuter E τ F)) {N : ℝ}
    (hN : ‖q.lineVec i (q.smallPlateau_inside hF)‖ ≤ N)
    (hN' : ∀ l, ‖q.lineVec i (q.small_outerField_inside (q.smallPlateau_inside hF) l)‖ ≤ N) :
    |⟪q.lineVec i hH, q.averagedTest τ S₀ (q.cutRadial i hF)⟫_ℝ| ≤
      q.basicSmallConstant * (b * s * N ^ 2) := by
  let g := q.smallPlateau * F
  let hg : SmallInside g := q.smallPlateau_inside hF
  have hHg : SmallInside (q.averagedOuter E τ g) :=
    (small_inside_operator hper (hg.outerAverage q.S τ)).outerAverage q.S τ
  have hT := hS.averagedTest hτ
  have e₁ : q.averagedTest τ S₀ (q.cutRadial i hF) =
      q.averagedTest τ S₀ (q.lineVec i (q.small_outerField_inside hg none)) :=
    averagedTest_congr hq hτ hS _ _ fun z hz => radial_plateau_mul hq hε F hz
  have e₂ : q.averagedTest τ S₀ (q.lineVec i hH) = q.averagedTest τ S₀ (q.lineVec i hHg) := by
    refine averagedTest_congr hq hτ hS _ _ fun z hz => ?_
    rw [averagedOuter_smallPlateau hε hτ hsupp F]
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
  exact abs_averaged_test_le hτ h hsymm hper hS hΛ hg hHg hN hN'

end JoinedParams

end NLW
