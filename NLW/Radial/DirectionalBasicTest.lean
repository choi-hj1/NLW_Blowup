module

public import NLW.Radial.DirectionalBasicExtra

import all NLW.Radial.JoinedLinearBasicTest
import all NLW.Radial.JoinedLinearBasicExtra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The additional test with the directional averages as a test operator

Section 5.4, the additional test (5.41) with the directional averages. The directional average on
`L²` commutes with the flows of `∂ₓ`, `∂_Ω` and of all rotations. Hence the averaged test `S_τ = Π_τ
S₀ Π_τ` has the same bounds of the commutators with these flows as `S₀`. For a coefficient `e` with
bounded derivatives along `∂ₓ`, `∂_Ω` and the rotations the operator `[S_τ, e] ∂ₓ` is bounded by a
constant times the size of `S₀` times the bound of `e`. These statements are for `|τ| ≤ 1`, with the
stated hypotheses on `S₀`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

namespace JoinedParams

variable {q : JoinedParams} {s b τ : ℝ}
  {S₀ : Lp ℝ 2 (smallLineMeasure q.S) →L[ℝ] Lp ℝ 2 (smallLineMeasure q.S)}

private theorem lip_directionalTest {T : AcousticTranslationFlow (Lp ℝ 2 (smallLineMeasure q.S))}
    (hS : SmallLip T S₀ s)
    (hs : 0 ≤ s) (hT : haveI := (smallRotationLaw_cayley q.S_pos τ).mass
      ∀ t u, T.act t (directionalLineAverage smallShellProfile q.S q.Ω τ (smallCayleyLaw q.S_pos τ)
          u) =
        directionalLineAverage smallShellProfile q.S q.Ω τ (smallCayleyLaw q.S_pos τ) (T.act t u)) :
    SmallLip T (q.directionalBasicTest τ S₀) s := by
  have := (smallRotationLaw_cayley q.S_pos τ).mass
  intro t u
  let Q := directionalLineAverage smallShellProfile q.S q.Ω τ (smallCayleyLaw q.S_pos τ)
  have hQ (v) : ‖Q v‖ ≤ ‖v‖ := norm_directionalLineAverage_apply_le smallShellProfile q.Ω v
  change ‖T.act t (Q (S₀ (Q u))) - Q (S₀ (Q (T.act t u)))‖ ≤ _
  rw [hT, ← hT t u, ← map_sub]
  exact (hQ _).trans ((hS t (Q u)).trans (mul_le_mul_of_nonneg_left (hQ u) (by positivity)))

private theorem gain_directional_tame {c : Smooth} (h : q.DirectionalBasicTame c b)
    (hc : SmallBounded (smallLineFun c) (q.basicFlowSize * b)) (hτ : |τ| ≤ 1) :
    haveI := (smallRotationLaw_cayley q.S_pos τ).mass
    SmallGain (flowDeriv (smallOuterFlow q.S q.Ω none).lpFlow 0)
      (directionalLineAverage smallShellProfile q.S q.Ω τ (smallCayleyLaw q.S_pos τ))
        (smallMul (smallLineMeasure q.S) hc) (q.averageConstant * (q.basicFlowSize * b)) := by
  have := (smallRotationLaw_cayley q.S_pos τ).mass
  intro u u' hu
  exact (smallRegularizer_directionalAverage (S := q.S) smallShellProfile q.Ω
    (smallRotationLaw_cayley q.S_pos τ) hτ).gain (h.smallTestOperator hc) none (by simp)
      ((joinedBasicGeometry_deriv q.Ω none u u').2 hu)

variable {ρ : Space → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ y, 0 < ρ y) {Λ : ℝ}
  (hΛ : ∀ y : UnitSphere, ‖outerLogWeightGradient q.S ρ y‖ ≤ Λ)

/-- Section 5.4: the averaged test `Π_τ S₀ Π_τ`, with the directional averages, is symmetric of size
`s`, and its commutators with the flows of the derivatives and of the averages are at most `s |t|`.
The flows do not depend on the weight `ρ` of the representation. -/
theorem BasicWaveOperator.directionalBasic_testOperator (h : q.BasicWaveOperator s S₀) (hτ : |τ| ≤
    1) :
    SmallTestOperator (smallOuterGeometry q.S q.Ω hρ hpos hΛ).frame
      (fun j => (smallAuxFlow q.S 0 j).lpFlow) (q.directionalBasicTest τ S₀) s where
  norm_le := (h.directionalBasicTest hτ).norm_le
  symm := (h.directionalBasicTest hτ).symm
  lip l := by
    have := (smallRotationLaw_cayley q.S_pos τ).mass
    exact lip_directionalTest (h.test.lip l) h.nonneg fun t u =>
      directionalLineAverage_outerFlow _ q.Ω (smallRotationLaw_cayley q.S_pos τ) l t u
  lip_aux j := by
    have := (smallRotationLaw_cayley q.S_pos τ).mass
    exact lip_directionalTest (h.test.directionalBasic.lip_aux j) h.nonneg fun t u =>
      directionalLineAverage_auxFlow _ q.Ω (smallRotationLaw_cayley q.S_pos τ) j t u

/-- Section 5.4: for a coefficient `e` with derivatives along `∂ₓ`, `∂_Ω` and the rotations bounded
by `b` the operator `[Π_τ S₀ Π_τ, e] ∂ₓ` is bounded, uniformly in the width of the average. -/
theorem DirectionalWaveOperator.directionalBasic_smallGain (h : q.DirectionalWaveOperator s S₀) (hτ
    : |τ| ≤ 1)
    {e : Smooth} (he : q.DirectionalBasicTame e b) {C : ℝ} (hc : SmallBounded (smallLineFun e) C) :
    SmallGain ((smallOuterGeometry q.S q.Ω hρ hpos hΛ).frame.deriv none) (q.directionalBasicTest τ
        S₀)
      (smallMul (smallLineMeasure q.S) hc)
        ((2 * q.averageConstant + 3) * (s * (q.basicFlowSize * b))) := by
  have := (smallRotationLaw_cayley q.S_pos τ).mass
  let p := q.basicFlowSize * b
  have hb := he.nonneg
  have hbp : b ≤ p := le_mul_of_one_le_left hb one_le_basicFlowSize
  have hp : 0 ≤ p := hb.trans hbp
  have hs := h.nonneg
  have hM : 1 ≤ q.averageConstant := one_le_smallUnitConstant _ _
  have hc' : SmallBounded (smallLineFun e) p := ⟨hc.1, fun z =>
    (he.value (z := (z.1, joinedLinearTorusRep z.2.1, (z.2.2 : Space)))
      (mem_sphere_zero_iff_norm.1 z.2.2.2)).trans hbp⟩
  have hmul : smallMul (smallLineMeasure q.S) hc = smallMul (smallLineMeasure q.S) hc' := by
    ext1 u
    apply Lp.ext
    filter_upwards [smallMul_ae hc u, smallMul_ae hc' u] with z h₁ h₂
    rw [h₁, h₂]
  have hz : (smallOuterGeometry q.S q.Ω hρ hpos hΛ).frame.weight none = 0 :=
    smallOuterGeometry_central_radial.frame.weight_eq_zero
  have hX : (smallOuterGeometry q.S q.Ω hρ hpos hΛ).frame.deriv none =
      flowDeriv (smallOuterFlow q.S q.Ω none).lpFlow 0 := by
    unfold SmallFrame.deriv
    rw [hz]
    rfl
  rw [hX, hmul]
  refine (gain_test_coefficient (joinedBasicAverage_directional _ q.Ω (smallRotationLaw_cayley
      q.S_pos τ)
    hτ none) (norm_smallMul_le hc' hp) h.test.norm_le (h.smallTest.comm none) (h.gain_space hc' hb
        he.wordBound)
      (mul_nonneg hs hb) (gain_directional_tame he hc' hτ) (by positivity)).mono ?_
  have h₁ := mul_le_mul_of_nonneg_left hbp hs
  change 2 * (q.averageConstant * p * s) + s * b + 2 * (p * s) ≤
    (2 * q.averageConstant + 3) * (s * p)
  linarith

end JoinedParams

end NLW
