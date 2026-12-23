module

public import NLW.Acoustic.SeedResidualFinalOuter
public import NLW.Acoustic.SeedResidualFinalBall
public import NLW.Acoustic.SeedResidualFinalTransfer
public import NLW.Acoustic.SeedLinearizedLeading
import NLW.Acoustic.BaseFamilySeedInputsField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The joined operator of a trial field in terms of the two prescriptions

Section 6.1, with the damping `δ`. Let `v`, `u` be smooth joined fields. The joined operator with
the large coefficient `P₁` and the small part `seedTrialOpTotal + δ seedTrialOpTotalDamping` of `v`
is applied to `u`.

* For `κ ≥ K` its component on the ball is the physical prescription of `v`, applied to `u`.
* For `low < κ < K` its outer component is the sum of the two prescriptions with the weights
  `θ d_b ε² / (4 κ)` and `(1 - θ) d_b ε`, where `θ = seedTrialOpBlend` is zero for `κ ≤ 0.91 K` and
  one for `κ ≥ 0.94 K` (proved in `SeedResidualFinalSlots`, `smoothOperator_outer`).

The number `low` is at least `1 - ε ^ (1/8) / 2`, where the left cutoff is one. The regularity of
the coefficients, the relation between `P₁` and the base, and the lower bounds of the denominators
are hypotheses, collected in `SeedResidualFinalData`.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

open JoinedParams (hyperbolicRadius)

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Outer" => ℝ × Slow
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Slow
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Frame" => Option (Option (Fin 3))
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The data of a smooth trial field `v` for the pointwise formulas: the radial profile `g`, the
coefficients of the background on the outer interval, the outer representation `A` of the
approximation `P` above the height `low`, which vanishes on the unit sphere for `K / 2 < κ < K`, the
large coefficient `P₁`, the regularity of the coefficients with their cutoff, the conditions on the
denominators, and that the two operators of `v` are small operators of some order and some size. The
size does not matter here: the periodicity and the condition at the interface are used. -/
structure SeedResidualFinalData (m a M : ℕ) (q : JoinedParams) (g : ℝ → ℝ) (P : Cover → ℝ)
    (A P₁ : Smooth) (low : ℝ) (v : q.fieldSpace) : Prop where
  profile : SeedTrialOpProfile q g
  far : SeedTrialOpFarAll (M + 1) q
  edge : q.ε ^ (1 / 8 : ℝ) < 3 / 20
  base : SeedResidualFinalBase q P A low
  cutoff : 1 - q.ε ^ (1 / 8 : ℝ) / 2 ≤ low
  support : ∀ w : Outer, ‖w.2.2‖ = 1 → 1 / 2 * q.K < 1 + q.ε * w.1 → 1 + q.ε * w.1 < q.K →
    (A : Outer → ℝ) w = 0
  wave : SeedTrialOpWaveBase m a q A P₁
  second : ∀ k n, SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
    (seedTrialOpFarD₂ q A (v : Ball × Smooth).2 k n)
  first : ∀ k, SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
    (seedTrialOpFarD₁ q A (v : Ball × Smooth).2 k)
  gap : SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q) (seedTrialOpFarGap q A)
  rate : SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
      (seedTrialOpFarGapRate q A)
  damp : ∀ k, SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
    fun z => q.ε / 2 * seedTrialOpFarDamp₁ q q.α A (v : Ball × Smooth).2 k z
  ball : SeedTrialOpBallAdmissible q g ((v : Ball × Smooth).1 : Slow → ℝ)
  slope : ∀ z, SeedTrialOpFarRegion q z → seedTrialOpFirstAt q A z none ≠ 0
  radial : ∀ z, SeedTrialOpFarRegion q z → seedTrialOpFirstAt q 0 z none ≠ 0
  small : ∃ (k : ℕ) (η : ℝ), (seedTrialOpTotal q g A P₁ v).Small q k η
  smallDamping : ∃ (k : ℕ) (η : ℝ), (seedTrialOpTotalDamping q g A v).Small q k η

namespace SeedResidualFinalData

variable {m a M : ℕ} {q : JoinedParams} {g : ℝ → ℝ} {P : Cover → ℝ} {A P₁ : Smooth} {low : ℝ}
  {v : q.fieldSpace} (H : SeedResidualFinalData m a M q g P A P₁ low v)

include H

/-- The small part of the joined operator satisfies the condition at the interface: for
`0.95 K < κ < 1.4 K` and for every smooth function on the ball its outer formula is the outer
representation of its formula on the ball. -/
theorem transition (δ : ℝ) :
    (seedTrialOpTotal q g A P₁ v + δ • seedTrialOpTotalDamping q g A v).LineTransition q := by
  obtain ⟨k, η, h₁⟩ := H.small
  obtain ⟨k', η', h₂⟩ := H.smallDamping
  exact seedResidual_transition_add_smul h₁.transition h₂.transition δ

/-- The part on the ball of the small operator for `κ > 0.9 K`. -/
theorem smallBall_eq (δ : ℝ) (f : Ball) {y : Slow} (hy : 9 / 10 * q.K < q.ballKappa y.2) :
    (q.smallBall (seedTrialOpTotal q g A P₁ v + δ • seedTrialOpTotalDamping q g A v)
        f : Slow → ℝ) y =
      seedTrialOpBlend q.K (q.ballKappa y.2) *
        (seedInputsBallTrial q.α q.ε δ q.Ω g stdBasis ((v : Ball × Smooth).1 : Slow →
            ℝ) (f : Slow → ℝ) y -
          (q.ballOperator f : Slow → ℝ) y) := by
  have hv := joinedSmoothAlgebra_contDiff (v : Ball × Smooth).1
  have hz {E : JoinedSmallOperator} (h : E.BallForall (· = 0)) : (q.smallBall E f : Slow →
      ℝ) y = 0 := by
    have h₀ : q.smallBall E f = 0 := by
      rw [q.smallBall_apply]
      simp only [h.1 _ _, h.2.1 _, h.2.2, zero_mul, sum_const_zero, add_zero]
    rw [h₀]
    rfl
  rw [seedResidual_smallBall_add_smul, seedTrialOpTotal, seedTrialOpTotalDamping,
    seedResidual_smallBall_add, seedResidual_smallBall_add, seedResidual_smallBall_add,
    hz (E := seedTrialOpFarE q A (v : Ball × Smooth).2) ⟨fun _ _ => rfl, fun _ => rfl, rfl⟩,
    hz (E := seedTrialOpWaveShift q A P₁) ⟨fun _ _ => rfl, fun _ => rfl, rfl⟩,
    hz (E := seedTrialOpFarDamping q A (v : Ball × Smooth).2) ⟨fun _ _ => rfl, fun _ => rfl, rfl⟩,
    smallBall_seedTrialOpBallPart H.profile hv H.ball f hy,
    smallBall_seedTrialOpDampingPart H.profile hv H.ball f y,
    seedResidual_ballTrial_split (δ := δ)]
  ring

/-- Section 6.1: for `κ ≥ K` the component on the ball of the joined operator is the physical
prescription with the damping. The functions `v` and `u` are read in the variables of the ball. -/
theorem smoothOperator_ball (δ : ℝ) (u : q.fieldSpace) {y : Slow} (hy : q.K ≤ q.ballKappa y.2) :
    ((q.smoothOperator P₁ (seedTrialOpTotal q g A P₁ v + δ • seedTrialOpTotalDamping q g A v) 0
        0 u).1 :
        Slow → ℝ) y =
      seedInputsBallTrial q.α q.ε δ q.Ω g stdBasis (q.readBall (v : Ball × Smooth) : Slow → ℝ)
        (q.readBall (u : Ball × Smooth) : Slow → ℝ) y := by
  have hK := q.K_pos
  have h₁ : 9 / 10 * q.K < q.ballKappa y.2 := by linarith only [hy, hK]
  have hc : ContinuousAt (fun y' : Slow => q.ballKappa y'.2) y :=
    (q.continuous_ballKappa.comp continuous_snd).continuousAt
  have hread (z : q.fieldSpace) : ((z : Ball × Smooth).1 : Slow → ℝ) =ᶠ[𝓝 y]
      (q.readBall (z : Ball × Smooth) : Slow → ℝ) := by
    filter_upwards [hc.eventually (lt_mem_nhds h₁)] with y' h₃
    exact (q.readBall_eq_ball z.2 h₃).symm
  rw [q.lineOperator_ball (H.transition δ) P₁ u hy]
  change (q.ballOperator (u : Ball × Smooth).1 : Slow → ℝ) y + (q.smallBall _ _ : Slow → ℝ) y = _
  rw [H.smallBall_eq δ _ h₁, seedTrialOpBlend_eq_one hK (by linarith only [hy, hK]), one_mul,
    add_sub_cancel]
  exact seedResidual_ballTrial_congr (hread v) (hread u)

end SeedResidualFinalData

end NLW
