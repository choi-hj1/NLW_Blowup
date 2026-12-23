module

public import NLW.Acoustic.SeedResidualFinalPull
public import NLW.Acoustic.SeedResidualFinalDamp
public import NLW.Acoustic.SeedLinearizedRadialOperator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The outer prescription of the seed in the outer variables

Section 3.1, (3.5), and Section 6.1. At a point with `0.85 < κ < K` at which the approximation of
the seed is the given function `A` of the outer variables, the outer prescription with the trial
field `d_b⁻¹ V` and the argument `d_b⁻¹ F`, multiplied by `d_b ε`, is the operator
`seedLinearizedFar` with the coefficients of `A` and `V`, plus `δ ε / 2` times the first-order
operator with the averaged coefficients `seedTrialOpFarDamp₁`. The segment of the trial field is
assumed nondegenerate. -/

public section

open Finset Set
open scoped ContDiff Topology

namespace NLW

open JoinedParams (hyperbolicRadius)

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Outer" => ℝ × Slow
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Frame" => Option (Option (Fin 3))

/-- The damping term of the outer prescription with the correction `A` of the base and the trial
field `V`, applied to `F`, at a point. The factor `δ` is not included. -/
@[expose] noncomputable def seedResidualFarDamp (q : JoinedParams) (A V F : Smooth)
    (z : Outer) : ℝ :=
  q.ε / 2 * ∑ k : Frame, seedTrialOpFarDamp₁ q q.α A V k z *
      (seedTrialOpHatApply q k F : Outer → ℝ) z

variable {q : JoinedParams} {M : ℕ} (hq : SeedTrialOpFarAll (M + 1) q)

include hq

/-- Section 6.1: the outer prescription with trial field `f` and argument `h`, multiplied by `d_b
ε`, at a point with `low < κ < K`. For `0.85 < κ < K` the functions `f` and `h` are assumed to be
`d_b⁻¹ V` and `d_b⁻¹ F` in the variables of the ball. The segment from the base in the direction of
`f` is assumed nondegenerate at the point. -/
theorem seedResidual_outerTrial_eq {g : ℝ → ℝ} (hg : SeedTrialOpProfile q g)
    {P : Cover → ℝ} {A : Smooth}
    {low : ℝ} (hA : SeedResidualFinalBase q P A low) {V F : Smooth} {f h : Slow → ℝ}
    (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h)
    (hV : ∀ y : Slow, SeedLinearizedHeight q (q.ballKappa y.2) → f y = (q.readOuter V : Slow → ℝ) y)
    (hF : ∀ y : Slow, SeedLinearizedHeight q (q.ballKappa y.2) → h y = (q.readOuter F : Slow → ℝ) y)
    (δ : ℝ) {z : Slow} (h₁ : low < q.ballKappa z.2) (h₂ : q.ballKappa z.2 < q.K)
    {e : OrthonormalBasis (Fin 3) ℝ Space} (he : e 0 = (sphereNormalize z.2 : Space))
    (hseg : let κ := seedInputsHeight q.α q.L z.2
      let jet := fun G : Chart → ℝ =>
        scaledAcousticGraphJet (nullSphereRadius (q.α * q.L)) G 0 κ (sphereNormalize z.2) e
      ((κ, acousticOuterFirst
          (jet (seedShellBase q.K q.ε q.Ω (seedRadialPotential q.α q.L g) P z.1))),
        ((0 : ℝ), acousticOuterFirst (jet (seedInputsNullField q.α q.L q.ε q.Ω f z.1)))) ∈
          seedChirpSegmentDomain (outerSeedChirpDomain q.α q.L) (q.ε / 2)) :
    q.amplitudeAt (hyperbolicRadius z.2) * q.ε *
        seedInputsOuterTrial q.α q.L q.K q.ε δ q.Ω (seedRadialPotential q.α q.L g) P e f h z =
      seedLinearizedFar q A V F (q.readPoint z) + δ *
          seedResidualFarDamp q A V F (q.readPoint z) := by
  have hz : SeedLinearizedHeight q (q.ballKappa z.2) := ⟨hA.low_ge.trans_lt h₁, h₂⟩
  obtain ⟨hU, u₁, u₂⟩ := seedResidual_base_jets hq hg hA h₁ h₂
  obtain ⟨hV₀, -, -, v₀⟩ := seedResidual_field_jets hq hf hV hz
  obtain ⟨hF₀, w₁, w₂, -⟩ := seedResidual_field_jets hq hh hF hz
  set c := (q.amplitudeAt (hyperbolicRadius z.2))⁻¹ with hc
  set w := q.readPoint z with hw
  have hκ : 1 + q.ε * w.1 = q.ballKappa z.2 := by
    change 1 + q.ε * ((q.ballKappa z.2 - 1) / q.ε) = _
    rw [mul_div_cancel₀ _ q.eps_pos.ne', add_sub_cancel]
  have s₁ := outerSeedTrialOperator_eq_sum (α := q.α) (L := q.L) (c := q.ε / 2) he hU hV₀ hF₀ hseg
  have s₂ := outerSeedChirpCoefficient_eq_sum (W := seedInputsNullField q.α q.L q.ε q.Ω h z.1)
    (α := q.α) (L := q.L) (c := q.ε / 2) he hU hV₀ hseg
  dsimp only at s₁
  rw [u₁, u₂, v₀] at s₁
  rw [u₁, v₀] at s₂
  have t₂ (C : Frame → Frame → ℝ) : ∑ k, ∑ n, C k n * seedLinearizedIterated
      (nullSphereRadius (q.α * q.L)) (seedInputsNullField q.α q.L q.ε q.Ω h z.1) 0 (q.ballKappa z.2)
        (sphereNormalize z.2 : Space) k n = q.ε⁻¹ * q.ε⁻¹ * c * ∑ k, ∑ n, C k n *
          (seedTrialOpHatApply q k (seedTrialOpHatApply q n F) : Outer → ℝ) w := by
    simp only [mul_sum, w₂]
    exact sum_congr rfl fun k _ => sum_congr rfl fun n _ => by ring
  have t₁ (C : Frame → ℝ) : ∑ k, C k * seedLinearizedFirst (nullSphereRadius (q.α * q.L))
      (seedInputsNullField q.α q.L q.ε q.Ω h z.1) 0 (q.ballKappa z.2)
          (sphereNormalize z.2 : Space) k =
        q.ε⁻¹ * c * ∑ k, C k * (seedTrialOpHatApply q k F : Outer → ℝ) w := by
    simp only [mul_sum, w₁]
    exact sum_congr rfl fun k _ => by ring
  have hsplit : seedInputsOuterTrial q.α q.L q.K q.ε δ q.Ω (seedRadialPotential q.α q.L g) P
      e f h z =
      q.ε / 2 * ((q.ε⁻¹ * q.ε⁻¹ * c * ∑ k, ∑ n, seedTrialOpFarC₂ q q.α A V k n w *
          (seedTrialOpHatApply q k (seedTrialOpHatApply q n F) : Outer → ℝ) w +
        q.ε⁻¹ * c * ∑ k, seedTrialOpFarC₁ q q.α A V k w *
            (seedTrialOpHatApply q k F : Outer → ℝ) w) +
          δ * (q.ε⁻¹ * c * ∑ k, seedTrialOpFarDamp₁ q q.α A V k w *
            (seedTrialOpHatApply q k F : Outer → ℝ) w)) := by
    simp only [seedTrialOpFarC₂, seedTrialOpFarC₁, seedTrialOpFarDamp₁, hκ, ← t₂, ← t₁]
    exact congrArg (q.ε / 2 * ·) (congrArg₂ (· + ·) s₁ (congrArg (δ * ·) s₂))
  have hA' := (q.amplitudeAt_pos (hyperbolicRadius z.2)).ne'
  have hε := q.eps_pos.ne'
  rw [hsplit, seedLinearizedFar, seedResidualFarDamp, hc]
  field_simp

end NLW
