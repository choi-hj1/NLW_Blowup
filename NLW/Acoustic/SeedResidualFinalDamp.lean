module

public import NLW.Acoustic.SeedResidualFinalSum
public import NLW.Acoustic.SeedTrialOpFarDamp
import all NLW.Acoustic.SeedResidualFinalSum
import NLW.Acoustic.SeedTrialOpOuterTrial
import NLW.Acoustic.SeedTrialOpOuterVariation
import NLW.Acoustic.SeedTrialOpOuter
import NLW.Acoustic.BaseFamilySeedInputsPointwise
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The damping coefficient of the outer prescription

Section 6.1. The damping term of the outer prescription of the seed is the derivative of `k ℋ / (2
w)` in the first jet, averaged on the trial segment. This expression, with `k = 1 + 2 α`, is the
coefficient of `δ` in (3.5). It is a first-order operator along `∂_κ`, `∂_a` (`a` is the slow time)
and the scaled rotations with the coefficients `seedTrialOpDamp₁`.
-/

public section

open Finset MeasureTheory Set
open scoped BigOperators ContDiff Interval Topology

namespace NLW

open ScaledAcousticJet

local notation "Chart" => ℝ × ℝ × Space
local notation "Frame" => Option (Option (Fin 3))

section Point

variable {J a κ : ℝ} {y : UnitSphere} {e : OrthonormalBasis (Fin 3) ℝ Space} {B W : Chart → ℝ}

/-- The derivative of the damping term in the first jet of `B`. -/
private theorem fderiv_chirp_eq_dampVar (α L : ℝ) (he : e 0 = (y : Space))
    (hz : (κ, acousticOuterFirst (scaledAcousticGraphJet J B a κ y e)) ∈ outerSeedChirpDomain α L) :
    fderiv ℝ (outerSeedChirp α L) (κ, acousticOuterFirst (scaledAcousticGraphJet J B a κ y e))
        ((0 : ℝ), acousticOuterFirst (scaledAcousticGraphJet J W a κ y e)) =
      seedTrialOpDampVar α L κ (seedTrialOpInvOf (seedLinearizedFirst J B a κ y) 0)
        (seedTrialOpArgOf (seedLinearizedFirst J B a κ y) 0 (seedLinearizedFirst J W a κ y) 0) := by
  set p := acousticOuterFirst (scaledAcousticGraphJet J B a κ y e) with hp
  set r := acousticOuterFirst (scaledAcousticGraphJet J W a κ y e) with hr
  set u := seedLinearizedFirst J B a κ y with hu
  have hd : HasFDerivAt (outerSeedChirp α L) (fderiv ℝ (outerSeedChirp α L) (κ, p)) (κ, p) :=
    (((contDiffOn_outerSeedChirp α L).contDiffAt
      ((isOpen_outerSeedChirpDomain α L).mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => ((κ, p + s • r) : ℝ × AcousticOuterFirstJet)) (0, r) 0 := by
    refine (hasDerivAt_const (0 : ℝ) κ).prodMk ?_
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const r).const_add p
  have h₀ : ((κ, p) : ℝ × AcousticOuterFirstJet) = (κ, p + (0 : ℝ) • r) :=
      by rw [zero_smul, add_zero]
  have h₁ := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hd hline h₀
  have h₂ (δ : ℝ) := hasDerivAt_acousticOuterResidual_line (κ := κ) (α := α) (L :=
      L) p r 0 δ hz.2.1 hz.2.2
  have h₃ : HasDerivAt (fun s : ℝ => outerSeedChirp α L (κ, p + s • r))
      (seedTrialOpOuterVar α L κ 1 p r 0 - seedTrialOpOuterVar α L κ 0 p r 0) 0 := by
    refine ((h₂ 1).sub (h₂ 0)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    have h := acousticOuterResidual_eq_add_chirp α L κ 1 (p + s • r) 0
    change _ = acousticOuterResidual α L κ 1 (p + s • r) 0 -
        acousticOuterResidual α L κ 0 (p + s • r) 0
    rw [h]
    ring
  refine (h₁.unique h₃).trans ?_
  have h₄ : seedTrialOpOuterVar α L κ 1 p r 0 - seedTrialOpOuterVar α L κ 0 p r 0 =
      1 / 2 * ((1 + 2 * α) * ((seedTrialOpNumeratorVar α L κ p r * acousticOuterSlope α p -
        acousticOuterNumerator α L κ p * (α * r.2.1)) *
          ((acousticOuterSlope α p)⁻¹ * (acousticOuterSlope α p)⁻¹))) := by
    simp only [seedTrialOpOuterVar, div_eq_mul_inv, pow_two, mul_inv]
    ring
  rw [h₄]
  obtain ⟨c₁, -⟩ := seedLinearized_contractions (J := J) (a := a) (κ := κ) (G := B) (V := W) he
  obtain ⟨c₂, -⟩ := seedLinearized_contractions (J := J) (a := a) (κ := κ) (G := B) (V := B) he
  have hs : ∑ i, u (some (some i)) * seedLinearizedFirst J W a κ y (some (some i)) = _ := c₁
  have hs' : ∑ i, u (some (some i)) * u (some (some i)) = _ := c₂
  change _ = 1 / 2 * ((1 + 2 * α) * _)
  simp only [seedTrialOpVarN, seedTrialOpArgOf, seedTrialOpInvOf, SeedTrialOpInv.slope,
    SeedTrialOpInv.numerator, hs, hs', seedTrialOpNumeratorVar, acousticOuterSlope,
    acousticOuterNumerator, ScaledAcousticJet.slope, numerator, gradSq, acousticOuterJet]
  simp only [hp, hr, acousticOuterFirst]
  have e₁ : 2 * u none = (scaledAcousticGraphJet J B a κ y e).R := rfl
  have e₂ : 2 * seedLinearizedFirst J W a κ y none = (scaledAcousticGraphJet J W a κ y e).R := rfl
  have e₃ : u (some none) = (scaledAcousticGraphJet J B a κ y e).Ga := rfl
  have e₄ : seedLinearizedFirst J W a κ y (some none) =
      (scaledAcousticGraphJet J W a κ y e).Ga := rfl
  rw [e₁, e₂, e₃, e₄]
  ring

end Point

section Average

variable (α L κ : ℝ) (u w : Frame → ℝ)

/-- The coefficients are continuous along a segment on which the slope does not vanish. -/
theorem continuousOn_seedTrialOpDampVar (k : Frame)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, (seedTrialOpInvOf (u + t • w) 0).slope α ≠ 0) :
    ContinuousOn (fun t : ℝ => seedTrialOpDampVar α L κ (seedTrialOpInvOf (u + t • w) 0)
      (seedTrialOpArgOf (u + t • w) 0 (Pi.single k 1) 0)) (Icc 0 1) := by
  have h₁ (n : Frame) : Continuous fun t : ℝ => (u + t • w) n :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hN : Continuous fun t : ℝ => (seedTrialOpInvOf (u + t • w) 0).numerator α L κ := by
    simp only [SeedTrialOpInv.numerator, seedTrialOpInvOf]
    fun_prop
  have hs : Continuous fun t : ℝ => (seedTrialOpInvOf (u + t • w) 0).slope α := by
    simp only [SeedTrialOpInv.slope, seedTrialOpInvOf]
    fun_prop
  have hv : Continuous fun t : ℝ => seedTrialOpVarN α L κ (seedTrialOpInvOf (u + t • w) 0)
      (seedTrialOpArgOf (u + t • w) 0 (Pi.single k 1) 0) := by
    simp only [seedTrialOpVarN, seedTrialOpInvOf, seedTrialOpArgOf]
    fun_prop
  have hi := hs.continuousOn.inv₀ hw
  have hq : (fun t : ℝ => (seedTrialOpArgOf (u + t • w) 0 (Pi.single k 1) 0).q₁) =
      fun _ => (Pi.single k (1 : ℝ) : Frame → ℝ) (some none) := rfl
  have c₁ : Continuous fun t : ℝ => (seedTrialOpArgOf (u + t • w) 0 (Pi.single k 1) 0).q₁ := by
    rw [hq]
    exact continuous_const
  have hc (s : ℝ) : ContinuousOn (fun _ : ℝ => s) (Icc (0 : ℝ) 1) := continuousOn_const
  exact (hc _).mul ((hc _).mul (((hv.continuousOn.mul hs.continuousOn).sub
    (hN.continuousOn.mul ((hc _).mul c₁.continuousOn))).mul (hi.mul hi)))

private theorem integral_dampVar
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, (seedTrialOpInvOf (u + t • w) 0).slope α ≠ 0) (r : Frame → ℝ) :
    ∫ t in (0 : ℝ)..1, seedTrialOpDampVar α L κ (seedTrialOpInvOf (u + t • w) 0)
        (seedTrialOpArgOf (u + t • w) 0 r 0) = ∑ k, seedTrialOpDamp₁ α L κ u w k * r k := by
  have h : ∫ t in (0 : ℝ)..1, seedTrialOpDampVar α L κ (seedTrialOpInvOf (u + t • w) 0)
        (seedTrialOpArgOf (u + t • w) 0 r 0) =
      ∫ t in (0 : ℝ)..1, ∑ k, seedTrialOpDampVar α L κ (seedTrialOpInvOf (u + t • w) 0)
        (seedTrialOpArgOf (u + t • w) 0 (Pi.single k 1) 0) * r k :=
    intervalIntegral.integral_congr fun t _ => (seedTrialOpDampVar_sum α L κ (u + t • w) r).symm
  rw [h, intervalIntegral.integral_finsetSum fun k _ => ?_]
  · exact sum_congr rfl fun k _ => intervalIntegral.integral_mul_const _ _
  · refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact (continuousOn_seedTrialOpDampVar α L κ u w k hw).mul continuousOn_const

end Average

section Operator

variable {J a κ : ℝ} {y : UnitSphere} {e : OrthonormalBasis (Fin 3) ℝ Space} {U V W : Chart → ℝ}

/-- Section 6.1: the damping coefficient of the outer prescription at a point, for the base `U`, the
trial field `V` and the argument `W`. The functions `U` and `V` are assumed twice continuously
differentiable at the point, and the segment from `U` in the direction of `V` is assumed
nondegenerate there. -/
theorem outerSeedChirpCoefficient_eq_sum {α L c : ℝ} (he : e 0 = (y : Space))
    (hU : ContDiffAt ℝ 2 U (a, κ, (y : Space))) (hV : ContDiffAt ℝ 2 V (a, κ, (y : Space)))
    (hz : ((κ, acousticOuterFirst (scaledAcousticGraphJet J U a κ y e)),
      ((0 : ℝ), acousticOuterFirst (scaledAcousticGraphJet J V a κ y e))) ∈
        seedChirpSegmentDomain (outerSeedChirpDomain α L) c) :
    seedChirpCoefficient (outerSeedChirp α L) c 1 1
        (κ, acousticOuterFirst (scaledAcousticGraphJet J U a κ y e))
        (0, acousticOuterFirst (scaledAcousticGraphJet J V a κ y e))
        (0, acousticOuterFirst (scaledAcousticGraphJet J W a κ y e)) =
      ∑ k, seedTrialOpDamp₁ α L κ (seedLinearizedFirst J U a κ y)
        (c • seedLinearizedFirst J V a κ y) k * seedLinearizedFirst J W a κ y k := by
  set u := seedLinearizedFirst J U a κ y with hu
  set v := c • seedLinearizedFirst J V a κ y with hv
  set p := acousticOuterFirst (scaledAcousticGraphJet J U a κ y e) with hp
  set r := acousticOuterFirst (scaledAcousticGraphJet J V a κ y e) with hr
  let G : ℝ → Chart → ℝ := fun s q => U q + s * V q
  have hGj (s : ℝ) : acousticOuterFirst (scaledAcousticGraphJet J (G s) a κ y e) = p + s • r :=
    (acousticOuter_scaledAcousticGraphJet_add_mul e hU hV s).1
  have hGf (s : ℝ) : seedLinearizedFirst J (G s) a κ y = u + s • seedLinearizedFirst J V a κ y :=
    first_add_smul hU hV s
  have hseg (t : ℝ) : ((κ, p) : ℝ × AcousticOuterFirstJet) + t • (c • ((0 : ℝ), r)) =
      (κ, acousticOuterFirst (scaledAcousticGraphJet J (G (t * c)) a κ y e)) := by
    rw [hGj, smul_smul, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
  have hsegf (t : ℝ) : u + t • v = seedLinearizedFirst J (G (t * c)) a κ y := by
    rw [hGf, hv, smul_smul]
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (κ, acousticOuterFirst
      (scaledAcousticGraphJet J (G (t * c)) a κ y e)) ∈ outerSeedChirpDomain α L := fun t ht => by
    rw [← hseg]
    exact hz t ht
  have hw : ∀ t ∈ Icc (0 : ℝ) 1, (seedTrialOpInvOf (u + t • v) 0).slope α ≠ 0 := fun t ht => by
    rw [hsegf]
    exact (hmem t ht).2.2
  have h₁ : seedChirpCoefficient (outerSeedChirp α L) c 1 1 (κ, p) (0, r)
      (0, acousticOuterFirst (scaledAcousticGraphJet J W a κ y e)) =
        seedChirpAverage (outerSeedChirp α L) c ((κ, p), (0, r))
          (0, acousticOuterFirst (scaledAcousticGraphJet J W a κ y e)) := by
    rw [seedChirpCoefficient, one_smul, one_smul]
  rw [h₁, seedChirpAverage_apply (isOpen_outerSeedChirpDomain α L)
      (contDiffOn_outerSeedChirp α L) hz,
    ← integral_dampVar α L κ u v hw]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  change fderiv ℝ (outerSeedChirp α L) (((κ, p) : ℝ × AcousticOuterFirstJet) +
      t • (c • ((0 : ℝ), r))) _ =
    seedTrialOpDampVar α L κ (seedTrialOpInvOf (u + t • v) 0) (seedTrialOpArgOf (u + t • v) 0 _ 0)
  rw [hseg, hsegf]
  exact fderiv_chirp_eq_dampVar α L he (hmem t ht)

end Operator

end NLW
